import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 108864805060668) (lf 57349)) (node (lf 85837127663781805736280084) (lf 954842294161932304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 927841585239539766) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 990868891083964428) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731907719) (lf 107212585041944) (lf 1098992666073202768) (lf 9731907719)) (node (lf 100616656707719) (lf 102265856147484) (lf 100616656707719) (lf 100616656707719)) (node (lf 1495254455284219916) (lf 13153853488) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 8121147507) (lf 9002947938064399990804) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892968591) (lf 837765199141748782) (lf 13892968591) (lf 13892968591)) (node (lf 59926672416781) (lf 113261778632782) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832803989) (lf 6567707497755597504520) (lf 14832803989) (lf 14832803989)) (node (lf 3293461) (lf 1044928579018031146) (lf 3293461) (lf 3293461))) (node (node (lf 954862087250813060) (lf 756688309945827344) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098977826827436180) (lf 837764097012875308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12986944728738600452128) (lf 8559955859918876213260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293511) (lf 945870276460675120) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204359) (lf 3359103) (lf 1098992666072973372) (lf 1204359)) (node (lf 1319055) (lf 98967322034200) (lf 1319055) (lf 1319055)) (node (lf 14027382981) (lf 113258019946574) (lf 14027382981) (lf 14027382981)) (node (lf 7584211047) (lf 7748398204264028389396) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 113262784528412) (lf 2885902347) (lf 2885902347)) (node (lf 101716168319113) (lf 954858784151683100) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965263) (lf 111063828521034) (lf 7583965263) (lf 7583965263)) (node (lf 8255332411) (lf 1044925280483147812) (lf 8255332411) (lf 8255332411))) (node (node (lf 82209907429036952849055752) (lf 12080930912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 91276186993368266130636814) (lf 954865386858905658) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761493) (lf 74770817613832) (lf 1761493) (lf 1761493)) (node (lf 3260709) (lf 1098986072627380266) (lf 3260709) (lf 3260709))) (node (node (lf 14429905047) (lf 98965710405648) (lf 14429905047) (lf 14429905047)) (node (lf 101167352037526) (lf 94566322405420) (lf 101167352037526) (lf 101167352037526)) (node (lf 1892547) (lf 765688909715030028) (lf 1892547) (lf 1892547)) (node (lf 3342673) (lf 97863783120946) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 107213659176976) (lf 111063828627530) (lf 11074084997)) (node (lf 352291) (lf 774702706307989528) (lf 352291) (lf 352291)) (node (lf 1712265) (lf 8322482288) (lf 1712265) (lf 1712265)) (node (lf 13577312605488242360368) (lf 7748434233061047418900) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 15944059559941) (lf 107214867333178) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 116555749425180) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 1044946171204460618) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 974959) (lf 107763146260516) (lf 974959) (lf 974959))) (node (node (lf 5570256915) (lf 981891933633462330) (lf 5570256915) (lf 5570256915)) (node (lf 1369155862660481040) (lf 11275206752) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 120410617757850) (lf 936823494652952584) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457327) (lf 97863783039024) (lf 3457327) (lf 3457327))) (node (node (lf 12416393367) (lf 6715389541134645952528) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 954858786567913518) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 828739301277106188) (lf 15638241477) (lf 15638241477)) (node (lf 3408225) (lf 9002920932959310135346) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 107212584484888) (lf 8117504250012521594950) (lf 11208351879)) (node (lf 125906229469349) (lf 837753101091291160) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053962173398212802) (lf 990868890211549196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528306159701) (lf 1044916484390223892) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973575) (lf 981891932693938220) (lf 1140973575) (lf 1140973575)) (node (lf 1417261) (lf 963864889532268588) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 1099005860212703327) (lf 64327672045651) (lf 64327672045651)) (node (lf 3482023) (lf 107763280085030) (lf 3482023) (lf 3482023))) (node (node (lf 46731190542357) (lf 117660831318102) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 927840490828185644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8389369941) (lf 9002947931467330224136) (lf 8389369941) (lf 8389369941)) (node (lf 3178809) (lf 108864805060656) (lf 3178809) (lf 3178809))) (node (node (lf 12550627475) (lf 783705508053106704) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 102266661994554) (lf 68723570860061) (lf 68723570860061)) (node (lf 127558852591782) (lf 990899679557025804) (lf 127558852591782) (lf 127558852591782)) (node (lf 3309929) (lf 891820490707484728) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548869) (lf 3375481) (lf 120959433146428) (lf 548869)) (node (lf 270363) (lf 79173159485456) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 100063075106870) (lf 56630687948871) (lf 56630687948871)) (node (lf 7181262891) (lf 1098955282677858316) (lf 7181262891) (lf 7181262891))) (node (node (lf 92918464454789) (lf 107212585271320) (lf 1044956067077619804) (lf 92918464454789)) (node (lf 127005338427527) (lf 11275272220) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535523139655) (lf 127550328922160) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986798647) (lf 9003056024455457079316) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361898509) (lf 107214061568046) (lf 44531361898509) (lf 44531361898509)) (node (lf 59927477723149) (lf 12080971872) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206597) (lf 7674512142180183867400) (lf 134705007206597) (lf 134705007206597)) (node (lf 3391773) (lf 828755793951522858) (lf 3391773) (lf 3391773))) (node (node (lf 3691192343) (lf 6715299469142098378768) (lf 3691192343) (lf 3691192343)) (node (lf 65424767508519) (lf 954857685445673004) (lf 65424767508519) (lf 65424767508519)) (node (lf 942181) (lf 882795696313630732) (lf 942181) (lf 942181)) (node (lf 3342667) (lf 1098992666072973360) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 3539327) (lf 1099005860212703292) (lf 1597579)) (node (lf 87971266216078) (lf 954855490180513816) (lf 87971266216078) (lf 87971266216078)) (node (lf 1712327) (lf 981901273442500692) (lf 1712327) (lf 1712327)) (node (lf 7449960495) (lf 81367887380500) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403029131) (lf 13087014940) (lf 10403029131) (lf 10403029131)) (node (lf 828755251310133384) (lf 100067638165532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 120959433171036) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727732084797) (lf 8117369123332002562084) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 114908697043081) (lf 12080930940) (lf 114908697043081) (lf 114908697043081)) (node (lf 96218744414351) (lf 102265856655418) (lf 96218744414351) (lf 96218744414351)) (node (lf 14363033752) (lf 74774038839304) (lf 14363033752) (lf 14363033752)) (node (lf 3211559) (lf 936842188229836842) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301653) (lf 774711504548495376) (lf 31337759301653) (lf 31337759301653)) (node (lf 171527639580696) (lf 954862088726675502) (lf 171527639580696) (lf 171527639580696)) (node (lf 1990851) (lf 107761535156236) (lf 1990851) (lf 1990851)) (node (lf 3293523) (lf 936856486578618418) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221601413) (lf 107214464483344) (lf 114362363510864) (lf 13221601413)) (node (lf 1400995) (lf 7822203197156533583896) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 107761267105800) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 828743699323617300) (lf 8255348851) (lf 8255348851))) (node (node (lf 3020136461) (lf 11275624560) (lf 3020136461) (lf 3020136461)) (node (lf 129204361732267) (lf 119855089664028) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 1044949469739343952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3162371) (lf 936838889694953508) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 102265521143866) (lf 12013707411) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 11275305072) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555816989) (lf 1098953083654209544) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244337) (lf 936849882931986480) (lf 3244337) (lf 3244337))) (node (node (lf 12416393365) (lf 7895981161854204739600) (lf 12416393365) (lf 12416393365)) (node (lf 67624059232299) (lf 95665834033198) (lf 67624059232299) (lf 67624059232299)) (node (lf 15369543845) (lf 828739304498331660) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 9002947954557074407474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 878297595049787416) (lf 1044943972449714246) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 954846690329395224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8634058124478159274122) (lf 107762072412180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681428) (lf 936856484565352468) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723147) (lf 94565516730412) (lf 5301723147) (lf 5301723147)) (node (lf 59926672416811) (lf 94569275260972) (lf 59926672416811) (lf 59926672416811)) (node (lf 1531287650685304852) (lf 630578717843881992) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227913) (lf 1044942876830400550) (lf 3227913) (lf 3227913))) (node (node (lf 10182981046450943836164) (lf 119859854573658) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973740181) (lf 98967590010924) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832845012) (lf 9003001974662858768392) (lf 14832845012) (lf 14832845012)) (node (lf 3522875) (lf 120959433146416) (lf 3522875) (lf 3522875))) (node (node (lf 14698373275) (lf 954862086713409552) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 116560312926292) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 13282196226605860044900) (lf 7674737324360576057356) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244397) (lf 1044942878038360120) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 548875) (lf 3506553) (lf 936857579513495612) (lf 548875)) (node (lf 221207) (lf 774702701744455704) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 102262098362426) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584194667) (lf 882796796362145812) (lf 7584194667) (lf 7584194667))) (node (node (lf 11342585993) (lf 95668450738204) (lf 11342585993) (lf 11342585993)) (node (lf 8486322021408760414342) (lf 819749693805658140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300559) (lf 107764085678130) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306077753) (lf 7674611236765148987428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 107214061666350) (lf 44531361882121) (lf 44531361882121)) (node (lf 95119165653132) (lf 837769597523804214) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002017000365523092) (lf 882795696045195272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3359007) (lf 93465736609834) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 8043465042451602014224) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855654) (lf 963864885774172204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 106994141370981130044981282) (lf 738667311950757900) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359055) (lf 1098999263142838320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 872488965) (lf 116561319460899) (lf 945864786552963142) (lf 872488965)) (node (lf 2214797329) (lf 92369178263576) (lf 2214797329) (lf 2214797329)) (node (lf 15637995657) (lf 116556286525524) (lf 15637995657) (lf 15637995657)) (node (lf 62129856946257) (lf 990873288056373268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624270987) (lf 94569275613228) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 12080578588) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 13154222175) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329235005) (lf 936838887815741476) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 936836693155233932) (lf 963877534855512118) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11745411214) (lf 113260972933198) (lf 11745411214) (lf 11745411214)) (node (lf 104576584825608357357895706) (lf 7674647250169005228040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162411) (lf 990885383758381098) (lf 3162411) (lf 3162411))) (node (node (lf 10330320810210796666888) (lf 837761899331797008) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416639145) (lf 98967724458030) (lf 12416639145) (lf 12416639145)) (node (lf 1876069) (lf 990868890009862156) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 107764085784626) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 954870333050617872) (lf 115461875138642) (lf 1105927)) (node (lf 1315106069726666786) (lf 927840489486008344) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 7181262859) (lf 74774039224328) (lf 7181262859) (lf 7181262859)) (node (lf 8255332435) (lf 8117396136133673811988) (lf 8255332435) (lf 8255332435))) (node (node (lf 774698310208405636) (lf 98967589773356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167055019) (lf 8053981212) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410819158163) (lf 1044950569250971730) (lf 120410819158163) (lf 120410819158163)) (node (lf 3227907) (lf 1044925280752042020) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 113262784806990) (lf 12013756563) (lf 12013756563)) (node (lf 102816485367955) (lf 6862972516317008347180) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241869853) (lf 990899679288590344) (lf 6241869853) (lf 6241869853)) (node (lf 3227955) (lf 13153828912) (lf 3227955) (lf 3227955))) (node (node (lf 6789122479188201341064) (lf 774698308798349328) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550600218) (lf 100067638509622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 990868890009960460) (lf 7986815079) (lf 7986815079)) (node (lf 3228003) (lf 990889781804892210) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13745036271621) (lf 878301993096364056) (lf 1098989367538319434) (lf 13745036271621)) (node (lf 1368103) (lf 981868288093667352) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 1098959680724262932) (lf 7315628107) (lf 7315628107)) (node (lf 134706483601589) (lf 107762072518676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731956875) (lf 94566322036780) (lf 9731956875) (lf 9731956875)) (node (lf 33538124898317) (lf 837765199477293102) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916693) (lf 7453115184498247565320) (lf 14295916693) (lf 14295916693)) (node (lf 3244301) (lf 8560226090190170095654) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190661) (lf 10939760736) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 6863008545114027376684) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810644) (lf 666609713886167052) (lf 1810644) (lf 1810644)) (node (lf 3309885) (lf 936857579513495600) (lf 3309885) (lf 3309885))) (node (node (lf 33537051025421) (lf 98965711192080) (lf 33537051025421) (lf 33537051025421)) (node (lf 516143) (lf 119858847940698) (lf 516143) (lf 516143)) (node (lf 1621361844068098150) (lf 8560199054298754662412) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3408241) (lf 8117504242315940200504) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 111057922768956) (lf 1204357)) (node (lf 516111) (lf 83570400133144) (lf 516111) (lf 516111)) (node (lf 13893165191) (lf 954876377143345230) (lf 13893165191) (lf 13893165191)) (node (lf 7584194605) (lf 882798995385434132) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 13087703068) (lf 1812045835) (lf 1812045835)) (node (lf 128104447402149) (lf 94566321848348) (lf 128104447402149) (lf 128104447402149)) (node (lf 114363102445710) (lf 114355585286204) (lf 114363102445710) (lf 114363102445710)) (node (lf 8389615731) (lf 107763145768996) (lf 8389615731) (lf 8389615731))) (node (node (lf 82209907356971112272592904) (lf 107214867431482) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 26941189349415) (lf 100066833203254) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 7674611221371986198536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3522847) (lf 945863685296504874) (lf 3522847) (lf 3522847))) (node (node (lf 12282159251) (lf 684626316519211024) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 94565516967980) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 765688906493804556) (lf 1876163) (lf 1876163)) (node (lf 3178833) (lf 9002839868166017318962) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 878285499884830736) (lf 1098987173883838534) (lf 2483134469)) (node (lf 1319065) (lf 6862963498122637312024) (lf 1319065) (lf 1319065)) (node (lf 1908933) (lf 119854821277786) (lf 1908933) (lf 1908933)) (node (lf 62129722499121) (lf 801722101559345172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1155085) (lf 12080971811) (lf 1155085) (lf 1155085)) (node (lf 58827026554891) (lf 102262903357468) (lf 58827026554891) (lf 58827026554891)) (node (lf 1728595) (lf 990900776048754758) (lf 1728595) (lf 1728595)) (node (lf 14020088513050138345532) (lf 936856485639094308) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 107214598537270) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 117659019247702) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960977617098) (lf 801715507710803976) (lf 120960977617098) (lf 120960977617098)) (node (lf 3309867) (lf 107764085309488) (lf 3309867) (lf 3309867))) (node (node (lf 10330428900450345582600) (lf 92368641392656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12416622745) (lf 837765195719196718) (lf 12416622745) (lf 12416622745)) (node (lf 7852630117) (lf 882803392895139852) (lf 7852630117) (lf 7852630117)) (node (lf 3359067) (lf 8117459203021131530290) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 107212048302096) (lf 1098999268511744092) (lf 4764803079)) (node (lf 99517413531813) (lf 98966248030232) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979607051) (lf 107761535279116) (lf 58829979607051) (lf 58829979607051)) (node (lf 16309182643) (lf 891794094777925652) (lf 16309182643) (lf 16309182643))) (node (node (lf 94567463469188) (lf 878301994438541356) (lf 94567463469188) (lf 94567463469188)) (node (lf 8633913991695816810658) (lf 819749701456150572) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929188018558074372242) (lf 120953527566399) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3293443) (lf 990883183661023270) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 116561319690324) (lf 1220629) (lf 1220629)) (node (lf 133602945163411) (lf 783720901215895596) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555767837) (lf 9002920909869565952008) (lf 53332555767837) (lf 53332555767837)) (node (lf 3359031) (lf 120952453562416) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 6862972500923845558288) (lf 6107144219) (lf 6107144219)) (node (lf 12550815898) (lf 954865387664212026) (lf 12550815898) (lf 12550815898)) (node (lf 6912794663) (lf 891820487754694668) (lf 6912794663) (lf 6912794663)) (node (lf 3178857) (lf 936849882932019256) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1188963496369373188) (lf 954846689523949592) (lf 8560280156475442823248) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 94569274638364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241787917) (lf 936838888822538276) (lf 6241787917) (lf 6241787917)) (node (lf 134706416484532) (lf 8117477200926966628372) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 11745222795) (lf 98967723991086) (lf 11745222795) (lf 11745222795)) (node (lf 26941055082509) (lf 95668786888750) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319301) (lf 8559919828922833928200) (lf 134704470319301) (lf 134704470319301)) (node (lf 3522833) (lf 107763548422186) (lf 3522833) (lf 3522833))) (node (node (lf 954846693886673028) (lf 13087244400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 819749698503360556) (lf 134702322458773) (lf 134702322458773)) (node (lf 778319) (lf 882786900220477452) (lf 778319) (lf 778319)) (node (lf 3162439) (lf 936859778536783920) (lf 3162439) (lf 3162439))) (node (node (lf 51131384569877) (lf 837748703850086416) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 12080611424) (lf 614467) (lf 614467)) (node (lf 128108541542568) (lf 936825695555420172) (lf 128108541542568) (lf 128108541542568)) (node (lf 3539313) (lf 8560280143281303289912) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 111063828348988) (lf 90117)) (node (lf 85837127663781805736280076) (lf 963849491537641488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 954863183003811894) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 9003001976861882023948) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325703) (lf 107212585173016) (lf 8560280157574954451026) (lf 92919001325703)) (node (lf 127005875314855) (lf 116559507521564) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124504285802479628) (lf 13154115632) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8121147495) (lf 8560280123490093989908) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 878304193596047406) (lf 1187857) (lf 1187857)) (node (lf 33538124849165) (lf 116560313516116) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416773) (lf 6789068426640514777096) (lf 16443416773) (lf 16443416773)) (node (lf 3424537) (lf 93465736511530) (lf 3424537) (lf 3424537))) (node (node (lf 1237015) (lf 6346364587667236257808) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 927836087681400876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1585320401457250336) (lf 6272631652368769122316) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 990906273405468720) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1044956066809086012) (lf 1597575)) (node (lf 1269911) (lf 819747501359153176) (lf 1269911) (lf 1269911)) (node (lf 1630405) (lf 113258020077646) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 8117333085738890510356) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033385995) (lf 116561319460892) (lf 5033385995) (lf 5033385995)) (node (lf 128105521160357) (lf 95663954444316) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465169) (lf 114362363281471) (lf 5436465169) (lf 5436465169)) (node (lf 8255266907) (lf 90167201628196) (lf 8255266907) (lf 8255266907))) (node (node (lf 79724190736521) (lf 13087703136) (lf 79724190736521) (lf 79724190736521)) (node (lf 91277957943850287122169870) (lf 981886984623177786) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150809) (lf 107761266720776) (lf 14430150809) (lf 14430150809)) (node (lf 3309861) (lf 8117459198623085019178) (lf 3309861) (lf 3309861))) (node (node (lf 7896026202252887867526) (lf 79171279880208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617260679318) (lf 94566322470956) (lf 100617260679318) (lf 100617260679318)) (node (lf 1990891) (lf 801717702841729036) (lf 1990891) (lf 1990891)) (node (lf 3162451) (lf 1098976173398392882) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221568645) (lf 878297594512916496) (lf 945870284111102032) (lf 13221568645)) (node (lf 417827) (lf 774702706844860440) (lf 417827) (lf 417827)) (node (lf 15638077577) (lf 630578720997998600) (lf 15638077577) (lf 15638077577)) (node (lf 13577312604388730732592) (lf 8117369114535909539860) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 24740957921293) (lf 113262785265742) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532267569981440010) (lf 116556554731548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102157552558725185994768402) (lf 1098989367538212938) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974943) (lf 1098986072224727076) (lf 974943) (lf 974943))) (node (node (lf 5570453523) (lf 107214866743354) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 11275272288) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 990866690986704904) (lf 1810525) (lf 1810525)) (node (lf 3506479) (lf 1098976173398310960) (lf 3506479) (lf 3506479))) (node (node (lf 88520954912905) (lf 6862963493724590800912) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487963) (lf 954858786836348974) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241445) (lf 882806691430072332) (lf 15638241445) (lf 15638241445)) (node (lf 3440993) (lf 7748569357542543196210) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355835527) (lf 92369177567256) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 99517413499013) (lf 927825092565123096) (lf 99517413499013) (lf 99517413499013)) (node (lf 981897982089117834) (lf 1044912086343999500) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867109) (lf 81371108704276) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154255887) (lf 94568939520044) (lf 3154255887) (lf 3154255887)) (node (lf 26941055131685) (lf 981879288041783340) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 134148204101727) (lf 51132995624981) (lf 51132995624981)) (node (lf 3383707) (lf 990883183661121574) (lf 3383707) (lf 3383707))) (node (node (lf 10182728842672787832836) (lf 117660831416406) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8929061900174174208146) (lf 954862088592457772) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241820701) (lf 9002956938666584981512) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 111063828348976) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 783705508321542160) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 113261778042958) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908841) (lf 1044942875085570060) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 909834889216999480) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 90119) (lf 3408249) (lf 127556503011388) (lf 90119)) (node (lf 270359) (lf 79172891181072) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 100063880609846) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 6789140490831622602772) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907717) (lf 11274838044) (lf 9003056064037875679324) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 11275304988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 7248273456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 1098959680724369428) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854089) (lf 95668451344430) (lf 26939175854089) (lf 26939175854089)) (node (lf 90673421238059478307602444) (lf 12080971888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510330671253) (lf 8117233999950018412552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3473693) (lf 107763548520490) (lf 3473693) (lf 3473693))) (node (node (lf 5838675991) (lf 6862873421732043227152) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 954857686519414828) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 7305649320498383061004) (lf 876647) (lf 876647)) (node (lf 3391821) (lf 115455969345584) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 13086515228) (lf 134148204101692) (lf 1597587)) (node (lf 2214830105) (lf 981877087944785944) (lf 2214830105) (lf 2214830105)) (node (lf 15638077639) (lf 116555749523540) (lf 15638077639) (lf 15638077639)) (node (lf 7449927759) (lf 107762072027156) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476770955) (lf 13087146012) (lf 11476770955) (lf 11476770955)) (node (lf 1044928033423917192) (lf 116560312827932) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096337) (lf 127556503011391) (lf 7584096337) (lf 7584096337)) (node (lf 68727732019261) (lf 9002812838871671652388) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 114909770817677) (lf 13087703164) (lf 114909770817677) (lf 114909770817677)) (node (lf 96218677297294) (lf 102265856688186) (lf 96218677297294) (lf 96218677297294)) (node (lf 1794139) (lf 1098953083654111240) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 9002947950159027896362) (lf 3227943) (lf 3227943))) (node (node (lf 31337759301641) (lf 783718703803252752) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405189058262908952) (lf 98967724228654) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1990819) (lf 891789696731316236) (lf 1990819) (lf 1990819)) (node (lf 3342675) (lf 945863685833375794) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074183301) (lf 878301992559493136) (lf 1098992671441977424) (lf 11074183301)) (node (lf 1466531) (lf 783709905562746904) (lf 1466531) (lf 1466531)) (node (lf 6107553867) (lf 891787499385962504) (lf 6107553867) (lf 6107553867)) (node (lf 7852679251) (lf 882806691966943252) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 783720904101576748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431499) (lf 7516979228) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 114356457824336) (lf 120410953392339) (lf 120410953392339)) (node (lf 3187075) (lf 8560280132286187012132) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 107214866972730) (lf 14161191059) (lf 14161191059)) (node (lf 102816619602099) (lf 11275305080) (lf 102816619602099) (lf 102816619602099)) (node (lf 6241869909) (lf 909834885995773960) (lf 6241869909) (lf 6241869909)) (node (lf 3326257) (lf 990893079265738800) (lf 3326257) (lf 3326257))) (node (node (lf 101715631349897) (lf 8043555114444149587984) (lf 101715631349897) (lf 101715631349897)) (node (lf 67623924949019) (lf 837769598329110582) (lf 67623924949019) (lf 67623924949019)) (node (lf 1099005867796758692) (lf 107761535254540) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3539297) (lf 8560235103986494619698) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7305658333200028598407) (lf 98966986489880) (lf 8117504252211544850506) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 954846691403137048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6241787979) (lf 936830092729516052) (lf 6241787979) (lf 6241787979)) (node (lf 13724918087124272316500) (lf 945863683820109844) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239495) (lf 94566053412899) (lf 3154239495) (lf 3154239495)) (node (lf 33538124898341) (lf 94569275293740) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804051) (lf 630578718649188360) (lf 14832804051) (lf 14832804051)) (node (lf 3260681) (lf 107763280478246) (lf 3260681) (lf 3260681))) (node (node (lf 10182981046451145187332) (lf 119859854639194) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 134702591025331) (lf 98967590141996) (lf 134702591025331) (lf 134702591025331)) (node (lf 14832845012) (lf 1044909887589253128) (lf 14832845012) (lf 14832845012)) (node (lf 3178813) (lf 127556503011376) (lf 3178813) (lf 3178813))) (node (node (lf 981886983751221386) (lf 98965710962704) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1423205656064000028) (lf 116560313057364) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 13282196226605860044900) (lf 8117459182130410602508) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260781) (lf 107764488437816) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 990900775847247932) (lf 77978150488493595035746308)) (node (lf 221199) (lf 783709901133414424) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 102262903668794) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930661) (lf 765693303735009300) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11342651529) (lf 95662008287260) (lf 11342651529) (lf 11342651529)) (node (lf 8486322024707295297670) (lf 94564442800156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114363102478534) (lf 107764488331320) (lf 114363102478534) (lf 114363102478534)) (node (lf 1693419988264583272) (lf 8560054952304818077732) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 44533509398541) (lf 100067638272054) (lf 44533509398541) (lf 44533509398541)) (node (lf 11611226252) (lf 927841590071377974) (lf 11611226252) (lf 11611226252)) (node (lf 1761367) (lf 7674584199774221926408) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 891820489767960618) (lf 3440927) (lf 3440927))) (node (node (lf 10268893331) (lf 684626314640162832) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 963864886579478572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892581) (lf 882796795825274892) (lf 1892581) (lf 1892581)) (node (lf 3408207) (lf 127550597431344) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409359877) (lf 117660831105059) (lf 990900782826750022) (lf 1409359877)) (node (lf 6509830169) (lf 92369178296344) (lf 6509830169) (lf 6509830169)) (node (lf 1712325) (lf 116556554960980) (lf 1712325) (lf 1712325)) (node (lf 62129856913457) (lf 1044916484390125588) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476885643) (lf 94569274826796) (lf 11476885643) (lf 11476885643)) (node (lf 32438747504683) (lf 12080611356) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 134153572876383) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68726792364093) (lf 990882084149493796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 936836693155233928) (lf 981891933365026870) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 26941189365777) (lf 116559507619924) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510733439179) (lf 7748434226463977652232) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195179) (lf 1044928579286925354) (lf 3195179) (lf 3195179))) (node (node (lf 10330428900450345598996) (lf 981877087407915024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639129) (lf 7822239238048180518958) (lf 12416639129) (lf 12416639129)) (node (lf 7315726437) (lf 1044912086343614476) (lf 7315726437) (lf 7315726437)) (node (lf 3473751) (lf 1098986073164251186) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1006706695) (lf 963877532305375248) (lf 1098993770953605202) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 954862087250280472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1098953083654234120) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 8560117993903508357140) (lf 7718199347) (lf 7718199347))) (node (node (lf 79174300680324) (lf 819749693805658147) (lf 79174300680324) (lf 79174300680324)) (node (lf 129204361715851) (lf 8322416668) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953375891) (lf 115455969452114) (lf 120410953375891) (lf 120410953375891)) (node (lf 3252619) (lf 91263492030502) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 113262784905294) (lf 14161240211) (lf 14161240211)) (node (lf 133603213615283) (lf 7822203208151649861676) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718605853) (lf 1044942874817134600) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277107) (lf 108856349261872) (lf 3277107) (lf 3277107))) (node (node (lf 1269787) (lf 774698309066784784) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 100067638640694) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 1044912086343712780) (lf 7047274567) (lf 7047274567)) (node (lf 3260771) (lf 1044932977333436466) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9739988966106397196292) (lf 878304192119652376) (lf 8117513262709334491216) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 83570400690200) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241738765) (lf 90166329212964) (lf 6241738765) (lf 6241738765)) (node (lf 134705544077493) (lf 1098986071150985236) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956871) (lf 107213927448620) (lf 9731956871) (lf 9731956871)) (node (lf 59927477723179) (lf 954858789789138990) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785989) (lf 7674476113383164837896) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293453) (lf 936839989206581286) (lf 3293453) (lf 3293453))) (node (node (lf 117110136316053) (lf 13087244384) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 819749696624312364) (lf 101716973625493) (lf 101716973625493)) (node (lf 794719) (lf 6567707499954620760076) (lf 794719) (lf 794719)) (node (lf 3326269) (lf 945864778902454320) (lf 3326269) (lf 3326269))) (node (node (lf 33537319477269) (lf 7896026197850478526480) (lf 33537319477269) (lf 33537319477269)) (node (lf 1507488) (lf 119858848006234) (lf 1507488) (lf 1507488)) (node (lf 1621361844068098148) (lf 7748569336651822268428) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3457393) (lf 8560226100085774745656) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 990906273405468732) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 83571205439512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 963883576398102606) (lf 15503909063) (lf 15503909063)) (node (lf 8389500973) (lf 7305676346494193844244) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885787659) (lf 100066497314844) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335497) (lf 98967723819036) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813011087502) (lf 115455096930364) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389615723) (lf 909817289648767012) (lf 8389615723) (lf 8389615723))) (node (node (lf 82209907429028706310520840) (lf 113262785364046) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 26941189349391) (lf 100066833334326) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134471) (lf 8117333079141820743688) (lf 14430134471) (lf 14430134471)) (node (lf 3178789) (lf 990899681570291754) (lf 3178789) (lf 3178789))) (node (node (lf 14429642899) (lf 92368640638992) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 94566053838892) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 882798994848563212) (lf 1876131) (lf 1876131)) (node (lf 3211601) (lf 107764085391410) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 107212047613968) (lf 936859786321461322) (lf 2483200005)) (node (lf 1319057) (lf 7600833261072361553944) (lf 1319057) (lf 1319057)) (node (lf 1613961) (lf 119855089713242) (lf 1613961) (lf 1613961)) (node (lf 62129454063665) (lf 882803393432010772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944059559947) (lf 12080971843) (lf 15944059559947) (lf 15944059559947)) (node (lf 90067113590792198824411146) (lf 113256140750876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033618231379) (lf 1044943972181205062) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020088509751603462204) (lf 945863684893851684) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1812111379) (lf 927848738104918074) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842879504) (lf 117659019378774) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 990912328639266970) (lf 9002812823478508863496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 936846584397054000) (lf 3326251) (lf 3326251))) (node (node (lf 84122774184073) (lf 92368641425424) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 927837188266770478) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 7674647252368028483596) (lf 7315693605) (lf 7315693605)) (node (lf 3391835) (lf 9002902918560800620594) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 107212048367632) (lf 127556503044200) (lf 4765048839)) (node (lf 95119098552453) (lf 98966248063000) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385788735498) (lf 107761535541260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 134156727763122) (lf 909808493555843092) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 94567664820356) (lf 878304193461829676) (lf 94567664820356) (lf 94567664820356)) (node (lf 8633859947400709554314) (lf 837764099965665324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206032956583854226) (lf 120953527591004) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3318163) (lf 91266713255974) (lf 3318163) (lf 3318163))) (node (node (lf 15944596496403) (lf 116561319755860) (lf 15944596496403) (lf 15944596496403)) (node (lf 133603213598867) (lf 783720901484331052) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389402717) (lf 8117504215927661133832) (lf 8389402717) (lf 8389402717)) (node (lf 3424567) (lf 127550328635440) (lf 3424567) (lf 3424567))) (node (node (lf 3959644179) (lf 7822203192758487072784) (lf 3959644179) (lf 3959644179)) (node (lf 12550750362) (lf 102266661765178) (lf 12550750362) (lf 12550750362)) (node (lf 15638257863) (lf 909834886264209420) (lf 15638257863) (lf 15638257863)) (node (lf 3211625) (lf 990893079265771576) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1188963496839159814) (lf 963859940656201752) (lf 990906274479308880) (lf 1188963496839159814)) (node (lf 100617059377319) (lf 95668786282524) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315529741) (lf 1044925280483532836) (lf 7315529741) (lf 7315529741)) (node (lf 1103514964915290292) (lf 8117504222524730900500) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 13892706443) (lf 107214464729134) (lf 13892706443) (lf 13892706443)) (node (lf 59926672416805) (lf 95668786921518) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 630578721870413832) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 891806189405732906) (lf 3178773) (lf 3178773))) (node (node (lf 954862087250813074) (lf 10939760760) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 828761849185206420) (lf 837764095133827116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1585320401457348688) (lf 7305577262904345001996) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211591) (lf 990902974870536240) (lf 3211591) (lf 3211591))) (node (node (lf 51131384569869) (lf 927820694518611984) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 12080578672) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 9002947933666353479692) (lf 1925227) (lf 1925227)) (node (lf 3178869) (lf 990893080339775544) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3342709) (lf 114362363281468) (lf 155653)) (node (lf 85837127663780156267462668) (lf 79172354179088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276495052932) (lf 954863184077553718) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960491) (lf 1044912086612508684) (lf 7449960491) (lf 7449960491))) (node (node (lf 11342520455) (lf 107212585238552) (lf 1044950569519480914) (lf 11342520455)) (node (lf 100617059360903) (lf 11275075612) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495254456089575436) (lf 114354578513968) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 8121147479) (lf 990873289130475540) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 954870335063883822) (lf 9346855575561) (lf 9346855575561)) (node (lf 59927477723173) (lf 117659825143894) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295802005) (lf 666607515668217864) (lf 14295802005) (lf 14295802005)) (node (lf 3490073) (lf 882803394908405802) (lf 3490073) (lf 3490073))) (node (node (lf 1677910035) (lf 6420151563962208682000) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 927836088755142700) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 738667307924226060) (lf 843877) (lf 843877)) (node (lf 3162443) (lf 1044949469739221040) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 3441023) (lf 120953527566396) (lf 1204363)) (node (lf 1269903) (lf 837761899868667928) (lf 1269903) (lf 1269903)) (node (lf 15637995717) (lf 113258020143182) (lf 15637995717) (lf 15637995717)) (node (lf 7584210991) (lf 8560054943508725055508) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 117660831105052) (lf 5033517067) (lf 5033517067)) (node (lf 128104447385737) (lf 95665028186140) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 114362363404368) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255135803) (lf 7453286336677250744356) (lf 8255135803) (lf 8255135803))) (node (node (lf 114908697059469) (lf 12080930928) (lf 114908697059469) (lf 114908697059469)) (node (lf 91277957943850287122137102) (lf 102265856458810) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761433) (lf 936823494652854280) (lf 1761433) (lf 1761433)) (node (lf 3326245) (lf 8117504234619358806058) (lf 3326245) (lf 3326245))) (node (node (lf 1253401) (lf 79172353622032) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 819754099905314862) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 828739301008605196) (lf 1925315) (lf 1925315)) (node (lf 3195219) (lf 891820490304831538) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10000375941) (lf 98966986424336) (lf 990906280384888912) (lf 10000375941)) (node (lf 1351843) (lf 774702707113295896) (lf 1351843) (lf 1351843)) (node (lf 1908873) (lf 738665112055087112) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 8560090972305744085012) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 119859855032410) (lf 1946296333) (lf 1946296333)) (node (lf 102816082665643) (lf 117655797940252) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438002440724053245970) (lf 945870277333106768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 909375) (lf 8117504231320823922724) (lf 909375) (lf 909375))) (node (node (lf 10134659219) (lf 107214866874426) (lf 10134659219) (lf 10134659219)) (node (lf 63225878470707) (lf 11275305056) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510321755) (lf 1044909887320457224) (lf 6510321755) (lf 6510321755)) (node (lf 3178801) (lf 101159096746032) (lf 3178801) (lf 3178801))) (node (node (lf 10805780629) (lf 7600833256674315042832) (lf 10805780629) (lf 10805780629)) (node (lf 67624059232307) (lf 95665028595758) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443547845) (lf 7674674273965792755724) (lf 16443547845) (lf 16443547845)) (node (lf 3473761) (lf 8117504239017405317170) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 92369177829400) (lf 9002947965552190685254) (lf 11208417415)) (node (lf 125906229502117) (lf 927825093638864920) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053955576127045770) (lf 76973062479884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867093) (lf 891820488291565588) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 107213927219244) (lf 5301739535) (lf 5301739535)) (node (lf 33538393350187) (lf 94569275064364) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327135158293) (lf 5460866824533992112136) (lf 64327135158293) (lf 64327135158293)) (node (lf 3178761) (lf 909834888009039910) (lf 3178761) (lf 3178761))) (node (node (lf 10182981046451145187346) (lf 119857706958938) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8929061901273685835922) (lf 963869287847215148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 8560280116893024223240) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440955) (lf 114362363281456) (lf 3440955) (lf 3440955))) (node (node (lf 12550627467) (lf 819754097892048912) (lf 12550627467) (lf 12550627467)) (node (lf 1423171021246398492) (lf 113261778174030) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 66528037642343) (lf 107761535647756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178861) (lf 936856486981271608) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 13154222140) (lf 155655)) (node (lf 270351) (lf 79173159616528) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 954865383100809274) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772237994) (lf 882795696850501652) (lf 15772237994) (lf 15772237994))) (node (node (lf 11342520453) (lf 13087604764) (lf 1098999263142969436) (lf 11342520453)) (node (lf 8486322024707362447522) (lf 783720896249823260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 7248535600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440393833) (lf 765702099828031524) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361898505) (lf 107214061633582) (lf 44531361898505) (lf 44531361898505)) (node (lf 95119232770189) (lf 12080971896) (lf 95119232770189) (lf 95119232770189)) (node (lf 134705007206549) (lf 666607518889443336) (lf 134705007206549) (lf 134705007206549)) (node (lf 3490077) (lf 936842186350624810) (lf 3490077) (lf 3490077))) (node (node (lf 3691175955) (lf 7822104113566684741648) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258023) (lf 954857687324721196) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 7674584201973245181964) (lf 942183) (lf 942183)) (node (lf 3457357) (lf 1044956066809086000) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 107214061027363) (lf 909835989533933638) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 92369178066968) (lf 2214830097) (lf 2214830097)) (node (lf 1908935) (lf 116556286394452) (lf 1908935) (lf 1908935)) (node (lf 7449731119) (lf 891794094777827348) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 13087211548) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 12080381980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510223377) (lf 127556503011423) (lf 6510223377) (lf 6510223377)) (node (lf 68727329366109) (lf 828752495416639524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720655664502898824) (lf 878304194132918326) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11745444006) (lf 113260972736590) (lf 11745444006) (lf 11745444006)) (node (lf 51133398278219) (lf 801715504489578504) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260711) (lf 945849387484594218) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 98967321968656) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 98967724359726) (lf 12416639157) (lf 12416639157)) (node (lf 1597603) (lf 909804095509233676) (lf 1597603) (lf 1597603)) (node (lf 3424597) (lf 990899682107162674) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 878304191582781456) (lf 990907379896516690) (lf 13221666949)) (node (lf 1351717) (lf 783709906368053272) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 936823495659749384) (lf 7181295691) (lf 7181295691)) (node (lf 7852679219) (lf 7305739396888977145876) (lf 7852679219) (lf 7852679219))) (node (node (lf 95117487743115) (lf 98967589584931) (lf 95117487743115) (lf 95117487743115)) (node (lf 129205167038635) (lf 8053850140) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092925651) (lf 1098992666073096272) (lf 133605092925651) (lf 133605092925651)) (node (lf 3195139) (lf 990882085223497764) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 954876383787122766) (lf 12013723795) (lf 12013723795)) (node (lf 100617462112403) (lf 810743601981407276) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398294557) (lf 936856483760046088) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162419) (lf 101162317971504) (lf 3162419) (lf 3162419))) (node (node (lf 12416458905) (lf 774698307187736592) (lf 12416458905) (lf 12416458905)) (node (lf 67623924883483) (lf 954863188640956470) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892455) (lf 909804095509331980) (lf 1892455) (lf 1892455)) (node (lf 3162467) (lf 945853785531105330) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1122313) (lf 98966247596056) (lf 8560226109981379395658) (lf 1122313)) (node (lf 8412526037914533249156) (lf 954846691940007960) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315529803) (lf 1044916484390510612) (lf 7315529803) (lf 7315529803)) (node (lf 13724936101522781798484) (lf 990899680093896724) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301723143) (lf 94566053601324) (lf 5301723143) (lf 5301723143)) (node (lf 24741897609229) (lf 98967724818478) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 882782501905465352) (lf 14295916741) (lf 14295916741)) (node (lf 3293449) (lf 7674737338654227218470) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190675) (lf 119859854671962) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 98967590207532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810650) (lf 1098953083654602760) (lf 1810650) (lf 1810650)) (node (lf 3244349) (lf 13154222128) (lf 3244349) (lf 3244349))) (node (node (lf 15944730714125) (lf 98965711093776) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 116560313155668) (lf 516155) (lf 516155)) (node (lf 1621357445551800420) (lf 8560181039900245147660) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3285391) (lf 1098986073566904376) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 108858899480636) (lf 1106053)) (node (lf 188431) (lf 98966247276568) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 102262635364410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389533805) (lf 6567806583544469602324) (lf 8389533805) (lf 8389533805))) (node (node (lf 6198790635083801870468) (lf 107214061027356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 94565516541980) (lf 101716168335525) (lf 101716168335525)) (node (lf 936862535504150670) (lf 13154115644) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1693419988264583224) (lf 765702103854563364) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 26940249612297) (lf 107214598996022) (lf 26940249612297) (lf 26940249612297)) (node (lf 11611177100) (lf 954863187835650102) (lf 11611177100) (lf 11611177100)) (node (lf 65426781003847) (lf 765686707470549000) (lf 65426781003847) (lf 65426781003847)) (node (lf 3473695) (lf 909834888277475370) (lf 3473695) (lf 3473695))) (node (node (lf 10268893319) (lf 684626315713904656) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 981879284283686956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925349) (lf 765688905688498188) (lf 1925349) (lf 1925349)) (node (lf 3457359) (lf 1099005860212703280) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 13087211555) (lf 1044943978355294278) (lf 2483101701)) (node (lf 6509830161) (lf 6420241640352802766872) (lf 6509830161) (lf 6509830161)) (node (lf 15638077637) (lf 981902372954128470) (lf 15638077637) (lf 15638077637)) (node (lf 62129722695761) (lf 81371108605972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 107213927809068) (lf 13624369291) (lf 13624369291)) (node (lf 58827831877675) (lf 100063611633692) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448465) (lf 909835982755938374) (lf 14027448465) (lf 14027448465)) (node (lf 14020088513050675347548) (lf 90167201726500) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 936836693155217544) (lf 107214598307894) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 62125695688749) (lf 116559507750996) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733373595) (lf 8117369107938839773192) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 1098971775352274986) (lf 3244331) (lf 3244331))) (node (node (lf 10330428896601853558792) (lf 92368641196048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107875993) (lf 819750797209681966) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852597349) (lf 76973062094860) (lf 7852597349) (lf 7852597349)) (node (lf 3490135) (lf 7453376416366379712562) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1543577607) (lf 981891930814890000) (lf 1044956072983199836) (lf 1543577607)) (node (lf 1315106069256880132) (lf 98966247833624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 1098953083654496264) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 828743702544842772) (lf 16443662547) (lf 16443662547))) (node (node (lf 774698310208405636) (lf 819749701120606252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167022219) (lf 783720904437121068) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056162730178) (lf 1098993765584724050) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3260675) (lf 107763279986726) (lf 3260675) (lf 3260675))) (node (node (lf 14161436819) (lf 981901280086278228) (lf 14161436819) (lf 14161436819)) (node (lf 102816619585683) (lf 783720899605282860) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321749) (lf 107761267212296) (lf 6510321749) (lf 6510321749)) (node (lf 3309875) (lf 111055640952880) (lf 3309875) (lf 3309875))) (node (node (lf 1946378251) (lf 810743600102359056) (lf 1946378251) (lf 1946378251)) (node (lf 102816283967642) (lf 100067638706230) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047274535) (lf 76973062193164) (lf 7047274535) (lf 7047274535)) (node (lf 3309923) (lf 9003056040948131495986) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9739988966106397196292) (lf 927848735823216664) (lf 8560235120479169036368) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 83571205996568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7315480589) (lf 107763146154020) (lf 7315480589) (lf 7315480589)) (node (lf 134706416615636) (lf 8117459186528457113620) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 11745239183) (lf 98967723819043) (lf 11745239183) (lf 11745239183)) (node (lf 59926403964941) (lf 95668786692142) (lf 59926403964941) (lf 59926403964941)) (node (lf 134705007206611) (lf 7748263089678137262088) (lf 134705007206611) (lf 134705007206611)) (node (lf 3457297) (lf 828755793683021866) (lf 3457297) (lf 3457297))) (node (node (lf 117110136283269) (lf 13087211632) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 819749697698054188) (lf 134702591025317) (lf 134702591025317)) (node (lf 778331) (lf 6789068428839538032652) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 1044943972181000240) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 819734304535265296) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 12080513120) (lf 1597507) (lf 1597507)) (node (lf 15638257833) (lf 8117504218126684389388) (lf 15638257833) (lf 15638257833)) (node (lf 3482023) (lf 936849884811231288) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1044949469739221052) (lf 1597573)) (node (lf 1319067) (lf 774711505085366296) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 113257214640206) (lf 14430036103) (lf 14430036103)) (node (lf 110016824881924623630630956) (lf 7453250299084138692628) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033271307) (lf 107214597963804) (lf 5033271307) (lf 5033271307)) (node (lf 128105521160359) (lf 819750793317302300) (lf 128105521160359) (lf 128105521160359)) (node (lf 1712209) (lf 108864805265478) (lf 1712209) (lf 1712209)) (node (lf 8389615707) (lf 936838887815643172) (lf 8389615707) (lf 8389615707))) (node (node (lf 82209907429036952849072140) (lf 117660831875158) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 61026184060971) (lf 100066833399862) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430134423) (lf 765686710691774472) (lf 14430134423) (lf 14430134423)) (node (lf 3195173) (lf 1044942877098836010) (lf 3195173) (lf 3195173))) (node (node (lf 12282159239) (lf 774698303697944592) (lf 12282159239) (lf 12282159239)) (node (lf 101167352135846) (lf 94566322274348) (lf 101167352135846) (lf 101167352135846)) (node (lf 1925351) (lf 7674611223571009454092) (lf 1925351) (lf 1925351)) (node (lf 3244369) (lf 936846584397135922) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 92369916657680) (lf 990902981850005578) (lf 9463472261)) (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 15637979273) (lf 8053981280) (lf 15637979273) (lf 15637979273)) (node (lf 13577312605488510992464) (lf 7453286327881157722132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140957195) (lf 100066832859171) (lf 1140957195) (lf 1140957195)) (node (lf 90068884532267570048622626) (lf 981901273039798300) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 63228026216531) (lf 108858899685446) (lf 63228026216531) (lf 63228026216531)) (node (lf 1007735) (lf 990899681167638564) (lf 1007735) (lf 1007735))) (node (node (lf 3422724115) (lf 954870335869190202) (lf 3422724115) (lf 3422724115)) (node (lf 1369155862660497452) (lf 117659019444310) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 120960977617050) (lf 828737102253850632) (lf 120960977617050) (lf 120960977617050)) (node (lf 3457325) (lf 990889780730806320) (lf 3457325) (lf 3457325))) (node (node (lf 10268893333) (lf 6420241635954756255760) (lf 10268893333) (lf 10268893333)) (node (lf 833265998702641304) (lf 954858784957300782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7852564517) (lf 8560090967907697573900) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 7674755359649806499890) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 89619862355984) (lf 1099005865581510760) (lf 9597689991)) (node (lf 125905692598437) (lf 7822239225953552613400) (lf 125905692598437) (lf 125905692598437)) (node (lf 129207314800843) (lf 891789698409218060) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 936830091722719252) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 927848737165393964) (lf 1171471) (lf 1171471)) (node (lf 8633913990596238000266) (lf 927836092513239084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056095482002) (lf 1098999263142862940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3326211) (lf 882803394639970342) (lf 3326211) (lf 3326211))) (node (node (lf 46730922074131) (lf 116561319788628) (lf 46730922074131) (lf 46730922074131)) (node (lf 6863008549520194945170) (lf 819754099771097132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510321693) (lf 8560226073697495678984) (lf 6510321693) (lf 6510321693)) (node (lf 3506487) (lf 7248248880) (lf 3506487) (lf 3506487))) (node (node (lf 3959644171) (lf 783705506442493968) (lf 3959644171) (lf 3959644171)) (node (lf 102816283967642) (lf 102266661896250) (lf 102816283967642) (lf 102816283967642)) (node (lf 15638257831) (lf 936856484028481548) (lf 15638257831) (lf 15638257831)) (node (lf 3228009) (lf 101162318004280) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1188963496839159812) (lf 963877532842246168) (lf 9003002014245277368400) (lf 1188963496839159812)) (node (lf 96218610196615) (lf 12080971804) (lf 96218610196615) (lf 96218610196615)) (node (lf 7315628045) (lf 90167202013220) (lf 7315628045) (lf 7315628045)) (node (lf 1103514964915290292) (lf 8560226080294565445652) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 11745222791) (lf 819750800632234030) (lf 11745222791) (lf 11745222791)) (node (lf 33538393350157) (lf 100067639099446) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832804037) (lf 9002641686692668473352) (lf 14832804037) (lf 14832804037)) (node (lf 3195157) (lf 936842186350526506) (lf 3195157) (lf 3195157))) (node (node (lf 7822230218758660702340) (lf 13087244408) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319140) (lf 837764096207568940) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12986944728738600452128) (lf 7453151215494289850380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227975) (lf 1044946171204288560) (lf 3227975) (lf 3227975))) (node (node (lf 85835946946058649289785356) (lf 927820695592353808) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 12080611440) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 8560235083095773691916) (lf 7449976939) (lf 7449976939)) (node (lf 3195253) (lf 9003002001051137835064) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 115461874925628) (lf 286725)) (node (lf 85837127663781805736230924) (lf 79172891050000) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 981884780768084022) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 9003056020057410568204) (lf 8255266891) (lf 8255266891))) (node (node (lf 84122371432581) (lf 89620399226904) (lf 1098993765584830546) (lf 84122371432581)) (node (lf 127005875364007) (lf 11275206684) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 120952655151152) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1044916484659019796) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854093) (lf 963877534318641198) (lf 26939175854093) (lf 26939175854093)) (node (lf 59926403915789) (lf 119858848399450) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416725) (lf 882786899952041992) (lf 16443416725) (lf 16443416725)) (node (lf 3375389) (lf 9002812842170206535722) (lf 3375389) (lf 3375389))) (node (node (lf 1677910023) (lf 810731505474273296) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 927836089292013612) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 738667308729532428) (lf 876645) (lf 876645)) (node (lf 3260747) (lf 114356457701424) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 3506559) (lf 127550597431356) (lf 1335435)) (node (lf 1237135) (lf 927833892416241688) (lf 1237135) (lf 1237135)) (node (lf 13356277897) (lf 963886874932985940) (lf 13356277897) (lf 13356277897)) (node (lf 7449960527) (lf 801722100888240148) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 119859854393372) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 95665565057052) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 115461875032146) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727732084845) (lf 7674647265562168016932) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88520417976457) (lf 12080513091) (lf 88520417976457) (lf 88520417976457)) (node (lf 91277957943849737030778894) (lf 102265856589882) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1745049) (lf 990866690986606600) (lf 1745049) (lf 1745049)) (node (lf 3162407) (lf 8560226092389193351210) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 79173158928400) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136281) (lf 837768498414829614) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 76969840869388) (lf 1925283) (lf 1925283)) (node (lf 3277139) (lf 909834888814346290) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11074117765) (lf 98965710725136) (lf 1044949475913433168) (lf 11074117765)) (node (lf 1368227) (lf 810743600639229976) (lf 1368227) (lf 1368227)) (node (lf 1044949476048404616) (lf 74773166424072) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7986913395) (lf 9002812830075578630164) (lf 7986913395) (lf 7986913395))) (node (node (lf 3020038157) (lf 13087604832) (lf 3020038157) (lf 3020038157)) (node (lf 96218878664843) (lf 119853210615836) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020455122562727954) (lf 990906273606893648) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 14093861976347205419070) (lf 8560226089090658467876) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 10403094675) (lf 107214866939962) (lf 10403094675) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 11275272304) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057755) (lf 74774038937608) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211569) (lf 107764488011824) (lf 3211569) (lf 3211569))) (node (node (lf 10268876937) (lf 7822194185559232315408) (lf 10268876937) (lf 10268876937)) (node (lf 33539064422427) (lf 95665565597742) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443547813) (lf 8560117989505461846028) (lf 16443547813) (lf 16443547813)) (node (lf 3490145) (lf 8560226096787239862322) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 783715955561054232) (lf 990900776921169990) (lf 13355901063)) (node (lf 6641602578041397330052) (lf 8043735262827291246616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173196812426) (lf 1098955282677751820) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724936103172250681444) (lf 909834886801080340) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239499) (lf 94565516541987) (lf 3154239499) (lf 3154239499)) (node (lf 26941055131661) (lf 94569275195436) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327672045589) (lf 6272523563778688778248) (lf 64327672045589) (lf 64327672045589)) (node (lf 3211529) (lf 936856485773312038) (lf 3211529) (lf 3211529))) (node (node (lf 10182981044251920580612) (lf 119859854442586) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 981883686356729900) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369885) (lf 990866692060708872) (lf 8389369885) (lf 8389369885)) (node (lf 3506491) (lf 115461874925616) (lf 3506491) (lf 3506491))) (node (node (lf 14698111115) (lf 837768496401563664) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064114732) (lf 113261778239566) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 66528037642341) (lf 1098986070614114316) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195245) (lf 990899682509815864) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 134153572876348) (lf 155659)) (node (lf 778273) (lf 92369177509912) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 981886981670387770) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 7674584206371291693076) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268844169) (lf 95660598911004) (lf 1099005860212736104) (lf 10268844169)) (node (lf 8486285992611741450374) (lf 98967589584924) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 134148203995184) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393785) (lf 765702100633337892) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 26939175837705) (lf 95668451377198) (lf 26939175837705) (lf 26939175837705)) (node (lf 11611226276) (lf 12080971900) (lf 11611226276) (lf 11611226276)) (node (lf 134704470204565) (lf 9002677715489687502856) (lf 134704470204565) (lf 134704470204565)) (node (lf 3522845) (lf 990885382684377130) (lf 3522845) (lf 3522845))) (node (node (lf 5838659603) (lf 7895891089861657165840) (lf 5838659603) (lf 5838659603)) (node (lf 93694038668630720082395158) (lf 963864884700430380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942187) (lf 8560027917512914272268) (lf 942187) (lf 942187)) (node (lf 3490125) (lf 120953527566384) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 13087703075) (lf 936857587298205766) (lf 1089541)) (node (lf 6509830173) (lf 92369178198040) (lf 6509830173) (lf 6509830173)) (node (lf 1630345) (lf 116556554829908) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 936830091722620948) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 13087244316) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962452104) (lf 12080513052) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7583965201) (lf 13154222143) (lf 7583965201) (lf 7583965201)) (node (lf 68727329366077) (lf 107763145867300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7674566190327676371080) (lf 927848737836482614) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11745443982) (lf 113260972867662) (lf 11745443982) (lf 11745443982)) (node (lf 104576584825608357357961242) (lf 882803392626704392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309863) (lf 8560280135584721895466) (lf 3309863) (lf 3309863))) (node (node (lf 31337759285257) (lf 819747500822282256) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974313) (lf 98967724425262) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929278100447367282850) (lf 936825693676109836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359063) (lf 1044942877635706930) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 927848735286345744) (lf 1044950575425060946) (lf 13221798021)) (node (lf 1315075282931302404) (lf 837768496938434584) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7181393995) (lf 1044909887320743944) (lf 7181393995) (lf 7181393995)) (node (lf 7986896979) (lf 7674674278363839266836) (lf 7986896979) (lf 7986896979))) (node (node (lf 95117487743109) (lf 98967590559788) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082649227) (lf 8322285596) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361361107) (lf 990907373118521426) (lf 133605361361107) (lf 133605361361107)) (node (lf 3219847) (lf 9003001990056021557284) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 113262784675918) (lf 14161207443) (lf 14161207443)) (node (lf 133602945179827) (lf 6715398563727063498796) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369947) (lf 945863683014803464) (lf 8389369947) (lf 8389369947)) (node (lf 3195187) (lf 1098979471933243440) (lf 3195187) (lf 3195187))) (node (node (lf 12416393353) (lf 774698308261478416) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 963870387895713846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 936825693676208140) (lf 7449944167) (lf 7449944167)) (node (lf 3195235) (lf 8560280139982768406578) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13745036271623) (lf 107214464548888) (lf 8560280153176907939914) (lf 13745036271623)) (node (lf 8412526040113556504708) (lf 954846692208443416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436432397) (lf 81371108990996) (lf 5436432397) (lf 5436432397)) (node (lf 13724936103172250566740) (lf 1044942875622440980) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 94566321848355) (lf 5301985295) (lf 5301985295)) (node (lf 59926403964965) (lf 819750800967778350) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 7305541231908302716936) (lf 16443416787) (lf 16443416787)) (node (lf 3326217) (lf 8117504232420335550502) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283283) (lf 13087146080) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 98967590240300) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832845012) (lf 6272559594774731063308) (lf 14832845012) (lf 14832845012)) (node (lf 3277117) (lf 134153572876336) (lf 3277117) (lf 3277117))) (node (node (lf 33537051025429) (lf 98965711159312) (lf 33537051025429) (lf 33537051025429)) (node (lf 516151) (lf 119858847809626) (lf 516151) (lf 516151)) (node (lf 1621361843598311524) (lf 9002902897670079692812) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375473) (lf 7748569360841078079544) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1098987168514752572) (lf 1138821)) (node (lf 778263) (lf 954846689523630104) (lf 778263) (lf 778263)) (node (lf 14430101703) (lf 102262903799866) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930605) (lf 765693304540315668) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1138699) (lf 12080930844) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 94566053412892) (lf 92919941079177) (lf 92919941079177)) (node (lf 114363102478478) (lf 111057050353724) (lf 114363102478478) (lf 114363102478478)) (node (lf 1693419988264484920) (lf 90163980402724) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 44533509398537) (lf 102266662314042) (lf 44533509398537) (lf 44533509398537)) (node (lf 1433647) (lf 963870387090407478) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 882798994580127752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490079) (lf 936856486041747498) (lf 3490079) (lf 3490079))) (node (node (lf 12282175639) (lf 684626316250775568) (lf 12282175639) (lf 12282175639)) (node (lf 101717107957927) (lf 981879284820557868) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 6789167508031340363788) (lf 1990885) (lf 1990885)) (node (lf 3539279) (lf 134148204101680) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409392645) (lf 13087244323) (lf 108864805371974) (lf 1409392645)) (node (lf 10805780625) (lf 810742501127585816) (lf 10805780625) (lf 10805780625)) (node (lf 14027366537) (lf 117655261151318) (lf 14027366537) (lf 14027366537)) (node (lf 62129722695729) (lf 1098959680723877908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624500363) (lf 95668787241006) (lf 13624500363) (lf 13624500363)) (node (lf 32438747488267) (lf 102262634922012) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027440272) (lf 936857580520210502) (lf 14027440272) (lf 14027440272)) (node (lf 14020088513050675216444) (lf 909834887874822180) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1204243) (lf 100066497888310) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 116559507849300) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410684874907) (lf 8560090965708674318344) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260715) (lf 828760191729549360) (lf 3260715) (lf 3260715))) (node (node (lf 10330428900450345598984) (lf 92368641327120) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 7822257252446690033710) (lf 12416622761) (lf 12416622761)) (node (lf 7047258149) (lf 1098955282677366796) (lf 7047258149) (lf 7047258149)) (node (lf 3539287) (lf 7674737345251296985138) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 107212048171024) (lf 120959433277532) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 98966247964696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829174300683) (lf 738667311078342668) (lf 58829174300683) (lf 58829174300683)) (node (lf 16443662515) (lf 107762072125460) (lf 16443662515) (lf 16443662515))) (node (node (lf 94567664820362) (lf 819749694678155308) (lf 94567664820362) (lf 94567664820362)) (node (lf 6862972516324592599178) (lf 98967590600748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043744303020015894674) (lf 1044956066809110620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3285391) (lf 936839987327270950) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 116561319559252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 783720900679024684) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057749) (lf 1098986070345678856) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326259) (lf 114354578489392) (lf 3326259) (lf 3326259))) (node (node (lf 3959660571) (lf 6715398548333900709904) (lf 3959660571) (lf 3959660571)) (node (lf 12550815914) (lf 100067638738998) (lf 12550815914) (lf 12550815914)) (node (lf 7986798631) (lf 1098955282677465100) (lf 7986798631) (lf 7986798631)) (node (lf 3342691) (lf 1098976173398786098) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188959098322862084) (lf 954846689523687448) (lf 9002956978249003581520) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 83571206127640) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315628113) (lf 891802892548751396) (lf 7315628113) (lf 7315628113)) (node (lf 134706416615604) (lf 9002902902068126203924) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892722831) (lf 98967724777518) (lf 13892722831) (lf 13892722831)) (node (lf 33538393350181) (lf 95668786823214) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785941) (lf 8117197971152999383048) (lf 121510330785941) (lf 121510330785941)) (node (lf 3490065) (lf 93462515286058) (lf 3490065) (lf 3490065))) (node (node (lf 810731505810817156) (lf 10939760752) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 819749698234925100) (lf 134702591025301) (lf 134702591025301)) (node (lf 778327) (lf 666609714691473420) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 108858899480624) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 837748703044780048) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 12080578656) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 8560226075896518934540) (lf 15638241449) (lf 15638241449)) (node (lf 3506545) (lf 9002947957855609290808) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 114356457701436) (lf 1138823)) (node (lf 1319063) (lf 783718704340123672) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 113257751511118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 7674611227969055965204) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885804043) (lf 107214866432028) (lf 2885804043) (lf 2885804043)) (node (lf 128104447402121) (lf 837765192095219740) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223439) (lf 111063828348991) (lf 6510223439) (lf 6510223439)) (node (lf 8389615675) (lf 990882084149395492) (lf 8389615675) (lf 8389615675))) (node (node (lf 82209907429036952849072136) (lf 119859855130714) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 61026049777679) (lf 100066833432630) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211594469526) (lf 9002776794681489833992) (lf 118211594469526) (lf 118211594469526)) (node (lf 3227941) (lf 107763548913706) (lf 3227941) (lf 3227941))) (node (node (lf 14429642887) (lf 783705503086903312) (lf 14429642887) (lf 14429642887)) (node (lf 101167352135830) (lf 94566053969964) (lf 101167352135830) (lf 101167352135830)) (node (lf 1990887) (lf 8560054939110678544396) (lf 1990887) (lf 1990887)) (node (lf 3293521) (lf 990889780730888242) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000343173) (lf 92368640958480) (lf 1044946177378549834) (lf 10000343173)) (node (lf 319523) (lf 774702705234247704) (lf 319523) (lf 319523)) (node (lf 1908945) (lf 8322416736) (lf 1908945) (lf 1908945)) (node (lf 13577312605488510795824) (lf 7674647256766074994708) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946263563) (lf 100066832965686) (lf 1946263563) (lf 1946263563)) (node (lf 90068884478223274941366282) (lf 116554675683356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618214931) (lf 1098987168514957382) (lf 50033618214931) (lf 50033618214931)) (node (lf 1007727) (lf 1044942876696182820) (lf 1007727) (lf 1007727))) (node (node (lf 5570207763) (lf 963877535123947578) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 119858042503258) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120960977551514) (lf 107761266819080) (lf 120960977551514) (lf 120960977551514)) (node (lf 3359023) (lf 1044932977064558640) (lf 3359023) (lf 3359023))) (node (node (lf 101715094462601) (lf 810742500590714896) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 954858786031042606) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 9002812825677532119052) (lf 16443580645) (lf 16443580645)) (node (lf 3375457) (lf 8560199075189475590194) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 107212048400400) (lf 134153572876396) (lf 11208302727)) (node (lf 99517145063557) (lf 7822257240352062128152) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410416439435) (lf 936825694683004940) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867123) (lf 990873288056471572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973579) (lf 963877534184423468) (lf 1140973579) (lf 1140973579)) (node (lf 8633913991695749628042) (lf 954857690277511212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 127550597431391) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 9002812839971183280166) (lf 3416479) (lf 3416479))) (node (node (lf 15944596496389) (lf 981902379597906006) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061901273753084066) (lf 837768498280611884) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057693) (lf 936823496532164616) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522871) (lf 134148203708464) (lf 3522871) (lf 3522871))) (node (node (lf 6107389979) (lf 783705507516235792) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 102266661961786) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 945863683283238924) (lf 15503777959) (lf 15503777959)) (node (lf 3260777) (lf 1098979471933276216) (lf 3260777) (lf 3260777)))) (node (node (node (lf 84122371432583) (lf 981891931351760920) (lf 9003056057440805912656) (lf 84122371432583)) (node (lf 127005338443943) (lf 100066832859164) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495245659191197708) (lf 1098968476817285156) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 134705476960436) (lf 936830093601931284) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 13892706439) (lf 878301994572759086) (lf 13892706439) (lf 13892706439)) (node (lf 59927477755949) (lf 102266662355002) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443482325) (lf 6272559592575707807752) (lf 16443482325) (lf 16443482325)) (node (lf 3277077) (lf 990885382684278826) (lf 3277077) (lf 3277077))) (node (node (lf 954862087049461892) (lf 684626310076760080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319124) (lf 837764096744439852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1585320401457348640) (lf 7674512144379207122956) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260743) (lf 111057922768944) (lf 3260743) (lf 3260743))) (node (node (lf 85837127537679366701088780) (lf 954842293356625936) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 12080611448) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 8560280119092047478796) (lf 8255283307) (lf 8255283307)) (node (lf 3228021) (lf 1098979471933669432) (lf 3228021) (lf 3228021)))))))
set_option maxRecDepth 524288 in
private def p28053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f418282569daf069403c4e338d5a139c3364e2d847a00e418382568fd3201c3f44d8b8d5e19b236bc6d7100219b23f8c1a1073d1e062d4859708091dee272813f02d11d862de82568eb308bc10d857f0e22208c3df475382d21cc639086ff8fda1bfa394c7050f922042393c50702f51b8e11083308dc30fbc0c48687072a1a5c369c759104620220c0c5c304d105ee0c0801902f51b3e05580d08b0f100430580b708c90eae31b85b305fe1abc19f87470e921b3c36987e70fba187415ac58b0bd904360a381450451001e086810b000e3db42198f8683fb1d3440987fa80131dec393400783fa042c071810d00e2039408180dd0dc6001c39886e0800f00cc00380091b1610cc7174009a17e0b841868ef90ec21ccc36787290fb60eaa003c0330b0e001c71984351c5d001e2c385c907fa00cc0178405056a001c3f88f851dae0a6471640078012001c00085d904ee1044350c72f0c0b1ef43c042b58d420ad22c3d0bf000e0004170830d1ed6161c77c87530ec21ccc367872904ee17643024d899eea3d8a371c10d0dc600d40188d8d006a00c42198d888f0b1b1c320882110461fba3bcc8130f091b2e36587789c5b0914507817304d91f6e00380010baa09da385c007000a1c2a3c6c7790ef7204c3ec42c38fea1e3210cc3fd058507f610c81fd02160434398c03508663a72286c8130e6108660fe810b0dc107f610c81fd0216038c086807101ca040c06e80330012000437183ab217e0b841868d8b1c5e38d470987610e661084367850d1c591d8600380030c060afa286c77b0e790eae019802f000e000c7158ed5217e0b841868f6d1df2180c15f87310e661b2c36787610ff61dec3ed8f611df60eac7b7837901a600bc01280ad02fe3d8c2868f7588e23da21d5c5df1eda16cc7a882450d5e034c0128f7504da42c41b9838507563d1a7bac259052a05fc7a384df0d2219ba77dc5df00d2091412e832f051d0eae34883aa9d1b180c3008f148dc7042c01880330dc635c46c5c5c907fa00bc28284048f4f1b5c3d347db8012000439ec5d308211b7e2f7830b8d9e1f6a10cc1fd0216038c0868103006a086436f830b1d411b7e081810d01c6042c0fe86e1043300cc0178007000a000c12282190dbe42fc17090c10b0e1d4c3f88f851c5e3e1c76b860305320afc136873506f20db43698f890e7a3cea3f8c3fd086a034c2028e331f2602b42858f7d08e23e323a9d0c1048a00cc0178007000a000c7b68f6b1c563b543018299057e09b439a837906da1b4c7b78f390e7b1d44385c3c10c9a0d2236dc6d70ea50ea6367877a83fb042c071810d01ca040c01a802f0012001c00081fd0752175413b872f0db61e04208870b216e034c0558e8c8e170ea42ea80090002001c13b872f0db61e04208870b217e0c3477c8efd08423bea385c5d50012000400382770e5e1b6c3c08411006236a46d784211b551b8e0188da8875300d41d4802f04321b7e06d830d1df23c0421a8efc843300c46d98da9086a36ba0fec10b01c604340188007000600040fe86df0baa09dc39387290d961b3c3ec873304320afa370c0351d311b7e0fe810b01c6043400380030dbe1ca43678733057e180c7b68f93086a3e1a36fc007000209dc2ec82b50c0a1a8621a84251ee118167b2842b1ec10ad615a8f6a8b0f3d447ab84351eb5143e40a872887533a8474c830b886a3a72161c5c50a1e101215acf7508423e120fec10b01c60434018800700020ad41d485d504ee1c9c39486cb0d9e1f6439987cf03fa08662c386030c0a18242f6863f0fe21b7c3c5848083fb042c07182190426083401a803100660024003800305860f7c0fe87070e161b8c37087630e7a0f3c18586a10b6616421d4c2b505c2038c08680e5020600bc00480070002362c13b872f0db61e0420883a901b642da1d4c2e10216040c1d44d8b856a0b84085810d020600d4018802f0bb20ea406d8d8a875300c4019802f075242fc6d1836d1ae142fe01780daa16f00d40188d8b9b1236342108d8a90171ca440a87328753430485c42b58216038c0388213041a00d401880330012001c00090bf04ee1c9c39486cb0d9e1d843ec87cf218a0f0415a81fd216e1c2438586df0dc2202c39e83a9061616cc2c885ef0d02193434a50c58e9e1ccc003800500060d242c782c2a16f42fc00080e3000e09dc39386cb0ec20b840858071020600d4018802f216e0ea61c383a8a17f0b84085810d020642fa85bc0db216d43062e185c91ed542de85b8d87048a09ac8608db2a16f42dc6c485c11b1d430e4098726a1830a8c6d250bf8bb21754018802f01b636a421c8df7085237b285ec7512177201c39a50b9848a09ba85bc5c30b92378a85ac7c5033f1fd437a419b8336067c0164199833a066401650b381e600b4268853c832706540c9802ca16301a414850af8ec6208c40b467f86d205241b046798cfe165c33c50ada15636541838f02a1570bec17c82e31b4142a66c28ea305ea3a32853c30105ce3c42852c3ff0802126a7f1cfe308ea3faa851c40107fa400c23a900c84a708f412950a1848e167c1ab8292a13f427c31c86351eb5427e7ae863b204d427684e8f410c763f4a84ec6390c6a3cfa84dc06100ca08a284cc2950629425e0f4853ca12b0124202509386120bfc1798d94a1230bcc17f83051d19) (ReplayFast.packedGroup 6 0x4562410c22f21c5206e01a90b690330bf488b48158b7238ca409c5bd1b151b861d386e0901f433c822480788ea443a202c40108091fd618291268f930fc488d47bd8c1243f23c7c57521b11cf61fb873c8ec300ec3b04777847a4302127c23d049d0c8e1f88322857b090415e42c184820b0215fc241057d116e1fc845a881b0fdc206441387ee104a1cac3ef072909e611f827884ef08fc13b4275847e09d2192c3f106490c861f8832087230fbc1c8438f87de0e3a193c3f1064d095611e825484a308f412842bb84820aea1a4c243069113161fd84c4881f0fdc207441187ee104220ac3f7082913061fd84c089930fec26444c387f6130a298c5750a61122e2bc848a8e271ddc38947698eee1da23afc7770ebd1be63bb86f884371f2410d470d8f921c323bac7c90f1d1bde3e486f68e0b1f2438240138eea004a3b9c7750ee51d2e3ba874a8e4b1dd439246ef8eea1bba3abc7750ead1b663de86d88f3f1ef43cf46f38f7a1bca3d4c7bd0f511fce3fa87f28f2b1fd43ca47418fea1d023d6c80f0f591ec640787b09003206c40c47bb90361eea3c5c81b0f151f4e41187d28dbb208c36e47b990461ee23d7c8230f5d1e4641187908ec7208c3b147ed8fda20023b7c7ed0edd1e76403879c8edb201c3b64749900e1d22378c8070de11e6e40a879a8e8f20543a347cd90261f32364c8130d911e8e40987a28d8f20a436347d7904e1b1a3eac8250d8d1f4e41086c68b231f4c2c847d18fa216423e7c7cf0b211f363e685908e331f5c2c847178faa164210dc71704351c5638a821a8e271c6410d47118e26086a36ec7110435004e36e80128db31b6400946d58daa004a368c6d100251b3636680128d931b240095169809a142c8a743cf87da0f3a1e8c3ed07a114be2ba852e8a2f15dc28b45198aee1462246c5790919131e1fd84c6a2cf15cc2bf457b8ae615ea2bec5730af9452e14b914aa2930a648a45135852e44d2895c247225542561fe9094a2630ff48985137849244da897c403225d09be122826ea16309148584581846a1602886c6092219440e11d9102a1e3196487850d38802434a716c5bb1c5906061228180a1bf100486f50bf87ee42fa3c0c0490f0109b6122826c84cf09141334269848a09a216bc24905ad0b6e12482da85b3092416c5165880242528a7c3fd080911a6200846888c7100423144618802118233fc24b0cfd135620184d48523091c148428d848e0a32149c24705250b7612482dc86bb092c1ae436184960d8226ec40309b9135e20184d68517091c145436584960d921afc24b06bd0d8e125836285bf092416f441f87fe107a232c40108c9119e200846689b7100c26d511987fe453a2d6c2492231008e2d68022a1ef171c87b510b848a442a864c24b219108660268218a2c716fc33b5161886604d28afc13d068e43fc0b4406182660184147515d8366456e3e18703901e1c0a8acc32f05151c063de870102cd455e2cf86768f6b1f243da475b901e1d6a8aac2370265454e0fa8cfaa2a3441c401514f80d2177c20f514d81fa03e401644d9880613628a5c245008244ac2c980daa29309142ee90ef002a0a428a3c1d704014516272904ca28713948275141845e1f2c100870f8eee1c3a89fc23703a1160e2b98582a27b1f0c406c80f101944e62b9822f0ab215fa685d1391a1607e40fd8ce49a17342c0fa8cf6a27717742fc51399a0a33ac0fb8d428e6b172439a44d98cb2055426c51378802182c2d740238b42008c14851358082017c04a51338c06026c2c882bf0fae1cee3ba873aa263013c202512f8296136a896c021012944ae02f8290a2530b141eb434784860d1a893c2ff06123612892c40302961362891c40309b144862e980590bde447e03c911d8fc21bb63de86eca237038c19251198c1602dc16e4d959b2a445c6cc82e91ba9445e84982e51b4136566ca8da705e636d2853c2fd214d4456120809b0581444e6f08de508e2376a888c04b02ed443e2399056a21b090405282c0a2171724027826ca213171c33b51078f7a1c02858c04704cd09be023826e8e7f13fc33c4735809e036a37ac5df2161063625882350ae618941f880e3077e1efc3e288230fea1c4439f86f50fe64414192811d023e18fc32082b10baa015c04d80310c060b0439c87350f7a201c36c872b002609e40c6821b03a60f6a882c62507e20cdc0718322a20703d409851018c4a185c31f45818ae612c42c050f7848a0de487b42578b7200d412b50ff8e9a1bea87ec0a5057d1d36409874ca1f7186430a8b9ca1f309141b990f7809609b287ad0f50b7a16ec82f50f59d8216e476150f3a09216e482550f182aa13721c9c3ef072543be2e180daa1db0ffc0318101083d0d66016819906b20e7a875c5c321d30c34873c04701b54396411873ea1c715cc2c081ff21c31f04384c81b0e1109ae11d80f50265036e122826a81af035c00b80da851f091c14750df815a1192858c2472161435e82490d720754376109811ca1b70ffc11d813300c603dc20f4135847604d286cc1d90a61435e23a8ddca1ab040424b50d3815a119a868c4cf0a79433e824847d1bb91f1e3e487c6a19b08ec09950cb808a043401650c98cb205541b050c781ea431611d812ca18316dc12a50bf8bb2016c20950b784a63df603b8efb8e3a1b9e40a86e684af)) (q (ReplayFast.packedGroup 6 0x432e0558249219548c605580d8a1f748c487d8b98a47308ec91bc3b707e548d621f82aea2f308bc0ec854922f2459a913c3a7244d48ce1d381890d0e0e52918d0fb0c3630fa917c4f50a812ac612482cf15620f62916c1a10a3d48ae11981b6a4531a1434a5227831246a2912c59d05b9488e88988072079053e0a9814f04512b262ad855d0a8a2b22910ca450c2a290290fc61b0c3229da90ec55b0aba286a561c55b0aba1554561521ba18e110488151a9846646a290cc015003e03621cdd0a10735485e0808498a42b3a5c6d382ed1ded47b60c891eca4270db48e24a07a426281c2558a0aa42712b42578c3ca3c3195c33d51cfa3c2080a859c5670c2a08bc25591b3216645628ddc22d018a46ea86ec7d3239d1bde11686f70e1a4372907c0c5045a12b4907521181ca08b4253920fa36642d685a811ca41b1d741c9520b81fa0a1419851d1a3a20472871c5730316438c2c15207a40e078c1ae520980ae09e2903d0c90a794816214849aa40708bc25591b2a4030cdc31f51ffa3c208028fec6150e1d2b362ad8567159947ee24591f98f2a1f128fbc33915d147d68b391330d6d47ce3af86c6a3e3100c200853aa3df040419851ed8d160e4a8f5d0d50b5a2fca8f4c02102ed47768ee81b68f2f1c4c3cb51e783221a2c3fc51e583c608a28f1c53f044a125a5ffc3b117fd47863868766a3bf189413887c88e1f075c34f870f040547763818710a3b707240bd50b38f8a1afc85951d980ae175486c51d7808a1b3a8eac04501a1474e1f687630dba0f3c0c191bf86860e7a8d5c30b0f9d2ffe13d8331044e0e825fdc1e92356425a5fbd1070e712fce080832e97cf1b6439c4bdf80da09c42f182ac97ab02440994baf859a0f6a5b6d13322cd2c36112813283e32fdc0f884ab17f52ac60a6802c94b303c409849ef84ce09a400b859505b507c65588be717fe07c45b683e30c36407a0f8cab117fe46fc2b389ef17ce474c1f08bdf04760fcc8d88bf717f60e945d785730afa18541f887c30f7e2c3438183b107762f5452c818917e607c486680dd0db9474e8e98bfea32f0b2c8cb51d397ce2fec30a901ea37f08bc5fb51bd8f621f0a8dcc16103fd1eee3dd87c0a36b3e1c1828e9c93df27bc5fd517b809609b24f7cab113de2f9c8bd8b6d01860ce406b8daea2f72ac48da8baf17ee46c45ef81d7018a15748bd83e117fd46d65fb91bd17ce038c19b91b5017204740cf87c523662ffa8dac3371eae36bc8dc81fb0b0146be3d787bf0b05465e1aa802c97cf2fdc8d7823b07e62f9c11991d314b12f9e5fb91af236a2ffc2ad8bfb0afa1f0c3e0875b10022f9c5b691bf15612f9e5fd8bf717ce2ac20c2c187030a0d1c36d86d497cf46bc5ff855b0afa1efc3b18be7175e03d48cb832f17be0ac41e8c1d707a12f9e8d78bff0ab615f43df861504760fcc1d2857307e22c341dd83b114b22f540c481f117ce1b725f9c06d036d07c65ea87c110021e2c3e1875b03a607640eb8bf317be0f641a190c90726150435e84490d7207c424151b597ee46d41178ab0a3a70eec58651b597f646d45fb4be781de2f9a8dad1af236a2ac25f3c4b517cd46d62ae857d0f821f1440087f317fe185431f86bf0c46189435c8be7175e0f841f180f7236946fe11d8bff07e60cd41f18617161a2ebc35c80f50d7a46fc19843d187c20f421cdc39b06c147460cf87148f271eec3c951cf8fde18fa8e6c58322b606e28e3c62501c61efc3e290e5033e1fcc88291c70239472e22591c98c5a122a8e3c2f50c7d471602590b8a38717bc8e0c30b0e3946fe1d2827104f60eec5ea8a5903120e528dec23517ed46ee30a86f8a3731efc872910505620c4a37cc0e30c4a1be28dbc22d2366467e1f0919ea36b2db48ca8bdea35f2ac45fb89ef17f612dc5ff855d0b021f140cf87c10e121efc3b190e5018a46d419c833716da2ebc080919517be0f848d751b5845a437408e83e307c203740718b6d17be46545d751b38abe15f28d8c2c507b608948ca418d866e06328d7c55f03ae45ec05c91a316da0c4c1589105175e0b145ef91ad83ae0f4634f83d0a35743241ec518381ba084c8c151a98b06456c0db46a584061c243e0857c8a631a942258530811302240678134a34f06641d051a581de12328d1c55f045e12c419c80c30b0245ec3e28213033e04728d0c0cf019a00b2265c5410a7e132c2b8519f83ae157c11787c10e120314101519d80320d828cdc04501a546660798132a32f03d48cac2c5065d1c3e35c870f103d464e04881349b3b0c1c6ce519185620c428c7c05f051d45668ac857ca1bb437410145dd8bba0a3a8c6c18b036d462e0ec855323131a74298517b845e45ea8b7d16f0c7d461e0f4853ea30b105c24a518387a20ac419751818d721afc31f517f81ea0cba8bec04104d945ee2c09179a1c2080a8bbc7c70e8545d60eb8202a2e702b406c51718082443a8b7d16d0b0512ee0ec869d097614ba8b6c7c70fed45ae34e852ea2b31ae4899c8010f81449e2c090b5023d446e24e857ca22f1cec38c510f8b8609b287ec7d30f7d438e36e87bea1b31b6438b47f984361f5a37cc11d0c7e1be43fc50cf803e02523c7c69d0f1d43062af9166a1671fcc31f47698ed21f2a719c1550cb20d8a414c6b70b721ae2413c0f12165209612091328eb315cc3ac4823848e) (ReplayFast.packedGroup 6 0x45b43205301863209da97fc149222143c620190f0a5fb07a41ed52fb8ab61a5489e91668aff15cc2ab86650afe4be689e8694a1ff43fc1a452f780b609da3d4c7a90ea94bd693884c0a5e707d43bd52f18b6e094a977c2db25db167414752eb8c16119a974c06f01954b9e0e681c104514b960878e2ea5c747cc1ca52e18c2217b296fc5d300b21042244c5d309114b766c581f51006441c3bd52db872e0a4296cc5d524114b5e2e985eea5ab143c36652d3872e0d82968c2cb03ca0f52967c14306924b0c12951e186e2478219fc277067e1d2439552cd804a0362897c533225d4b2e1f0866ca5931f4c4048696a58f009406a52c58b7a193412a834725871d3438d52ab8286194c263526fa4de1f5a007c00f0691304e37692aa981f303c609854915711fae3f687eaa5830d243ab8718a57f1d343b552bd8a02476a95dc5950b4619d295cc52d098d4ade36486faa56b430c13b52b380324ac601280d2a55f15042b64c1180ae30426c5c4e50c96362a956c31906794aae02b8078a553174c02c85ed00ee12a420852a7804a0d92244c05909114a9631a85eca543174c95052a380ee44742f652a18c7617b2244c4890821494e1e09252a53f174c2f6529d8caa448a94dc5a305bd4a6608180d2a52f181438b46d78dae1dfa88bc609222e4432944c03125114a562e383792171499e16c926705ad4a4e376928e8f2b1e543d952918e5206ca947c05900f14a3634881f0a51700ec0d78c10a513043c03b52878b4619da2f5d1c10bd54a1602c81af00f14a0e1af835d0b3e008414952818b3a173486f8487082149fe243873ca4fb182c05b82dea4f718dc2f65279806a1dda93bc6030f9949d68918019229d49ce26292718f4e1dfa8e1c5b723861dda77dcefb04a549be2bc80ef043549b61d486cca4d71b6439152698bbe01a414952678b3a007c1495265803e034a931c5c122d1123e2478586a4c3174c206525f8a66434a92cc5c524b11d763ae87050365497639087ed0ccd496e32a8674a4b3142484a525782aa19641b251918172464292ac7e90c39494e0018005058242f41a4525182ce4544335524f8782180c88a524d8b7e19ea925c5d30827016420952498076059c3988254a48f194c0a184c4a48b17142819240a4871fb439052418086453a91fc64d0cd548f6020923b8b8e09b2900c05f051547f63129200a3f70fb434f87d2a39f0924123832c8d731a7c35c51c98076093a8d6c32f06620b2413f85aea32b1b2437d8166a26703bc8e4511b8d0a062c28c4c41846a03948fd8582987b08e41f94c15806a16f4608c0791df60952605c0f101e600b2043c08700fe00b2604c1d70d3e0f3a5c3c5470af92b36345819107292ad61f182b32359008e07a8023065d1dd62af82028ecb062c3428516804708ec07a82b124720cc41388ab500461dd48d883f307720eb45588c3d187e2b2c6088a730eca3022558c61516891d961f091ad24661d6c3b2477580462ad487d4023956a08ec90d92390172008c8d883f307722d146058a2c804708ec01183b907e5008e55a9239168608ec07a921b066248e45668b87158a0eb455a827101722c64919875d0eea008c135849d150a159c2424023804602ac124803d00be44ac558802d0b3a078416e4c0b950a2c941158b978ace1c3a5c3cab524722d12566cab5247228b255ac0f5243602ac198923901722ad456283b9075a2b341178a33145e157c30a870f144a46545c38a1c96ef1c9438c4ad1868619741c04acd958a0ee455a9239141d2b1611d83f2956f44cc35d4ab5a47a31046058233034a08ec07a921b01560cc413892390562092405c8acd019e0c348d8855b07e60eb401186f516ee2b4455b8ab50d3e12ac30a81890afa1f0c3e0875b10020e3c1ca86b506861a2c32e8ac50702066c28f810d09e205e25bbc55b04662ddc30a823316521c3e1f0870e96ef30541f091ce959b31046058233243648e405c8b77159a2a241f191fc959b2ddc9208c41181608cc11d80f524360cc491c83f3075a2b3454480ab01722e1e1f18b87009240325c3c0230476092407a8ab103a60784101802d0e12017c3e0911b04d52dde920923d1882302c119823b01ea486c1988271247202e45cf8a970abe48ec1f983ad0dea2ddc0c4855f240612ac3e187c10eb61e2c241844909360e3c5c3834308960f640f48b96a47748fc91d52419882302c30a861b173d48fe5bf83e1152d48f611d83a507e5473e5688c150abe46b40eb91cea4772dfc3878a96a3fb2ba45948a89168e157c30b870e988308ec1f98c0b046603d490d833104e248e405c83a5075a48ec8fe80f5232a310291dc233031248cc3ae87c70e0a160c0db849d00da09aa8fecb1114fe2c6c2ad83e123f948963e187c5101a1fcc3608696988303d490d833124720eb4605823304e202e4620803d04d612742c187c30eb648cc58d82330b061f043c58ad90c32156c2424c41a462486a360c6c10c792ac6011909b04520a445589224984b160c919875f8ebe1f2a605c23b01ea0cc41388c0b075a0fca1a6c199005a0d341cf4c2386a20f62605d23901ea08ec198923d04d601b437a921707e60e94605923b093e12ac6114c0b981631046128189094246a291ed239247948ee11985830f861d6c91d523d893a08cc2c187c30eb62d2c91dd233163d))) (q (q (ReplayFast.packedGroup 6 0x50d69bb933b249550ce214851ea86305640ff542f84864ca28add15b22cd15fe119857ea85b0584948542b808a05daa14c34b07b1509e123824b0739080611591670f861f043818709040206caa12d1fb0d3e0f8440b86b6a3ff4dd41f081d723fd508e01a8f7d26ed2d4619b8b50a8431494520541f86a60f62a0ec01d00520362a0dc27d00d550660228178a82f30949138bdf2745239621f82aa91c7238c47285aea2bb08cc0b0915d227150563428696a827199435b5411815e0b6aa07c5310f271e4c8d1540d846606249ff540b8cca294aa04c66516054d8624f9360a80f148488c4b6d96da1ae2a02c13f0ea501868c78060a807148486d50ab8b92171c82f4d83a156360a0dcc161037146ae8d5929ea5234a4434a540183e2489c5ae53ffa2ba15f29fec53f27f715049fcc4eb0ae11aee5b686baa7b7023c9ed53f78f9a1b929faca8f02c22d8a8a0d1410af9271625884a513894f2e1198231136947de9e591f6a7e743848b34bcd955205845e653f180b2492c996d32d00ed4fbe6fb86911bf54fb65fa922717a547ce19a833913c127764ee8339066e2d524eec9dd066a2732566d3bd04091a2e1f7868b23e62b32108c21110414d960c49364a7d701dc366c6e70d9945d611783df22e94fa629f853903c6448a612c23318494f9e0c481b2a7cb174c8e153d5a7aa4a7a9f1c05927c34eac94f53df8d0e0e9c34b53dd8c7a160a5c6c55b17194f6e07b84b522a93f8e25292269b873f8c6e14ffd8d661abc7fe46a78d4e1f4a9ecc3190f794f5e01a937700b23df2394c1b70e521a529eac7d925ef430c10252b584a63bce38f87490679082e18c8ef2834306841d04209a56a1c6a103d2550e3d08162ec92f6837308141048206836b06e410581b48403084410053c18d3e4f029e9c75b26c94f462af91b321c2081a9ddc99b067229e257bcaf727762b9a876d11921da0caa9e7d3cd06723642505cbc70666282a9e6c1f1130e0e9c4f253cb93720ce45a34d9183e22f4c1d38a56965f2cbc24f8b409b07360c6c84af795ee0ce419a89aaa7933b241808d8c87bb07a41ee4eb79d6e3b0274ac069051d0e6603283989b233a541738d908013175499080090bd9360e18082e91b0527f64fe849f14094f1e343857e95ef26dc1998af6a78b1b9403b53c38c6e4122743ce8727854cd699a80769d0f18ec31c8e86a78739fc31b8e7ca7831a1c0c487f8a77f08cc2c1480b901609da9dec72f0c0a42fa1ccc39905214eee4d4833715a934460198d10a77318545b753b7a2ba160a8fbd1f713a14ed62ea85eca76705241b053b195b22ba41d38a1ca75f04340bb53ad844e04b29d5d11d00ed2d6619b8b58a7532d3419b89bea74f12d409953a5a35e2d929d1c6870d2d3ade75e84711d6d4e8689e8582a73f2b9c30a8aeaa73b1a1c964539b84761b3a31ec7c50fe618f29ccd2311d294e5e17e8de4a72b4adc0b45393843a0894096539187b6079406c538f96de2d7c1f08a8ea71b4ccc03b538b809203629c4cae70c362d229c3c18b23514e16326813d06914e0e1db8b6aa7034e0417f82fd1b214e066c383011d694dfe1b383d8a6fb012c1b98266a6f704f49a3537990121a529b9c99d13860f844e9536f8b2e164c1cb92db00420d92413c225104d4ca61fd9328a59f194c967511787f2445a8e6c2332399438e11990e28df30cdc37c51c78672471a412c2f510490d662d48358a62f138c98b52a58b664a9296ec5b925b949ee2d9927a9883129c620439b80ca0e6a3bac22f0ee946ee25791ba907b4dcc41e487d845e21f285ac23521694bce01d8254a573138c95c524f806e4bca8e5c2f3249d468e07791ca8a63077c298454d87c6468a25dc54d0975440619a9100a6b70bd49b7419d833a4d6a9bbc03525e14dd61f08c08a36708bc8d947bd84821ef23b0c23d0ec145c61529170a6bb01049ae5373866622c29b8c04922e54dbe04d936d8c060afa9b5c53308cd4ba61fc809d25d21b229b4c33105ad4d9e32b836b0cf54d963438392a6c702ac053832ea6c315f48fc848c956f185455b9202a6bf009400c812b01a54d7615290ee80c7018c114535b85020e829acc5d504ed4d5e31b8bfca6ab03dc114487d8a92459a43dc87b10fa16ba9a9d00908e2400a85ac33701c612c485a8580a6a30394254862309194d3e32b8674a69b02d429a8466a69702ac16e5349845e08025c3c235094e2e1a9a3c64d068d46be11991af0ec94ae609f92b8a68b195c33b475380761d4c12a47afa4521ebc40453438b8e0dd414a826ca6831284596533f8b8e0dd433d533da5be4cee3028722a50b00cc9425339829205fa33fc3970cfd4c5e0fc86b1262d4cde14a910aa487490c12a533584ee4cce86186e4a663090417283190f794cbe05582daa65b1bbc3c1532b872e0d7a93bc2410b6649da994c1430ca64b0219fc319067d4c9e02b881aa64b00e42db82f904a544c62e49130a647050c1a453218baa015c13b531f89fa15aa3cbc7970915102e25f840b0d914c761b991c4a2db45b431f531b8a5a4aaa98cc05b0bb2104298bc64b22a21dea98ad167262744f434b531183164c3e119915d22cd4c3602b86c894cb014436440ed89562992074c0e901da1b22985c5c704dd4c26026850502f94c1e0b39151a2a219b294ac04b25294c1625885812607) (ReplayFast.packedGroup 6 0x34c272933aa9db040c2d880ad01a6035c01782e104a5539e23b8ca8a9c70b8406b533b808a31a266ecca908ee32c266ad33b24c132562ba8573185131fe27b912e898315d42bb864b098131c66c58c9498cf192c2cd85990aea15dc26484c1026e04fc26f8c69008a00b40698179032a07149aa44c3815a00b221ec63919051036659843908763154670840d18e210f466a842329ce32fc3c1877f18fe016437787a70986137c8a7804918ce330e08894e298ff16c42e48c7f29c2338a21ec43d0b2a338c23d847708da319c66e925f198510f621e8c6700923a42a75c0a7015a125a930c5790aee4982a74c7830dde4a12261c5750aee04fc26154e78aee10ec2118c55249632fa8b9c14b005913ee02c840e881b32cc8b98cc3081a31fc2e4916909f545ce2368ce2881b13ec21e8c67081a02b4659804d0af215cc931917301a6338c67082e1020618d421384b318aa1e843eec72526ed10f623d8ce2881b32fc65980ad081a10f227dccdd08ee338a206c04d0af215d42bb85890b0a16c4206914f0efe137c27d87a70982335221eccb3009a034c08185790ae6539c62a843d19c2323c31d84b3253e1e743ee54e79966013402c90b6a9cb12cc3ce871e83b7143405082c103b61b221a3c653068d538e0188076a16f00d406c80d305c2040c85b54df8e36537aa70c7830d961c94a6fc7d926ee186494f54dd809e172485c51bd8b0646f428c54db8d5e16e430e54d9a2fa164c8c74711827604e409e8710a9af49f424b53a784764e9a975c0b725d54b1e00c92c6a9ab426c14942dd85ba0cb2148c32f01fa0a42a69c66503e153362c394cd08c93aee2708ebaa99b03e41974ef385f23bcc99242dd81f20b72a65c2590705531612c82ae8c7f188c254863ea96b012c133407d846a12c42c1407b80fa000403d541ba39e00b48a6805f0661020e041941aa8af065c0e84731807609543988162a7c318943e95365a99a3da2935c0b9062505ae84f8f5682cb05ac0028164849f49ac12752ff80b218dc2d993e0a5bb02dc93e8c230059362e2dc8d8aa37700dc96e439b829a0e6a6c1c33723750bb66c182eca5d30dbca2b52c186da4bfa8d2c3a726c9435e31691a49d2b177c74a50ad80624ba23cbc5790f2d102e1fb840aa153090c960418583120612764d0d729a611ec2368dda88d711ac7b142eda152531485682ed1b6936766ce94cb1bf20bb47644ed19da252d470254d39bca11bc8204fe395ca2b7456c8ae9143a3f8c57354d18aa2157461441eb816a14dc0f554cf89ca377aa5cd4b91c554d0623c8f64965f2cbc2559340a99b38ac2738f6ea997367479454c989e644c231ec63d0af93a46276914e9b3b3a441778d9c9d23363417a8e90a98f16dc02c8f7ca98b42a417790aca9872b645728a1d244e2ba29ffc22f02c24ffaa60c05b21b14ca611f85d5265152961c194a506f952fe2db85bb20b552f627894729a67192c3268d329a9f341c6ab84e51a9d52ee02284f728e552e67b784e51ecd4b3600c92cca96f192c33646a5845e1a92a5ac2ed1e6552ce02b8f7ca96316ec7bec0351efa0952a43c659290d52be01d8d06a95716ec12a532987824ca2776c05900ae3bb29e4d3c905f637e417c93c8a1234244a5554ad88da3d8a848d0911e060bac7514ef79dee0bd47ae509385e2424c78154ab9dee3d741778e96a3f347e489954a9848a097c016543982c208ac1d39438a94f16ec993534983b215249a443918d0e0e42a52c14902f145b68b6857ca37308ac8dc412f843e089c09754a3858a0c3a3b4d1b30ed20f42a33c1e328cd528627e9130a3eb4e8491451138cca155c8fa4807a226488c403847d2081527e719922ca93b016c13c549ba3a61efaa4cc6150d71525e01e80d2a92b02ac187549389463072847c63b0c72423aa42d48513d5524611a85828ce30dec1be867102f1523e12e82aea91b200435a548ba56650aaa44c4450551521e0aa84daa89f0d2ca2783d8a90b2eac19b8bf49df73bec03c49f38d0a27caa41c01b004e034aa40c21f074151fe31d86e0a4cb005493253238c9a4c8aa3ec1fb134d51ee8e08250864f03bc1934b6d8abe2db2a3cc259062951de1508297074151d631c9088a8e7052c0bc438f83120e3aa38c6152119434686890d2a8df407c31b901ca8cf519c2a0546d8c2a4562a35d46b0c7618dc6af546b9aba18e46b5546981ee1252a33c53f09a215c2a32c0f300d5518e2e9927aa8c300d47be824ea8bf137c2b8545d833a0d329d6c21f2759505e10f9416a8b709241228310a7bb18549ee53d1845e4f42a2cd3c715512f3e3428bcea8af195c88454558152029c114545381520362a28c0b3045105b60c9816d005950963429424961b0874586544f84460e7a0bbc14b02ed513600b82daa88f00940bc5175874e511a857c55b22cd2ad62af8ab5215e1d9c180870d22e942be1f18ab5215e1ae29ffc55927fd4e9e07b8091274d512e2a481d90eb151261d38ba4a7e7157c9f98774a88f08ac0b08665287151160b08b02a887011c36750a7a14e3652a20c55d104150fe2af8758a87b0e9c89e53138b061a1498953bba7762a1a8fbd1f7168d50ee12583a282db05b40e8543983121a1c94852bfa57e0fa2a1bc49f23454f4e87380db008204d2388d3d30e21505e1138132a27b08cc2c1913d282d)) (q (ReplayFast.packedGroup 6 0x30de23c84771bc90d1e0a18346986b050c9618346985b16dc1284c21a0be11ec8254c1fa0b611ec8234c1d9c0a1a447044c1b8efa0df2603c59d0b2a17e2601d2d504ed300611f8057035e46525f7c5a3254d2f5602590ee9577090404d86c894e308fca60480b821e4bfa394c4ab17051b0e2de9243296d17a6255857c887b04fc27282578c96131a10bc80b057d08261048252841f038c8e841e78ace186c387411384762f52002c5770ae615e40898c1b1576095c00286c3041e085c60f81e7183217a432e86570a4a298c21e942c83cf044c2bc85730aee148460d41e383ce078a261c03d098517a62bb85730af2306c2908674887b0e941d387f1180109ce1b783d884af095c00285c50b2a044c86f8c5b000a17141394113800a044c28184ff19b9044e2b88cdd022612748f180050b8a45942f4843c822729c408980050d8615d410782170aee15cc24e8c35082e148424c80fb01fe1ca433a4a718aea15cc61c41138ae629c42ba849d000a19542bb8113186929c624e80050caa29c429e82250932108c66e4a71800a280e27f85708227105c089849888bb16bc22e853e92cb07a4206879d89b20f6221ec43d19b51e6e0f483d88e5325944b3865d0b8a16fc223852500da29c439483a7074a301c5f78b3f011a0d323bec59b0b5619d2382c9b5095e2d02259c5bf0ce9095e00285c50965078e0f1802c8227089c28f40058226001424e82570925044e3cd8112881b07a42a04113800a1274089840c8da74f7c36991a4822715e42ba85730a4230640898c2889931c94a5544b3994211b4658425784ae12ca089c493092e146c1128540800b095c2648cad0992103412b8113000a318c2909164800b001412b84c908f2335a264c4c908ee1df2330c5bd09c21ac4a5b44c988720014654440d881a15dc2b98b39274e280c2578c36881b15e42bb8573183504be07b8498800b1274206811304ae04bc29986610872329c24e840d04ae04bc29984b30226198422284390aea15dc3258c9d0e0a1e0c3bf86ef0f4e1324002800d189253bc03b47058af215dc207805918911986330843b1959198666884b3197615e42bb8447189e1e7402c84c124e2103a259c423085a32b2097c661025e12ca22fc0b508cd06de00b9446825f06dc26f8533025e103408982570a6606dc3ce840108be1c123ced169087233442728c6c8e0b105c12b840d0af215d42bb8cad194e3274222864b09ca31246348059081e1e0c3bf86ef0f4e13240a18c910496147c0cd80451986316a097c79d04ae044c2bc8573093a119486f8c1d002e12bc20289fb195a1114216812f0a3d06de2998521036d09ce23d8cb0836f15e42b98c1904ae044c206820f042e12746168525082e29a4916921718062ef437093df074e09cc4088705036e308484a9131087231ec63185bd02223df2610c577194e32742609271217d1e76259845d0f3615e42b9852118311e6e20685790ae6307c3328c208efb10e465844b38a4215aa12bc2570c6a12cc3be84170af215cc60e477d8aee15cc61b46618aea15dc2b98c348b17146c275853326d6168c26a44b384ae12cca7382570966044c2c585e988ee11ec2f4914e8b1712cc12b8113081a137c23b847b0b1617a60248c608967095c08984b3193a13f423d879a8967095c31a846d081a16d408985790ae60fdc2e992610efe1df436583a90f4e1e743ec84b30bd211ec0818661188613f43cd4c43994e328462d80ad267519862da84eb0f36328462d853324be521c64a85fb1922198412187ce8f37490484a91310f351e86024879f815a034a3cdcc4318ba315c3ccccd524f1162e8a7842309fa13b465c8ccf24c249c426042579962044c206825719b61e642c587a5075249843d0479989be139c8a7804d18dd162e089840d0982334c276914f009210f623c8c6484af32c408984fd226242549208c7d18ce31940888c50822710f42e485b1081a1e6c6448799188a31cc2d885c9022632243cc8c4708da162c9bb825705c24dc464b458b991218d42368113009216c42bc85730e361c8c38f871d0d961e8c3cf87e90616498425985f30bda040c2c58c4b084632d2625c5950b6202b492f80d505c21874a6d86650982326a623c477190d311621e879b0b62172464487990876311a3ccc6350af215cc21d8c4b188a045c3cc84b2989718d417d8c8d04a21c6c36592610846312a646c5790ae6045ca729376991317242bc857318fa323431d843b18a2045ca72927898ef05240be4c678aee10ec2118c51197a00d49f841138b92044a3d0c4231979044e089847b0f42315a089cc7d18ca044c64647998f321b2c930842318ed1e8621d8c43006a52ac38d86cb24c2108c62e479b887a17043cd8c630b8211ec66f479b887a01242e485c118f6337c2ca840d0af215d42bb8573191218e417d879b01a6040c25987990f421e8c392876118da11dc2368cd71982142c92f90df19a24f6c32584c9026e05e23cdc0ad08da330221ec595081a15e42b98cdd196211ec2368c5b194202b492f90df21a6329c29a8c670f561e94392879b253232b42e18c7529da10f42595299881a3374658847b18b616542368ca124be329c05690df21a614d463387a50f3615e42b985e30c6a172c25980472531044e2bc85730c764c9408994e4a9df045c641533b8982) (ReplayFast.packedGroup 6 0x8b425391b30ed21f0415887090626080e05c8a6e821346c44968bff1181041e01580c3236221041168543225e100420183ef0312080c083893b128615e407284a723661efc36e81d303b21b1a083c18907de08b42a1912f03ae0f841b1894f0eb24fcc083810502123d5c2208d2086c7075c0c483ef045a15e407286dd04361c1c3b38a6f14c60f42101c22d12a6252c4b9857901ca075c50b87cb0b0225e2015c841225e00ac07288751936246a015d12f0c56030c8d88841045a150c101802b111221c4439869f07c2075c43783ad1102220ca4d8580805716a40158c9b06c624540cbc3b3032e0e7a101d12f0c5646c420084030406074c0ec81d70d8f15044a0462b8ae615e44a74203a36208b489782030f96214c64d862b0322213c48d8879124518ae1f786dd04361c1c3b389191256207c1f7912f062e0fd434f83e114de0f449ba8345123607c434386b910521b1c315882490a721d444488791101080e1f7822d0b5216642d285a107fe100c38981830322080a427c8890a4a258a101c2030a3e21ea101c3ff0806326c28f891c81872104116912f0b5216642d285a107fe100c06188dd11e615e4072820317fe23641f788e3094e46cc3df884f0dba060c0c8851f11bd213e200840303b2075c470840d11b5080e45a80c39082030c014801d01a2150c8978203067218646da420381861004201895112f2128c1f1820312d210344a2896f0d3e484479b82e90ed1080e11681d904061c243e08b8712dd210642b885910b6150c41d822f225e213c252857d0f8e188c2bc83ff0806210442683ed10aa212e3eb86870d0a212c916885290ab1a7c42f48418a8620ec117912f109e12942be87c70c4615e442a884117fe31bc42548558806100420688550d3a217a911c029003a034c84951e3a3c625ca89ec3a7227a0edc44c5203913a48b445251e38a9225b2296ccf719ea14b467851c7894e1da24b3d1c70aa6157c4b351c79152151c4535195818a29ba35cc3e10d7145ce11a811f22b3067c3e2807ca25f0ffc2008100a1df0ff42009222a13f15842a5896ca1270ff420088068203040424d4fbf895618548b6475f846643043af91a49f7b1bd48f74ea99d522d027dbcc9b22f93ed66488ec8957b15142ae855515793cde2af822f22b13aa64da833715e93a9e0c483a724553a96077862d26c1337e50f83371301336e8f78cda99bb16549434cdb8b0e0cb266bd4bf1d8216cc75f4cd397ea12b44f64cd199a218ec9e14cd1a08e18e482d4ccfa3de161a661d09f28dd330657c8337137132f61ec82d6857f0ddc0bd400b85d20c64301935900160afa65dd3d91e2d32e61ba82a12479307e60f8de2996b11b481f4c9b877230f264bd4670ad91ea63d48348992b4d3c1bd4c9181ee03c42324c8d8c9a0d22644d36301b1321ea4a831498fb0c3499747f983de04ec0b4431b86361fe2007c3c1001e0b0263dc0f5066131ce11785490af91e56342818b0952188c072848b0f2a145a637c3ef0d0e1f5a636c4af23f920666ca881921251fd63fa82f727011fd63fa8ea3060636d220bc41718cf12d40974c6385920cb2630d2f52495315e21f8fa88b6316c423d8fa9087e16c479c8faf08f616c47d4842908823e944058d2e8d434b7c3509320989f119c62792ec901700c44054c4fa5d62fcc23144918162124423145b198ae0fdc627847b08ea11f42198fc51c7e3ef48b4850b0432498c2d885970b923f247e3912f1d4e174c7e1823d060e192c21d8d3126ee537c38e87cd06164b8262bc43308f6108c7db4c4f8866313c23d847d09fa3f12627c47b08ea11f46278019004a453c2ca8c57097210cc6314c4f98c2313c23d847508fa319c62bcc4f226200dc23d8c570866108c7538fc31f6e08f4183937707f604fc02c93d70e3602f43644c67a262448c28d8c6718da314421c8fbe98db10cc7e24c678b66448c2898c6718a231b47544c678b663a946338fb498db3ee4633d4e124953196949872298c3313c89885a30b2e453c00b8c6098c73f147de936b1f85318623d847518ae10cc7538fbd060e4ddc23284230e36121c7db8c5d8d964b7a62bc43308723f1a627c47b0876313a628c53309b5313e2198d3097f70eec61e46f9845a031437c4a6f83ae0f841014a6da93e1fc2534c2d701f6535a533c31926411c361e881d70ed21d9c24e870d026202e43ba4a63856249aa52fc64b027e494252ec50914a717148a74a3d9dea3cdc1e08f44841b01642ec807726664822090c03f22e5046e08d820d0241285e1f781890e2503b60768a730942298a076c49f01d9184e33186130d6921de52e898d14d621dc51e8a1714d215345374879894e46ca43bca2914ba263450b8a6914de157c529825914d612c42c0887714be1da4158830e90ef0b8452e898d10f221dc8d8818d1491297652e823b07e60ec45144a5d94de285c5358c4f147a299c1f08a5d14bd299e5358c4f147a315c6288a5d2932297a52eca6914da285c52e87bf24052976534857323622924312823b07e6297434383ef0fa61a745148a67076e15c45fd4c57942e20743e3920314d1313e5358c4f066a29240118a5298a3159c50b4c4f9452285c1f18a6d247219e4a058f5e98970b5c623c0af28a1311619b862500fa12c49814c4380fa12c48e34c39a8122c3a610cc211bcd)))) (q (q (q (ReplayFast.packedGroup 6 0x22640eb943e820b1004201869f0d3a2464206891e81d715cc1fa8685031648a49888765282a1f5c91586630cbe077a073c233215d014e29380531152014c4b98053110208ac20184010ace039c2b6840d128616a42cc85a50b4203ac47180c903cd03ae20184010ace039c2b6840d128600a401585a505be0c4c2b380b90e1e18544b740e78052007487780d3158a0edc463405387fa1004201810701ce014c07581d3081a15b42888159020a25ac01581d883a703ac0738053020e157c11791670f821c24015831f02b206c448181d3109a213c4a2431f8056157c11791670f8a1fcc3e08709063e240c2538383118209644a288db09564402253c3b711810c7e1f090a314dd07662af822f22ce1f0438487c30e060ffc20181b1128207640d99311031222320ecc0290b4a0e941d388c512660d2c1be825907e60b6c10e83da83630f848a341058abe08bc8b387c10e120fd49a4802b07c60f840828835121a251c0e9885b031a25d2082c55f045e459c01581d90d3a1f0c381831f020a06c40c483a7036506c625388ff01c61d640c588de820b157c0ec822f22ce1f04384802b26920f8c34e831f03fe03043df87b90f1e02741f0852f10021f0c3d8870307ea0ffc2018385245a12ec0c5911b097a12fc0d8811100de043c082875907e21b144168909260a45b436c86130ba6180438b44bb87ea20cc49f8961031a236218fc31f03a6216218fd1670f8e15cc1ff840303a6210c1f886251095074e11d91670f861c0c1ff840307e60e941d681b32622060c0c4851f126103ae0738053020e157c11791670f821c241fe8401080603ac41c9195018a21cc206887f0ada0764a18851081d703ac061887481d7157c11791670f8220043df87b90802100c225887f081a21cc1f094991105014e43088ad0466039c200840300a61c0c3e191670a8621e2029c0e7020e0ffc2018053245a074c07541df8066173c09f877b0df61b2c3d187cd098a189c96f911a81d708cc26f83f507fa0ffc201882b118622940c5922b036601b40ac80330a22150c8b387c30f7e1ec4406879122361d9407586950d2e174c02c813f0cc61dec2f186fb088e1b2c3d187cd0d92127439e825708b203a4313848a83a708cc07383a50056074c562883a83a72254461882b0ae60fd44558625188601f40c687bf23f6227a029c053074e2272029c23307fa100c0e985110a86459c3e1880d00a63a9c44e41d382b206cc0c4889c80a708cc2b983f507fa100c3ad805301d622740c48687234a4f7c91981b30d2a090c09e85b50baa015c0ac80330ef6144437d854321861d343e6916726b20c7c3df862923f503ae327865f0d29014e3ad87b104661d9402981b30312237a029c2330ae6137c1fe840302b200cc288854322ce1efc3e58053027605a437d874d03a603ac0ef88df063f1a1c8d28c8d0d29074e1fa84010806103444f882b113a0774986923280a71ee42a1803309be1004201916b01d6103444f88c3113a47ec34b91a5142e48cc18f85cf027a014c13b8169220e1cba075c52112bd039e45784010806039c0ec81d712da10344a540e7911208cc073854322ce1efc44484bb046615cc075802b122103ae1f888710db9039e44484bb12fa08cc41b810707ea0ff41ff84030a22056445788690f861f0438187b10e12074c31581ff0d8e06cc0d883a7006200ac49c8911245a0fc44b1944b0eca039c07180eb097e4faa25dc3ff0806062c0c484ba83a7074c0ec91f112d918ae2ae88ae820f041c4be88890cba22bc27f83ff080600ac48883f10c56204442f83a7127248b44b1818b0d8e512c438c0dd01de42944a94869846615748b3462b8802100c3e3887d0c55217e1ff84030d2a48a40d4c6870975041e015885f09fe10042018539020e100c20085390cba15cc45081a9110a21fc430886911061a7443e83e107e218943df87d30d0a1a1c46e88708353100c20085390ae608cc8b387bf0f82200445383e103de06a44b589750d3a185435a41a98466459c3e1880d035248a434a868711ba237e290893091bb0ffc201922d075a513c49f48d987fe100c47f922d120d06a61d283a703522364481944f11fd23661f8875901ba03bc852893b289e24ba453c8ad112a229c45588c307e21a749f048c387fe100c3428687240522d6316926e91430ff4804485f89fe217a446c95f245a24ca43dd48d0f81217e283885e90f314e44b3485f87fa217c0838e6c90bf100420185389083194c4204857845e215625286230c79214e0b983b906f51be625786f8909f031485a444b88961e3a424c3f1005623ea420c143103f0f041a490bd22191eee11e85bb0c022ddc129476781c603bc42480c312351c3601a85d904111b1e20084030c5714e44b645458bb2527225dc939245a258a253c3ef07e223fa1b1c545281d030e1ff8401018504262af822f09761eec8b340c3896a51a2015c02b01ea08ec01180c3236245fc15888991256246449183e10e19041e4b391e3115d030ea0e921a8057488c01580c31132210408388ab111a44bc45084a9115244f445640c38056030a083cc9b10c1030e4468bff113900ae91188410a86030c0158107236244bc1ff84030212254c4a5893912e603941f681d7245a129c8718962821344bc084892f17fe230a084c10906c624d45ff88c686c7) (ReplayFast.packedGroup 6 0x128439448ad8876403233dc5070caa19ea270ce6d1cd613847394845875e2112455c53d08c51b7e2da86df0cd522a6282913083db04ec0f6816880bf017c14f85dc914f17643e648a58b2e17e2451c0352385228601a8c108dbf1b7c3fe489fa83e16ba44ec30d265e1654137489b861a42c244cc64b24ed225e1ba923a88171b2c11f931908aa102a44ac10f137919f627f867c912300548f44387870e0d1a013c3c1004d22363e2819f10dd22260c581a8910f0eb4a27485d8b862172442c64d0b721abc301866d0ff614343a6800e91070a8c39a48818b924c720f3c1e7249521fe0d78a5e90fb16fc9a2487983d24bf41ec88672192103243ac6250be521ce23e8f6c90e31854636486f846a0472435c22d0ace4652427c55d109d1e4e3e3807c80cf1e4c225406380ce018a37bc0c50ded21a60f494288f3b07a43ce90968bd3156c2f44867816e182c16d40ff81fe00b2430c4b1046a449a42fc059022e4eac950485d854643e242dd2970821216609f84c6864f18b41934853a1be10322a3c69d0a8e1f4c3df916689ef13dc892424f847a093a2f9c55b1f7d17c69de854489f3195427c91228b0b17cc2c285f0803b007496e4121803a0482261c01d0985117600e845c83c700740f14851803a506a426c01d234d212e00e94a8909300748cb4845803a51720b6c01d02d9210e00e8c0a907b00748d6434d803a0d3241dc01d219520e600e91a0833300740cc4193803a064a413c01d104d066e00e819a805b007401645af803a16ba41bd1f3141520d623a8ee4906704f432690a8906308bc5b645ab845e4fca225c54f0895020e07e808286b316ac1ac482f8b6e4bca416c29729b100160028c6a905700146524811800a31323c7c00519911e360028cc68efb001463c4767800a317a38bc00519951c3e0028cc48daf001466646cd800a32da297c01d062e14bc8a646c7845e4502362c23325f5061612181848d1715dc34546978ab62ada327c241222d18ae2b194d08b5308ac86045a597e643b22ccc5b11b7114c60c591dc898b4efc25fc3a703661f0a0efc005193103462388d50804f194c92992ce8037006c26288b1004e232400dc01b098a08ec1f983b7119e2494013c52f048a092419a90908037034425f80270a62077c44d801b11a912fe2d28245049612fc1be837b0a0e1df225fc027124a14bc31288451242038c11a84b103e212fc5fd886a897f12fc2cc45a5804e03441db81df112e233c00dc3e300350346013885d0a6224dc4bb80d10b4a24a2298c24b048e0ec41ce40d1910e08c44bd852f066e1894071824b04920e9c25f8949147a25c41db84b10b31009e0ef852f048a092441e90911161006e17080270036034429845a5849609141dc8853183516861228247088223922ccd3bf0f861d6c3e587bf0ae60fbc34391a5142e245c1e587d28ad33cec1e08efc8a5f473c2974531848a092429885691b0e0b9c747456985c60be46cc4531848a092490a452f8a5e1314465452f8ad223f4298886712160e9c45b852f11ee091412483b71d5a3c241778fdc8ad3509c1d888b68a63326c47b452f897e240448783e1112113161228249061d12fe125824907ad021e1dc867880ff007411b84bf00fe021c8d08a58897f007409a915501e646820d9c68703121c0c3ad880d0366469434a815915a112f6056919a867f01642ec833e88d70ba419f44039eca11ac7b444019a6634ec3298d6287fb41dc3298fc887eb1764538431f9b9e406c0fb8e5c83bf520ca2d41d9861a0aba083c2590551030e34d86990f9d014e34384be805714940bc4029860a4b3a00ec10712de041c2018401063e251420689691156077c2a5805300520ff400e91390ad61efc3c8802b121250dc4a880c301a60fd442c4107898a041c0ec840308021034029856a83b3077c0ec84030802103484f41d987fa10047c78f751ef5041e0ef81d900a616a42cc83fd0a5e19d425e81068a5f07640ef80530b52166401483fd003a10042018675098a103484f8569100e14bc4b984ab0af61f0c40685310c6e1a5c1d2857f958a034a298c3fd20ad14be3329470898b16a42cc80530cea07640ef831f07fa252c25ec6650c2a417a0efc05312ae014c18f893d12b2228c2018401081a2554418887d09561efc3c8802b120a468c0ef894d0186214218fc053063e228c25e85a90b32014c33a81d907fa19942b0905900a615c225fc3a70afd12f618f88ae881315e445a431f897e014c18f856f097a16a42cc867503b2131425f83e103ae014c4ab822f27e602e420444c587fa199482c44bf80a60c7c25e8029003a25b44b9887d0f7e1ee429889530186034c20444bd8ace158c4ae44bb8aee509218fc053063d129e9a9900c8813014c2b8909287ff1b3403c4363893e0d8a0ecc0530ae207621fac0c51bc10c7e20084030ae214e20f3c78d25ad077e1fa8105031907664ba805312b60ff44be85610c2a415a0e9c409097e43620d4c233276d03ae2da86d70e79014e02980eb1255041e1ff84030d0a06a2082c235188503ae293805303e221241ff840310de00ac47d892301d60e9c48a922d123a062c3b38107123e512c44c40eb90de04140f8882f1092137c49182330a4224740c58767020e247c2a3944b22ce1f0c3e387030f622034075410790921004201840d1232)) (q (ReplayFast.packedGroup 6 0xe8a22fc1e308bd254e59f8551150925462b38a8486c72bfc5808b0915da0d8c583494f848a44fc49a94b4929b164c2ce944d01b5252e2ce841e929311b46f842ef85de0c1c6cf49438b6e250a4a3c6db191925162818678928700d49f146758b26167c33a487f806621fa4a0c46d200524fe1798d9a927b006c01643f587ee0fd249dc93b1b950bd66c782f51d2524ee23a9002927303b477a8f4d05e63d1249bcda51e9a0c247a24819903203b477b8d94926b08dc0b6913e926703b46d983091f251fd607687f51d2e369c1838f5c926316cc7b6492f9b4616c47a0492d874e26ba3aec1890eba48ca495c60d0b5d24a6040919882e3170c873416d82e205b23d4ce8b211a421c83887a91fad24960b7802c8f5304f498d86530f5113760a784dc9247515406c4333803e0cca490c2d705b2005c2ca90b8923f0ec4157491da1360a2a48dc8ab100d24662769130922b088448a4917825604941144915a8221674a6a47318b6e1cc2488c59d2255243e966942a921b157c988490b822e3a9a484cb3f230e4fe4206490786724232482cbd7074e296a20dc41b0bc113360f88a5b24662f5a0d1c65b029e13340d149038b4a111a0f3c69103cd24062e991aa91fb13bc99f48fb829e448a470cfe709ce3fb2456c1e30a7d20de25584ad13f91b8e2aa940c8d9f16549a5433989ce415a19ac14f0cb50cce01281a2860312ac4f542ff829e144217dd47f18490bde63e859521cd0b9e8a8816885cb06f40e2822885c74fbc6e242738dc60fca076c2e105c60b9c076873504e503b617382e305c21cd402390e70b2a03b417b8c7d05c90bde198832d01ea1b3a174c42928c90b9e07682e305c22fec17485c305462b141f9821d043e088419883a105ee09bc85c801700320bec9e782e685f74da416d83d905f3168c1b042f785d20b8c1518ac529c6429c5fd82e305c20ba49ae82a3158a0fcc10e80ed04420cc410f83a1106e538c17d85f505ee0c0417c82d7066a007c4568117066610ac6e742f9866217d49ae82f911f610b403542e985d20bfc17082e329ba09ce139890085ff0ba417f8bfb01da0edc15683f3010a087410f822107420cc441b842f0bc2429c199c2e305c20ac4433849b05ee23ec17c833506660ce45e48aa517762ee48e38bc4866b238419a8985074e275a17cc2d505f123ee4258c2305ad0bfe17182e10122431c562823b27260ec41db812d01e2429c16b82db07b216542d1919d21710ba617082ff01ad0b9617282e88b57075c2d548e1934a27dc5028a0d156a277a17dc2fb11c20ccc5e483e3154923864d283e314190bfe171804717f603b41708ac504764e9ca2983b1076e53741378c7b0b2a4cbc06c9219259a437ca2a81a3099615b425382e585ca0bfc78f489f887e04d2174cf0b05d24032180cd47060233aa17ec5871d9103b617180ed051f170c14c913a81db03b444f828f05c24eec17e82e305c21cd40648dca85fb0b8c170873504e70bfc9cb40ed913e0a3c17182e1052a0a5c07694dd05ee238461e83f3043e20dc13982fd0602351c813810f0d224f3447d902a85fb227c17e427385f609cc6c888fba5d20e7a470c89f05c60a5417b80ed051e09ec61e93ce915b0c040878d4685fb23f46ea427391f607c2076c2e3052a227c14782e101da429c17b83f3043a087c13988e1106d03b61718297052a227c14782e104fe09ec13e90a705ee0ca445685ad187a03b417e84b709361084480c8fd20190bf617e8301203e11bc80c42fd9baa37342368dce81db0b8417f82fd1c0a33ec46091eb1bf218ec08b8a0701da0e9c4fa48c1a40a12da456c8c1115a212a470c8fb11c20c048138691205523ee17f82fd183909ce1b78273073e499a17bc2f705fe0bf46e448e191c2374a173c2e705ca0bf46cb48ad83c20b4244fc28f29c50bee19c8335133e0f8c4f1428f85c60b8447d828e85ef37041808fdc851f0a3c17082fb113e0bdc11d88ad025a03c407992ef214d0b9e6e082e71e1123fe290851b0a8215aa456c2e305c20a5c39a88ad11fb0c046e5428f85c60b8414788fb8b860a6421f93d2851f0bf417f82e505c60b8417d889f1b422b1411d828f01024e4c84d428f852a0a3c977828b0b26005c1d690b8913f0bec17182e105ee439c8588ac50b260eb414642f785ee0b8a17dc2fb08820b8417190c7008e322217dc2e305c20bec44f882d229623de1d68ac4913f0b8c170889f05ee1cd244fc2e305f6111c17b8e9485f703d417d813085a30b4417c42fba2fe0b84171804724610be600d8261113d0bde14a8ac485c70bdc17182e105f2012417d8eb505d248c474748f380664bfa17dc2f700920b8c17082e505fe4e6217cc2e31d5e0b8c17f8ec085ef4e04171c2fb05ee0b8c78882f91baa02ac170938b20190d6e1ad85ae839700cc98b41bf839606fca2a4131847604c2472c39724d1238e02b85d5254523863488dd691bf052401648dd8d5a1acc7af420b84163e1a46dc1f12892291a46ccf8f1efe11cc6da4303a7923a746d783031ead163e2de92f2898f163c2fd84c70a5611a246ad09724f9233e1fb83fb1ee5232e2fd87ce91930d9c18a41e583ca22de0f0802c837706ec0e188b6918f3d94462d4ad1ed9230e8fc91b291830b3c19748b7a8aa466a45ac565282505560aa865925a522be186930a8e53) (ReplayFast.packedGroup 6 0x326654483a714fd32365748ae5143a29e4575875f15b131e62808570989f08d4117897e8bdb447c2f64c378fba1f8a59fd45501a52bf65848b0f14fa1da457f4aed808e443a55fc14d06c124de076893693c7467c1b540c98192031c4cd466f81da3db4334cf51061236a2086c10d2831162633785890cd125ee4f19118924b05d449245dda13617724b6c62522dd256e07a941082a305441ed492b8c324e22180c4af06010b3e1eb83d9059e22da26ec56d09ba144241dc22b0811203e41d880e916312bca49483b986e415c23d8de08c5749dc79544c38c562afa20dc4ab09422f8a201c4031bc207e46bc440383f607d4736401d888a00720d1c0ed1161049e7ab8f891e763bf44428f86803b10ec0d1801d077a31e204ac59322ad02060f88afd074e288200ec01d00da106c201842f012a04a404081270246006c41c814f12da04bc56283a5167d100e20d801d007a02540948081024e048c066801b1072066457691e512aa313c201441b92f6307c0d1c095158a256c00e80950246049c040803d06e60da41bb801b075a008c41d810d240200b4261817928aa0ccc0d1841b0b9624aa4adc95b18f32b1404a495b803a0254094895b085e048c0938081007a01b41d28c8d019a006c0978839029e31e459fcb2f19a22cfa646c01d012a04a44ad842f01da01b409783ad1fc5307624f8b8492b702544ad8ac498170534016495b812a008c00e8123024e020409483ad240225ec00d8839029a256c65c830f1836231a4adc01d012a020401183ad12f6049c091801b1072053c0a682e10702196c132830d2972302c498801b2402256c2d785fb1ea232347b78c1d1e7132367a08edb1e064ca47c54c0b9f26302c79f4c79833610bc28f497b812a020400e92cd0036007409484c3118d25b6217922c812b007401e9265012905f6086817c89c325b427084e712f520c657f8831161131be52d8a150ed2293a62fcb69280228da628cd791ce211d47334c1f81da2b5a601d36b0b463142576c19923ca15b20a6c151029a08a200ec441003921ce91293be90a336a44398f688417161c098cc031ec5007621d8131003a25e4576910318be214417e859d0b2a463c8be831518de03b460f8ae715aa18dc1054aed92f22bb400e8c79226a336c2374c7992f231e418a8af698f325e421780ed003a01741888ad698df301c4284c6d99be28ba568cad11cdd04c621d84450262317c3824c6b84764d52098caed003a161c6358131192216544bc8c1f22fa03b431d831115cd31ae5768587003a117c232859512f2307c8be80ed0c760c444e784a31709317e07b8130960f26b458584b116112c069b285332971135e29984d695db10ec7644831961e20c453e47058e0a12b425589b6836b06d4119915a90af2fd424f8be4906b29f45808b0b10ae2c22237cb0b135a0cdc576434d88de20d41a68db4906b11ec2368dac88df36bc7bc84751f0d0d362378f7e803b10ec00e408b906a364a00ec441182210bc00e806d1d9231ac62f808b0102008c0988851025e219c0788595069a4f4c5978b0698bf10bc7648c5f18d70fcc18982210932161a62fcaf700ba31361978ac384420fca488d01b1bea07d473d405da42e0bf200ecc1112220914020805d0102008c5618313003a11047644ac38082036c2ca844110a33ed4098405d86ce0104217845f158644d442880950626017460d8ec9093612da60dccdb1719244660880ed075a111422083151d92307c48880232402219c5738ad50c6e18ec105c20b1e51244657b8c1b19b62444a664c438f364baa601cc031ed9308e3cd856c983b221477c4c1b9f7a485a608c44112f1302e7ca8f5b110a3c02601c4751b510f4e1e98c01a5360d92143c2c9050d2f265f985ad020121464288af6978b49f490b85869777137c8984b8da5d61e6c93e48a58b3e22925c3c4cf0a712dde19b8aee96db33045a34b3f96762d049c38a2e960f3674a614ad1a0ba139c82a4287850e16ba561c0192259169674a85df0b492ade3d192aa90ff139443f4ab58c324ee2538c0ed25592456194891483db00dc0f64a6381da424241ec01b10790cee076833a868303b41a0433d81da0cf243ec30d28850dae11790c085ef0c3417b419586d621f2041c1950105023629984f30b2a119c012859709b5021604680851279297e00d85ae94b315dc8f34a0b80663002503c23f180510261f8840883b709040ed471187de1c42502c0ed25690cfe076833e9093092c424434da84e0d324fac4ef24b5278e86a8e9492eb0f04419437b958625d455f434f869e0dea22fc017219d0d6e0f0835a803b182c22f801c92cf195c4b3497d873e509c0cc47eb8fd618724bdc4e320a525e66d48f6508f63db2306d0e50f220c9c89982b1089218324bbc2cd061d13de2a084f70a7d2136a13884c86b7006c1ad83da92a72b244a9446b80ae175423549758ac6159c617435b859a0d6c1ec4973a4fa507c89b4971a4d20aaa17fc1e3005a15b417f496f9eb2404c6a18ee3067e3c3a4b6d059228a13824b5d3fb0ad925a60cd851b00d521ee43d857c90630f8441849678caa055a4b1c0b508c525865b481f1274a28da4afc9591711257623d8dca840f081c129495ba40210bc2f047bb8c9a0fe43dd49598aaa2e324abc1e30a7525462ad895092ab0664016822902a2))) (q (q (ReplayFast.packedGroup 6 0x23c562816d07722fec56b416d82da070411b83b917f6149c491804901da2c0c2b88d9d1ed105b609a85a1046e04b407980f1275a099c0e8843309ee05b42d381a3192204c227bc1350a4a10cc13385a1275a08dc09680f301e2253c0e880f52726149c49a941110ce168c27b8ecc84cf0ee411b812d01ea099c2d089ef0fea2b5a133c3b90b4208dc09693930a4e3b2ca6e826704d200642ca85970a4a448c64885411d9b15ac4034ecb8b4224d61768ad68b4308dc09680f501e603c409a93ad272610fc2d083bb03a224d477282ad0096471446f8593032e5352762d0791ab64184a638ec496432cbc8224a8396422a0a034c24700d200b2759d01320463ef47594955a8ca25526b2cc1d0b723b2c7be8d649d63359c7669067298e42224afceb1203a3504a639010816b02d423245618ac2257a483c9071d092556a1d89549da33b4482e85b920b53b462d98ed09ffb3d44767cecf20193b462da905e9c2338442358e6e9d9f402c69f8ee108d63c2a42bcffd10ad258ea538ee68bc317842d745358a6a258a43cc8790ad924ee49d900c983b35a476794b12119215e559855d17f11ebe59787ae8837106c42b40278c06009a17ad393218e2472177ced105ea0bbc76847298e5230745cc509f845205340594abf957e50440a846a78c5e1a9a4f9c68713e52ac65588b40a1373dbc77c8f39110a3db2450c8a1279628b277fcf591f223e3c79e88851dfd049e7c38f571dfa0bcc0935093964e2bc419b89b0a1232c6c6128b40a0e3011c1365053989e4c524aec95d2019083e118820e927f24fc6f2420b81da082c1765019a032402a480c3f71201413680d907d20f63f144428f24a07b41647d69057110a3c6a80cd05d1f5e3c74442905a81a335540688d4aa00735546a5847519d92d664e880ed16b22e7a2b0c9590ac22e727f6c8ab0a7510660f88a3716d230945ae4021802a008420c4d6187ee40b2567d21d14a92b266b08dfb021e3e22563c50322610d6e012835b05bd25462938678823308c408c454f92a23fb454543d387a62b24567854f158d3ffe2818446916f0f5496888b69ffb156c2b38aac9fdb15745a2439183e20e446374c95821e35fa2f7c5ef17d215845fc45ef8aaa156c5f64551992a0e0a006c6ed001a01e2175c5b728f617ba013c2eb004d0f4e2ae8550816702cc1e9488585e622127dbcfb700392456112891491bf092c46f42ff843a0bfa0e9c3fb03a506ce1d381b292d300544b445478aea151a42dc3f710b511ae31b846a85a30b441ed4a5987de2962167c353059d187e30f86210f9930fe2fa85ae885710ac0354b838bea111c2ef82aa938b30fc155441988323aea254c9c5139a12a45c14fe7989e459a7f1cc4f0b053efe0768b5b13a60cdc5d04c7789e231da64ccc99141d3ef6a638d4286bf2d8c55583e317d905461b0815106bd3ed60f88b6f146e2a3c5b18b5d29a650e2488c0ed151a0cdc54a41fb83f624427bac0ed27522daa7b9c1450a3d3cfe46d8d91066e4f32795cb4316320e9c51646e3946e2d8c5b48b5d27ea1b8a627c233189d333e6678866876b0ed4a2b4f0f9e1e3c4625584ad139d3c3e4e684af1731021604282ae8ad315a47ab4f099b3a0dea780c42b09353bde89d832c9deb10e421d82ae9d1f0b1c7474ee5888248d21aec14d06b922869e58c4e8aa3159c2a847afa0fa3b1477790791ab616d445045198a323d5a0abc02502ae134423345199f121ac47c1431f8d0a062c3d7851883f707ec18f48b186d222c2771cd251d3a3dc4a1a8f849d8700641b240ff81fe12ac2568a0c9d7703ec24c4eb5858e14ba042c2cb06a202120e7c1cf00390246048808f00392f3e3438bce9d2f295c4c38337148d30ee57d8b49066e26ea2a8c551187507ee0fc81fb1afd3a561d894d505553a4e5548a15184a2ab2297c52f06553a3e13e802c9c0b2d2c5a1855f1511131611984c498df2f2c5278c2517b50e461c88aad07c22fe21c8c1f10af631bc3e187bf07821d6c3b18391099a4dd45544df1a72653524b8c3b112e1375e0628a7a911b22342bd4b7796ee2c6a637c57b18de1efc612876317ae2aa41e88bca9b9b0fb49e04dc986d21e6a6e0c3c1057536b65f992eb0201302e6d69054957b0924194827d058e302a1d7c3af1d29130ea15948b028a051c48b41eb957a07ac2614dada0664f5c6a84c778a36136261fd269088d22c60e48c76906f20dc45843af875e49a24fecf69268236a24fdc52f065d22c645889fb094227f2504c6250fad03fe50484af187d03ee07d80fe9b2f365c4cd4c618c9631826d3c199074536960fa8dfe9b33366475e4da380424b6a6d0cfad1e364134420903c9b3b158c2b08a8a9b333aec76144c3957a130a2a5d2fd290e0f5a0f5c54b0ac62b1a0a9c15303d5083e1f8820e9b2f26ec1f089b096432cdc1f08b208237031408d4d958ede0faa6c3cbf9155a0f845ed4cd3955e2ff41f08bdc86030c046694d3d83e22da45ae943d146d34ce82e91431cdd30e661c81f099bf35e4a678de68bdb015c2ea85ec99b73d1469e810f1b8133369d08692941704f45054ccb8c3619b243fc6910b6a21fa664c43f12f1331e7fe8fff0d623fea662cf5f1eba1ab47ac4cc19ae204447174cb98632002261bcc37253d23864708e4a996f260c4e889cd287a2702652c0b108cd) (ReplayFast.packedGroup 6 0x15c41bd8a832011019618680cd0256049406784b50036127403f80890a5215c40cd851f122e053c0a9883901ce09c414685cd00ca4d941bd8efe80cb15c417f824b00ca2b446ce87ae85ff15c4253408989be0224059d09b1ea1022626f80cd024a033c00d849d011202cc11182ff28ca09c4146859d0b9a02d4125c06504963b4482f90411ce23ec478f83f90c1225d2125c637203102ce09580b9093a245c48e8183016611241258f1f1dd60c6453d8af107c22bea125c07f1562406431b8a2f150e06a40fc894a816725ac29f89068113040c2d3406580fe28bc8488b4680c7033400d83810b960c3c0a68065107202cc600806312ee507c2f04087810e022444f4087811204d412583b70112021c03f823b025a4e4c07880f706ba012c44090b9222216540a58c91192e246a1aec23b01124e4c09690c70762092c1db808706ba1fd4155859d0b3e0e4464893b307aa4e3c219893a87232454862424b81120edc0438315213201fc88892c1062610cc60d8151992e201a044c0890986021c1db93a7049502261db808700fe243c26183b7010e01fc066942b02f60e44044830d07624e9c03f817b02962c3495e88a91fda0f4c0a8900881130aac2ef808889870edc043807f09850e46282844684974af421c8390810f021c44f808704960edc2a182a30bc60e949d384390d4a03b45318f650b0e2312352c07f0e522dbc0f88b6916d628dc30a88728a870edc04382a3061e033c00d843904964e9c86685871086325c1c8c85708364112125c43f010f068c043813482ab150c7574089961a08ec1358e94810f0edc0d18087072202241d8826b219a0aac5869283122a0f6a044c39104960edc0d1808701120aac5869417072e055411d826b219a4d549418843061e25dc2c38853192e0f4c35286e28e971f8c3a5834087230ec404383b703460aac1389417161a0e9403f8103047609ac9aa885712e20f6420d839112bd1b8e13589c48d4b040c20d84231d89150e77094b31a7d144631a88e2883b3e1474e8d25298e3dc220cc4fd088d0d7e279914e86bb37c4155433580fe487a0d1c42903460ec41db8087055610cc138849d00fe040c20c80ed05d1068e0438315076208ec1db8087055609c412383a5024a033c18784330b960cd40d1835d0736427a0d1c0b905c2040c42b835f18460f647598eb103c220e402881a3183a3594357935686bf215c24e807f07220d7a19ac247157a3a3c19a883c86bf01fc24e81f11d2631bc0eb84b500fe07c442b8e9318de1a945f18bab14aa2fd45fc8bd10af2188c077822b1b990ba67b58d231d32531c7b04065848e0534187909f00ca20e2043c3b7010d039e0cd841d28c9021e3718047052a0d7c11d83b118f6021ca6e90b90b2a165c63e8abf07ae137c47d80e701da426a073c07f16de2d745b58b5f146e2d345b481f101ce0fbc343869f0c4a15cc87e40878476011c12282e1019a0c341748b0d282e04cc9aa88430a22054404384fd09da209c45583d31ef63e0c2368f8e810f2c341ed810309fa209c1e98cd328d6150c0438f2482a308ec586813309be148422390db11e6167c4b5946702a2241e1e9903c8a8718eca3a451182063ff4288841b1ead1446661810309fa108c41383d312dd0ba611d89070866049406685110a86088c17482fe8a8702e424e88570a8613dc66945438a8625ac2248d87129715ec3e0878b08fd248630a8a4c920f10cc47dc1031ff923ce07980f712963242288d2fd019a15b4288814f107225a487883d686bf1b8c14a83b1226223cc2b888fb26ca0d7c7a848fb80fe03b47da48f3a2620c342b885ef1ed2040c2b885ef201201fc47d8877120e0f5c1a188f3179a2aac5f481f10ebe2fb2483caab17b20f845f648fb95a21384483854b0c6e334a46ec6b111ba3e5a43ccf8f0d5e3e42371d16110f2214437188790a2212e41228135093a4eb49c9807f01da08ec1db812d26aa03c429088fb104e096c4b0487996063d444f783b70762431c43c892110324e3a581c295020603b44f78c7b076e0ec443c8921271e3b3a4f7c245275a4e4c12d8313047643149aa88430b0e325a4a7c1f51bc924d61fb805927d5085e18c805b042d23ee231880691e723cc68342798baa09e2479ce191c2239c2371c3b70dc51ebe31b89068dc704d421487af00fe14a409a849d275a4e4c1d2823b0762431c28f90c902d6206437147af826a12d489888f28a832fac30a8bec846f0a54858416d844a535a0b5c3d91895023e661816a80ff01fc61e4087a0f641e42358eee80ff2fec292808f02da149c11b81a50a8210cc21c801b07720ecc1358087219a442c2b893db12522c3403f88fb0516519c0f587ae91f703c464888ab0b2a168c93a454197f6023c0b68527046e150400d88fb129e301c09a90cd019e4f6c4948c91115a24d24a7c52517f6150447d808f0a4e111c86690db27b616742cf8c9127d224d60f58b2091f7149c2b84541877205b447d8429087e023c1708527020615c42f7854091f7021c1dc81c917f614942938237126a0494838859711f615c42708b02926b12d40b6852711e70c4c2c38571100d169e8058e57201a40047a888f31a7d16864548ef48a83302c75e44f79ed2415431b9056810f149c043426789a615020e8d0831bfa11f484241a39a4e3e34a118e9e82db)) (q (ReplayFast.packedGroup 6 0x522c304c1c91879178603f85cb8a0205e22d3c7d90fc2143437682c1000601e22cfccc71fbe3f6c3568fdc8747369c1d180cf275900a66c78dbd1ba600a46fe413381ea04ca2a1d05120be1394738451f810e0aba288c94f1ce1132e7fa8dc51fb23fdc72791bb1fdd130e0f88b69023e2d92252d44514f911664ae9004838b1abc1c841bd80fe07140de8b3e884f0a6c00e440781da206a1cec1f5030509562de803504a90a2e96b929f25be492c3ca928e803f3d0c1ce8fd508b2007c7558f43073a3f542db80ed080e3eec1458fc928f64a82145cfb3003e3aac1ce8fd51e8603b42038fbb091a0a2a203cfb3080e3d0c2108fc9022e109c69d44079f66101c21d8d3a880f007c7558f43073a3f5407693d7080d12362db8c3688ab16dc206c05902d50e7621c8fb2803f007c1ce840d1f463d0c07683f3043a0f649c7439d803e10347cc84551b7e0c347a18f07091a3f5457682991dbe0c6461e8c4d073a236a246c40d1f32007c7a18fd70c6e0fcc61e821f073e364222fcc3d0039116631b8fd6803f3f5c00f845e86b309141328263058e0d64143428b886e34ea0ddc1110a21007e2468fd7081a035c12c830d1e863c1c7d1837f02b2007c76f832d0632326c1eb8c3b212629ec45086b323fd007e7eb80d7061a10341bf8259037634ec22c83172336007c1458497873e087c1f941bb837644d222cc37f1f463d0c78382e108b2045c7e484bd1f821ef43998747067a18dc7ea84351f6512362068ac488b30f5c6cb440d881a0fd469d8fd708b2011c2458fd50b663ecc99b94dd1e863b7c186863719723c1a245c2a3221d117e2d88dbe88b336fc22ac5b11fad105e29992ea881b3ecc20684391fa910367a183f51a760dcc72380331fae16cc7d984331f92217c203c4231f7506fe0df845e87eb0a840e743dd8542021a1cdc69f07c23cda1c8d1cb07821cdc3b783e886ef45dc882436381f646121aecf01092d081e2dd8206866739c473684711ccd0bfe0a28916807300e401a8ce883a716f492e8254823f28dc11988d1119a144c342818b16d6047c25593bf12c246f48fa9387262606a43df85d30b6a13943258059006604fc3c887b902821b9437d87fb00ee1deca5b855f03a64b7c42d87830efe004c3d381d510b211648c441d3897215cc4668623188247ec2248b5f081a2d9c22a845303a5050609f80330ba61b2c3d1861f0f9a4b7c42c845301d2122a08fcb6b15ae047c25884a5028226fa08fcb6b15ae28dc1d38b5d17fe2d3431283f1074a062c3428513046615cc9df8961237a1efc3e290e50fa6067c3f9811f158a26fa0a0d3a716c1047e328862507e208cc19b91fd01c63114882811f10de0c942ff90e30b66026c038814107e90bb60f483dd073608a2173c5970b26368c96942cfa192425c903420187f622620c3c27d04fe0b3c2d741839526060c0c38a1083072a5c0c18a92836b193409e82e68307060c53c4187836a2a520c1c2010306061ca1e8a9117fe2444562899c84032a541008a11036b01fc0da8a988403060c0c3943d0466060c5488bff151a25b430a8a98836b26742ad8183046a15f43e287f310e22a3430a81b50be61afc43d8a970c861a4453c81871e9906d69dd8bff17f62a445088a97287a061e1db8a8e830712ac54a416f80fe464c176415582aa01fc06e823b275e006c0aa8c7901ba089407880f301ea03dc42188df02963fb41ec836282ab31e406e815904760e9403f8103075a0ddc0118373003a05bc57a8b19168228b45428b43168a0fc431281890d0e08ac8ba929103661d7459982710a4214140aa8b390d5215dc3ea416f80fe0e940ac816f168e38145188b1d2622503459e84a5082e2cc20b7c57306e60ddc1d2807f02de287c5178a23141e28cc1f886250d0e08bc1b585470f7e28ac8fd8dc9144905be03f94bd02b2040c0b78a7f163e157c48681b5261e080458b8183030e0f8c290851f28c22c542118d9882df006c0ac8189098a4c3c24e8f09026605bc421413380fe007409942f7941e28941ef8a1c82ab3abc80785bd02a90bd603f82ed803a04d206ec04500960c54025804501ba0bb417a803f272608ec9d69355026a431c56a8add00fe287453c822b093a05641d28ae50aba3a94444940d080e2b8456c922d075a13c48ed40dd85ea011411d803f025a03749c993ad26aa04d4863804b074a50443fa803f008a431c24e802f02b201fc0818a1d15ce2b5456e862515ca4efc8e681a90f7e06243c8860d041a123217ac03f00fe0edc393808685d319e4043428d8c060b0210bc5d9042d092e824903b08e241120cdc5e50ccd05ae01a8efa82a708b406281fe82a324ac9cf4089a86614a2032cad915d228742628ae480c7021c03183ad02a2008c11d836701124e4c9d6937f26aa05ac40c806481131cd403f92cd21ce011c17b859701b2248c9c880ad01520ccc265856d0a42136c270808882a3018c0438381075a008c1a1807f191a1fd403f8343191a03b425a810302a601240a8415381b202ac531939100c9054621482e880cb01fc0328a1c81cf0124644406595d22b6c56c8aeb14f22b5456e86870d3e075c0c4883a80c7018c21983ad0036021c11d90c5062a0bd4464831301e203cc1318c1b02a200b2031c087074a049409583ad004610cc0318367061a0f5c21480648113) (ReplayFast.packedGroup 6 0xdcc1b382ef1c8a10e471d42ef86ce0c9426f81cd06ea0dcc3bf82ef0087010c71342ef86ce0c9426f837506e61dfc0e686af037e18dc13a8e150c060d943258e4109da38ea13ac4df015a011c35785b9048a1934442866d06ca1fec2fd86cb0f46434c86f852b255638842998537099e1344711802d08ee014470c8e1f0b92108422e92811c3507360df837506e61dfc1b38e390c9a073413a8e5b05de398472b85c922ca137c17f8e290c6e0d9435684fd1cbd0d962dc87eb0cd90c96186860b18864d2a17fc5fb0c06434c70b879b061a4d2a177c3730872395a13ac3731cae10cc2368e5c84830fdc45341cd86e6395c1b98d77009e172423a8e5b038211f472f41c189fa10120dfc37301da38a41b98309037e03b46b8804701560b8406c41bf81da0dcc71482f31c25068e69f82f31a2d02c63d78e0f0066344a046cdc3200606bc62840738c4a0c92021c8851c25009e0138d8f226213f46ff8477086637da013c015086637dc23b8dff004e37f4014c08d09e6453c00b80191805009e0588d81086637dc23b8dff002a01cc7038a5d008633e42e28509097200ec2dd824d084637b402c928b1b8e374c9b38dbd0052009c1df8bc51b3d01ce0588d81086637dc23b8dff049a005441d852b25d60bbc3b080730add02c62198df708ee37fc00a804d0a1645a40468dfd016236f46e980271b3e2e342c3813b8846485a013c5bb004d02c62ca859b029200540588df708ee37fc9a682e502f102c605880fb08c9040638d87210d961fb420a858d102901ce39087ed0c96205427e8dfe802b214c23a80151bc610cc39a401580e609340d181bf008a00f473781cd20ba090400a807f019e147c0c18a1d02c2070456f4015837e00bc03985bb10a604ec0d1846d208e0114737824104a61c843f6871b0e9a1b2c0e6905d007a354c00a900b1b16413c27584b70852121c81a810100b24c6420784111dd2144c2e684d905263ebc1c2937a848303b47b541bf834606fc82e81cd940604ea0e0c073038204ea0dfc1a3037e39bc039813b0ae20706275904f107614ac2b641bf90a611b40d190470b9604ea0d1c13b00e616ec429846d24b20124219907f09fa10ec3c084231aba418c02c81a31cfa06f40dbc1b7216d068e0df8d5d20c6016401a85bb047a0fe49458ff303461c6c28686cb03823c9c052828d0d920efc09b813d0faa3f1c2898365217e0e5c77841c19aba418c02c85bb015642da0dfc3052039068e3b080ed1f09003601d858f24920034391414d81a6321c06b413b90a611b4238813a80e7214c236847100e604ee83c843320a904e609e864d260d01ce429847508da21e475f8de3208e011c0398e6f092e0bfc2f0407390a611d46f1900b029a21f478e82f300e6171c09c8faf1082413c27a925a8273171c1b786570cf901ce42984751bc611b4823900b20ba1abc0a680731fd221f47b584411aa606bc61e8c4d1332167c53b407380e6354c15081bf292d01ce1d2887d1e3a0294120900b008e32b465583f90066068c0e093431dd2015c7b5933106321ce439986ed0db2143c0398139027604f413b82750216045410d85d7241907060d1900b10fa3c74179905d0d5e207c7d78367008e296c0e681c1167d207e09e881e8347035c805887d1e3a0bcc05286010345207e326881e86570d9c71941a39ed621f478e900b008e034c93280a7085240d410b8ee9052a4d0c411839720323ebc968816107822a020a6c4751bc611b4823900b008e0fe40818129024a354c7b5803303460c340668f1d048202940a68ac526860dd4774832b00ae4cc418c87390dda1b64039815b153505360948d53006604940958047048a4fe482e8f1d048205648058d33209e406409f8d8b029a1fec532802c83473dac07681291aa6011c06c818301560cd40d781a31fd20dd498541a38252354c0ac8161035e40647f48367034642c243cc85308da10cca508ec690a7214c81f4873808a172e43985cb05ff051c17f92b290e701140de485390a610cc8364853996a11dc837883d89fa15c241dc5b90c96139421e87ab0f461c943fd8ccb0ec10cd619a807f24411cd639a847b12911cd639a8df680c304cc03048278aae209a41cc3f91ac117c64b882ae850f092414340678942019a101c55f23661da43e082b10e12080c1884327864e17c486b48278466459a3f0c52716c503260648183018a26a21b0c5f7187d0a0e85085af05060d823eac137027e448c83a47af806a00ec684479582764adc0f645df9d7216dc8234491a3de177c90b414fa4be14cc2d1849109b64d7c0a7477f9ce610e43bf843b1a1d1dfe71b8795022e1dfa3cace891d161e5431b85b30e964a7a3cac4231ced1dfe2198e808ebb0164936924a8e6b11d483646e38a02466c02286a5837a06da328cf2120b2417c1e086b3181d125e24b80d68c1b331446e88788c130ec44be4497892e2fec12c948a8b3f0cdc49044978c1a0dcc1b684970b3d16ae28081b68b3f18341b683730c1243dc18680b907ae31341f9821d0b3e16ac3288c991e56157c37186a5168e26e485a8af88dc7287c51790b513011a961d3892d15de42d458d465194662c7c1d38b4a8b573d147a78f4d147a1abc595459f817230ec2d5859f097a52ec95745ab8b5632641f090928b57326484985ab1d51190e5bb89ae8c1b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1434883828d000605a20e5c04708b9027e04f94c91aad027e67e847d1ad101a6021801f027a0fd41b3837506e610041d581cb1ac6027c67e803703ea01a40b48d1f0df61e8c955852b1aae4baca508d5908e635a204fc3f506ea314c62a8043003e04f41d2852d06921d5c3d59247013e347c17785c91aad027e09e83490ea242ec3aa910705e6180c929828d02ce05a43fc809f045614c2296c01f07ea0dd41df83c101d6347a0e5c37306ea0fd41d5801f008616e4357814f03950eae26f91311a9d072e35785b906ea0fd41b38401003e010c442866d0ff61d343d19385077e072c6768cf519ce528421992ab004214b20e5c3f501d6345ca5084331a3611dc68c40eb86ea03aa0a7c03703ea06d2075c0eb05dd007e1fa8367029e007c21c8d2e803f053c21c83671e720eac1b38fa506ea007c0e58f9b029e170c1518599082a3c1430180ed0c9e536c31c8c568c9f1f94861858d22763b722c6c0590bb24c021d5c42d029d072e0a7836708723ec20a7c3670756193c1d594a106ce3ebc1b38375003e163435785b90756072c1fa804306e6018c32b8f390c6e19f47d5859909d618dc43e814f1d1a18743f3830b08524a7c7d2467d8cae1abc272864b23760d946dc860310fa3c1232bc2f306123c1443e8db88b1b0eac1b394a11f350eae0e58367075610cc7cd43ab86ce0dd400f83ab0d621abc7e843ab83960d9c02183f506ea007c1d584331f6210cc32b84e708e216647d383251e723c1407686370c06536c1b287e70b1a0c2c93d465788663eb21d5cfcf1fa634dc2dc8033262e3f2c48c8fae83970dd41b3804307ea0eac00f865703963e7423b8f9e83970dd41b3804307ea0eac00f86570cfa24642dc86cf1f9e34dc0e58fca8d9f0dd41b3804307ea0eac00f86570cfa246421185b90d9e34d47e28fb90066217c79e46cf86ce0dd400f804307ea0eac32b85b908ee34c40e58fc28cfb3eb423b8fa88caf3f4c7d08d391fa216d401993171f9a24647d843ab86ce0eac327d4a11f610eae1b38375003e0fd402194a11f5e3e6c1d584468c1713ac26b80250b150ebe31b86351f050eae2da8fa91a5e3ce484e8033022e0eac4718317075e3b722f0c1f50b6a342c6fa8033084637ac42f8db08baf4afc9c245cb852a25ea2d8c2950de9167e42f8f5e8ad704d44d28ac90222045c6db45378c6e3e4228fcad30c6a423c7ca41fd9a72351c68e864d036a19b40fe870a8a130bcc1e080a505191246356849089eb13d40fc81f51c0113d66ea81f7204913466a18d2d1a421ab4326849181da0d921ccc85f1ea10cce800880b1ea10bfe35681b484eb09d40fc81f71ba509d66d2902283c719348af41cd806e00cc67641c5a06e3c4c0e28dd8838337740fa9004837f07e40fa8e02833707d401b813d0c9a0f0487f816880d304f401b81f523962fdc0b4404386e6010c738804306e6066c73f83f51a1a01a471a8e87022e52841b980431cc60dd43bf8e850d6228341ee8b48833710cc1b980431ce1055e358947c81d70c34367406980860dcc21c8e708087066c17f804306ea0dcc3bf81cd0d5e0d9c0348d791ae609d46b78157084210dc2c391311af63394243843509be01640758d8082af01a41b980431af20dd43bf81cd06ce35cc13a81571add01a6199843305fe0ccc02785c90382066c021837506e61dfc0e686af037e16e403484df0cda20143b9847b0d5e07ec1f5406985fe0ccc02785c903820dcc92084230872078c034811125c901a60f1837500860dcc3bf81cd0d5e04d4a3e806886670dcc199847b1cd10cce1b983331cde0fd46838e2b101610a4732433386e611ec21f8e6883c70dcc1ba877f039a0d9c680827519fe055e01082fe80d339d4741880b1c6100863059131009e0d9c1b98245016e161c9758b8d18361244010921703c60a54034839902ad066e021837506e61dfc1b3864d03350bfe021837318a2010c1b982ff08da11d42198d7e85ff0dcc0218d7d08fa44c427e8e7884eb2eec442419b8b6235ca021c37506e61dfc0e686af037e0d9c13a833303361724a64909505de137c02182ff1c7a3904300864b06c9066e1ba83730efe07340df83670336105471d8e190c060f04357800f0ed60f9a0cdc275008e0dd41b9877f039a06fc1b380151c76066c22ec30d2461066e32686af0b72399c70c8e8d0782003c32787e50ff6066ca6d400f8a1a1d340074415854643aa007c64d001d0cce1ba827506e61dfc0e681bf06ce0ccc2e4913109be0bbc02182ff1c7a11c472142ff8d5e193444283650c023872177c87d07ba43a2021c0430c6e18e417788851c7e10d472242ef9c3e10d4712427586ea0dcc3bf81cd0d5e0d9c13a9131064a0bbc20a845d05fe13842a593651cd218e460b83c11c31117613a845d099f14cc2b5445d86ce0c9420a82ef04ea44c41ba83730efe073435781bf08ba180c44283c1297239ac3bf85b91cd24c8c31c92550ea111768988e18882b0dd41b9877f05de0d9c19282752262073417f837306ea073413a8367064a0bbc20a91310efe16e470c8603078210a40a78e651cd650bc2e9843f1a651056898877f0d5e0bfc270854b1cda38641e0856315710bfe4428e1885df09d4898837306ce38ea13ac4df039a06fc1ba83730efe0d9c19282ef00860bfc44282751c4a18e421f8e1e85ff) (ReplayFast.packedGroup 6 0xc03486af06ea0084768801f00860dcc04781f50612053c2eb83bf011616b4975825903462c02045c021011e000c02181f50272022c14a8131034718dc543413980420dd4768800300d21abc04783090272010c00f81f50bae0efc3268001006604f412180570baa4d6418b81a3111606fc04b809d05be3d8c2fd86370f9a07463f294da837f015c8ec86d10c021bc47b1810f0195068e12c81828273010c00181f51b2a1cb2047c00300d20dd40108ed1003e1934021800104860dcc1d2808f09ce337c6f084171bb60fe430081390fa21fa433794db0c6e36a209cc5d30baa37646c981278a3610a42e5408f8d5e1934019813d048606d409c866d0806069c3fd87ff18b631643a687e926f64e141e283df011e377c20b8ddb07f21804a6d87cd0c3e17442ea92e2811f1e8c326824307f6095c923852b25d6376c30094db0f9a187c2ea868a804301a40018043000200cc00f83f506e644c426f80210b721abc0da81f9294210cc2f08274804344c426f85c9009e01a40018043000200cc00f813d29423a4427a81690df61e8c01086b107a606d429585b5087a0742010c003003e010c034913109be0004019813d294213d40b486fb0e9a4e141e0842308664224798907b20ce16d4010885f11b101a60018043000200cc00f813d06ea01a40478e0903ea417c02785c92262528474884df211a421c0b483d30df614ac55b408f80d20dd4047843320bd023e1ba8069011e528482f408f811e0dd403480470006007c1b383732156417c17791311d223cd426f83c10f51023e1ba80690006007c1b383251e6a0f0482f843907ae023a04fcc07025e1192047c37500d242040008f97022e423c4fb83dd164d01a6047806906ea3dba047c06906ea52842198f9108ee3e22034c003003e0fd41b38375048a023c15185c3087210b4034843f2276301c63d813527a62c34a0b812f18fa011c06690df07aa51940168c970a7e1942034c375003e090c021813d000200cc034808f054610b421c843f01da26dc4d4863904c6308483280d3012e24d2047c069000600040218375074a023c89894a10866149c09383dd013e422c83f81f90d66147a093c127211641fc35980fe824f03b40df408f811e011c03480ed024e068c0dfc637136e09644e741a38f3e0052093c375000201a402183a500fe0f7482e809f806618dc97f8a87145e058459a852116760c7c5a3408f80d2000c00083f500860dd404f808f06ea10a4610409fa94210cc0df8135134e18542b5408f8066023c82e880b2071023e70392ff1bdd01a60008375021e01a46f3808f00d2000408b8375087e412a047c06906ea4174000837500d2040c43e80030086007c7908ed1022e023c81c84292095023e30183c10c6e042c08a811701da00cc1fb8059253e1f642d3850d0d96076c0d38509057a4b7c1f8831d0f2d01a6000811707ea0d9c1ba804f0b9210e42198e91084641fc034907707fa41942d98637253e0bbc1fd85d30c561f62034c1171591000e1ba8003201e0dd4001902b084601a42d98439205101a61ba8003202e00041ba8003008600cc21c84332052167c81040038002000c034808f0172116404f900b08520cca04fc00300d202e421f8458811f4034034c00300d25284219902508f2407a034c4330b7244c426f80030172010c0008033003e0dcc03494a103f60bfc80d406988f6000e0008043000601a47ae808f0872409a047c0330b6a10cc211901f10be4052034d00d000701a421f8069087201a42e182a30002068c001406980d2027ca50842303fa023c6e784771ba1023e1ba913109be007c3268043000200cc1b381cb011e0cfc786904d024e180c248433f8b7211dc809885f1eb107f680e84772045027e21980698b72007c3268043067e139c272900900d2401c301809f2016372c000801f048640140fe8940867f16e400f864d0002010c6e5900b0006011c0e5809f067e401431a8941015a036406982591ea2040c2358b351dc214842d2409f8c06027a19fc5b90066402c8008399200907f605685330b16118c800848700b2174c42d41a3885a40147a881170c72400419f913b1dc1027e805801f04863d4431b842912024002034c4df2262000e6e581cb1e1500061fa80011aaa52841fa80011a8e0dd46b6801f0086359c27381f90d6235542e4800305de33ec0a785b508f235ac21a8d5e80070fd46a383751ada007c02183671a3a07f41e085b50bae35ac17088828003007c1fa804306ce0dd41b980011a9219342dc80032262137c0348d430d5a20543fd874d270a0efc04f80eb1a2a348430184d10c7218dc6a084351a89027e6758d0b006e06d2034d4a100070fd469f8001803e0fd4021837300d2000c2dc86af013e000467681f50612053c1c884e71a2e354420b900280031abc2dc864d2262532426f8d0b110a19b40a781b50ff6339c67b800108ee11c43658cf319e210d4210858719f249fc677409f8086000c00f806907ea027c0fc81cb034644c4a6484df110a346a0d1cd510396345c0d18885103e137c2678d4a813f000c357801f07ea010c04f83ab1a2e068c1f4c3c10bad0eae1ba82ef061a02ac43e859500460b6a04fc91900d1000e0348043003e04f41fa8375013e14b46ab85c92262532417784df1a5635a468f80ed03f21acc1f4876b0ee2)) (q (ReplayFast.packedGroup 6 0x8673882a11aaa3db4806800120be0f7424b8de5021e4af40ab9056803f4e34533400f8d622aca001c001054629f442e800300020a8c8858e708007000c00082a315da003c21f82f5135a004608781171bf1000e00082a315da45c4001400f9eba07d46da4003a2a6351a000c021087201a40008043003e000c008805d07c24e143a7850f001e00842e182a306e61444875842d1eda3c7c89d90370b1a3baa02ec00f004201d4031805c80eb01d421f802080eb000402c800300d20044354800f0042010c019801f00ea06b40d3808b0872412408b808f1dd608341c685d900ee1b9436590c30e9a4c6413b938507861022047c0210b860a8c89d408b88723db203ac00f004201a40018043000200cc00f813d02c61bec37e874d0dce4e1403a83c101163e1c7818111082a36d2045c00f0042000408781171e5210546fc401180c600440078f6d01da01a4001801f00860dcc2888139270a1d443b683e68023003c7b68021054601a400180430002007c1fa8011082a3794087889f13350176216903680233c7c1e085d705c20bc40b8893e801f018c00f8003008601a402e87fb0e9a4e141e1937b07de200c88386cb00420a8c2e1800f00220004019813d0486022c216843f0bf244ec2e6808f013e37740e08eed205e3b9c23a816308220fdc1c581ad01d21e5a04fc63908f636a2047d0eb1e2e18e477c408b80ba1fec021801f000601a401082a30b86003c00880010b7200cc06c864d0486187c1fd842d01150176021801f000601a401082a30b86003c00880010b721abc01980d90bc6193409e8243074a362c336866709be44c42fc8c07227617342ed808b01d610fc047805d0bfa18c43118eed10b640ba047c5b9078a17fc419405d811616e43268243011e4d1c36d85910c02027c02e40eb887e20aa04fc0590486023c9a387550c0a1b642088413012e121c3428465193e4b22047c3ef2739022e1fb83f900bb022c78940118b720bcc1e08603270a1d4485d828d002217e42e68832801f01a4001801f00ba0bcc301800f03a1017602e80638872008202ec05d00c5022e819902d082e40c202ec021082a0d9c216843f1d9201745c640638086007c0008033000601a406c86af0b723c6c0318d9b237611d40a78f191e2a137c26740638086007c000800300d20084151813d048610b4789805907ee3be4019843f1e2e045c03b817105c2011c37286e90d921fa404b94db01a6027c7464021803e01a4326800300860004019802100c616e4357808b01b2023c09380eb036a19b43fd81cb0e9a1e8c78d938507be066c1b285fb1d1a434c056936b0a5610f478c419b8c6e3be2093c6af0b72193417983c10c064e1400787510fca1fec85d861d0cce0a342f28011106503ae021812702c203ac0458063011e0084023819b04b23be431b81bf01a602a405392e7145d06fe03f8a2e8337137c075808b008601a427280031e32152c093816100420dd406b807f07ba0bda093c0eb008601a4045801f0006018c04781270336060c0d1c0ed1df1066e12c81a31df1049e35782f307d103ae0e5802081b31abc2dc84e703f206d2047c08b000601a4031801f0086023c7b593850ea21db435780ed07cd023e04580210006007c1df83c101d63c72045c00300d2018c35785b90042007c3268043000200cc1ba85c922620bbc26f8885036a07e404594a11e5d022e35785b92262137c33687fd061652842198423075e4a7c79140638042011c034800300860004019801f06ea018c2e482ef01160f0479985b51d22023c98b8f2c8117018c89884df003e01a40018043000200cc09e93850eaa441c0b481f9011616d4047d4a10866108c7c7907b10be419a045d4a12111018e1ba8ed10042007c034864d0486010c1b9905b02724e143aa86db00c60ce42a1808b01b202b4047936b206e17ec2e983f70b21036602180010066007c09e824320820fe436c805700b23bac093903681170dcc1ba85430086137c09c80970116011c0e580d90a960964540408b89be011c0b081cb01b2034c2a5825900fe2892031c04300d2007c0108139270a1d343a8874920b60dd47688047000600041fa83730116025c0698f6d0206018c66883408273000c00f83bf078203ac78f408b996232bc3268033027a1bec3fd816902ce1fe4965866d247e07cc0d393850d520f8c34681cb0ea23c7c85d8dc1058218a418d8f6c8043007c034864d0006010c0008033027a090c1ba80211da2022c6f281f520b606fc0cd81691e3e1bec3658139206e0fdc02c85d325be4e543e6848708ae161c82041398086000c0fa80010066007c09e81690dfa1b9c03481e3070a04e42d890491dd6044402b8076837f022c02180690042137c2b883388273010c00181f500d20004019801f027a090c0cd81e302d23c7c1c286ff091e16c48208eeb07f2027402b86d48117000c03486af06ea0084768801f00860dcc0458de303ea0c240a7839108ea450c5688f1d082e40fa045c00300d20dd40108ed1003e00040218373011604e46cd81bf110a376c26f84e719be133c6f041bf9b3624fc40f41398d5e00cc09e81f5061246ec0a7839109be139c78c8f1b027211d478a41398c9a090c299808f038a04e428984d709aa00942d184668273174c1fb875d2496025c1d488cb08cd023e28d860a8117) (ReplayFast.packedGroup 6 0x10ec21188110d9a49e402c810085df10e421d878f0aea15dc40884ed08461c3c63086cc85bb1c5c28282dc85cf1c5c26f882b05bb44c43be82dd0876204216ec4390f1e00d421186cd24c213243c142d985ba1c5c415847d0f1a10e421d94a10f1e20443be842305b2335436642dd886610fc2148441196232746568c491016320a16cc30726ed0b0667186d70582108465942c1997e0b042bc857700b2103c36587d90dae32cc21a8ce10ba649ec64742cf8af215dc27d42c381da094a160cc550dae10dc6594249956a2dac30d8bfc841b0964187417d8d2217ac3bb403f977e2f0401f89db058229241188bbd00fa0b3c0be83a7041a2bca0becbbd007e276c258824915e605f416142cf96a62efc5de803f13b62a842a68bc285873d242198f468583326c5d4424995e609245fd8a48849300fc0768b5313b62bcc5e08231177a12c403e817d287a08365e18aa11766157c5d4888704b208345db417d876e2ea201fc249007e2bcc04882e9158900fe11d824901ea0b0403f817d007e011409642c1849201fc43b82c101222b1417484a4858315c41bd85411d0909b6076861722d90926011923915e50506119818b0d0a160c8de91a90f861efc02c880d0f22062c3428233237a46bc9149313111246a432585e7006605049e24229a5be016499641e18c6a12320e2c27f04d9061e93c803518c9051e11284990a6905160a281d90156092433c92bb26960b6c157826104be061c1564145896619e42df934f257619d415e8c3d0156071418681070aa201143388145028e0d6c19482290476466a0e2c0ab04924d2ca0f944f043a08940f0810d0aa2452412f884b10fa071449442bd8b7e19d42fc42bb868619740ac815685031a3443d42758abe08bc8d990e114dd09b616e833084cf08ac9f34257802e095a131c3430cba055a106c7c10e121efc3b1820d14dd095e0128eb4848b12fc2d4423786d61f0c40686250f8e1efc2af8573074e1d7c343818905f64f7c8fd8695029e4c3c2ea85e70d3620ca111c01906aa25f2106d19107a107f62198f6a83f7311c29741f3870a43220f5c0012215079632a88fc83c707240bb41db849200b416590b883a3000414a82e704d907161ec81e504460894079417190920a040b8415782ae0e020dad21710ce124a0cdce57036a07140cd8e5c838b38a473186370b66395c0e28d05022e108c72c874b2541071621d8e5680171434861800a836b10e4730419b8866395a03cc2a300f10606000933682e30b2c426414f87e22822079c4430855018664394970629010e0308047008609144218227044a259c000910880c30004023848b048a210c079812301ee0494112808704da442c2c9859519220184223841f0a42099c47f81eb2089018604380f7165d010e11083f300860004122804710860524091812501e2088404394b504da164c030807f07460ef209ccf850ba63dc207dc22105c203ec09c83f3000208da09cc22101f60b8409c814f261504e617080fb02720004561415780020dfa09cc123216209bc2e18138829f00041f9413987ba0ab207dc2e10246298c4ad80fb180e04e41548087032a0b8453180f501e20b5c11283d8827303d411280fb0442177414e83f281f70b8453180f510ce03b409280fb1d3a3a8c2368e9a81f703b4093812301f634a41828d20824f16ec2db8f9281f70b84531895b0b3a03b409180f5024a0884093813901f6016402b8f771db617c403040fb824a03b4531812702723e1c01a810300ee03ec372413981da048c09283051eae0c1401a82e112b6167407680f501e2088411281030c6a238c4a18cbd1ea63b4c03088e5055d049e0768f93060a3d6a07dc6cb05c2298c07a886701da049446380fb1efe1224088c4231eed03ee17080f510ce03b4182846d1ea903ae2e4909481d30b645f782d681b31a1c34a40cba4e6104a04fc6590cfd023e34892d680f300040c040758002251202ec0fb092900866da81111f0d007e0108001201a007c53e8aff07c22c3a010c001003e008402e92fd1ce2403453e81f90ada415a034d071062501760108f1f003e4034000824526fa012c8bd90ab00ba3ec41e08069116e07244484069a57a403482b86b117c101760e492c08043007c000889b1bca00846aa805d1eda043c0aa89ac80bb007c000889b201a144453e4021839e007e001905b052a0a847758d5500ae1754010803300ba007c18b9334803f007c78f805d05423554010803302b2000c82d82951dd6175402b8f6d01da4034000889d1bca144403b86e50dd61ba486186ff0de248240658385013a41046678c1b25d6097486482cf20a2493c82f806389fe4d9a00fc05d0542355401080330006416c14a8eeb00ae007c7b6405d8042000c82d82951dd60a846aa8f6d201a0004081810f1bca017482f8ed100d2227478f8a6721861b94031406980d221f478f406985620cb2031c057006601e40d3810f1bca042c657889d1e3e0c6403181f903de1d645d54063822e412401980ed0632299c397872b218610a4883860521761f6481b877b0f7a0a2a02ec2a11aaa3db40878de5022e042c08a8021052a3bac02b80ed201a32c4657800320b600044578f1f0632299c397872b0dda42ec3de805d078e028415d405d806601e40d3871505861202010ce710042010e00081c90e4d))) (q (q (ReplayFast.packedGroup 6 0x1bcc1df8569215a3de42c3813b24f90f461e583d087eb0fd42018e2e880b0e9c61a440384323d92200c1c9057d0fd67c0813f07d2349401983f51e9206bc0b386fd0dce4a3c1e38f6487eb3e047b283f507fb10e47c243f59eca44c474e85c526ce3cec32983e91a4a49e42db871b280a1e8c1e5925922ca3e0c95c8f78842f085c7c143e988763d9215fc507057d0f7e27f82dc87ab07e47ab41e38002078a007c3d11f1200047c1800f1ead0f460f28f811b5e0f447c184e300022aac28189fc87a3171c27f8f871eca013c20284751ef10f2e6d781f51ead0f1e2118f7086471d0419143c383920da21acc0c5018e060a0c6c18d00f90a16142835887832b141398f3e837700c42d981ba87570bc49bc43a3807634420fbc1f71b5d0e565208983146a311451f438181ca0bfa1b4c14906d24c22013c47b004d05b627e84ed08460cfc41b9217070205b4975849287030e0402483128703108c19f8837009206d440c8f0e867f012421d8134809310ec02442179f023e2474e833f1c5d012610b83ab042e1e8410b801b00920f041c084ed1d22165c1ca926511590e5602492b109b50e06219821700ba10e43828049021a0e541c086a501a50e5621982170e0a0174024810d087214141d18394878310cc10b805d0872108c15789190a720f0424988368783017421c82af0092043448c85a108660f4c1ca43af9c5e3d247c28d251f1221fc7c043a380360124932895712a50e067848394842f01740248433282e085c066857e842f012411d8922825f03dc597405d907a10cc0978049021a017404381eb0872108ca0b8b0d0a7a13b40818f0918d6085a097c433263e0124086805d010e07ac21c8423025e254c0818217965e3b1202ec0490846006c1d183ab0702172421982951232000443e90b905c21e8495980d324ca255c02e809707a620dc830906b1e4a3e0c83d82171ddd0eae02494a102990e8e0f5838087334dbc0ab43959cf63fc48398d5b20f221fc83e43918f6a0bd21c6c23f23b105b684b927d02da14ea1c5c4231bd10e06024814c842f180410b437f8002122a020c03d00820c521bdc00106290dd652b861514b50dce5198615145d0c7e31b801483c3078472784331c950786725849d1caa393c0f0847708f639446ba92590efe13f432e91311c920e0c3578bec83c3137c0f08e4b2262382c1828e4883c3392c26f91311c1610e421d84330846394c6818e4f03c23932183cc1f06ea03b44d48ae5046a0dcc57b807d0f7e1d8c18f83ad110e2bac56d81830d3e0f848c181d7060d0c7e1b9837501da26a4572807d0f8620343ad87cb0f7e12c411a91f715ee0c5c56c83ef0d0e326c9d88a1d27461a549139233234a062431985e500de042c13b81a905e20c7c17b872d0796251a1bac23b07e601fc1b980ed15ca2b5c1d68001095601921b9c0ed15cd06de0b08559036d0d9e7178d251f123e147b881af006616d489043659b123db2006c5b5001905fe025837902fd0d8e293801c86bf021c154435b894a28821aac9d11382077c4e64021806a52ba008c0110041045e660811719290cfe01d858f0e46441c38d87a30d8610f42a9877a83ef07dc717414fa3d629a2002c005029d083e002820e867300143534333800a4372194c0050f090c960028a16863f0014388431d800a47ea18dc00523a10c1e00291d28437001410d42ff800a1b7217bc0050e250bd600287d685e300143e942ef81da46d2173cf491c5e04e46928f7129d2104a0e3c1c9038d0b767b68f6508ee3da216ccb69169a26fc6228b6a838f071c15742cf885236b2160c13108660d32091c1230556010c15642119d3a3e147b8848d1a49077e4c181df0f86274c1b5818283bf1a1c1d381890e061d6c406922b072a4f7c4df806d04e2178c4d483b7055906f67878cb6836f08449ff412b9bee18dc6fc410189de4a72002c005020204ac41541298b660022002c101000a04a462482cf19621b2c3ec8c8328c606f2094c441000904362818a52820310cc002c82b000a49144088503226210e4211877d0f1e1e643664005800a10cc086810105b20b0462d8cb1195211c465080ad02521c6c25e80d301ae31a402382e1036d04a6365800502520b3c095c429193904a6624844100090436094810105b2316c6588ca918d2011408681df0256329a0efc2c10d5a16e426087a30ff652da095c07f29790436094800505b2316c6348125025601fc26f810c825304a416e81af074a01b403f8cb1190603b41738cad0c6e077c52b94c514810b9e21f800485bb04a403680051962324c0438c83037a077e2b98637168104a600282d918b604a462441bd887e32b2080c005020221cc6348cb1058215d42b884eb194e10f43d187fb18e106de3b08c7482030b6462d400590560b0416c87670e2e16e408081df000a1c3c26f9095299217043be878f0af210ec21188110d9a4cf493c400589be139441580050092528421d84230efa204436681bd00b206da0efc1010e2e0b0441582e70e1e13043d187fb03be142c16e800483bf13043d187fb0c9644c43be881303bd0b9e08082d90ece20ac02485790aea15dc2b9802909e60d7c2cd8c191852309c269836281ef03dc86642dd9b16077a080c82b0f1a0b9c38b82c105b21d9c2bc857700920b7400282ef2262453c3be85c10f1e) (ReplayFast.packedGroup 6 0x52e5a18b4716962a2409d8ae907c60c1c859413b968e12ac5448b4b02762ca45a3869f07c208bc09c413b83e22d2c544822f168e17a43e0878b1c0a12ac30a813b00020c5405c8484827746c409d8ac5137104ee57c8a89109e2d1a09cc55b28d904761f1822f0abe185c13686bf1e6d0406219800c81eb10cc19f40e78b7a16ec84040e58c2a2e5a06ecee70a8a40ba061c9a3159621c455140a3a5be3daa04fc09f0621018e0258062813f161c403404d80960134031c04506290136031804b060e01340228ee5013b31e44074063805e0c1c1db80dd1ee901760768b58805f0c1c1db83bb07620e94076806316d600bc0f880ed16ba03b40158b690d0e03b40ef92f9292100be0768b6f062e07c4076866316ba2da44688c5f119a00bc51b83ef0d0e4efc02e93210baa1efc319850f01860bc2031c0ed00563c3a02ed3bf0f8620349d18b5c805f03b451b8b5d03e22da417d8b6a80570c1c63d8091218e45fc07a8113062e040c19d87470e3a008c0e580e7191200bc02e829d005501760768cd704a60924760402b860e072c7724029800242c498583dc801f12740b6400d87a2059402e800d001e00ac1f481c7055e0aac15f809f1f12028c79d400d9c5e003c0068f650052018c7c492590699018e02e8e9d07d23494019800f097232142de858f0e361c74365830b08723e142118f7100c604040c3405d9eca2464007400d801e003448c82dc801b00ac1f4800d00ba0aba006cf65001a3e2400784ef01ca38bc7c185c526ce3cec7ab813d03f210e474e8e2f1f0a16dc211809d0ea500367b280e51c5e3a742c7871d06161c6c36585bd1f06139c1f48d250066003c25c8c8502ca3dc421c8f8500c60034080d3e524964b7c94f86490c8e1d94311839081cb00ac00783e900ba03940e382af05560afc04f8f891e7619340b2806281cb01747c2800f09e2052c7b284231ee203947c485b50202448c322811d1e921a4404787df0fda1464333411d8096078a080c00f09e203947c485b507d23d942118f7100963494289852503ce05dc0008f4881cb052c0bf40a38c9a018a02ec43905b900ae1e8816500ba00ac04e80a302763d92051c02b00ba02741f48d251ee238bc01984df001e07942e38f4905ce06bc94285130dd6040437f813702c63d5c0fa8daf212a3d9204ece2f1f0a3a742db823d07d234947b8805907ee00cc00784b9190a49e420e81870e361c8c38e823102ba069c36586ed06161b2414580df0146027418d405d9f0a00ac00784b907d234940ac814b00ba3a7401a80e51e923d942118f71023a3e2427484f90b8a19ec3d685130a3a14941b887c327e20e7ca488f2a823b1a449f240e581ca01347b240e588023e240e4805d001e00ac26f88b11e761934031851b09be14a2031c3e91a4a3e1474e92790e3a0c2c39186ed0e361b2c2db8035047a003c25c8c851ee204e420e83f725ae4b7c94f87cd05161a3431386010c0e0cca02ec00f0096078c7c290f71f1216d401584df001e0fa46928f4902ca3dc402e81e702fa3cea02ed0f71f1219347c286910b6a3dc404787df0fda199c0318f568057017471783d11f0a3d9401581eb084643dc8858f4902723e241b686910dbe193479d402b80ba38bc1e88f65009a3e1400784f102963a740728f49023a3e2401584f8823b16dc00783e91a4a095434887210e3a1fb4185923f011e3cec63b8f7081cb01747178f65009a003c278814b039205e2031c6af1f0d01761e883e91a4a01740d78f49035a069c00784b9190a3e140e98e9d00c6059437f8f71027249e420e88a30e361b2c92592df0eca03943d987b7033e0bdc0f6811c83a707ac7b2416588463d9202ec00f07d23494019805d0dfe059c09e8f3b02ca07dc0e984d883ef003c27583d51f05074e2928a2882fb144c26c413b9f120fa421181eb08723d247c2869106cd017602e80638e420fa46928e9d1eca49e41fe405d8dd60fa46928f65084607ac7b892851e91003e031800f1f12140c1ef400f8cba018c1f4813b1eca141427e8439075e01747c18e2f03ee003a09dc65d00c6137c7b2850509fa085a031cf8107d234940318f890c9604ec74e80350b7a05f4717813f09ca074c38d87230e421e8c88387ed10b205a4a5b852b0aa615bc7c141d382fa38bc09d8e9d00c6163c7c4417d87d2349409d8e9d07a23e1493c871b1eca1d340e981c91f02018c09d83d102fa3e2432583fb06d23cec1a3932303920da479d83a507d23a742de823d1eae0bbc1e284231dc6084430f868a83a7018c09d83d11f0a3e2474e85bd07d234947a482551eca1c74185808f078d05f61f48f851f123a742de8d25006a08f432583fb190a175402b8f65009a0f2c4588f4904aa1a440be871b03a6187c86187cd04f21a6c307838906650f2e02b85d51f123a742de8035047a192c1fd8f3b24f2050c38d86c921861d343e6809726b24c8c2fd82b9062e0efc16f8efc80c7018c09dd1311ec9018e0318f81027638bc1e583d188723d921e5c3e91a4a3a7401a8f491f0a3d942e284231ee2478479d877727ca10140c3413b87d2349474e803500c63d240d78f6508723e1441787230dda4a3c1e3406387ea3e041f48d25080238bc019813f09c63d947c185c5087242540318f851b5e0f441e583031e763a749bb82430e6216dc38d8723259e)) (q (ReplayFast.packedGroup 6 0x1ac65e82f905b501ae40c82d8805b01e414785c3187a0fcc5628273043a087c110802d17aa484c1ec806b092e2f5414780790742206402e843f1e1e003202ec18b13ba01740de84b1066e28d4a1e8b4e80d70e84158886706ba01ac076811b1f7e27740c184a9196e1da45a8406b887e0792016c07907e6088410f821d051e09cc562935d0036055c06d835107b60d4c43e886701d2301c16a825f005a01ac07984251d9103a62e18361129a16ba06dc157051e01e41f9821f074209cc074828f00f20fcc10f83a102ae036c12f925704e62b1461e935d03be035c40c818b0036178c21f842d072a3aec08b41df851e01e41f9821f0742055c06d9257044209cc5628c3d26ba178c9638819031610fc21683950932045e25481df099632dc0d7811681b7170c4528ec301b5077e6a08d091abe077c679406980d20c3a0f6c17b0479020669e8080828f0e8c70640b1940610e421f880f0162035c21c843f0b7e203c05889f5085a092c0f68267028e083466e41eda42e124c0f68499044a08348b1867919ba4342125c439087e02c4382824a8187156c2b380c28497153c8224147906e437c12540d59a9a06bc73440b1885a10e421f80b1180e051c633880f21be2cbc12540b1887e035456283b7016219e2133c587036712dc0d94263848a05ca123c55d111909166198c3104c62b0412389ff17f629ac5f583b7185650f48db82451809098e12389ff095a30aa12ac687074e1a52123cac100fe29ac6158c3317d62b1461883ad000206546024245910e3032120d03b19763b9a11ecc3906b61dfa119c36521be214205bc0af016e126a0dfc307005e06e61db8f74836b171c1b79070836720dc125417396162a1c5a481b5145e05cc59a81b307c22c9c4438b1b22ea052a0d9cb4902e62cd42b281b5145e06cc4db8b41104e1f0438480c5037106d664d8b0a82e705cc1d281b5187a28ba0b9c1b5145e2d045a48a8706d61f0c406875b029606cc4db8b0b13c605cc5938523110e2cec58d922904c647b20dacb4116922a1c1b587c3101a1c0c0a581b3136e2c2c4f18b27110e2c6c343875f074e084415d869483672d045a481bf150e08ac562814b0b522c2c3e183ad000206cc58d41958456091207dd46b021e04aa07bc6231881039e17e8310816310e421f82a701622c349d38087022613fc27780f11156106c12540b189be10e4216843f054e0a7415180b1062e485c0178c6304ae20dc232824b1a9a3ae427584ff006a039c07b40b1860210e4216843f054e0a741518f7501f6092c28084ff016103ee151843f061e2e340ca8445010e149c29080d507623dd415183a50bc60c3c5c68e9710ae07c41a18bcf0da6414c5e840b1a1ea03b4249883704963ae405884eb04a61c6c817903b2092412c8218ee70c02192c0e340f7940a412c82490430c2a1b0a06ac44501f603dc06a414789fe0af206ac439085a03ec00680d5028e1c1206ac979001a231405681b501aa011c5318f0e828f10b421c80fb05ba003446285f7028e17d490b823312e60c02119c20d060103ee21c82dd001a10e422281e5026a231405690df0b0e168c60380fb019e08cc043857e846713fc106924c81f707942228135001a10e446290df180e04d4006872901f6044a116cbc905ad088e18f8340842f18dc076811a841f0004a6e41f9a1c206c20c5c183041e158c10b8a4102c208ac0fc8b9103162e7c5cc916722ba1f041d38b6b0e122dd44438b7d03622e82107c18303f22e4410b8a410316046c111822d139e0d645cf83a716d62dd4573888717fe2df45ab81d71e1e083a116c2231732060c2ae8217148208ac0fc8b91173e1a148b383a70f7e2dac5ba8ae70046221c9d38b5717422df45c2862d0639088e10b8a41030607e45c888e911ce2e645d08b9f04560dac3e18703231a1f043c587bf0f7220343d8890d02b6057c2ae86850d8a197c33187652236505402c85d3044621643d587a50f4e004c1d48591017e1044228849f08fd088e8c5844b089e216a10bcb99042e01fc78842178306149c5c5807f139e07e45c8835917322e84a2f810904ea2e543ce8b7c842b159c37b41f9a8422dac0fc83b715cd07e65d08b9903062dac5cf85a90f7e1d8c3e1880d0eb61c0c0fc8b7524664f7c75382710bc601b41568ae683f307e43f84211874e099a08dcb9903060c1c9c1811b042107e61a1834b26ea2df208dc11b1482149c0fc411b8aba06940818307173e3f9c3e1870316d60edc5d089e316fa221c08d41f9860e4e0c61e81f904232b144e741f997162e7c2aa8a410466459c3e18703060e07e408dc11b16e907e65c58555148208cc8b38b6b110e060c5be919f1741046e485943c819308b406280e4800f2b9400384ab15cd001e56b818315ca2bac8d987c5033e1f0438487c30eb607e44d4856d11660c1ca2f8adf0192483c435811b0426085407080e301be001c56d9441110e1e6c56c83430a4e28740d7815b07260e3c3448a0683f3060c572822f060e2b9c5758ad7004621d456a41f78092111a0fac08702a907b646a92ea83cf4e1479c41e5906e00320f1d285223a4a7a0efc3090739074e1db94ca811f16d404741c7847e09020bfc0ed239105f601a82c2804b00941114133847604ca0bbc247050505b604c879482cb0edc174416380020a120aec1cf08bd) (ReplayFast.packedGroup 6 0x3ae402d829b1dce175493d87d90fc6430c39287db25e1016e0158043061a3ae40059047001a334482485b3062e353401a8a048087411c006802b001633440b9803b209216cc18b830f007b0a8414a8d4d00123b9a01dc02b0016016c00690470016334418b8eb9007639a4417871f0e920cf201dc02b00c63ae40069047001603b4616871b0a1a00ec02180d2803b2f745578bfd04ea2fd2005c019001600742f8842f0031002e0068cd12092007482380430056096401e82a1052a3534773800b1e2e0c346ee810f13d9002e538800b0e8900f60158259008600347f2803d00be35340878ddd092e2fec06a8e9680bf3f940158259008600344168bfb07e6520479f403d808627b200ec07900190066006801d00f2412400e801900860034058904b200a1abc61d401d803a40bc00680ed007a3f9415082a719a23ae482385df253e1f8c3928c2c807b0074015803d04b2111475c902f001a03b40409046807b40bc02f9047007a0e9400e80190086003407683f31e7e087ca3b8eb90103177c074825080bf00f41d2801d0032003402f83f329020f0201ec093003b40bc6a68059088e00741518fe501021cbc376803c8103111c00e802b04b20a8c7f28299001a03741c28bfb07810076824902f1a9a016400680ed1d7216ec00e810f103500766ee90491d7216ec00680ed1a9a00d4129871f0fd21c843b7871b2186111c8178059003200ac802830f190e00747f2829d01623b9c82585d904ee1abc04082df077e0f9a040c5bb01da17ec30e8337264d00762dd800d01da00d412987230dda40bc0219285233639a200cc00d062e006400e904901020a8c1508295208e33446a681291dcd020600e8081039e3532040c00d00f2006400e8001008600345768ddd021e26b200ec019008600ac006801d010237740418d4d021e26b406d836d200a44a46cb40db801a02046ee8d4d021e010c73481c11335020e00e815c810300ac02dc30d1899007600c9217062e40bc015800d01da007414c82a51dce318c6a682050e5642ec3a4805b061a437c120405b801a3774087833a807b010c00692851cd2125c9448ddc803b40bc18b8019208e174c0068447052e3b9c10290c30fb249ec8244019a05e00340768eb9003a02040d28019208e11540498d4c8033007475c8317205e003407680f900323f9414e82a71dce353402b870c80333ae400e80f90102020c0d280db205e003407683a5003210346a6403b862e00ac00680ed058e02b407340199d7203e418b801b00560034076803d053e3b9c12b85d900b6064c10480190076070c73440e79e2e1ef481d4081803a3ae418b902f001a41242dd80811fca039c21382a71dce411c66893d481cf40bc6a6844702fa0a7438d92f71dcd020675c802b209216ec00e80db062e40bc00680ed04a21c6c390871f21861fb43b78749040a0cf419d8ee719a20a7c6a68059251605ac0858115016239a40d580f72095007606d8eb9205e00ac00680ed01ce3f94079801d1a9a01642239049016216ec825817d01024a2c0b587210216045473481ab0fda1dbc07bc0631cd23ae482480b9001a03b465190050d5e0fac1f381d7297a0bfc82187070cc207fa079c0f3001a05cc2228cd081cf03dc73481c9005603dc7348063062e40bc0068eb9039e353482485bb02fa1c6c86182050e3a0c2ca3187230dda1d348d890471dce3ae46a68035205e052c89d936f251e52f47d486e101cd03de0e78d4d209240bc0068eb90b7605f438e830b28c6411c058904b062e1c6c86182051dce1d34015815901ee528c08b80fd0779045e1c2839726f63ea207ec0b1073244ea07bc1cf01e73534824902f001a3ae42dd817d0e461bb402c80351dad03a638e830b19a24a7a073c3472085036e90b80e700550206203805901e5010e0218eb900fe040c00680ed0476020400e81331a9a2c340b9904919a217744b1408180862b14048808702ca2e0c05894031ffd010e0488135158a010c866407999a205ca015c0db20920034076818b0c2a00ac03c816f1f7d01e6006830700f20a7456280d680570034183807905323ae414e8fe5053e353407e80ed005609ec216921701d203dc05882fd23ae0e0c04040fd82fa03e62dd904881ef003419780f91e2e03a403c8307053e3534216902f00b20fdc90b802b062e0a6475c8035053a3f94076871b0a1a1ef407b80d5009a27ec09b8abb23aa377207bc0ed0316260c51d80f7147d03a60d28079001a0c1c14f8d4d085a40bc02c82991d7202c460a904a815f02c41c14079801a0c1c0768ee701b601e475c80e9062e0cb41988221044e03f4057801901620a9c8798d4d00ae00d410485d901e710b48174019862e006c75c8ee7001a3f941548431205e081439690c30db61c6c0bf8e69009a00640908fa9070e410a074c00d060e036c03c9489001a0c1c06d807903720244058835e81b7036c824407985460a940748079209103a66a68fe51dce00340768f17065a0c6407480f300fe28d406a9295002d03ce7f2800d01da125c06a8c3d146903a600680ed1bba05bc44a407981b60a6403c85c3008e09bc9cd923681b7003410b904680f3333c764406b81c60cdc430402da53e4f8c3ec84a318b900660a481fb11bd005e2f185c3051e01e401690b904de0fcc5628273002e006410e821f0742)))) (q (q (q (ReplayFast.packedGroup 6 0x8660038496842f001c460420d800e424a105c00713e508260038f74840f001c9b94205800e3f8a0ffc0071e1d07ee0038f3e83ef001c74b41f5800e525a0f5c00718d907960038c3a83c3001c75440ff800e03fa0efc0070601077600d892483a3001c6cb41cf800e313a0e6c007160d0726003846e8387001c5b641c1800e12f20dec007233506e600387048367001c93241ab803621120ccc0072795064e00392b281a7001c06940d7800e035a0bfc007108d05f6003898c82f7001c4ca4179800e27620b7c007107d05ae00389e882cb001c4f34155800e27c20a8c00713c9052600389ea8283001c4c3413b800e26a209bc007135504d600389ac8267001c4cd4131800e271a097c00713a504b600389be8257001c4e64129800e260a092c00713a1048e00389c08243001c4e1411b800e27e208bc00713610456003898a8227001c4cf4103800e26f207ec00713ad03e600389d481ef001c4cc40f5800e2802079c00713d903c600389b481d3001c4c040e7800e272a072c0071309037600389e081b7001c4e440d5800e2682068c0071325033e003898e819b001c4c440b5800e265a059c0071375027e00389a48137001c4bf4091800e277a03dc007096d019600389b28047001c4c840158366001e56280910046019400a807b000e09ac1d8811324d2048a011c0230122001c09740958c6a009a046d22f0a7d020669f84330101012e025836d2671020669f8d471a8201240404087849a1fd2040c47b19d501fe71a93851e8101ee048800703ed010e80590270092009c219901c807b377403d803d1b1a22a4021407b808608646ee40439afe01ec0588df7008637746bf8ac700f737746fd803d1b1a10e4211807f00f637ca03fcddd007a24646c6407b9bee37a42e9843b19e6192c272887f1b8a07ac6fc800d24f604ac3ef82450fda106440a8df4807b377421c8df700f6377403f803c80f737ec03d8df307f616f41268ddd1b76050c6e783030876108c6fc825119e637a438d803500b2531c0c3848d0d964b14967824f046218bc92581dd078a037c52c407b9bf616f41268ddd097201ec6fb8423060610ec6f48df904a233cc2e9871b0e461c7401a94c7007a1b2c376830b05161eec6dd403d9bee09346ee803d1afe0f0c18182e305d501ee21c8ddc807b377403d87770e3a0c2c2db85e3010237a401e929e8103108c6ee4043808637e203fc5d3071501ee019843b19e5019e34f88b480a31884412402f8d0e0bd2014c0b1055d008e00380f5001500560488135000f10cc04880071aaa00540118248800f00542198007060e01fa003c091000e00545628029087e0aac1d880870866335c25a80230206025466e873f21be08cc75b802f00a2101a003c007012202040fa8ac4800f01ec00a8007066a10cc21f80910852020476881030046019c82f928d20b501ee214807b000f08ec048812d01e24eb49c99355002a008c2198081010e0c1c098885108ca001c2ca82690415020611d8091025a008c2198cdd14063244403407f82a23db203dc091086610fc11d812d01e24eb49c993550046040c046846519ba3b4403d4015802a2b1203dc067035e38ac7388e6f1cca202c6bc40679fd207840338fe1039a4f8a033cfe91e8e18dc7f54015812200540b28023010e337425a82e1087e10cc081842909fe1004119807b19ae321c04f806708ca033c01082530e3e03443a490b704460164040906880f710cc0118091002a021c25a816509fe13bc17092e90b8e026c40380b5115e36842534015887e008c21981730a9e005433c84ff09ed019e2198c8708ca3ada00ac07f004607b426f814b02e612d41d28433093a040c00a830f0b0e10a4290883911722c2451081411609005600d823b012212d4033812d019e01fc0668023077a06640f684df086610fc0aa8173061a41c48bf85950b2e437c214852112aa13740e882ed002a01ec05940158a9e005441a407b8c6e20c2033c433044a0494189858712d6201a032c0b1010d008e91c849d00ca019c06d813b01aa10cc048807f0206008c56288f7074a000418a830f096a02e415880dd141e218c4328a1f144648741b98a27045e46cc34388551aaa230c3e380050bce179403d844d0d324fda06ed3bf098a1efc53f88bd117e2c4c57790e50f2206dc0a0832681ab01fc5458a33158a23dc11793bf000212fc58f4067a47205cc0328ac5096a00041878587062a02e491c802300fe2a145168b4515ea2cb411580e500ce2424592406580ca43ec91c830708663db2032d239060e10cc03280d501b6185c7b640dba47205ca06ad239060e1274011817315162bec117815112d9019691c8aeb01aa48e424e807f0476221c1f9800100c9035691c8183093a46cc3e088010e121efc3b1855f045e2b6c1f0869f03624dd415d86b6816b19dc5c383d28137337423080b50a79020e7fc8f4b0c6e3fea028c0510525020600f8ec127ae40da03cd4a502f5018e0bc94731ee614a202fc5b3056a081a02dc9510e4d010e0068315042d00f6095800c80771a3c34883288057026c5f3935a8033018c46f400b803210b40068cd10016411c01d8ddd0056411c2d99048805705cc18b800d00863ae401e8fe5005609645ff8bfb1b21010e18b8ef28077002c18b904700560034076904919a200ec0b98043061a) (ReplayFast.packedGroup 6 0x10e402480270b66003c2198423087636140068dab19d200e404a802c804f10e4013810081170054107407f887601fc0018033009236ca03fc07f049a0abc0b98101010f18d4001407f801e10cc006807f000618d421d80e080ff3a84007d131001e040203cc5d52186080496c81f31ecd011e18780158092005412c8047030a034c03c841b00f6002a03cc0a7042e53aa01dcbf90c2a2fd200eca750c2a29ca00ac049003a0054186803b20e22bb42c9816f17e601ec2908363120500ee186816f17e60054132832d1dee0d8ca038226803b012410c8e2b003a3dbc0238079000601fc357808705c20c3400a857f015a022c01d856c810f0004587403b9df23d8c05280030c06320435784df0a564bf407f88c700f6121c22d87890f0e1de439d87ed0fca0a349b68d8b0b12536c1e486251ece00ec043408b808e06141b2408786563d1a03fc0491ea101e600e830d0432055c05c83d7003f0734120401d802a011c0da88970b8e137c186821901a606cc0c28193012e029c05489fb02de3edc1f9821f073e023441183d30ada3dec7188f3d1e96349c76c83f91415005600f801d061a011c0c291310ae201e405d8014803f011c0c280eb0ae20d9200ec30d003a007c13180b90ae2183407a8c2f03d6038c59b808f007d007e8988219003a15c49b2401d861a021c045809904b201fc047801d07e608741ed809d0a52086489885710852238453681fa803b086402380b906fe44c42b884e115a2152c00f863700390276898800a81330964131808f007e0cdc0b5408f865a0a54626408b810e07b40b7830d00023132043cc9b17f605bc18690710b26165c19681c3032e0a4203fc07f04b212740238233083501fe186816f17e62cba03cc2590cf1018e61e8062802f02c400b40458872011410c809c808b01fc0228439101e1404058804d062a08340df807880ff10e474c807780ee08840e0836480ef3044008407580ea10ec0228c1080eb0114008c087002100d621c8cc8806710cc0194011802210e41268003006a003404a8315031500d62198011800600447b4803508e23d8a02bc3051ea100d600881c110a100466918003002236a4716871b0d9600d4027c42900f63d84243843f014500d600180111b5200ce23d800c802321cc0e088c68007000c1258d288007000c00888a91ed90046019804900663a8c01a808b1f2610cc211800d00223ddc11484a1128500ce751803501163e4c0198db512f210a403d8f77090e4b7c1148783018e1f72019c04500073db4047800312323e2a001c24b1a52013c04780031f26108c7bb83f703023b6c2ea8057047e01d47cb85b51c6a00cc645813f0c961394065851500ee0e343648013140e18a437287d90f061eac94f92a9087a1a8c1994077809e023c03a8f970c96092c6948e3500fe06b40d380031f26108c7bb81811db6015c2da820f0066322c04b80ef0dca1f6403b929f01be02640508db5061a3c0a06fc0df0baa015c11f82ff04361fbc3a1863f0d42216c15c910481df192c2da86cb0f46071c39e843d0bf6114c243852b08d23dfa03fc24b1a52013c04780031f26108c7bb83f703023b6c02b823f00ea3e5c2da80011c6a00cc94786e50d96430c3d1873d24964b642438385021a0ffc04b807f1f16192c272843d038e102c2638f7e80ff092c69484231eee0fdc027808f00063e4c0c08edb047e015c71a803300024a3c37290c325b20e1408683ff0d96492c0c893210e7a03bc03a8f970b6a17b4311874d22421a3425c90c90a2e01fc3d982b70645043609f813d1f1643247a0408f84963a8c21c81271f2638d469480330eee10cc38d87230e3a003436586ed06164aa4088404f830e3d347b6804f08723e4a027c04f1c6a092c69481af0066108c7bb928f0dde1f8c047810d1f2d061e71a824b1a523d340d78ea304a23e4c0c38f7708463db2128c24b1a5238d40d780b11f2e305402c842d1eed092e21d8f6c848b12ac0684223861a0e0a022c045043205320c2c0ad01a50386157817281772fcc0b7402b8abe16043e088010e121efc3b187cb09620fb435c937503ae29bc34f876901761adc326818504760bfc070802a8427375c09b406787c2019a0c6c105031907160e28a5e82db00dc0b64139895604e2106cbfb060d00be1f7802e83d712c48ac886e83cb12c48b941e19042084c44641c997fa2abc4f18bdc80d30c1c0b78069058a0ac4122406982de0c1c0348597038746c4196932b189906a6a0f8baf14bd05be0e48173035207ac0f081c302de0eb411184ab01b106a664d81c882df06a40b7833702e505be0a580b3035205bc0b98c3d07e6078409981eb043e16a411b87bf0392088c3b1944f073e08340e88343181106a60e48af5026e052c0b984b1193607ac9df87bf0ec603645bb83ad110e0fcc0f2820d14f6087c34f81d707c246fc1e740d9a77e1f0c406875b074e06248d280d9057606a200cc37d00320e0a122c1cd15f9090657f8b0f14fa09d4584423da7da295a11dc3f101c60bda119d4eb01a508c62998c7f0b464d349b58ca505ca16aa02fd3772382017a0a3c06101ad0086010814684572da485a8b4c844f01ec2234007800e0d520a6c00702990176003805c8187001c06141bf800e06fa112c0072909018600380608037006c1b04223800e190a110c0070dc5)) (q (ReplayFast.packedGroup 6 0xab200dcbfb003500ae3e388570b01006e00f803b046a015c0ef802b00a24efca1e87bf0f821d8c384805f066e23d447c8ba51536157c00d8ba707c2023200dc06b003e011c1f982cb059a087410f819d004a0f641d0893d01064284020801b03b1017e016805680a300ac00f80570076291c0fb8acf0b021efc872806c8057007c1d8802b03ee01fa015c1df00764efc3e287f300a2156c015405190e2015a015c01f00be015c0ef803b00de2e9200fc85700d646c40388051010e01a45108b0f15fe22e445d803b00ae16043e08709046a007c53e80c103620f84015408780e2015c0168b0e8057056c015407197fe01460388bd70076015c2c0807112261f0440087090f7e0c5c11a806b03be07c48d88bcb0d3e184c554805114de1ae43b486830d022092038c071161e01c453e807100d646c401d8057062e017c0ef8aff0b021f0440087090f7e1d8c11a869f14de1ae40d8876926ea0f8441486b7018204f49ad83450e721cdc88387ed02ce19ac037c06f184901c601d80570b021f0440087090f861d6c3df823500e22fec04381f0811716043e08709046a00ac0af81b0810f077c01d8687184a21b402b81df00d646c4637831700763a4c26680518ec629bc34f93750d720c741f087690c261adc326805080e309c401d80570b021efc18b805f03be07c4343806f00e20eec139407180d647bc8d88057149e2944311831d14b501be34383ef0b021f0440087c3101a1d6c38187bf074e4694753940d04aa4f7c326813d00e2179c990872f0e5a441c3f686db02d219b41a483390d7101ae02b81df001e00ec09680870b021efc3c8808b146e07c408f809516ba3094138806b062e2b348f7935116c101ae02b81df001e022c51b8087007607c404a8b5d074e50340c4812d00d601bc2c087cb046a2334468805f169a08ac0b6823a812b003c02b803b025a022c56b84c3010e16043df90e517fe0ec40d08b4d0412477a035c00f00ae00ec096808b15ae021c0ef806b18be2ffc5a6408da6ea06c409e8a6f006e00aa045c05f001e1f82043c00f007615740c14083808e022c18a405f80be00ec06a8235010607c45598c3d074a0ecca2c408383e200ec02f8a1501062a6c53e8bff1552014c55940838106137c2f7408380be003c0c1805703be00ec2bd87bf21ca017c06a80832209017e02f81f081070ac4023406d8c4a01ac6228bdf0f9101a6034819680bf00ec2ac84df00ae15c402f84df007615c4036855900ae05545eb884f17622ffc58784df00ae017e30a805e80db00ec02b855909be01b433c857101061a4429b908c8107137c2b8806d0bc6015c01d822f03be15649e38b0f02aa03140db8a5b0776020a036c03b045e077c2ac857d0f8620343438385274633343328b0f17f6241202bc1df00ae00ec007818b03e205cc5fd804714ae0ac49df87bf010e09c455780f3046a01b45d691b117fe47bc5ee8bd317ca0fb40eb8189070101b603680f2810f4efc3df90e501e630945e98bff175a038c190406d81c60314123405783e200ec007818b02e603cc5fd8a57277e1f140cf805700da023411e406d8076003c0c58bfd010e05cc5fd8a5701e6015c55793bf0f821c24493806d021e01c4037917927a21dd45f881af02b607543cd824f06861d7c5e983b11d5a005466d4087801e062c0f8808714ae2fec66991b102dd021e007818b008e00ec0798235277e1f0c3e58703012a01b40b98aaf19a6021c8d882cd07e650f410e821f17a60f640ce83a1004a0d5c0bb801b291d025601d93bf0f8a067c0d2800f031608f4669808d808e03cc8d88bad02de038c1d8811901720c540ce80250117097412d81da810f03cc085817307622f4c10881ef064900ee01d8aad001e2da45fa8149000608948d88bdb01922fe2040c809102e1a4c31a86b480ff0dd40014047808e0c4a02fc67929a64232024cc870355010e007818a802f18ec043400b82ba002c00b81df001e51e40ff4035801e07fa005c4410876002a00bc0d7002a051a007c05f001e005c03f80ed000608640454017808a003e00782e101da0924001400f806a003c0008016806b003c0008936802f072c49c400f85c2005c0768003001e0bcc01a80490396068a007c00f01da000c0cd8f53013a010c2d980970101003e01a80ed085210b4007403581da000c01a808d0852009a01ac0ed0006025401a809901420c246748441004d028604c80ed0102027621d8f50813303b4001809d0132010a04ec0ed000624cc04cc5b3012f18640f1409581da066c1848d70806b03b401a408d81da36ac1848f52808b10fc022408b81da19a203fc0ed05c2083c03f4079829e10a405b822c804f009c4bc405f85c2035c3fa405783922fd2010c02710a1003e0078003002a00840c58f5105e6072c77c40218006003431a8f6a80130084004800f1a45002602b8021000616cc0068635000205cc14a805f0116005410c8ed503164c2c1378e2b276a00247b785950fb20c5c3a6932f1df20acc03c81e680bf000c006863502e60a540078ed5037636a202bc021001e3daa010c021004e3a62010c003004e01d4010808d00ae000c006863519ae0e94129871d0616348c640805f0b0a4a942e885cf1ea21aac35783aa811b009c7b54039802a0c4a019c173150a12c4099402d8c2a000a013c0030066) (ReplayFast.packedGroup 6 0x5cc42781828027003400f800d008600340158013001e060c0958d83001100ae006802b001200bc00783bf00120034106803701c608d4258807d03d601540f2896d0f7e180c88a803121ca1ce46098072806f1494293813101b600f40c1810901cd00be00788ef11e20634097402b80121894292800d041a0fc401c802b005e003c5c988ef174623c4097868501c608d4258807d03d601540f287bf056e00c41788037079a063c17f402f9702041408d402b8012003401c8625041a00bc007802b024100be004800f007e149429389590d3e1894024823500d6048c0988045005e199418e87c7010215ea024c625041a17ca022c20b024900fe0498239076a0564293800f030615841b5822f03f100e631285250a4e003c0c1856117122e745cd8b7b171e199425d4013801e2e72006c00d17f6004a00ec4b10f260142009c00902de05cc3128013003a04cc545802b846a17ca00ec013001205bc11781730c4a00744278172803b17cc0594013801203c40b98b451b062a12006c009001a28b40b98005109e283a006c009001a29cc00284ad039e29dc023801b28f209641db8a19015606f40fa820300560abc1f9814514c219cc2fa821d0351003600283370006007430a884f14350026004800d0025008634f813880130024006c01b00420032004c009001e2d6a016c00f03050026004802d001e040a016c009012212ac30a80dd001a006c12c8113073605e464d8887000a065407e400980122a9c0168aa5096208d400680390f7e00fc31b8633008a012454f8bfb1426009c00d88871539012634f82810639011601c87c50fe6030a01fc235154a12c401689110072011401f87c50fe61f0c40680490186012a024c00d0cba006c64d825903a6284c0ba93df00922a72025c7c3101a2a9434986bd0c2a21ea022c7c50fe61f0c4068aa500be155c33287c1100203b44478893154a179c2f286370d6a1aec34d86990d3e1c643b983e4807301f4552402d805a2a92014c3e100ad009e258805300dd00861db825928f2321c0de80610052074a004c4ad046a160c006801b002e2f1c004888719360edc5da943d1495005e25680c50abe08d42c187c10f1618542424013801e2d52006caf500362bec006814b14f604dc11a81730962157c01d8af1110e2bbc0378c9b143d00360068a1f0023326c00d400d826e05cc2588a7b0ab205bc0b0821303c100265528091233e2ee2000c01b0012000418383b7001900060008009009a053418a400d8002002c02282ae8003003400d80011879003600d800100160024006801300220c1a009c0010016041c009400d80360db4000800d0012013400b825904ca00e40b782c70592058c37a8063297a196c0ee828914bd005e00483070532006c130800f03160db4000800d0432002c02683f3297a196c10e821f073e0f6402e8007038a09f462682d300f20774394808901f5004e139816e80230114156400d86f2016a004c009002208640104009801600240098045055e05cc00b800d004e10cc03b4027808a002415780110a9e3a7a004c04500ea002c00484331d31004e009804503f9004e0018011008a3e3423b800c8023004410c80270a020044898804b0432002c0018045058224bc11884290486233c7b589311a4636a40278f671ec200c43c183a90ca6050c2e9805900261f3c05e80bf0c22027a008c00b00d210cc43980111d3101a6005804500d206e4006406b973608d4092406980120aba033c0010035017e33286150d821a4a02bc1d70962157c02f405586ee01f2020c00b055d00f697e886712c900de1ff805500b246f2015c38300350096443801a803f007c021402381da12bc2b383e3042a1fdc40e9180803f007c30a86191489007e00280d706b20014257803d08663792002c0f702f60344255809b006e001430a811d0ada0e6c0948cd9022a007c8d8802b0049007e002802302fa03dc0bd81cf0036010408a91b1110e039406683f10c4a007c05a404181ee0014011869d0136073c1f09113016900de0028023013615240684025800a008c34e809b18e61efc17880b50d0a14840674005804a05ec12280d1003600dc07b817b0136073c01d811503d20f6c1ec91b30f8e157c072862510d2033407483b704b202d4343800500821aac31e85e30109010607b809b01d251e405c83b70082532c0ac93d08083026c0bd865d0d2d00ee8d987c110021c243df87630abe1a7c1f0937503621adc15d801a806f03dc068817b0956026c8d987c110021c243df87630abe073c18b91b1022a09d41cd876903624dd49ad8739007600dc09e87008077026c03380b4805718940724025801e04a200dc01b00ae0094001861502a9009600d80d5004a02e40bf806b00ae00ec0aa802b236203e40b78bfb008e0c5412d81f102820b2c11b8151076205c4304402b8036055402b803b01aa08bc0b2869f07c204e2012c01b02aa07c401d801b01aa08bc0bf806b00ae077c13a8165236203e43128135008e2fec1658141005608dc0a883b1004a0674041893d002a010448f85e327b900ae02b86250036035401d822f0be5007e3438546803701ac00d80570076011c158910500561d0a00dc01b003e2ec200dc057003e006c0b7802c8037006c0f8405f8116056c3634051866e18943a187f70f92190413885e30016))) (q (q (ReplayFast.packedGroup 4 0x9e139800880470024168801a803f2ffc004401984fe0022006c3b70019005e00080ae802b30f4002400d877200160118015002e007c0028033040a1f043e288010fe600348d88a810d3e05cc2a786150d6a197400d8047075a0b1c139920b02c60062006c13302e621c40044005803600140a580150019008e00a8a84803f00540164017951600562a78017003e2cac00d81d70166003c5758173168a12c400285810f821c24062884f02a646e4004802302b22cdc02380150296036458f83ad04e6088c1a78673050d008e5758173016612c40048047062a0dec0a5827301b2058c58f401f802e02cc0078aeb02e62d148d8884f0011005e0dc8005033205cc011800f003e005c572401f82e6185400281990372008c37c8009019203142a7801f23622c940a591b3004e1f0400d8b110f160eb424183f3089208749fe402382e61854078811d073604ec0158116803f06e40b980050332185400f869d004603c408e813902760744015d1b1001205bc43a402392a615b40dc81730c2a41ec03d86f9059e002200fc17300ca1be4064802300122c8c8d88ae2801b2a1401980d914fd00160b98005145a073c258800d141e003c50e91b1144a00ec5194013802600d412c801a8027003c18a84af03150036004800d0026003c572800f0276) (ReplayFast.packedGroup 3 0xae0078055007a00fc020802b00ae010a02ac00f00a900be0168037005e0132000c0010419001e000800680ab00040c540538002060a028c001040d013e000812e809b00045b8404b800204aa024c0011739011e0008b78808b00045d140438002290a020c00116fd00fe00088ec807b0004475403b8002235a01cc00111a500de0008a38806b0004090403380022912018c00116e500b60008b7a805700045cd4015800228fa005cb890003002c058800100560052005c00b008e003400a81d900590056006801480370104002400d801a006a00bc017003500260478008805f036400d402da8f2006a015c1d30035)) (q (ReplayFast.packedGroup 2 0x2401382b1039600640098023002a00a400b802f0ed2002a014c00f00560f84020401b801e01546c180528017003c01891750015005e007805500a6137c00d84b1002d006e02a800f019200b200bc00f00aa157c037804d007600e40144015801e00543b48036801b003400b801a803b50f400e801f008d) (q (ReplayFast.packedGroup 1 0x3c00280070096073c012804f006a014401040058022001402a800f001a019c004804900660114258801c8013003c006806700a60fcc10e801b003e) (ReplayFast.packedGroup 0 0x55001e0014003800100061854027400780aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28053 : (runProg 6 (evenMask 217) (s28053,get4 s28053 0) p28053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h38 h78 h88 h94 h96 h100 h102 h108 h118 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s28053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R (R Z7688 u34 34) u94 94),(R u1 Z3 1)⟩,⟨Z694,(R Z4888 u126 126),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5628 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7032 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z174 100),(R Z4108 u112 112),(R Z7832 u118 118),(R u100 Z174 100)⟩,⟨Z951,(R (R Z5061 u20 20) u78 78),Z951,Z951⟩,⟨(R u38 (R Z1947 u34 34) 38),(R (R Z6361 u34 34) u88 88),(R u38 (R Z1947 u34 34) 38),(R u38 (R Z1947 u34 34) 38)⟩,⟨(R u63 Z3019 63),Z7157,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4322,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1092,(R (R Z5227 u20 20) u26 26),Z1092,Z1092⟩,⟨(R u108 Z2175 108),Z6735,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3418,(R Z7408 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z511 u78 78),(R Z4734 u20 20),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1339 u94 94),(R Z5362 u126 126),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2478 u64 64),Z6898,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3649,(R Z7546 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7717 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),(R (R Z4923 u20 20) u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1845 100),(R (R Z5834 u112 112) u126 126),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2811 63),Z7076,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4160 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1010,(R Z5095 u78 78),Z1010,Z1010⟩,⟨(R u38 Z2033 38),(R Z6539 u34 34),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3137 63),(R Z7212 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z379,(R (R Z4406 u26 26) u112 112),Z379,Z379⟩,⟨Z1150,(R Z5251 u20 20),Z1150,Z1150⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z6795 u88 88) u94 94),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3493,(R Z7452 u34 34),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4754 u26 26) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z5416 u120 120) u126 126),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u113 Z2532 113),(R Z6944 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3696,(R (R Z7586 u94 94) u118 118),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3984 u20 20),(R (R Z7746 u34 34) u118 118),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4949 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z5872 u120 120) u124 124) u126 126),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2884 u64 64),Z7101,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z258,(R Z4208 u20 20),Z258,Z258⟩,⟨Z1048,(R (R Z5175 u78 78) u120 120),Z1048,Z1048⟩,⟨Z2104,Z6619,Z2104,Z2104⟩,⟨(R u63 Z3241 63),(R (R Z7255 u34 34) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4496,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R (R Z5307 u20 20) u112 112) u120 120),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6832 u94 94),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3540,(R (R Z7499 u88 88) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u108 Z601 108),Z4786,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1452,(R Z5492 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2570 113),(R Z6971 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3759,Z7611,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4052 u78 78),Z7778,(R u65 Z126 65)⟩,⟨Z905,(R Z4999 u120 120),Z905,Z905⟩,⟨(R Z1918 u102 102),Z6087,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2968,(R Z7125 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z305 15),Z4296,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1076,(R Z5202 u20 20),Z1076,Z1076⟩,⟨Z2142,Z6707,Z2142,Z2142⟩,⟨Z3335,(R (R Z7343 u34 34) u94 94),Z3335,Z3335⟩⟩,⟨⟨Z472,(R Z4684 u120 120),Z472,Z472⟩,⟨Z1285,(R Z5332 u26 26),Z1285,Z1285⟩,⟨(R u38 Z2365 38),Z6868,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3581,(R (R Z7522 u34 34) u88 88),Z3581,Z3581⟩⟩,⟨⟨(R u79 Z656 79),(R Z4811 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5531 u26 26) u126 126),Z1510,Z1510⟩,⟨(R (R Z2645 u119 119) u123 123),(R Z6997 u34 34),(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩,⟨Z3799,(R Z7643 u34 34),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R (R Z7693 u34 34) u94 94),(R u1 Z7 1)⟩,⟨(R u15 Z726 15),(R (R Z4900 u112 112) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R (R Z5647 u112 112) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2719 49),(R Z7036 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z179,(R Z4120 u126 126),(R Z7849 u118 118),Z179⟩,⟨Z962,(R (R (R Z5071 u20 20) u78 78) u124 124),Z962,Z962⟩,⟨Z1978,(R Z6391 u88 88),Z1978,Z1978⟩,⟨(R u63 Z3036 63),Z7171,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z357,(R Z4360 u120 120),Z357,Z357⟩,⟨Z1096,(R (R (R Z5231 u20 20) u26 26) u112 112),Z1096,Z1096⟩,⟨Z2179,Z6741,Z2179,Z2179⟩,⟨Z3452,(R Z7423 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z518 15),Z4738,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1350,(R Z5399 u112 112),Z1350,Z1350⟩,⟨(R u49 Z2511 49),(R Z6907 u34 34),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3670,(R Z7551 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7731 u94 94),(R u65 Z30 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4930 u20 20),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5843 u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2821 63),(R (R Z7084 u88 88) u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4176 u78 78) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1017 u88 88),(R (R Z5102 u26 26) u78 78),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2040,(R Z6555 u34 34),Z2040,Z2040⟩,⟨Z3184,Z7223,Z3184,Z3184⟩⟩,⟨⟨Z392,(R (R Z4418 u26 26) u126 126),Z392,Z392⟩,⟨Z1167,(R (R Z5256 u20 20) u124 124),Z1167,Z1167⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R Z6804 u88 88) u118 118),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3500,(R Z7472 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z568,(R Z4768 u20 20),Z568,Z568⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R Z5424 u26 26),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u113 Z2537 113),(R (R Z6949 u34 34) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3704,(R Z7590 u34 34),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u26 26),(R (R Z7752 u34 34) u118 118),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4959,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5991 u34 34),Z1871,Z1871⟩,⟨(R u49 Z2917 49),(R Z7107 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4242 u20 20) u120 120),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1053,(R (R Z5186 u78 78) u126 126),Z1053,Z1053⟩,⟨Z2109,Z6643,Z2109,Z2109⟩,⟨Z3317,(R Z7276 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z440 65),(R Z4510 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R (R (R Z5311 u20 20) u120 120) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2352,(R Z6838 u94 94),Z2352,Z2352⟩,⟨Z3547,(R Z7505 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u108 Z607 108),Z4793,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1456,(R (R Z5507 u120 120) u126 126),Z1456,Z1456⟩,⟨(R u113 Z2577 113),(R Z6980 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3763,Z7617,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R Z7794 u118 118),(R u65 Z130 65)⟩,⟨Z912,(R Z5038 u112 112),Z912,Z912⟩,⟨Z1923,(R Z6131 u34 34),Z1923,Z1923⟩,⟨(R Z2988 u26 26),(R Z7130 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4303 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1080,(R (R Z5206 u20 20) u124 124),Z1080,Z1080⟩,⟨(R (R Z2160 u34 34) u44 44),(R Z6717 u88 88),(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨Z3353,(R Z7359 u34 34),Z3353,Z3353⟩⟩,⟨⟨(R Z484 u26 26),(R Z4700 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1317,(R (R Z5336 u26 26) u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),Z6880,(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,⟨Z3596,(R (R Z7527 u34 34) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z660 79),(R Z4819 u26 26),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),(R (R Z5568 u26 26) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2668 u36 36),Z7002,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3813,(R Z7649 u34 34),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R Z7698 u94 94),(R u1 Z14 1)⟩,⟨(R u15 Z731 15),(R Z4905 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),(R (R Z5702 u112 112) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2756 38),(R Z7058 u34 34),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4130 u78 78),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z967,(R Z5075 u78 78),Z967,Z967⟩,⟨Z2007,(R Z6411 u34 34),Z2007,Z2007⟩,⟨Z3086,Z7195,Z3086,Z3086⟩⟩,⟨⟨Z366,(R Z4368 u126 126),Z366,Z366⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5235 u20 20),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2187,(R Z6754 u34 34),Z2187,Z2187⟩,⟨Z3460,(R (R Z7442 u94 94) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),Z4746,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1363,(R Z5405 u120 120),Z1363,Z1363⟩,⟨(R u49 Z2524 49),(R Z6915 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R Z7563 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3946,(R Z7735 u34 34),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R (R Z4935 u20 20) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1854 100),(R (R Z5850 u120 120) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2862,(R Z7091 u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z233 65),(R Z4190 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,(R (R (R Z5113 u26 26) u78 78) u124 124),Z1023,Z1023⟩,⟨Z2050,(R (R Z6563 u34 34) u118 118),Z2050,Z2050⟩,⟨Z3196,(R Z7241 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R Z403 u88 88),Z4448,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z5290 u20 20) u124 124),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2319,Z6811,Z2319,Z2319⟩,⟨Z3517,(R Z7484 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R Z587 u44 44),(R Z4772 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1425 96),(R (R Z5430 u26 26) u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2541,(R Z6955 u88 88),Z2541,Z2541⟩,⟨Z3719,(R (R Z7595 u34 34) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4024,(R (R Z7757 u34 34) u118 118),Z88⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4971 u26 26),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u38 Z1881 38),(R Z6023 u118 118),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u49 Z2929 49),Z7114,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4259 u26 26),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1064,(R (R (R Z5190 u78 78) u120 120) u124 124),Z1064,Z1064⟩,⟨Z2116,Z6663,Z2116,Z2116⟩,⟨Z3321,(R Z7290 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z449 65),(R Z4640 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1267,Z5315,Z1267,Z1267⟩,⟨(R u38 Z2357 38),(R Z6844 u34 34),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3557,(R (R (R Z7512 u34 34) u88 88) u94 94),Z3557,Z3557⟩⟩,⟨⟨Z612,(R Z4797 u124 124),Z612,Z612⟩,⟨Z1471,(R (R Z5517 u26 26) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2596 49),(R Z6988 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3769,(R Z7628 u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z152,Z4072,(R Z7817 u118 118),Z152⟩,⟨Z917,(R Z5047 u112 112),Z917,Z917⟩,⟨(R u38 Z1932 38),Z6167,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3001,(R (R Z7135 u34 34) u118 118),Z3001,Z3001⟩⟩,⟨⟨(R u79 Z328 79),(R Z4311 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1084,(R Z5210 u20 20),Z1084,Z1084⟩,⟨(R u108 Z2166 108),Z6723,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3375,Z7380,Z3375,Z3375⟩⟩,⟨⟨Z499,(R (R Z4718 u112 112) u126 126),Z499,Z499⟩,⟨Z1324,Z5340,Z1324,Z1324⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126),(R Z6887 u88 88),(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126)⟩,⟨Z3603,(R Z7532 u88 88),Z3603,Z3603⟩⟩,⟨⟨Z679,(R (R Z4825 u26 26) u126 126),Z679,Z679⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5578 u26 26) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7013,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3827,Z7669,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R (R Z7710 u94 94) u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z738 15),(R (R Z4918 u78 78) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1798 100),(R Z5819 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u38 Z2769 38),(R Z7072 u34 34),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4136 u26 26) u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1000,(R (R Z5087 u78 78) u126 126),Z1000,Z1000⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6507 u94 94),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u63 Z3125 63),(R (R Z7205 u34 34) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z375,(R Z4376 u26 26),Z375,Z375⟩,⟨Z1130,(R (R Z5243 u20 20) u112 112),Z1130,Z1130⟩,⟨(R Z2214 u44 44),Z6786,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3467,(R Z7447 u34 34),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z550 79),(R Z4750 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1375,(R (R Z5412 u112 112) u120 120),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z6935 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3689,Z7577,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3976,(R Z7740 u34 34),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4940,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5864 u112 112) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2875,(R Z7096 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z247,(R (R Z4197 u20 20) u26 26),Z247,Z247⟩,⟨Z1039,(R (R Z5137 u78 78) u126 126),Z1039,Z1039⟩,⟨Z2083,Z6587,Z2083,Z2083⟩,⟨(R Z3201 u64 64),(R Z7250 u34 34),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4468 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,(R (R Z5299 u20 20) u112 112),Z1198,Z1198⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6816 u118 118),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3524,(R (R Z7491 u34 34) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4782 u20 20) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1432 96),(R Z5451 u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u49 Z2546 49),(R Z6961 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3733,Z7601,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4040 u120 120),(R Z7765 u34 34),(R u1 Z92 1)⟩,⟨Z901,(R (R Z4977 u26 26) u124 124),Z901,Z901⟩,⟨Z1891,(R Z6061 u34 34),Z1891,Z1891⟩,⟨(R u113 Z2958 113),(R Z7119 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4264,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1071,(R Z5195 u20 20),Z1071,Z1071⟩,⟨Z2133,(R Z6693 u118 118),Z2133,Z2133⟩,⟨Z3325,(R Z7316 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4664 u120 120),Z459,Z459⟩,⟨Z1277,(R Z5325 u124 124),Z1277,Z1277⟩,⟨Z2361,Z6862,Z2361,Z2361⟩,⟨Z3572,(R (R Z7518 u88 88) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z622 15),Z4801,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5525 u26 26),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u49 Z2610 49),(R Z6992 u34 34),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3793,(R Z7636 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4095,Z7827,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R (R Z5057 u20 20) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1939 38),Z6207,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z3014 u124 124) u126 126),Z7148,(R (R Z3014 u124 124) u126 126),(R (R Z3014 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4315 u26 26),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1088,(R (R Z5220 u20 20) u124 124),Z1088,Z1088⟩,⟨Z2170,Z6728,Z2170,Z2170⟩,⟨Z3399,(R (R Z7401 u34 34) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4728 u120 120) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1334,(R Z5351 u126 126),Z1334,Z1334⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6891 u34 34),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3642,(R Z7539 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z690,(R Z4848 u126 126),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5583 u26 26) u112 112) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2695 u120 120) u124 124),(R Z7020 u118 118),(R (R Z2695 u120 120) u124 124),(R (R Z2695 u120 120) u124 124)⟩,⟨Z3832,Z7682,Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R (R Z7689 u34 34) u94 94),(R u1 Z4 1)⟩,⟨Z695,(R Z4890 u112 112),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5634 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z7033,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z175,(R Z4112 u120 120),Z7837,Z175⟩,⟨Z952,(R (R Z5066 u20 20) u78 78),Z952,Z952⟩,⟨(R u38 Z1948 38),(R (R Z6363 u34 34) u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z3023 63),Z7167,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4324,Z353,Z353⟩,⟨Z1093,(R (R Z5228 u20 20) u26 26),Z1093,Z1093⟩,⟨(R u108 Z2176 108),Z6736,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3434,(R (R Z7409 u88 88) u118 118),Z3434,Z3434⟩⟩,⟨⟨Z512,Z4735,Z512,Z512⟩,⟨(R Z1340 u94 94),(R Z5393 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6902,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3651,(R Z7548 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7727 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4924 u20 20),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5836 u120 120) u126 126),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2814 63),Z7078,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4164 u78 78),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1011,(R (R Z5098 u78 78) u112 112),Z1011,Z1011⟩,⟨(R u38 Z2034 38),(R Z6541 u34 34),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3138 63),(R (R Z7213 u88 88) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z380,(R (R Z4408 u26 26) u112 112),Z380,Z380⟩,⟨Z1153,(R Z5253 u20 20),Z1153,Z1153⟩,⟨(R u108 Z2272 108),(R (R Z6796 u34 34) u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3495,Z7457,Z3495,Z3495⟩⟩,⟨⟨Z562,(R (R Z4764 u78 78) u112 112),Z562,Z562⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5417 u124 124) u126 126),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u113 Z2534 113),(R Z6946 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3697,(R Z7587 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R Z7748 u34 34),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4950 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1863 100),Z5955,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2885 u64 64),Z7103,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z261,(R Z4224 u20 20),Z261,Z261⟩,⟨Z1049,(R (R Z5177 u78 78) u126 126),Z1049,Z1049⟩,⟨Z2105,Z6627,Z2105,Z2105⟩,⟨(R u63 Z3242 63),(R Z7256 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4500 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,(R (R (R Z5308 u20 20) u112 112) u124 124),Z1235,Z1235⟩,⟨Z2348,(R Z6835 u94 94),Z2348,Z2348⟩,⟨Z3542,(R Z7500 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z602,Z4787,Z602,Z602⟩,⟨Z1453,(R Z5493 u126 126),Z1453,Z1453⟩,⟨(R u113 Z2571 113),(R Z6972 u34 34),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3760,Z7612,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4053 u20 20),Z7779,(R u65 Z127 65)⟩,⟨Z907,(R Z5032 u112 112),Z907,Z907⟩,⟨(R Z1919 u102 102),Z6091,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2976,(R (R Z7126 u94 94) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z308 15),(R Z4298 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1077,(R Z5203 u20 20),Z1077,Z1077⟩,⟨Z2143,(R Z6711 u118 118),Z2143,Z2143⟩,⟨Z3341,(R Z7349 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R Z480 u26 26),(R Z4692 u126 126),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1286,(R Z5333 u26 26),Z1286,Z1286⟩,⟨(R u38 Z2366 38),Z6873,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3589,(R (R Z7523 u34 34) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z657 79),(R Z4812 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R Z5562 u26 26) u112 112),Z1520,Z1520⟩,⟨Z2647,(R Z6998 u34 34),Z2647,Z2647⟩,⟨Z3800,(R Z7644 u34 34),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R (R Z7694 u34 34) u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R (R Z4901 u120 120) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R (R Z5652 u124 124) u126 126),Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z7041,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4123 u20 20) u78 78),Z7850,(R u100 Z180 100)⟩,⟨Z964,(R (R (R Z5072 u20 20) u78 78) u126 126),Z964,Z964⟩,⟨Z2001,(R (R Z6393 u88 88) u118 118),Z2001,Z2001⟩,⟨(R u63 Z3037 63),(R Z7172 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z359,(R Z4362 u124 124),Z359,Z359⟩,⟨Z1102,(R (R (R Z5232 u20 20) u26 26) u120 120),Z1102,Z1102⟩,⟨Z2180,Z6744,Z2180,Z2180⟩,⟨Z3455,(R (R Z7434 u34 34) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z519 15),Z4739,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1355,(R Z5400 u120 120),Z1355,Z1355⟩,⟨(R u49 Z2514 49),Z6908,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3672,(R (R Z7555 u88 88) u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3902 u78 78),(R (R Z7732 u94 94) u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z759 15),(R Z4932 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1850 100),(R (R Z5847 u112 112) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2823 63),(R (R Z7085 u34 34) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4180 u78 78) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1019 u88 88),(R (R Z5108 u26 26) u78 78),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u38 Z2044 38),(R Z6557 u34 34),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3186,Z7226,Z3186,Z3186⟩⟩,⟨⟨Z394,(R (R Z4420 u26 26) u126 126),Z394,Z394⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5257 u20 20) u126 126),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2295,(R Z6805 u88 88),Z2295,Z2295⟩,⟨Z3501,Z7473,Z3501,Z3501⟩⟩,⟨⟨Z573,(R Z4769 u20 20),Z573,Z573⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5427 u26 26) u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2538 113),(R Z6950 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3706,(R Z7591 u34 34),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R Z7753 u34 34),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4963 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1873 38),Z5995,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2920 49),(R Z7108 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z4254,Z268,Z268⟩,⟨Z1057,(R (R (R Z5187 u78 78) u112 112) u120 120),Z1057,Z1057⟩,⟨Z2110,(R Z6647 u118 118),Z2110,Z2110⟩,⟨Z3318,Z7287,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z441 65),(R Z4512 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1262,(R (R (R Z5312 u20 20) u124 124) u126 126),Z1262,Z1262⟩,⟨(R u38 Z2353 38),(R Z6840 u34 34),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3551,(R Z7508 u88 88),Z3551,Z3551⟩⟩,⟨⟨Z608,Z4794,Z608,Z608⟩,⟨Z1466,(R Z5509 u26 26),Z1466,Z1466⟩,⟨(R Z2593 u118 118),(R (R Z6982 u34 34) u94 94),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3764,Z7620,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z139,(R Z4066 u26 26),Z7799,Z139⟩,⟨Z913,(R Z5039 u120 120),Z913,Z913⟩,⟨(R u38 Z1926 38),Z6143,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2989 u26 26),(R Z7131 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4305 u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1081,(R (R Z5207 u20 20) u126 126),Z1081,Z1081⟩,⟨(R u108 Z2163 108),(R Z6720 u94 94),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3355,(R (R Z7360 u34 34) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R Z485 u26 26),(R Z4704 u124 124),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1318,(R (R Z5337 u26 26) u120 120),Z1318,Z1318⟩,⟨(R (R (R Z2396 u78 78) u102 102) u112 112),(R Z6881 u118 118),(R (R (R Z2396 u78 78) u102 102) u112 112),(R (R (R Z2396 u78 78) u102 102) u112 112)⟩,⟨Z3598,(R (R Z7528 u34 34) u88 88),Z3598,Z3598⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4822 u26 26) u112 112),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R Z5569 u26 26) u120 120),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R Z2669 u20 20),Z7005,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3814,(R (R Z7650 u34 34) u118 118),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7701 u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),(R Z4906 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R (R Z5704 u112 112) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,(R Z7068 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u100 Z187 100),(R Z4131 u78 78),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z969,(R (R Z5084 u78 78) u112 112),Z969,Z969⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6455 u34 34),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7199,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z369,(R Z4371 u26 26),Z369,Z369⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z5239 u20 20),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨Z3463,(R Z7444 u34 34),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z539 79),(R Z4747 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1364,(R Z5407 u126 126),Z1364,Z1364⟩,⟨(R u113 Z2525 113),(R Z6922 u34 34),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3682,(R (R Z7564 u88 88) u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3950,(R Z7737 u34 34),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R (R Z4936 u20 20) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5851 u120 120) u126 126),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2866,(R Z7092 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z237 65),(R Z4191 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1025,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1025,Z1025⟩,⟨(R Z2055 u36 36),(R Z6567 u34 34),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3197,(R Z7244 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z404 u88 88),Z4452,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1185,(R (R Z5294 u20 20) u112 112),Z1185,Z1185⟩,⟨Z2326,Z6812,Z2326,Z2326⟩,⟨Z3519,(R Z7486 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R Z588 u44 44),(R Z4779 u20 20),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1426 96),Z5436,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u49 Z2542 49),(R Z6956 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3721,(R Z7596 u34 34),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4028,(R Z7758 u34 34),(R u1 Z89 1)⟩,⟨(R Z887 u20 20),(R Z4972 u26 26),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z6025,Z1885,Z1885⟩,⟨(R u49 Z2932 49),Z7115,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4261,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1065,(R (R (R Z5191 u78 78) u120 120) u126 126),Z1065,Z1065⟩,⟨Z2122,(R Z6667 u118 118),Z2122,Z2122⟩,⟨Z3322,(R (R Z7309 u88 88) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z450 65),(R Z4648 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1268,Z5320,Z1268,Z1268⟩,⟨Z2358,(R Z6845 u34 34),Z2358,Z2358⟩,⟨Z3559,(R (R Z7513 u88 88) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z618,(R Z4798 u126 126),Z618,Z618⟩,⟨Z1490,(R (R Z5518 u26 26) u120 120),Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z6989 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3771,(R Z7630 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4076,Z7819,(R Z162 u20 20)⟩,⟨Z934,(R (R Z5051 u112 112) u120 120),Z934,Z934⟩,⟨(R u38 Z1933 38),(R Z6179 u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3011,(R Z7136 u34 34),Z3011,Z3011⟩⟩,⟨⟨(R u79 Z331 79),(R Z4312 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1085,(R Z5215 u20 20),Z1085,Z1085⟩,⟨Z2167,Z6724,Z2167,Z2167⟩,⟨Z3378,(R Z7381 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z501,(R (R Z4720 u112 112) u126 126),Z501,Z501⟩,⟨Z1328,(R Z5348 u112 112),Z1328,Z1328⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6888,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3604,(R Z7533 u88 88),Z3604,Z3604⟩⟩,⟨⟨Z683,Z4832,Z683,Z683⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R Z5579 u26 26) u124 124),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R (R Z2673 u20 20) u36 36),Z7016,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3829,Z7670,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7714 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),(R (R Z4920 u78 78) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),(R Z5824 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u38 Z2773 38),Z7073,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4138 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1004,(R (R Z5088 u26 26) u78 78),Z1004,Z1004⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6511 u94 94),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u63 Z3126 63),(R Z7207 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z376,(R Z4392 u26 26),Z376,Z376⟩,⟨Z1132,(R (R Z5244 u20 20) u120 120),Z1132,Z1132⟩,⟨(R u108 Z2217 108),Z6789,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3488,(R Z7449 u34 34),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4751 u20 20) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R (R Z5413 u112 112) u124 124),Z1381,Z1381⟩,⟨(R u113 Z2529 113),(R Z6936 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3690,(R (R Z7578 u34 34) u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u78 78),(R Z7741 u34 34),(R u1 Z43 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4944,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5865 u112 112) u126 126),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2878,(R Z7097 u34 34),Z2878,Z2878⟩⟩,⟨⟨Z249,(R (R Z4199 u20 20) u26 26),Z249,Z249⟩,⟨Z1044,(R (R Z5168 u78 78) u112 112),Z1044,Z1044⟩,⟨Z2084,Z6591,Z2084,Z2084⟩,⟨(R Z3203 u64 64),(R Z7251 u34 34),(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R u1 Z411 1),Z4484,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5300 u20 20) u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2343 u111 111),Z6817,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3525,(R Z7494 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z593,(R (R Z4783 u20 20) u126 126),Z593,Z593⟩,⟨(R u96 Z1437 96),(R Z5485 u120 120),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u49 Z2548 49),Z6964,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3735,Z7604,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4044 u124 124),(R (R Z7766 u34 34) u118 118),(R u1 Z104 1)⟩,⟨Z902,(R (R Z4978 u26 26) u126 126),Z902,Z902⟩,⟨Z1897,(R Z6063 u34 34),Z1897,Z1897⟩,⟨(R (R Z2961 u123 123) u125 125),(R Z7120 u94 94),(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4268,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1072,(R Z5196 u20 20),Z1072,Z1072⟩,⟨Z2134,(R Z6695 u118 118),Z2134,Z2134⟩,⟨Z3326,(R (R Z7318 u88 88) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z460,(R Z4668 u124 124),Z460,Z460⟩,⟨Z1280,(R Z5326 u126 126),Z1280,Z1280⟩,⟨(R u38 Z2362 38),Z6865,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3575,(R (R Z7519 u88 88) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z630 15),Z4806,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5528 u26 26) u112 112),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u113 Z2623 113),(R Z6993 u34 34),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3794,(R Z7639 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4098,(R Z7828 u118 118),(R (R Z166 u20 20) u36 36)⟩,⟨Z948,(R (R Z5058 u20 20) u78 78),Z948,Z948⟩,⟨(R u38 Z1940 38),Z6223,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3015 u124 124),Z7154,(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4316 u26 26),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1089,(R (R Z5221 u20 20) u126 126),Z1089,Z1089⟩,⟨Z2171,(R Z6729 u118 118),Z2171,Z2171⟩,⟨Z3412,(R Z7402 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4730 u124 124) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1335 u94 94),(R Z5359 u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6892,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3644,(R Z7542 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z691,(R Z4879 u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5584 u26 26) u120 120) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z7021,Z2700,Z2700⟩,⟨Z3842,(R Z7683 u118 118),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3849,(R (R Z7690 u34 34) u94 94),(R u1 Z5 1)⟩,⟨Z696,(R (R Z4898 u112 112) u120 120),Z696,Z696⟩,⟨(R Z1763 u102 102),(R Z5635 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2713 49),(R Z7034 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4116 u124 124),(R Z7840 u118 118),(R u100 Z177 100)⟩,⟨Z960,(R (R (R Z5069 u20 20) u78 78) u112 112),Z960,Z960⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z6373 u88 88),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R u63 Z3024 63),(R Z7168 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,Z4344,Z354,Z354⟩,⟨Z1094,(R (R Z5229 u20 20) u26 26),Z1094,Z1094⟩,⟨(R u108 Z2177 108),(R Z6737 u94 94),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3437,(R Z7413 u34 34),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z513 15),Z4736,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1341,(R Z5394 u120 120),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R Z6903 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3661,(R Z7549 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R (R Z7728 u94 94) u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4925 u20 20),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1847 100),(R (R Z5837 u124 124) u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2815 63),Z7079,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4168 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1012,(R (R Z5099 u78 78) u120 120),Z1012,Z1012⟩,⟨Z2038,(R Z6543 u34 34),Z2038,Z2038⟩,⟨(R u63 Z3140 63),Z7219,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z383,(R (R Z4410 u26 26) u120 120),Z383,Z383⟩,⟨Z1154,(R (R Z5254 u20 20) u112 112),Z1154,Z1154⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6799 u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3496,Z7470,Z3496,Z3496⟩⟩,⟨⟨Z565,(R (R Z4765 u78 78) u120 120),Z565,Z565⟩,⟨Z1394,(R Z5418 u26 26),Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z6947 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3699,(R Z7588 u34 34),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3994 u26 26),(R Z7750 u34 34),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4951 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5963,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2912,Z7104,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z262 38),(R Z4236 u20 20),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1051,(R (R Z5181 u78 78) u124 124),Z1051,Z1051⟩,⟨Z2107,Z6631,Z2107,Z2107⟩,⟨(R u63 Z3245 63),Z7274,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4504 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1248,(R (R (R Z5309 u20 20) u112 112) u126 126),Z1248,Z1248⟩,⟨(R u38 Z2350 38),(R Z6836 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3545,(R (R Z7501 u88 88) u94 94),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z604 108),Z4791,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1454,(R (R Z5503 u112 112) u120 120),Z1454,Z1454⟩,⟨(R u113 Z2575 113),Z6975,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3761,Z7614,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4055 u20 20),Z7781,(R u65 Z128 65)⟩,⟨Z908,(R Z5033 u120 120),Z908,Z908⟩,⟨(R Z1920 u102 102),(R Z6095 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2977,(R Z7128 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),(R Z4300 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1078,(R (R Z5204 u20 20) u112 112),Z1078,Z1078⟩,⟨Z2146,Z6713,Z2146,Z2146⟩,⟨Z3351,(R Z7354 u34 34),Z3351,Z3351⟩⟩,⟨⟨(R Z482 u26 26),(R Z4694 u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1287,(R Z5334 u26 26),Z1287,Z1287⟩,⟨Z2367,Z6878,Z2367,Z2367⟩,⟨Z3593,(R (R Z7524 u34 34) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z658 79),(R Z4813 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5563 u26 26) u120 120),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2652,(R (R Z6999 u34 34) u118 118),Z2652,Z2652⟩,⟨Z3810,(R Z7645 u34 34),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R (R (R Z7695 u34 34) u94 94) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R (R Z4902 u120 120) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R Z5690 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2750 u118 118) u119 119) u125 125),(R Z7043 u34 34),(R (R (R Z2750 u118 118) u119 119) u125 125),(R (R (R Z2750 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4124 u20 20) u78 78),(R Z7851 u118 118),(R u100 Z183 100)⟩,⟨Z965,(R Z5073 u78 78),Z965,Z965⟩,⟨Z2002,(R (R Z6395 u88 88) u118 118),Z2002,Z2002⟩,⟨Z3073,(R Z7188 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z360,(R Z4364 u124 124),Z360,Z360⟩,⟨Z1108,(R (R (R Z5233 u20 20) u26 26) u124 124),Z1108,Z1108⟩,⟨Z2181,(R Z6746 u118 118),Z2181,Z2181⟩,⟨Z3456,(R Z7437 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z524 15),Z4744,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1356,(R Z5402 u126 126),Z1356,Z1356⟩,⟨(R u49 Z2515 49),Z6910,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3675,(R Z7561 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3914,(R Z7733 u34 34),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R Z4933 u20 20) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5848 u112 112) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2826 63),(R Z7086 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4184 u78 78) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5111 u26 26) u78 78) u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2045 38),(R Z6559 u34 34),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3194,(R Z7227 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z400 u88 88),Z4424,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z5288 u20 20) u112 112),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2300,(R Z6807 u94 94),Z2300,Z2300⟩,⟨Z3503,(R Z7477 u118 118),Z3503,Z3503⟩⟩,⟨⟨Z576,(R (R Z4770 u20 20) u26 26),Z576,Z576⟩,⟨(R u96 Z1421 96),(R (R Z5428 u26 26) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u113 Z2539 113),(R Z6951 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3710,(R Z7593 u34 34),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R Z7755 u34 34),(R u65 Z70 65)⟩,⟨Z864,(R Z4965 u126 126),Z864,Z864⟩,⟨(R u38 Z1874 38),Z6003,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2921 49),Z7109,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z276,(R Z4257 u26 26),Z276,Z276⟩,⟨Z1058,(R (R (R Z5188 u78 78) u112 112) u124 124),Z1058,Z1058⟩,⟨Z2112,Z6651,Z2112,Z2112⟩,⟨Z3319,(R Z7288 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z446 65),Z4624,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1264,(R Z5313 u26 26),Z1264,Z1264⟩,⟨Z2355,(R Z6841 u34 34),Z2355,Z2355⟩,⟨Z3553,(R (R Z7510 u88 88) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u108 Z610 108),(R Z4795 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1467,(R Z5514 u26 26),Z1467,Z1467⟩,⟨Z2594,(R Z6984 u94 94),Z2594,Z2594⟩,⟨Z3765,(R Z7621 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z141,(R Z4067 u26 26),Z7800,Z141⟩,⟨Z914,(R Z5040 u124 124),Z914,Z914⟩,⟨(R u38 Z1927 38),Z6159,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2990 u26 26),(R Z7133 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4307 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1082,(R (R Z5208 u20 20) u26 26),Z1082,Z1082⟩,⟨(R u108 Z2164 108),(R Z6721 u34 34),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3357,Z7363,Z3357,Z3357⟩⟩,⟨⟨Z488,(R Z4708 u126 126),Z488,Z488⟩,⟨Z1322,(R (R Z5338 u26 26) u124 124),Z1322,Z1322⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),(R Z6883 u118 118),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126)⟩,⟨Z3601,(R (R (R Z7529 u34 34) u88 88) u118 118),Z3601,Z3601⟩⟩,⟨⟨Z676,(R (R Z4823 u26 26) u120 120),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5571 u26 26) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7006,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3823,(R Z7651 u34 34),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R (R Z7703 u94 94) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R (R Z4907 u26 26) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,(R (R Z5705 u120 120) u124 124),Z1791,Z1791⟩,⟨(R u38 Z2767 38),Z7069,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z188,(R Z4132 u78 78),Z188,Z188⟩,⟨Z998,(R (R Z5085 u78 78) u120 120),Z998,Z998⟩,⟨(R Z2025 u111 111),(R (R Z6495 u34 34) u94 94),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3094 u44 44) u64 64),(R Z7200 u118 118),(R (R Z3094 u44 44) u64 64),(R (R Z3094 u44 44) u64 64)⟩⟩,⟨⟨Z370,(R Z4372 u26 26),Z370,Z370⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5240 u20 20),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2203,(R Z6782 u94 94),Z2203,Z2203⟩,⟨Z3464,(R Z7445 u34 34),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z543 79),(R Z4748 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1366,(R Z5409 u120 120),Z1366,Z1366⟩,⟨(R u113 Z2526 113),(R Z6932 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3684,(R Z7565 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3966 u124 124),(R Z7738 u34 34),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4937,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1856 100),(R Z5853 u112 112),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2871,(R (R Z7093 u88 88) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),(R Z4192 u20 20),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1032,(R (R Z5125 u78 78) u124 124),Z1032,Z1032⟩,⟨(R u100 Z2063 100),Z6571,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z3198 u64 64),(R (R Z7246 u94 94) u118 118),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4456 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1186,(R (R Z5295 u20 20) u120 120),Z1186,Z1186⟩,⟨Z2330,Z6814,Z2330,Z2330⟩,⟨Z3521,(R Z7488 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4780 u20 20) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1428,(R Z5440 u120 120),Z1428,Z1428⟩,⟨(R u49 Z2543 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3722,Z7597,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R Z7763 u34 34),(R u1 Z90 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4975 u26 26) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1886,Z6027,Z1886,Z1886⟩,⟨(R u113 Z2946 113),(R Z7116 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4262,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1069,(R Z5193 u20 20),Z1069,Z1069⟩,⟨Z2130,Z6671,Z2130,Z2130⟩,⟨Z3323,(R (R Z7310 u34 34) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z452 65),Z4656,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1273,(R Z5323 u112 112),Z1273,Z1273⟩,⟨(R u38 Z2359 38),(R (R Z6846 u34 34) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3560,(R (R Z7514 u88 88) u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z620 15),(R Z4799 u26 26),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5519 u26 26) u124 124),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),(R (R Z6990 u94 94) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3773,Z7631,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4092,Z7820,(R Z163 u36 36)⟩,⟨(R Z938 u20 20),(R (R Z5053 u112 112) u126 126),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1934 38),(R Z6195 u34 34),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z3012 u124 124) u126 126),Z7141,(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4313 u26 26),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1086,(R (R Z5218 u20 20) u112 112),Z1086,Z1086⟩,⟨Z2168,Z6725,Z2168,Z2168⟩,⟨Z3395,(R Z7399 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z505,(R (R Z4724 u120 120) u124 124),Z505,Z505⟩,⟨Z1329,(R Z5349 u120 120),Z1329,Z1329⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6889,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3613,(R Z7536 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z688,(R Z4835 u120 120),Z688,Z688⟩,⟨Z1659,(R (R (R Z5581 u26 26) u112 112) u120 120),Z1659,Z1659⟩,⟨(R u100 Z2683 100),Z7018,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3830,(R Z7671 u118 118),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7715 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R Z4921 u20 20),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),(R (R Z5832 u112 112) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2775,Z7074,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z201 1),(R Z4140 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1005,(R Z5089 u78 78),Z1005,Z1005⟩,⟨Z2030,(R Z6535 u34 34),Z2030,Z2030⟩,⟨(R u63 Z3127 63),(R Z7208 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z377,(R Z4400 u26 26),Z377,Z377⟩,⟨Z1133,(R (R Z5245 u20 20) u124 124),Z1133,Z1133⟩,⟨(R u108 Z2219 108),(R Z6791 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3489,(R Z7450 u34 34),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z555 79),(R Z4752 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z5414 u112 112) u126 126),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u113 Z2530 113),Z6939,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3691,(R Z7581 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3982 u20 20),(R Z7744 u34 34),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4945,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1860 100),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2880 u64 64),Z7099,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4201 u20 20),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1045,(R Z5173 u78 78),Z1045,Z1045⟩,⟨Z2095,(R Z6595 u118 118),Z2095,Z2095⟩,⟨(R u63 Z3237 63),(R Z7253 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4488,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5301 u20 20) u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6818 u94 94),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3531,(R Z7497 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u108 Z595 108),Z4784,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1444 u124 124),(R Z5490 u112 112),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u49 Z2550 49),Z6968,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3756,Z7605,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4046 u126 126),(R Z7767 u34 34),(R u65 Z115 65)⟩,⟨Z903,Z4984,Z903,Z903⟩,⟨Z1911,Z6067,Z1911,Z1911⟩,⟨Z2965,(R Z7121 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z300,Z4284,Z300,Z300⟩,⟨Z1074,(R Z5200 u20 20),Z1074,Z1074⟩,⟨Z2135,Z6699,Z2135,Z2135⟩,⟨Z3327,(R Z7322 u34 34),Z3327,Z3327⟩⟩,⟨⟨Z463,(R Z4672 u126 126),Z463,Z463⟩,⟨Z1282,(R Z5327 u26 26),Z1282,Z1282⟩,⟨(R u38 Z2363 38),Z6866,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3578,(R (R (R Z7520 u88 88) u94 94) u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z632 15),(R Z4809 u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5529 u26 26) u120 120),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u113 Z2624 113),(R Z6994 u34 34),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3795,(R (R Z7641 u94 94) u118 118),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4100,Z7829,(R (R Z167 u20 20) u36 36)⟩,⟨Z949,(R (R (R Z5059 u20 20) u26 26) u78 78),Z949,Z949⟩,⟨(R u38 Z1944 38),(R Z6227 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3016 u126 126),Z7155,(R Z3016 u126 126),(R Z3016 u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4318,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1090,(R (R Z5222 u20 20) u26 26),Z1090,Z1090⟩,⟨(R u108 Z2173 108),Z6730,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3413,(R Z7404 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z509,(R (R Z4732 u124 124) u126 126),Z509,Z509⟩,⟨(R Z1336 u94 94),(R Z5360 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2476 u44 44),Z6893,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3645,(R Z7543 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z692,(R Z4880 u120 120),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5585 u26 26) u120 120) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z7024,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3843,Z7684,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R (R Z7691 u34 34) u94 94),(R u1 Z6 1)⟩,⟨Z697,(R (R Z4899 u112 112) u124 124),Z697,Z697⟩,⟨Z1765,(R Z5643 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2717 49),Z7035,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z178,(R Z4118 u126 126),(R Z7842 u118 118),Z178⟩,⟨Z961,(R (R (R Z5070 u20 20) u78 78) u120 120),Z961,Z961⟩,⟨Z1977,(R Z6387 u88 88),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z7170 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z356,Z4348,Z356,Z356⟩,⟨Z1095,(R (R Z5230 u20 20) u26 26),Z1095,Z1095⟩,⟨(R u108 Z2178 108),(R Z6738 u34 34),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3451,Z7422,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z517 15),(R Z4737 u26 26),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1343,(R Z5395 u124 124),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R Z6906 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3666,(R (R Z7550 u88 88) u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R (R Z7730 u94 94) u118 118),(R u65 Z29 65)⟩,⟨(R u79 Z751 79),(R Z4929 u20 20),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1848 100),(R Z5839 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2820 63),(R Z7082 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1016,(R (R Z5100 u78 78) u124 124),Z1016,Z1016⟩,⟨Z2039,(R Z6547 u34 34),Z2039,Z2039⟩,⟨Z3182,Z7220,Z3182,Z3182⟩⟩,⟨⟨Z390,(R (R Z4411 u26 26) u120 120),Z390,Z390⟩,⟨Z1155,(R (R Z5255 u20 20) u120 120),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6802 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3498,Z7471,Z3498,Z3498⟩⟩,⟨⟨Z567,(R (R Z4767 u78 78) u126 126),Z567,Z567⟩,⟨Z1404,(R Z5419 u26 26),Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R (R Z6948 u88 88) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3703,(R Z7589 u34 34),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3995 u26 26),(R Z7751 u34 34),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4952 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1867 100),(R Z5975 u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2914 49),Z7106,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4240 u20 20) u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1052,(R (R Z5183 u78 78) u112 112),Z1052,Z1052⟩,⟨Z2108,Z6639,Z2108,Z2108⟩,⟨(R (R u63 Z3247 63) u64 64),Z7275,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4508 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z5310 u20 20) u120 120) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2351,(R (R Z6837 u94 94) u118 118),Z2351,Z2351⟩,⟨Z3546,(R (R Z7502 u34 34) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u108 Z606 108),Z4792,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1455,(R (R Z5506 u120 120) u124 124),Z1455,Z1455⟩,⟨(R u113 Z2576 113),Z6979,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3762,Z7615,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R Z7792 u118 118),(R u65 Z129 65)⟩,⟨Z911,Z5037,Z911,Z911⟩,⟨(R Z1922 u102 102),Z6099,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2987 u26 26),(R Z7129 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4301 u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1079,(R (R Z5205 u20 20) u120 120),Z1079,Z1079⟩,⟨Z2155,Z6716,Z2155,Z2155⟩,⟨Z3352,(R Z7355 u34 34),Z3352,Z3352⟩⟩,⟨⟨(R Z483 u26 26),(R Z4696 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1316,(R Z5335 u26 26),Z1316,Z1316⟩,⟨(R u38 Z2368 38),(R Z6879 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3595,(R (R Z7525 u34 34) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z659 79),(R Z4814 u26 26),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1522 u26 26) u32 32),(R (R Z5564 u26 26) u124 124),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨Z2658,(R Z7000 u34 34),Z2658,Z2658⟩,⟨Z3811,(R Z7648 u34 34),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R (R Z7696 u34 34) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R (R Z4904 u20 20) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),(R Z5701 u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,Z7046,Z2755,Z2755⟩⟩,⟨⟨(R u100 Z185 100),(R Z4129 u78 78),(R Z7852 u118 118),(R u100 Z185 100)⟩,⟨Z966,(R (R Z5074 u26 26) u78 78),Z966,Z966⟩,⟨Z2004,(R Z6399 u88 88),Z2004,Z2004⟩,⟨Z3075,(R Z7191 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z365,(R Z4366 u126 126),Z365,Z365⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z5234 u20 20) u26 26) u126 126),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2182,Z6747,Z2182,Z2182⟩,⟨Z3458,(R Z7440 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z525 15),Z4745,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1362,(R Z5404 u112 112),Z1362,Z1362⟩,⟨(R u49 Z2518 49),Z6914,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3677,(R (R Z7562 u88 88) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,(R Z3918 u26 26),(R Z7734 u34 34),Z35⟩,⟨(R u15 Z762 15),(R (R Z4934 u20 20) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5849 u112 112) u126 126),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2860,(R Z7088 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4188 u78 78) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1022 u88 88),(R (R (R Z5112 u26 26) u78 78) u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u38 Z2046 38),(R (R Z6561 u34 34) u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3195,(R (R Z7238 u34 34) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z401,Z4440,Z401,Z401⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z5289 u20 20) u120 120),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2318,(R Z6808 u34 34),Z2318,Z2318⟩,⟨Z3505,Z7483,Z3505,Z3505⟩⟩,⟨⟨Z579,(R Z4771 u20 20),Z579,Z579⟩,⟨Z1422,(R (R Z5429 u26 26) u124 124),Z1422,Z1422⟩,⟨(R u113 Z2540 113),(R Z6952 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3716,(R Z7594 u34 34),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R Z7756 u34 34),(R u65 Z71 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4967 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u38 Z1879 38),Z6019,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2926 49),Z7111,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z285,(R Z4258 u26 26),Z285,Z285⟩,⟨Z1063,(R (R (R Z5189 u78 78) u112 112) u126 126),Z1063,Z1063⟩,⟨Z2115,Z6659,Z2115,Z2115⟩,⟨Z3320,Z7289,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R Z4636 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1265,Z5314,Z1265,Z1265⟩,⟨(R u38 Z2356 38),(R Z6842 u34 34),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3555,(R Z7511 u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u108 Z611 108),(R Z4796 u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1470,(R Z5515 u26 26),Z1470,Z1470⟩,⟨(R u49 Z2595 49),(R Z6985 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3767,Z7627,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z146,(R Z4068 u26 26),Z7812,Z146⟩,⟨Z915,(R Z5041 u126 126),Z915,Z915⟩,⟨(R u38 Z1928 38),(R Z6163 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2991 u26 26),(R Z7134 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4309 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1083,(R Z5209 u20 20),Z1083,Z1083⟩,⟨(R u108 Z2165 108),Z6722,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3359,Z7379,Z3359,Z3359⟩⟩,⟨⟨Z495,(R (R Z4712 u112 112) u120 120),Z495,Z495⟩,⟨Z1323,(R (R Z5339 u26 26) u126 126),Z1323,Z1323⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6886,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3602,(R (R Z7530 u34 34) u88 88),Z3602,Z3602⟩⟩,⟨⟨Z677,(R (R Z4824 u26 26) u124 124),Z677,Z677⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5577 u26 26) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z7008,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3826,Z7667,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7704 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z737 15),(R Z4914 u78 78),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1796 100),(R (R Z5706 u120 120) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2768,(R Z7071 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z194,(R (R Z4134 u26 26) u78 78),Z194,Z194⟩,⟨Z999,(R (R Z5086 u78 78) u124 124),Z999,Z999⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6503 u94 94),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R (R Z3096 u44 44) u64 64),(R (R Z7204 u88 88) u94 94),(R (R Z3096 u44 44) u64 64),(R (R Z3096 u44 44) u64 64)⟩⟩,⟨⟨Z372,(R Z4374 u26 26),Z372,Z372⟩,⟨Z1129,(R Z5241 u20 20),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z6783 u34 34),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3465,(R Z7446 u34 34),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z544 79),(R Z4749 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1369,(R Z5410 u124 124),Z1369,Z1369⟩,⟨(R u113 Z2527 113),Z6934,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3688,(R (R Z7566 u88 88) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3970 u126 126),(R (R Z7739 u34 34) u118 118),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),(R Z4938 u26 26),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u100 Z1857 100),(R (R Z5857 u112 112) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2872,(R Z7094 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z239 65),(R Z4194 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1037,(R (R Z5136 u78 78) u124 124),Z1037,Z1037⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6575,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R Z3200 u64 64),(R Z7249 u34 34),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z406,(R Z4466 u126 126),Z406,Z406⟩,⟨Z1192,(R (R Z5297 u20 20) u126 126),Z1192,Z1192⟩,⟨Z2339,Z6815,Z2339,Z2339⟩,⟨Z3522,(R Z7489 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4781 u20 20) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1431 96),Z5447,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u49 Z2545 49),(R Z6958 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3724,Z7598,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4036 u112 112),(R (R Z7764 u34 34) u118 118),(R u1 Z91 1)⟩,⟨(R Z889 u26 26),(R (R Z4976 u26 26) u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1887,Z6035,Z1887,Z1887⟩,⟨(R u113 Z2947 113),(R (R Z7118 u34 34) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4263,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1070,(R (R Z5194 u20 20) u26 26),Z1070,Z1070⟩,⟨Z2131,Z6691,Z2131,Z2131⟩,⟨Z3324,(R Z7313 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z455,(R Z4660 u112 112),Z455,Z455⟩,⟨Z1274,(R Z5324 u120 120),Z1274,Z1274⟩,⟨Z2360,(R Z6847 u34 34),Z2360,Z2360⟩,⟨Z3561,(R (R Z7515 u88 88) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z621 15),Z4800,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z5520 u26 26) u126 126),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u49 Z2609 49),(R Z6991 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3774,(R Z7632 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4093,Z7822,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R (R Z5055 u120 120) u126 126),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1938 38),Z6199,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z3013 u124 124) u126 126),Z7144,(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4314 u26 26),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1087,(R (R Z5219 u20 20) u120 120),Z1087,Z1087⟩,⟨Z2169,Z6727,Z2169,Z2169⟩,⟨Z3397,(R (R Z7400 u88 88) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4726 u120 120) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1330,(R Z5350 u124 124),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6890 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3620,(R (R Z7537 u88 88) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z689,(R Z4846 u120 120),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5582 u26 26) u112 112) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2689 100),Z7019,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3831,Z7672,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R (R Z7716 u94 94) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R Z4922 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R (R Z5833 u112 112) u124 124),Z1817,Z1817⟩,⟨(R u63 Z2808 63),Z7075,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4144 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1006,(R Z5090 u78 78),Z1006,Z1006⟩,⟨(R u38 Z2032 38),(R Z6537 u34 34),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3128 63),(R Z7211 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z378,(R Z4404 u26 26),Z378,Z378⟩,⟨Z1148,(R (R Z5246 u20 20) u126 126),Z1148,Z1148⟩,⟨(R (R Z2241 u111 111) u123 123),Z6792,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3491,(R (R Z7451 u34 34) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z556 79),(R Z4753 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z5415 u120 120) u124 124),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u113 Z2531 113),Z6943,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3694,(R Z7584 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3983 u20 20),(R Z7745 u34 34),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4948 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z5870 u112 112) u120 120) u126 126),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2883 u64 64),Z7100,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4203 u20 20),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1046,(R (R Z5174 u78 78) u112 112),Z1046,Z1046⟩,⟨Z2096,Z6599,Z2096,Z2096⟩,⟨(R u63 Z3238 63),(R Z7254 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4492,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1205 u20 20),(R (R Z5303 u20 20) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2345 u111 111) u125 125),(R (R Z6829 u34 34) u94 94),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3536,(R Z7498 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z599,(R Z4785 u26 26),Z599,Z599⟩,⟨Z1447,(R Z5491 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6970,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3758,Z7609,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4048 u126 126),(R (R Z7768 u34 34) u118 118),(R u65 Z117 65)⟩,⟨Z904,Z4995,Z904,Z904⟩,⟨Z1912,Z6075,Z1912,Z1912⟩,⟨Z2966,(R Z7124 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z302 15),Z4292,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1075,(R Z5201 u20 20),Z1075,Z1075⟩,⟨Z2136,(R Z6703 u118 118),Z2136,Z2136⟩,⟨Z3331,Z7331,Z3331,Z3331⟩⟩,⟨⟨Z470,Z4676,Z470,Z470⟩,⟨Z1283,(R Z5328 u26 26),Z1283,Z1283⟩,⟨Z2364,(R Z6867 u118 118),Z2364,Z2364⟩,⟨Z3579,(R (R Z7521 u88 88) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z634 15),(R Z4810 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R (R Z5530 u26 26) u124 124),Z1508,Z1508⟩,⟨(R u113 Z2636 113),(R Z6995 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3797,(R Z7642 u94 94),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z172,Z4104,Z7831,Z172⟩,⟨Z950,(R (R Z5060 u20 20) u78 78),Z950,Z950⟩,⟨(R u38 (R Z1946 u34 34) 38),Z6231,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R (R Z3017 u124 124) u126 126),(R Z7156 u118 118),(R (R Z3017 u124 124) u126 126),(R (R Z3017 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),Z4320,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1091,(R (R Z5223 u20 20) u26 26),Z1091,Z1091⟩,⟨(R u108 Z2174 108),Z6733,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3417,(R Z7407 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z510 u78 78),(R Z4733 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1337 u94 94),(R Z5361 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6894,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3647,(R (R Z7544 u88 88) u118 118),Z3647,Z3647⟩⟩,⟨⟨Z693,(R Z4886 u120 120),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5586 u26 26) u124 124) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z7031,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3845,(R Z7687 u118 118),Z3845,Z3845⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28053 ok28053)
