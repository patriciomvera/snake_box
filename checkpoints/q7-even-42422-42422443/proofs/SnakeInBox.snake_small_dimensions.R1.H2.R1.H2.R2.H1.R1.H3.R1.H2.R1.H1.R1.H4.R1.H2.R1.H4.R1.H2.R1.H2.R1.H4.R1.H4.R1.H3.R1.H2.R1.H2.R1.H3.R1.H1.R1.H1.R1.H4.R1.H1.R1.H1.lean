import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 120957419880486) (lf 57349)) (node (lf 2214830105) (lf 16643981379) (lf 2214830105) (lf 2214830105)) (node (lf 15637995657) (lf 105559559241768) (lf 15637995657) (lf 15637995657)) (node (lf 16175177957) (lf 1099000915765919782) (lf 16175177957) (lf 16175177957))) (node (node (lf 9740061023700435124228) (lf 3539279) (lf 120959567364166) (lf 9740061023700435124228)) (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 102266795671606) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724918087124272316500) (lf 1004418177973239864) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659219) (lf 3441021) (lf 9002956974950468698186) (lf 10134659219)) (node (lf 135802102669479) (lf 85772107743256) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441861204) (lf 1135012667535818816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 7231790284410349322248) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 10939105320) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 10469670940) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369543845) (lf 990866691188293640) (lf 15369543845) (lf 15369543845)) (node (lf 2023647) (lf 7748434233061047418900) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1138823) (lf 3457325) (lf 108863060230186) (lf 1138823)) (node (lf 864779649611399312) (lf 107214866645050) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15772377291) (lf 131948912312360) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 12819300408) (lf 16040943791) (lf 16040943791))) (node (node (lf 9814001136677396004875) (lf 3359067) (lf 129756465823826) (lf 9814001136677396004875)) (node (lf 59926403964965) (lf 927820693310341136) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262509879364) (lf 136352327729216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896983) (lf 1062972120760156228) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981044251920580612) (lf 10939924496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 819738698689380376) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600452128) (lf 981897974907617358) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727329235005) (lf 8117315064743311228936) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 131948912074792) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 927827291588378652) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 828743701672427540) (lf 15503777959) (lf 15503777959)) (node (lf 8657838145) (lf 8117513229723985657876) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 120958225186866) (lf 4630814725)) (node (lf 11074289796) (lf 963883583041880142) (lf 11074289796) (lf 11074289796)) (node (lf 61028331806791) (lf 864791188308672556) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153054011731837160) (lf 14094426194) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 3342691) (lf 8560136028093227171896) (lf 1171471)) (node (lf 131403384938639) (lf 131951059927056) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868569) (lf 136353804124246) (lf 16711868569) (lf 16711868569)) (node (lf 66528306077753) (lf 1004418179181199434) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 89620398538776) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487979) (lf 8855256894083166552088) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 1117010363385905238) (lf 1876131) (lf 1876131)) (node (lf 141304224653501) (lf 828737103596027912) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719763613) (lf 131954482479148) (lf 121508719763613) (lf 121508719763613)) (node (lf 614467) (lf 100059182366760) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 14966620196) (lf 16712016101) (lf 16712016101)) (node (lf 3178761) (lf 111061680865316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 111063291478076) (lf 4764917767)) (node (lf 1035927981531652258) (lf 138551552344148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 1135026961187029036) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 882810542271004722) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 9003002003250161090620) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 9298086833846011674640) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 927841584434233398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 1004423677276291154) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598996) (lf 878297595318222876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 981870486713860124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 860280996443275272) (lf 7047258149) (lf 7047258149)) (node (lf 1007727) (lf 7748380189865518874644) (lf 1007727) (lf 1007727))) (node (node (lf 86441664369572614215221262) (lf 12483584058) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 14362001448) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 1062939679261450276) (lf 16846250155) (lf 16846250155)) (node (lf 3277077) (lf 1044925280483409956) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 6936804525309719674918) (lf 548869)) (node (lf 2214797329) (lf 878304194132918326) (lf 2214797329) (lf 2214797329)) (node (lf 127556637982856) (lf 981897974504865832) (lf 127556637982856) (lf 127556637982856)) (node (lf 1957999) (lf 1004410480452206634) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432583) (lf 3293521) (lf 13556645962) (lf 84122371432583)) (node (lf 32438613270539) (lf 684626314640162832) (lf 32438613270539) (lf 32438613270539)) (node (lf 1089990970752647314) (lf 131953610063926) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104933028069) (lf 1004410481660166204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 3383707) (lf 8707908158857985982556) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9297861658262689251352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 1135012667535917120) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 90169080578056) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127819) (lf 1597480) (lf 6107127819) (lf 6107127819)) (node (lf 1135012671898730652) (lf 138548935098396) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 1062924286098661384) (lf 7047274567) (lf 7047274567)) (node (lf 1827007) (lf 7748461254658811691028) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1204363) (lf 3440943) (lf 120957688315946) (lf 1204363)) (node (lf 352291) (lf 107214866743354) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 11677319212) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 13154902084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1663115) (lf 3318163) (lf 134155183489116) (lf 1663115)) (node (lf 1351139265865949226) (lf 9664036880) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12618104422856248672326) (lf 13825212494) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130775) (lf 122608834707526) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 864780748316999696) (lf 86321931657349) (lf 86321931657349)) (node (lf 11511308765289750265880) (lf 1134990677302935576) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 1135020364117311566) (lf 843877) (lf 843877)) (node (lf 114852675792889672658288700) (lf 101164197019656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10478164982626875818004) (lf 1335340) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11806492703664705568800) (lf 981870486714220572) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642281) (lf 909808494965243924) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249018097) (lf 91270471270436) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1220741) (lf 3440955) (lf 103366441533496) (lf 1220741)) (node (lf 1368103) (lf 1080977167783411747) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 102261024309292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541480) (lf 14764728412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723147) (lf 3178857) (lf 7748515317645549535288) (lf 5301723147)) (node (lf 1071961176664227982) (lf 819734302656217104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278219) (lf 138553095848026) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 1062960575552520266) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 10939990040) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9298023787849274884120) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 1117024657037197408) (lf 1892515) (lf 1892515)) (node (lf 139104664395965) (lf 9002893888271801679880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832607389) (lf 11678277678) (lf 14832607389) (lf 14832607389)) (node (lf 1663171) (lf 6442811432) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 1004406082002976804) (lf 7449976939) (lf 7449976939)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 127555966140476) (lf 11208302727)) (node (lf 31338833174565) (lf 1135024766928781398) (lf 31338833174565) (lf 31338833174565)) (node (lf 1513271053890756624) (lf 102266258800686) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16846315731) (lf 105015306485810) (lf 16846315731) (lf 16846315731))) (node (node (lf 1225023081257508878) (lf 3342709) (lf 945863679390908484) (lf 1225023081257508878)) (node (lf 8929061901273685835922) (lf 1116971880478834704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 9150666024534118629430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018041) (lf 1062972121699680338) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026781) (lf 10469343260) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 860288693024784392) (lf 7852564549) (lf 7852564549)) (node (lf 909407) (lf 101165002326036) (lf 909407) (lf 909407))) (node (node (lf 1564833) (lf 13826023502) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 16643981352) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930667) (lf 14966636582) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424537) (lf 8707854084876131860516) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7748515307749944885286) (lf 155659)) (node (lf 6509830161) (lf 963877534855512118) (lf 6509830161) (lf 6509830161)) (node (lf 58829979607051) (lf 117653516222504) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584210991) (lf 1004418177033715754) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731907717) (lf 3293523) (lf 134153975529546) (lf 9731907717)) (node (lf 102816082649227) (lf 7600761199080276983824) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 12483035194) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885498596) (lf 891820484734795844) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161436819) (lf 3539327) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 864774695634141208) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 963883575726997582) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 8117306057544056471560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 113262784528424) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 837755299040804892) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 747678908379611156) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3195187) (lf 6936804527508742930474) (lf 1597587)) (node (lf 1400995) (lf 927848738507571264) (lf 1400995) (lf 1400995)) (node (lf 15906611397) (lf 12885426220) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695761) (lf 13288333382) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279627) (lf 3473761) (lf 6936804531906789441586) (lf 10537279627)) (node (lf 61026049810471) (lf 1080943082922672144) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 14630469716) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 1004423676470984774) (lf 16577781975) (lf 16577781975))) (node (node (lf 83572884127876) (lf 963877532305375248) (lf 83572884127876) (lf 83572884127876)) (node (lf 136902151184537) (lf 10201235480) (lf 136902151184537) (lf 136902151184537)) (node (lf 843843) (lf 1135024762163740756) (lf 843843) (lf 843843)) (node (lf 139105067245789) (lf 111059801817096) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164998020239958036) (lf 102265520603180) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 869299194305118368) (lf 1134992876326518812) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196222757368004648) (lf 1044916484390510612) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 12348686392) (lf 13221666949)) (node (lf 56628540153895) (lf 1135020368882270286) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998051014) (lf 1116998268757737516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 15571083368) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956871) (lf 3342697) (lf 1098979471933440056) (lf 9731956871)) (node (lf 11289668611578869858322) (lf 864770298930003984) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 50033349713947) (lf 136355548954736) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 115461539381328) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7896026202252887867526) (lf 927848735823216664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399583387) (lf 1116976278525444120) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 122606687084582) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345000124) (lf 8560280116893024223240) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270351) (lf 107214061338670) (lf 270351) (lf 270351)) (node (lf 1459212463387459588) (lf 11677319208) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7181262891) (lf 909817291058266148) (lf 7181262891) (lf 7181262891)) (node (lf 3408145) (lf 828752496758816804) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 111063828348996) (lf 11208417415)) (node (lf 57728185999399) (lf 1135026965952036954) (lf 57728185999399) (lf 57728185999399)) (node (lf 63228026200147) (lf 136351119769646) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 1044940128856637490) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 3449251) (lf 9002956971651933814852) (lf 87970662170760)) (node (lf 65424633258023) (lf 981863890047156240) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 927847081992372288) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 1062970465587028060) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094446217) (lf 107212853379100) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 85768349777948) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 891787499385962504) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 111060607123476) (lf 2105583) (lf 2105583))) (node (node (lf 1564827) (lf 14631067738) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 963870381587218472) (lf 14430036103) (lf 14430036103)) (node (lf 13429788193594314408036) (lf 1004410480183771174) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440925) (lf 93469628776486) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 97867943788586) (lf 1138821)) (node (lf 12953329821) (lf 1080971125167358006) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 136347495596072) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1098983323848310826) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3424599) (lf 15838576720) (lf 2885804043)) (node (lf 1053937981793255562) (lf 8855139796094808195088) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045637) (lf 12885590080) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147507) (lf 1004418178778546244) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496389) (lf 878287698908119056) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772715033) (lf 83569326489624) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 1117005965339295822) (lf 1827035) (lf 1827035)) (node (lf 68727732019261) (lf 7231871349203642138632) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550627467) (lf 117660831105064) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 9150449837458353291292) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 9932890132) (lf 16040911047) (lf 16040911047)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 101167015591986) (lf 2483101701)) (node (lf 10773348923201055662114) (lf 1135012670153392192) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129757137682628) (lf 786476) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577380161132323242064) (lf 655423) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187973) (lf 3162467) (lf 7231970454783723536440) (lf 1187973)) (node (lf 11142328850567594819598) (lf 9664364560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 16912449620) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 1099000917913403462) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475160) (lf 136349643374616) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892581) (lf 136347495694420) (lf 1892581) (lf 1892581)) (node (lf 139105067049149) (lf 127552476479496) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730843) (lf 119859854393388) (lf 121508719730843) (lf 121508719730843)) (node (lf 1153027620231119008) (lf 1080949679992864796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145191) (lf 1004393987374891044) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 101166076067876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 129754720993336) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 6443139139) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092016033906830) (lf 1135020364117164076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 16376127604) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 3375473) (lf 8707854095871248138296) (lf 13892706443)) (node (lf 102816619585683) (lf 9150449830861283524624) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 7600923349557583544374) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 129757338239056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143619751945) (lf 1080971123154092056) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 819740897712603164) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 860277697908342792) (lf 1876069) (lf 1876069)) (node (lf 1056891) (lf 7748371182666264117268) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 1080971124630487086) (lf 778267) (lf 778267)) (node (lf 1876165) (lf 12482723880) (lf 1876165) (lf 1876165)) (node (lf 15906726059) (lf 1004418176631062564) (lf 15906726059) (lf 15906726059)) (node (lf 3522833) (lf 7748515306650433257508) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541129293831) (lf 3195211) (lf 127556503011396) (lf 22541129293831)) (node (lf 57727112224777) (lf 136352529055840) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 927837187193028654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 1004410481391730744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 3219847) (lf 9003074065242245660740) (lf 3422724115)) (node (lf 101717107957927) (lf 9150666003643397701648) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 9150512907644345892928) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255332443) (lf 1099008064269221996) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416458905) (lf 89620667432988) (lf 12416458905) (lf 12416458905)) (node (lf 68723570745373) (lf 783712102706954268) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676933) (lf 1004413776705437704) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 127553281785876) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 16107462768) (lf 1826967) (lf 1826967)) (node (lf 15637995717) (lf 102260219002920) (lf 15637995717) (lf 15637995717)) (node (lf 139104396091627) (lf 1004418176765280294) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359007) (lf 107763280150566) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 127554489745446) (lf 90117)) (node (lf 2214830097) (lf 16644595832) (lf 2214830097) (lf 2214830097)) (node (lf 1908933) (lf 1080969471201902632) (lf 1908933) (lf 1908933)) (node (lf 16980517101) (lf 12819185706) (lf 16980517101) (lf 16980517101))) (node (node (lf 9740061028098481635332) (lf 3178833) (lf 127556637229126) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 83572547584016) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089990970954113218) (lf 105565330604086) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936101522781798484) (lf 1004423675531460664) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094675) (lf 3506557) (lf 1098993765584617552) (lf 10403094675)) (node (lf 100617327796375) (lf 7084252369413516525592) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 963875879816708160) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 7748299118475156291592) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 13086588968) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 10469769244) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1004423672310235144) (lf 1892455) (lf 1892455)) (node (lf 2023615) (lf 9002812830075578630164) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204359) (lf 3506477) (lf 111062083518506) (lf 1204359)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 136347495694376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 14966784056) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171595) (lf 3391835) (lf 134154512400466) (lf 1171595)) (node (lf 59927477723179) (lf 79170474672144) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544200348022960848916) (lf 138551351017536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 1098986074036666436) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 13087408144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 864774695634173976) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 8855419053356566134862) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68726792364093) (lf 8560036922513145774088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025429) (lf 131954482479144) (lf 33537051025429) (lf 33537051025429)) (node (lf 11806492703664705601592) (lf 8855364982673246896156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1004410478975811604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249050873) (lf 8560235087493820203028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122437) (lf 3277113) (lf 127555295051826) (lf 1122437)) (node (lf 15302172834) (lf 981897981551394894) (lf 15302172834) (lf 15302172834)) (node (lf 44535523106831) (lf 100061195714604) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731837160) (lf 14093639762) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973579) (lf 3424615) (lf 8707709980683172020280) (lf 1140973579)) (node (lf 855780147877691534) (lf 136349106503696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2039961) (lf 14630518874) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 990902975072010314) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282175639) (lf 107212584583192) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 7600923333064909127704) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 1135024762163822678) (lf 1925351) (lf 1925351)) (node (lf 141304224522429) (lf 8117396129536604045320) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12684861589) (lf 136350381572140) (lf 12684861589) (lf 12684861589)) (node (lf 680003) (lf 105557411594280) (lf 680003) (lf 680003)) (node (lf 16712081641) (lf 1004400584444756004) (lf 16712081641) (lf 16712081641)) (node (lf 3211529) (lf 11006509092) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 12617121852) (lf 4765048839)) (node (lf 1035923583015338118) (lf 981902379597906006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271053890756686) (lf 131948912312364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662515) (lf 1004410480989077554) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 3178869) (lf 8117459212916736180292) (lf 1187857)) (node (lf 1089973376620322978) (lf 981863889644453904) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 9150512902146787754038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114361) (lf 1044950569250971730) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598984) (lf 10940022812) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 85768349745180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 9127321608) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 9002758786880050085908) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 13087752250) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 14630469672) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 1062972118612672548) (lf 15772246187) (lf 15772246187)) (node (lf 3293461) (lf 8117513238520078680100) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 828753596270444582) (lf 90119)) (node (lf 4362346521) (lf 864791194952532022) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 113256140750888) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 909820589593149482) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731907719) (lf 3342673) (lf 120959835799626) (lf 9731907719)) (node (lf 58827831877675) (lf 9150269686876188377104) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206034056095482002) (lf 136351656640566) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1004413780195098684) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 3408255) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 83565836828696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 9150666030031676768320) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 6789140484234552836104) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 107214597963816) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 819740899725983772) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1062972116733624328) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3506479) (lf 127554758180906) (lf 1335435)) (node (lf 417827) (lf 1080966176089964602) (lf 417827) (lf 417827)) (node (lf 15906611403) (lf 927837185984806956) (lf 15906611403) (lf 15906611403)) (node (lf 1974385) (lf 13154115652) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3375457) (lf 129757942218856) (lf 11476787339)) (node (lf 1351139265865949220) (lf 864770297587662864) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 12618104422856248672278) (lf 131955220676686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 945864779774967878) (lf 16712130743) (lf 16712130743))) (node (node (lf 702645114753925252) (lf 927831143100301328) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288719513) (lf 100065759117336) (lf 106115288719513) (lf 106115288719513)) (node (lf 942181) (lf 9150666037728258162766) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 103363220307976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1597484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 85768350105628) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605860044900) (lf 122605479264276) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018049) (lf 6789149506826970382372) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1351813) (lf 3506491) (lf 107764488110136) (lf 1351813)) (node (lf 30239724216359) (lf 1080977171206242382) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813078204559) (lf 927847081589604396) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525096) (lf 14967079004) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301723143) (lf 3211625) (lf 8117450199120411656248) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 9150404794865009737744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278171) (lf 16107044960) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710125199416) (lf 1062960569982378058) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 9150512885654113337368) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1135039055815114848) (lf 1990891) (lf 1990891)) (node (lf 139104127525053) (lf 945830694042075144) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939732) (lf 13087653934) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 131948911886376) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1004410480049553444) (lf 7315742795) (lf 7315742795)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 129754989428796) (lf 13355786375)) (node (lf 22542605918217) (lf 119857706958938) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 105564793733166) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 122607492530226) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 3252619) (lf 1098986069003206724) (lf 10035389081661512728584)) (node (lf 1499191) (lf 1134986279256752144) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 864793388674187322) (lf 1810525) (lf 1810525)) (node (lf 16712016057) (lf 1098993770618060882) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393367) (lf 864780749122306076) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311931) (lf 864776894657429532) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 882810539452432392) (lf 7852564517) (lf 7852564517)) (node (lf 115457138689183988937637950) (lf 103364025614356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826977) (lf 1597524) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 16912449576) (lf 15503843527) (lf 15503843527)) (node (lf 62129722712109) (lf 1004400584578973734) (lf 62129722712109) (lf 62129722712109)) (node (lf 3490073) (lf 8707908128071660404772) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3211559) (lf 9002893904764476096550) (lf 286739)) (node (lf 6510092321) (lf 981891933365026870) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 119852807913512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 990896932791222314) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268844169) (lf 3424597) (lf 14093533264) (lf 10268844169)) (node (lf 129205167055019) (lf 702640712344371216) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 136351925076026) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754148) (lf 1004411581708681284) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 1597475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 927825091356852248) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 981897974504915022) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 8560027915313891016712) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 10939433000) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 9297996768450533867548) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004393986301149204) (lf 16040927463) (lf 16040927463)) (node (lf 8658067553) (lf 8117450179329202356244) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 8707691958588081111082) (lf 7158066364012550996100)) (node (lf 1466531) (lf 981890282822516800) (lf 1466531) (lf 1466531)) (node (lf 1810629) (lf 13825065004) (lf 1810629) (lf 1810629)) (node (lf 70926084186193) (lf 14966898758) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1187979) (lf 3490145) (lf 8117414167024857743410) (lf 1187979)) (node (lf 61026049777679) (lf 102264245534736) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577650899) (lf 786516) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 1044943972181205062) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 981891930814890000) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897432) (lf 119856968712216) (lf 105565532897432) (lf 105565532897432)) (node (lf 843811) (lf 119853210615892) (lf 843811) (lf 843811)) (node (lf 139105067245757) (lf 9127460872) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361557) (lf 105564055535660) (lf 10537361557) (lf 10537361557)) (node (lf 1153027620231151800) (lf 981870487116922908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044840) (lf 1062954525352886292) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3187075) (lf 93469494558756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 115461069619256) (lf 13221798021)) (node (lf 30239724199943) (lf 117660831105108) (lf 30239724199943) (lf 30239724199943)) (node (lf 999912930287337614) (lf 1135012667535654956) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 15839256684) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 3244397) (lf 8117513249515194957880) (lf 11745239183)) (node (lf 11289920815357227327522) (lf 7896071233846752313360) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104575551798932480008470554) (lf 138554572243056) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130793) (lf 122609640030288) (lf 16712130793) (lf 16712130793))) (node (node (lf 1253401) (lf 963859940656201752) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 9150666008041444212760) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 1826879) (lf 1990819) (lf 1990819)) (node (lf 9445872513899808129212) (lf 8707854069482969071624) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778273) (lf 963877534318641198) (lf 778273) (lf 778273)) (node (lf 1459221259480481796) (lf 95663149137960) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 1004413778584485924) (lf 16040960235) (lf 16040960235)) (node (lf 3440913) (lf 8117396144929766834212) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13153992772) (lf 13355901063)) (node (lf 57727112241161) (lf 131952334995552) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 819750795330633774) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 1062954527366152242) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 3506553) (lf 9003002007648207601732) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 9298140877041540218896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 7896134310629814681664) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615723) (lf 1062972122370768988) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268876937) (lf 963877533110681628) (lf 10268876937) (lf 10268876937)) (node (lf 35738221912093) (lf 1116978477548273692) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 1004411577682149384) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 9932767252) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 14631329882) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 981884780365135912) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630956) (lf 1004411579695415334) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473693) (lf 97867675353126) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 101166478721066) (lf 1204357)) (node (lf 10805780625) (lf 1135014320695902262) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 138546787287080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 12819251250) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3473751) (lf 16375513168) (lf 2885902347)) (node (lf 1053944578863022218) (lf 9297861653864642740240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995510293) (lf 119859653066816) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 1004423676336767044) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 107212047712272) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136297) (lf 1080947480969150488) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 1135020364117213262) (lf 1827031) (lf 1827031)) (node (lf 70926889558125) (lf 7305658325498614562824) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111115) (lf 119859854393384) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 9298023790048298139676) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 14966489108) (lf 16040911015) (lf 16040911015)) (node (lf 8658034753) (lf 7748542319452104507412) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 103366038880306) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 113255335444515) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 16107044908) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 1564752) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1286289) (lf 3195235) (lf 7305757431078695960632) (lf 1286289)) (node (lf 96218744414351) (lf 117657408552976) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 119861129461846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 111063492853834) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838675991) (lf 1080971122617221136) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120780440) (lf 7600878297068635340824) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 138546787385428) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 129751499767816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805813397) (lf 10939531308) (lf 10805813397) (lf 10805813397)) (node (lf 1597507) (lf 1134992876326617116) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 11006369828) (lf 16712016103) (lf 16712016103)) (node (lf 3293443) (lf 103365099356196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 134152767569976) (lf 2617319431)) (node (lf 100617059360903) (lf 13087014996) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 6443139116) (lf 62128917192783) (lf 62128917192783)) (node (lf 7718199347) (lf 16375513183) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 3457393) (lf 9003002001051137835064) (lf 11745222791)) (node (lf 133603213631667) (lf 9298023783451228373008) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 864791189650931766) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 134153237332048) (lf 17249018101) (lf 17249018101))) (node (node (lf 31338296188949) (lf 1135014318682636312) (lf 31338296188949) (lf 31338296188949)) (node (lf 7010609527555859234970) (lf 864776894657396764) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 738665112055087112) (lf 7315726437) (lf 7315726437)) (node (lf 1056887) (lf 9002749779680795328532) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 1135014320159031342) (lf 188431) (lf 188431)) (node (lf 1613957) (lf 12885426216) (lf 1613957) (lf 1613957)) (node (lf 16040943819) (lf 990882084351082532) (lf 16040943819) (lf 16040943819)) (node (lf 3424531) (lf 8560172045895129923620) (lf 3424531) (lf 3424531)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 129755526299716) (lf 22541666230281)) (node (lf 57728185999369) (lf 138549404860512) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 95663954755630) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306045013) (lf 1004411580903374904) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 3375485) (lf 9002956972751445442630) (lf 5570207763)) (node (lf 101717107957911) (lf 9298239956233342550032) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 9298086860234290741312) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255332411) (lf 1099008066416705644) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416393353) (lf 107212853477404) (lf 12416393353) (lf 12416393353)) (node (lf 11658900734477227884572) (lf 102265050841116) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676901) (lf 105012487913480) (lf 15906676901) (lf 15906676901)) (node (lf 2056415) (lf 129752305074196) (lf 2056415) (lf 2056415))) (node (node (lf 1564815) (lf 16107724912) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 927847081589604392) (lf 13356277897) (lf 13356277897)) (node (lf 16175177963) (lf 1004423674323501094) (lf 16175177963) (lf 16175177963)) (node (lf 3408159) (lf 108862791794726) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 129753513033766) (lf 155653)) (node (lf 4362346525) (lf 16912769148) (lf 4362346525) (lf 4362346525)) (node (lf 1613961) (lf 1135012667535654952) (lf 1613961) (lf 1613961)) (node (lf 16980484325) (lf 14966669354) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740061028098951421958) (lf 3211601) (lf 129755660517446) (lf 9740061028098951421958)) (node (lf 25841543503883) (lf 6715299469142098378768) (lf 25841543503883) (lf 25841543503883)) (node (lf 981902380672499858) (lf 12214501430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936103172250566740) (lf 1062954527768805432) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013707411) (lf 3539325) (lf 1098999263142838352) (lf 12013707411)) (node (lf 135801968418983) (lf 702645110390882328) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 1080969471202164800) (lf 16980353243) (lf 16980353243)) (node (lf 16980598971) (lf 9002677715489687502856) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 107214061027368) (lf 3959644179) (lf 3959644179)) (node (lf 105565801365660) (lf 131951865233436) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449944167) (lf 1044909887320743944) (lf 7449944167) (lf 7449944167)) (node (lf 1958111) (lf 7231952420594004721684) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335431) (lf 3359023) (lf 11409162282) (lf 1335431)) (node (lf 303139) (lf 981891933633462330) (lf 303139) (lf 303139)) (node (lf 14832722117) (lf 138546787385384) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 12819333180) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 3490139) (lf 127558113624156) (lf 1269899)) (node (lf 59927477723173) (lf 79171279978512) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879316) (lf 13825114190) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046451145187332) (lf 878301992559493136) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279021593) (lf 83569326522392) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095471648) (lf 9298140911126400680014) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672658419804) (lf 93467615510536) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537319477269) (lf 136350381572136) (lf 33537319477269) (lf 33537319477269)) (node (lf 96718788228421268288241696) (lf 9298086840443081441308) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 891794096455729172) (lf 1908841) (lf 1908841)) (node (lf 17249050865) (lf 9002956945263654748180) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 129754318340146) (lf 10000343173)) (node (lf 125355399856260) (lf 113260637192270) (lf 125355399856260) (lf 125355399856260)) (node (lf 61028197556295) (lf 1116992771199516716) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507124990184) (lf 14966997074) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3154255887) (lf 3506535) (lf 9002857885863061717048) (lf 3154255887)) (node (lf 1071961176664260774) (lf 138548129792016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644751512) (lf 131956025983066) (lf 16644751512) (lf 16644751512)) (node (lf 13872528070710259515448) (lf 1004423676739420234) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429659287) (lf 89620398571544) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 864774697781821464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 1080983764853325914) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 8560117987306438590472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345237) (lf 138549404860460) (lf 14832345237) (lf 14832345237)) (node (lf 1614019) (lf 113254932512808) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 860288694903832612) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227913) (lf 115459727441956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 115461338054716) (lf 9597689991)) (node (lf 1035927981061849222) (lf 117660831187030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791076880) (lf 138546787385388) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880275) (lf 1004411580500721714) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 3277173) (lf 9002902928456405270596) (lf 44531361898505)) (node (lf 1089971177395601554) (lf 79171280338960) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 100062001266742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018089) (lf 1062964973599031378) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428900450345582600) (lf 13087506460) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 1116978477548240924) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 12818907144) (lf 7315693637) (lf 7315693637)) (node (lf 974959) (lf 93468420816916) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 12886237248) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 786472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 1099000915631702052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326229) (lf 9002956954059747770404) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 8560118003799113007142) (lf 155655)) (node (lf 6509830169) (lf 927848737836482614) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 1080977167783411752) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211047) (lf 1004413778987139114) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268778631) (lf 3162451) (lf 127556905664586) (lf 10268778631)) (node (lf 58827026554891) (lf 85771570872336) (lf 58827026554891) (lf 58827026554891)) (node (lf 51132995625029) (lf 105565599039546) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863588) (lf 1004418178241675324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 10200875032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 9298239982621621616704) (lf 138553297944732) (lf 138553297944732)) (node (lf 16846250171) (lf 7231862342004387381256) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 107214866432040) (lf 10537361555) (lf 10537361555)) (node (lf 138551150198940) (lf 7084387479601361141788) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449927751) (lf 1099000913752653832) (lf 7449927751) (lf 7449927751)) (node (lf 2105473) (lf 8117414150532183326740) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3522863) (lf 129753781469226) (lf 1597579)) (node (lf 1351843) (lf 1080971125435793466) (lf 1351843) (lf 1351843)) (node (lf 1810635) (lf 12214255660) (lf 1810635) (lf 1810635)) (node (lf 62129856946281) (lf 14966882372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 3408225) (lf 134155988795496) (lf 11476885643)) (node (lf 1433647) (lf 79170474704912) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 136353267253326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 1004418178912763974) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 927848735286345744) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184567) (lf 105563317338136) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 9298239990318203011150) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 107761266884616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164998020239958042) (lf 100066497314860) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 141300197728441) (lf 1080949679992766492) (lf 141300197728441) (lf 141300197728441)) (node (lf 108807751488355205487820840) (lf 1004418175557320724) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 17248952513) (lf 747687703466000420) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1613957) (lf 3178813) (lf 108863999754296) (lf 1613957)) (node (lf 56628003282983) (lf 1080977173353726030) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405532717199) (lf 105558753935404) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 15570821224) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3228009) (lf 9002893914660080746552) (lf 5301985295)) (node (lf 1466419) (lf 837748701165731856) (lf 1466419) (lf 1466419)) (node (lf 67626206978123) (lf 16643981408) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 1062972121162809418) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 878301993096364056) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 83569326850072) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1135043453861691488) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 1044909887320621064) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 878301994572759086) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 136347495268392) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 891802892548751396) (lf 7315742763) (lf 7315742763)) (node (lf 3440907) (lf 134151425392676) (lf 3440907) (lf 3440907)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 134153036005436) (lf 11208351879)) (node (lf 57727112241189) (lf 119859854442586) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033618231379) (lf 11677630510) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 945860937054306354) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 3375481) (lf 8117513256112264724548) (lf 9731956873)) (node (lf 31339772796967) (lf 963849491537641488) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 864793389479493690) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 1099000918718709842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349909) (lf 927848736091652124) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064438813) (lf 85767544471580) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 1004410478170505224) (lf 6778560549) (lf 6778560549)) (node (lf 2105595) (lf 107762072190996) (lf 2105595) (lf 2105595))) (node (node (lf 1269911) (lf 14362894422) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 927841584031383592) (lf 13893165191) (lf 13893165191)) (node (lf 62129722662957) (lf 860288695038050342) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375389) (lf 9003056033251550101540) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 9002956955159259398182) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 107214598307894) (lf 10805813401) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 6443139112) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110620845065368920025317422) (lf 990885382885965866) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 684626317392527492) (lf 3359063) (lf 14764703824) (lf 684626317392527492)) (node (lf 837765199679471754) (lf 8043483056850111528976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 138550948364346) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105316) (lf 1004413780731969604) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1220629) (lf 13086916643) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 83568521183256) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 113256140800078) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 91268592222216) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 13086916648) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 864776895999770652) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 860280997248581652) (lf 16577798375) (lf 16577798375)) (node (lf 8658067521) (lf 9002893894868871446548) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3277107) (lf 8117414162626811232298) (lf 1089541)) (node (lf 1351717) (lf 105564055797824) (lf 1351717) (lf 1351717)) (node (lf 1941701) (lf 688172) (lf 1941701) (lf 1941701)) (node (lf 70926084153425) (lf 13556768842) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1286283) (lf 3514795) (lf 9002956961756329164850) (lf 1286283)) (node (lf 11142112669538808283150) (lf 105562780467216) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134423) (lf 16107044948) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 1062958370959122502) (lf 16577650871) (lf 16577650871))) (node (node (lf 85772108734596) (lf 89619862126608) (lf 85772108734596) (lf 85772108734596)) (node (lf 136352328261814) (lf 10201333784) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 1135026961187029076) (lf 942187) (lf 942187)) (node (lf 139105067180253) (lf 115457848393736) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684861595) (lf 13086916652) (lf 12684861595) (lf 12684861595)) (node (lf 9445602264933595545760) (lf 8855419025868775440412) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860028456) (lf 1062930883168428052) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195139) (lf 6789167521225479897124) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3408193) (lf 120958627840056) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 119859854393428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998050958) (lf 113255335444524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 15838576735) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 3211631) (lf 9002956965054864048184) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 864770299735310352) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961242) (lf 138555109113976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 120959097602128) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 963877532842246168) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393243) (lf 85764860084252) (lf 138001394393243) (lf 138001394393243)) (node (lf 1597603) (lf 122608834625599) (lf 1597603) (lf 1597603)) (node (lf 9335178535360133824700) (lf 90169885884436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 981891932828155950) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 1080959575597105192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 122606553006116) (lf 16846266603) (lf 16846266603)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 115461874925636) (lf 13356032135)) (node (lf 31338833158153) (lf 131954482479200) (lf 31338833158153) (lf 31338833158153)) (node (lf 63227757748243) (lf 837765193840148526) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329415253) (lf 1098983324385181746) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675923) (lf 3539321) (lf 8707908145663846449220) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1116971880478933008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 927847082797678656) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 1099000919389798492) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393365) (lf 981874339434151964) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 1134992876326191132) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241445) (lf 909832137216704520) (lf 15638241445) (lf 15638241445)) (node (lf 2105535) (lf 115458653700116) (lf 2105535) (lf 2105535))) (node (node (lf 1237135) (lf 1335392) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 100062001020968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 1004413778718703654) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490077) (lf 101166210285606) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 103365502009386) (lf 1335429)) (node (lf 12953329817) (lf 864793393975787578) (lf 12953329817) (lf 12953329817)) (node (lf 14698537163) (lf 119853210615848) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 14966734898) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 3490135) (lf 120960372670546) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 79167790317584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 12885688384) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 1044942872669577284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 89619861700624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 1134990677302902808) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 963883576398102606) (lf 1827023) (lf 1827023)) (node (lf 68727329366109) (lf 7453232278088559411208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 13087014952) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 927827290783072284) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 860285395295158292) (lf 16577781959) (lf 16577781959)) (node (lf 8657969249) (lf 945837291111841812) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 11946033202) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 113255335444547) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 16643981356) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192107241) (lf 778320) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286277) (lf 3260771) (lf 7748479288848530505784) (lf 1286277)) (node (lf 131403384971431) (lf 119856431841296) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040023) (lf 14362083414) (lf 2040023) (lf 2040023)) (node (lf 66528440295481) (lf 122609103142986) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261784) (lf 819738700702728216) (lf 136352328261784) (lf 136352328261784)) (node (lf 1990885) (lf 1135039055815114836) (lf 1990885) (lf 1990885)) (node (lf 141304224719037) (lf 134149546344456) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894365) (lf 13087014956) (lf 12684894365) (lf 12684894365)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 12819136548) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 107763145932836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 107764756545596) (lf 4764803079)) (node (lf 127005875364007) (lf 131954482479188) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 131948912214060) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 16376389748) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 3482023) (lf 9003074058645175894072) (lf 13892706439)) (node (lf 133602945163411) (lf 927820693713305616) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 864791190456238134) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 134155384815696) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759285257) (lf 107212853018652) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 927827290380107804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 1004392885984198664) (lf 7852597349) (lf 7852597349)) (node (lf 1056863) (lf 91269397528596) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 12215148598) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 13825065000) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1004423674189283364) (lf 16040943787) (lf 16040943787)) (node (lf 3490067) (lf 8707745998485074772004) (lf 3490067) (lf 3490067)))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 134153572876356) (lf 79790579942186610048679940)) (node (lf 10920940896786378440740) (lf 138551552344160) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 133605361377491) (lf 1116988373153251374) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 1004413779926663224) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 3391869) (lf 8707854103567829532742) (lf 5570453523)) (node (lf 135802102669491) (lf 702645107438092312) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 981890277923520576) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 6051198663690790535176) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 1080971123422527516) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557187741) (lf 105563585773596) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 122604673957896) (lf 16443547845) (lf 16443547845)) (node (lf 2056383) (lf 134150351650836) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 16643981347) (lf 1826959) (lf 1826959)) (node (lf 1908935) (lf 105558753935400) (lf 1908935) (lf 1908935)) (node (lf 16980484331) (lf 1044957720237375526) (lf 16980484331) (lf 16980484331)) (node (lf 3440927) (lf 111061815083046) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 134151559610406) (lf 286725)) (node (lf 6509830173) (lf 16913031292) (lf 6509830173) (lf 6509830173)) (node (lf 1908873) (lf 113255335444520) (lf 1908873) (lf 1908873)) (node (lf 1135039063399416036) (lf 860285396771553322) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9740061028098951421956) (lf 3244369) (lf 134153707094086) (lf 9740061028098951421956)) (node (lf 58827026571307) (lf 7084234350616960499728) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089988771729391762) (lf 12214599734) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028083) (lf 1062972119954849848) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 3359103) (lf 9003002015344788996178) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 702645111196188696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 1116998268757999680) (lf 14832853149) (lf 14832853149)) (node (lf 16846315739) (lf 6125057697579801018376) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 1335336) (lf 6107127827) (lf 6107127827)) (node (lf 138551351550138) (lf 136349911810076) (lf 138551351550138) (lf 138551351550138)) (node (lf 7986815079) (lf 1062954524547579912) (lf 7986815079) (lf 7986815079)) (node (lf 1958079) (lf 828743700665794580) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597575) (lf 3408175) (lf 115460130095146) (lf 1597575)) (node (lf 319523) (lf 102265520914490) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 1117024657037197352) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 14966816828) (lf 16040714415) (lf 16040714415))) (node (node (lf 1400971) (lf 3277149) (lf 129757136912476) (lf 1400971)) (node (lf 1351112876580225060) (lf 1080943082922639376) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1761367) (lf 119860592590926) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657363) (lf 878304191582781456) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511056563710617518104) (lf 1116976278525018136) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12987084341976450596896) (lf 1117005965339394126) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 114852675792889672658419772) (lf 97865662087176) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569877) (lf 138551552344104) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601568) (lf 963856087936303132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 1004411578487455764) (lf 66527500754985) (lf 66527500754985)) (node (lf 17249050817) (lf 9003001981259928535060) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 134152364916786) (lf 11074084997)) (node (lf 125355399856260) (lf 113262784675918) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465358) (lf 102260219002924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 14765514844) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301739535) (lf 3539303) (lf 882806687403638840) (lf 5301739535)) (node (lf 1071961176664260750) (lf 7084369458605781860368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1794139) (lf 136354072559706) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1044946171204460618) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159251) (lf 878297595049787416) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8855301930079440338968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1135026961187078234) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 7748515291257270468616) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730837) (lf 138551552344108) (lf 121508719730837) (lf 121508719730837)) (node (lf 1630403) (lf 5637505064) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1004403882979688484) (lf 1925227) (lf 1925227)) (node (lf 3260681) (lf 120957285662756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 120958896275516) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513271052884099088) (lf 1135043453861691436) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880243) (lf 1004413779524010034) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 3309941) (lf 9002920942854914785348) (lf 1224996691971784712)) (node (lf 1089973376418857106) (lf 1080943082922999824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 1116992771199860790) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 1062964968028889170) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715094462613) (lf 878301993364799516) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738222026797) (lf 1134992876326158364) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 14966390792) (lf 7315693605) (lf 7315693605)) (node (lf 974943) (lf 97866467393556) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 13087801408) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 16107044904) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 12819152934) (lf 1941613) (lf 1941613)) (node (lf 3375385) (lf 8560280132286187012132) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286727) (lf 3326245) (lf 8117414160427787976742) (lf 286727)) (node (lf 4362346513) (lf 107214598209590) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 1135020364117164072) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 945860936517435434) (lf 7584211023) (lf 7584211023))) (node (node (lf 84122371432581) (lf 3277139) (lf 129755928952906) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 7084252365015470014480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045651) (lf 12482936890) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105330) (lf 1099000917242314812) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 819738698689347608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 9298276011418640646208) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 738665111048454152) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 105564055535656) (lf 10537361547) (lf 10537361547)) (node (lf 138551351550108) (lf 837755298235498524) (lf 138551351550108) (lf 138551351550108)) (node (lf 6912794663) (lf 738671709124853780) (lf 6912794663) (lf 6912794663)) (node (lf 8658067577) (lf 882786896194338836) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3162419) (lf 134151828045866) (lf 1335443)) (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 1941707) (lf 12482723884) (lf 1941707) (lf 1941707)) (node (lf 62129856946257) (lf 13289119814) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624500363) (lf 3440993) (lf 134156257230956) (lf 13624500363)) (node (lf 25841409253391) (lf 79171280011280) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038389123694614) (lf 138552290541646) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 990900776048754758) (lf 16577880247) (lf 16577880247))) (node (node (lf 85772108734610) (lf 107212048072720) (lf 85772108734610) (lf 85772108734610)) (node (lf 136901614297241) (lf 113259898847256) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 117654187327572) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 108860778528776) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020038606868) (lf 107214597963820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197728417) (lf 1116978477548601372) (lf 141300197728417) (lf 141300197728417)) (node (lf 13282160193960349040680) (lf 990873288258060308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 1157563659344281792) (lf 8117315080136474017828) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 111063023042616) (lf 11074183301)) (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405532684431) (lf 105559559241772) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 15570108511) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 3309929) (lf 1044936275599687736) (lf 9731956875)) (node (lf 63225878437907) (lf 7600923328666862616592) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 16912449632) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 1099000918181838922) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 1134990677303263256) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 122606552866852) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131196) (lf 9002956938666584981512) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270359) (lf 927848737299611694) (lf 270359) (lf 270359)) (node (lf 1459221260487139394) (lf 138546786959400) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255266891) (lf 1004411579561197604) (lf 8255266891) (lf 8255266891)) (node (lf 3375377) (lf 6936804524210208047140) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 108864805060676) (lf 13355835527)) (node (lf 31338833174537) (lf 1080983770423492698) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757764691) (lf 11677728814) (lf 63227757764691) (lf 63227757764691)) (node (lf 9224480056519836713138) (lf 990896933328093234) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 3424633) (lf 8560235113882099269700) (lf 10805715081)) (node (lf 65424767508519) (lf 9298122862643030704144) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057755) (lf 9298023806540972556346) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 1044956066809110620) (lf 2056315) (lf 2056315))) (node (node (lf 10805780629) (lf 89620667334684) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 981870486713892892) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 891817738707189768) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 108861583835156) (lf 2105591) (lf 2105591))) (node (node (lf 1269903) (lf 14630469667) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 100061195714600) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 1004403883113906214) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391773) (lf 9003074047650059616292) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 8560280133385698639910) (lf 1106053)) (node (lf 10805813393) (lf 1080963977066709046) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 131948912214056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 1062954526829281322) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3408215) (lf 15570108496) (lf 1138699)) (node (lf 1053944579064422562) (lf 702640713149677584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 113262583201856) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 122608700489796) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 878285499884830736) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023607) (lf 963853888912687128) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1080977167783460942) (lf 778319) (lf 778319)) (node (lf 68727732019293) (lf 6789149491433807593480) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698111123) (lf 117658683621416) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 864776896805077020) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 12819005460) (lf 15638257831) (lf 15638257831)) (node (lf 8658034801) (lf 7748524305053594992660) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 9003001993354556440618) (lf 1409359877)) (node (lf 55528357437477) (lf 1080969474624847936) (lf 55528357437477) (lf 55528357437477)) (node (lf 1941725) (lf 14630469676) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 14966931530) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537279621) (lf 3539297) (lf 9003001997752602951730) (lf 10537279621)) (node (lf 11142328850567594852366) (lf 113259361976336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 16643981396) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 1062972120894373958) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 107212048171024) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 131951596797976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106994141370981130044981282) (lf 131948912312404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067180221) (lf 120955406614536) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832345243) (lf 119857706909740) (lf 14832345243) (lf 14832345243)) (node (lf 1153027620231151776) (lf 9298140883638609985564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803303) (lf 1099000914557960212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 97867541135396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 127555697705016) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 10939531348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998018190) (lf 1080977167783411756) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 15839518828) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 3285391) (lf 8560280143281303289912) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 8855301925681393827856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357895706) (lf 837769591886659638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130745) (lf 122610311200848) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759301653) (lf 107212585041944) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 10469310492) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 127556167467103) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872510601273245884) (lf 7231862348601457147924) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 107214061436974) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 12214255656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 945846088077295652) (lf 15906726091) (lf 15906726091)) (node (lf 3490065) (lf 8707691955289546227748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3162443) (lf 120959433146436) (lf 1122313)) (node (lf 57728185999397) (lf 136350381572192) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 7600923345159537033262) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 1099000916571226162) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 3187075) (lf 9003056050843736145988) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 1134986279256850448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 8855365002464456196160) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 1062977062656868447) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780617) (lf 981891931620196380) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311901) (lf 7600842270470639566876) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 909801897895477256) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 120956211920916) (lf 2056439) (lf 2056439))) (node (node (lf 1564823) (lf 1597536) (lf 1564823) (lf 1564823)) (node (lf 1630405) (lf 1080963973643681832) (lf 1630405) (lf 1630405)) (node (lf 13429788191944845590572) (lf 122606687223846) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522845) (lf 103365233573926) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 107763548586026) (lf 1597573)) (node (lf 12953329809) (lf 927848738104918074) (lf 12953329809) (lf 12953329809)) (node (lf 15772278987) (lf 1080983764853276712) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 12348547128) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3539287) (lf 127557442535506) (lf 5033517067)) (node (lf 33538124898341) (lf 9664004112) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135043605) (lf 131954281152576) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1062957271447494724) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187346) (lf 878297594512916496) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953443865) (lf 10200907800) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695248) (lf 9298122896727891165262) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727329366077) (lf 747672310303211528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 131952334995496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 8043708243428550230044) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 801722103908155412) (lf 16577781927) (lf 16577781927)) (node (lf 8657969217) (lf 1098959680724140052) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 115460666966066) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 113262784577614) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 61028331806795) (lf 16912449580) (lf 61028331806795) (lf 61028331806795)) (node (lf 141303419347177) (lf 1826896) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85771571773572) (lf 3309923) (lf 8117414170323392626744) (lf 85771571773572)) (node (lf 131403384971407) (lf 9664462864) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761433) (lf 131955757547606) (lf 1761433) (lf 1761433)) (node (lf 70926621122665) (lf 945866978798223434) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 819738701508034584) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1135043453861691476) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 6936804508817045258248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832378013) (lf 131952334995500) (lf 14832378013) (lf 14832378013)) (node (lf 581699) (lf 360488) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 11006631972) (lf 16175145189) (lf 16175145189)) (node (lf 3350935) (lf 108862657576996) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 108864268189756) (lf 4764852231)) (node (lf 819750800901554310) (lf 136352529055828) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 119853210615852) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 860288695843356722) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 3506545) (lf 8117450201319434911804) (lf 13892968591)) (node (lf 133603213598867) (lf 9150512881256066826256) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 8855301946572114755638) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712114409) (lf 990907373118521426) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330320810210796666888) (lf 89620667007004) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150620029082) (lf 85767544438812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 1004393985495842824) (lf 7047258181) (lf 7047258181)) (node (lf 1007735) (lf 7231871355800711905300) (lf 1007735) (lf 1007735))) (node (node (lf 778255) (lf 13087719478) (lf 778255) (lf 778255)) (node (lf 47834057990151) (lf 688168) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 1044925280483532836) (lf 16846250187) (lf 16846250187)) (node (lf 3178773) (lf 9002893903664964468772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3457359) (lf 13288210502) (lf 9739988966106397196292)) (node (lf 10920940896786378440712) (lf 1117024662070427760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410953375891) (lf 1135002771931168814) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681428) (lf 122607895183416) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 9003002008747719229510) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 702645107706527768) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718556701) (lf 105559559405632) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 81372987424776) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 113260167282716) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443547813) (lf 1004418174752014344) (lf 16443547813) (lf 16443547813)) (node (lf 2023663) (lf 7231925398996240449556) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 16644333688) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 981890277923356712) (lf 1630345) (lf 1630345)) (node (lf 139104396091621) (lf 1062972118746890278) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473695) (lf 11140726822) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p32650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91612f8261002e14e41225273893e49c6340926f87aa239e43488e69ec703e48094f5f9ebe3d8a936c57b237949ae10c83b6a4d308741db52678fc6239a932c06d24ba098a931c5f90bfe155a930c78b058207fa92fc0750b420fd292ec0db01ae00ca92dd1b524690f561de83d4a4b3007c29f912ca4af151c0138262a4ab0e7435581430615494e28887a10a45493e91e8640a0230da49274f618e0614243a844878796121a7afcf5f1ec2127c8084f5f892e124c7af525186e6493e27d922aa49b0e7c069914aa497125c87652498f321454923846d1142228c48488ff1156225c29181cf09551fde42f87f6a457084c915524783161bf423684d4a48b024c921c21b02f94906382835ca47f0a4c1ae45278a22149a91ec6190c2e155a91dc39d02860c1a91cc20709f614443cc85230d8648de45788ef91e223ba91ac511040e13ec29145818b2e1712029c58100a548ce4178860a4633e9c8798495220d48be3b787770e99404e1de803f0242478c1ea44878cda121a7b1cf63202a12548094db79b6e3bb424a8ea4a45b41f47be84952145121e0888486a45714443d0852323361a52914c18308da134a913c3c90bc6155a912c547004e09921afc39b06bd488e0f181ed02f948860f581f902f9487e906821503da072a90ec1070911486e00f8027012948669079212a42f146c26252158ee2174c3a9521380d20992908c5190a36120a907c59f0b361e2a16ac22b05a9483610a817ca4170f2c0838486a4131c141af518f8f4a463a903c7a7076948161e58486a407233c3e4c8a90f9148060528033033e0f2c1e487030a0a1382873d087212210f484d50e5a1ca439c21e90eaa26f08bc2cb8260904b44dc41251ff818a0ae21b0c39b06c147f61cd870506c147ee2f180af05350b261cf82c8a3f30e6410c83b0848f08b42bf8246a3ef157c2d851f5858a47ce31286210aad0f461de83d0a3e3157c1ea51efa3de47c46418323191547c618a831d194147be59c8b2b062e2cb28f6c39b0cbe198c1b151eb8736197c331835ca3d308a404f828e87af15941eb4869915221a23f1c8a90fc509060258240a3cf15dc3a3868ca3cb1d2434751e390d61f9642887e480a7014c89647118a861514388511f8b42447a8f0c0c523bf22c43eac8dd0faa03a28eec611072e031415b51db870647663d383b6874f1e4c1c8821306ea0e9a8ebc79507494756288879d08c214928e9c21f076d47461de856507a544c62b191308fbf20bc3ef51cfa3661e8c3c546e7878e147428d83f48dab1b54373878a905f23dc41751cd845a013c12250f9a39a15ac2b390f8a39b3f742b18fdea3973ef41358ff8a393044424542f5872a0bd28e3c03b07a601fc3e1c7c310c5465e1c89196a38b00ec1e951c3878e01bc06f83f4a3830be488f51bf8066449416e830aa37b012c89651bb921220928dccf5504d63d728dbc5110a4a06a48dac8ad0fdf23fc3f751b38e021bfc2ab51b1843e46be06980f0a35b3f0c7ff826b1e6546ae2ed862884c708bc131511f845e447a1dcc3990f560cb41dc51a987320ee28d3c5710dc217128d2c1d701d1468e38185090ea546860c184d6a33f184431d44558a3a037c22a519d8a22084c8cb85252337216c459c8b5116546661ca8313232f084c1d451958092040c01951938dfa062c1a3519187361c348c7c6170f154636336811105c9462e32e855723131a9c3485187893e03e409151858ac208f28c1c58f00c60f9a8c0c08122ff201c3e1c8f90f8545f630e8646a2f70a9411f517982a6020a8bbc225100a08f28bac7050f1545ce3d2874ca2e3234c404516f84f208ea8b6c7b310c145ae38e849d0d0545a605f81b3037607fa8b3c35103fd459643288d391d6234a8b1c1bd01de02fa3dcc7b911ca1a0a8b0c6b5029e0c2a43bc87711ee21828afc569007e127c1eb515d8c7e18f43c5515b892e03ec09151598ad608fa8abc20703c2148c3fc890911554556091915390161f8646b87e0a2a31b3436c878aa29f04ec34e81630d9223ce3f588b511e5453630d8646a29718741645149872a04e434f82f70d92451e41d890911d9090e38184e4826b15d4121412f826a006c0975145814e02fa8a1c6d30dca1e2a8a0c59705fe01c4132464b820607fc0b3812a8c8b19143b8864aa27f172c2fb51398a5a16ba003c007000a44e2081c103020207fa89ec22d048144ee41788f711c511563138454a2330e7c16347578a3a189c22c47558eaa1db43ab483384664462004c009000620ca89cc65505a9205628e84548f7f1efc40a4873915221ca89bc90911b121b647b88768f671ecc436513590da23dc464481991ee2062899c86f10f144c638f85f6911f1ee4447512f801200042c483e4919716c43dbc7b7119520d63dc883490df1edc43748338b96105a409c8f910250b0e1cf82c2902323dc408481b906623ac40d512d845a091a895c107026544a646e87d4a24f05240a68032a24b052c0a380328283050409f8032876f0e641db51238e06064c27251218c8e15bc324511f80ea099288ec519083a115288dc37d04320eda34ac391074d1a3e34a853d0d1d4466082866305c9445e24c848d21a908ee112823aa22b1dd43b6819106bd444e835863120d144463ba877300da01c40ff510f809204ca886c2a3054a3eca885c2130749) (ReplayFast.packedGroup 6 0x22cc929411982324a2c65048dd8c36447446e8814a56f21a43fe52b3809e491e2ba912ca343216c45984fd24a504668d08cd5248e4acc08c52b5917a22aa08cc05317d22e1c8d4821f043a33345618b3909fa01ec90c8b39170e3cb479b91e51e7a15a409781191dfd4ace10c91a8a563019403381fe8f771eec3fe52af8ade1712923d1a1248e4ab610e91a8a557078446052a981d218e43ecc7d911c1491e8d092472352079c10f8ccd15860ffc7e1845d08c232b466892a78c36115a943c043017e49960108094a48f2ce45f491a1248e46a2930c56924e149264628536a48f087c561807b1e1148fe2b78580a34333541b291a1250e3282914c4f9196d480630d864091bb331c20586f511b9468666a920123414866023913ca40309040e48ccd196e13e47e351ff9f7a15a47e651f58f26475e27e92a4a3432e1c66a91a102ea12fc1958cc1199a322c3478cb7027a1a8c3c9820709fa4a944578899095611ac8eb8053245a125c8f8c4931ed9475e7aa84971f9946865c38b39025e09048d051c7807e49c28e2c61d058946fe088866d05cd46de30e88e4a3434a647aa519d802e008c09951998fd2058a8c7c1f32401461e1cf9260a2d301248b45185873a46fa8abc51122ad0b1e11782c6a2d71a749245163873e47d28acc22f2431452610391b6a2170ef48e34911845e4992487c5132451148e3cc8522921b158c8b5490b87224672484c31d2291241e289924691ff0e7c91f48fd807647c247cc701231d23de1cb91fe91e30e448eb43d7877a0f5a475c3bd238923963d6864691bb144c8d048db807a456246bc225230922d63d091989153010c8b148a5807e461a168c22b05a10ea61c883a8856f0e5c15b428f84520a3a20dc3c108351496288852487c30efc1f043e7877e0f9a17bc39505ed095e113825684ab089c12a4259844e096215cc39705710ad61cb82b4882f0f0420b42f3872a0bca11ec225047908e61128238847f089411f42d784560b5a169c22b05a5217e1c8910a874b0e441d243a387220e8a1e9c3bd07a50f3e1de83ce88f30f0c23c43e3877e0f8a1f2c3bf07c911de1e1847689a7144c26944d78a26135a223c517088d1f7642f87dc90bb217c42e484190be2102416c85f10591f6642f87d883c322d40f040ff916a03fa3fac8b50fe9214645a88a48faf22d43eb47eb916a1faa00ac8510029203e428880e8f9721443e5483990a220e23ddc8a90f7522264548888912322a444848d591ba236a43fc8dd10fd208646e8820917723c445d47bd91e21ef2449c8f1112522664788898918f23fc47e48a391fe228a423c8ff108d207e47f881e917b242445e47cd92121f32450c90911412256484889490fb242443e48459212211241dc9091075231646b88e4914f235c453484f91ae213a421c8d71085221e475888690f723ac43d461591f21852442c8f91109200647b88008f6323dc3d8488d91ee22323b5c9110ed5230e485876a9183243c3b548bf921a1daa45ec9070ed5185646a86148b23231c2c848bb9186164245cc8c50b2114de45e8536900722ec29b4801917214da3ffc8c10a6d1ff645f853683c320040f047f98ffe07823eec80303c11f6e3fe81e08f9b1fe40f040ff8fba03fa3dec7db01fd02863e680a0802b1ef400a47bb8f7600523dac7b500291ec63d88014a2f708942b1917a868f0e4c1a3434987260d2226ac51309a912a628a84a88957145425544af8a2a12ba256c5150959112628b8448882b0f0420a441987821062209c3c1082511ee1e1847aa54b1444291451f8a22147a290c5110a41494e1099252a4830e6c92042438a32090a903c399240d48563bc9214a42708bc90952278462489a904c39b241148761e5921ca38316848e04241845a09028eac21123a9465e3d09196a3d317448f451c98cda47228afc3bd22bd464e1c99192826b08b409a5183877e460a8a5c39f2295448e2849122a4bf013c89e42c5873e0b12165c39f0595116628e8458852b08c414a429984620a6214bc231052d138628c84e088470f2421144538a3a114a228c51d08a1115e28e845686130e74184430d873a0c32187c39d061d120e1e5848286c70e6c1b1435d87360d721adc39b06b50996117826484c308bc1304267845e099a14dc23105350b8611982e085cb08cc172448b8796122a242c3cb0909097e117825e8977146c25d4307873a0c1a185c39d0615446e1cd911a85d308cc17442e384660b8a173c23305cd0a76118829c87eb0f1c1fa4489879612221d9c39907650ed61cc83b487630e641d8511d8c364472274c51909d1139628c84e489c7146427144e78a32139a92ac3c724bd48961979254a4230f2c90851fb846247ea2aac55524494a8e2bf91cca3b708648ed518d846646328b0c39d22c145061179140a54333543478cb70cea3f3294fc5710d194a767e6849f1f794a6e30e86488fbf03e416a87df02454a6608d8cb6a52f03c494ac06d04c54a4e0218094a523070c097528f82c24a3645787e991e21fa2163c25f04ca166c163528b99aa0d9494352898586036c06980948ff71fec0f05287996e3334942c4f924554a0e01f83d4a503048c93fd1e307a9205e4788816a4fb20fc44ec8b5113920f6478883ca4f70dd461e52738c3a190a08cc11924e549e69158ccca4ef034c93ac21b01e1)) (q (ReplayFast.packedGroup 6 0xdd466a534b8d5a1e2a9a4c613088d4d1e384835f268b199c3c5534384324d063d683b6a67f184c15b533d8b624cee3db8806a673084466653378cba1a4299ac18106d206b2999c3770f2a1a52998c4fd0f2614928cfc7a724d123de45888d5225222ac8dd80c50c22467c47b827301d54cbe08c84eb09e21d4c3818cc6a65b1de41b0532b8bb20a5a993c795264d4ca63d68648a64f1a5439588c710a94c96094812700654c8e99092daa5cf1e94973532190b622cc293531f8e06064c8da52d1a5a218e298ec527251a058a415c1830302331c64987031055188616182c90c420a6a969c20709d6149465b88af02364b4a98dc56d2633010498bc3cf262b08f4989c80f10d54c46062828301d247748dd87cea61f07d40be530b874a4b3c0b15309a24a0c32224c0cd08914c1638784e8a6071a8c09e84aca5ff050c18552e98d2a4bbc07442df8e120b7a96cc0d101e10b7e0ca82df06c54b4e3f48160920b22843f6482b883a067427347278e560ebe3fb8904857303540784119875e0ae43d281191056180c3938b87070230f484c917d0c8e0a8430b8297204920ae1d782b90f4a33349748ac30e4e02ec5c34727999a0d9496c92f1199a0ae41d787a50c06191c96c820722fa31c48a68cad019a18241b2837f187a324c0c08283056e4b4c41542b98e4e333415c8ca1042633541b293028e4f4c1466682b919aa0e1c0c880bb1586117465692ff09d613bc39352ff85724bfa982cccd057233545c384fd25ff0d9466692f1a45632828d2c143061919d604992748573335433a82b9199a07249149094857319d466a8b87234a0ae45614a018f5a10dc8be49fd80d2098a393ccc70e1e46d233ac3af199a19d4561845d195a186c66a87ad0732280c4ff914d224219242f385fb0b72155c393837d19261bdc9148ccd04221e4c1b292ba8e4f14741c687090f16199c217881508aa07bc06c829906c519d605d82b9875e1eb408c8cd5199a0d945c384fd17d20ae49788f3701262e1c27e82070f2628044fe8b39025e19d41ff8405080e4a947bb908120ee4294456811b0b12231c39352f1843e01dc13c826b236203c4852900101a216e413142b9987a1eb410f91a917d20ae4049832b236203c46458c71016610dc068824b0c8e097c30b9005053212be1508ff0857313f410387ad043e46a4188879317d22ce495288af11561fa48dd84af043e1eb403b826b236203c4638843701820ae4963c6090c8d469666682110f260d9427e8525115a22c43f79129234a06b294cc59704c5330609d8162895f4a640b243af86ca33446608ca1199a084c257878d0d2a216c459930b01760eba660c3af199a12bc66883650f4e4bfc66a48238326139a1d7cccd095e1dc466883af06ca2e1c650820726122e1c230845b158632b498280d5102a107496343af970e333425787a719aa13f4103878d19a20ebc2928cc125e10ebe25783af199a1dc4668846108b62b0c65680d51046115a986c18309ee135e37a84d6a5e30d94978482387fe03c2257c36519a212bc411838319421e7c66682130d2a216c45980bb26172b0c983c4610a4d208e411930719994c2696c92dea60f2e1c96c930599420d9491551b5883a139a411cb87104646d2963c4f1198d46d61b28cd1095e0dfc6498ccd25b2081c3ce8181236a14928c7c7ef0359208e5c38ccd25b212bc61e837f19260d9408c8cd1170e33342308ac308b632b496382070302463c969882305514b1e06a828105064b1a8c7c0d5170e324c0c08c3d13fe0a840d687ed108a0d2437786fd198e141420e845309ce0fb405c8197231d4c0e91492de895f334466a84af199a0d9497fcc3d0bde4bf405d8ac324524bfa980c41d08a94bfe3c892f123a94bf623080bb158512be6688cd50f220d945c384af199a13f4103852525e233062f78c3c895f2e1c6688cd50f220d9461e838d071e17bc1cd8ccd09fa081c230845b158632b410f851d01aa4a9445788ad1132231c395875f0dde1bd4663841d033a114c0ff84e907ba0fa409b846b095e330297dc41d25f3067438784e6a5ef240c45992a4a5eb0fa422952f388c23332978c8ad1162231c46a872b0ec218e296ac79f0d29046696a8ac30232333497482411f854b5605d92d4a5df1f5c42d52ed81a64462155c69505564bae4108858a5b71e8434a52d5a5aa2e1c96c8ccca5ab2e1c666811925aa4b6c56151b5a36a06b296dc20706ca4ba496f8ca106fe30f46498181035a1fcc3f79129104222b407482ab23aa031c2f392daa5d311742308cd1195a4b9e301914ca5ab4b5408c52e5835a4b8e3f788ad25494b5696a8241017210cc3a48fbd1f9a32dc249849f1f8a44ac7aa52e181a64b2296fc7a10d2a466c29252dd91aa18ea96dccd1229a32b296cc4fb196d4b5e4738684a5ab09047e352d38fea06b2945d28b01d1238642e88e0a48f011c92352d1a596149a967c7eb10b54b360c186f508da1352965c8b311bd4b2630e9118a58f31c4962c62722314b0e30982b8a58306040d647d981d61f6431d52bf911e219a95ec6f509a9046612081188ceb1e4c37892a5115a231c33a8728a5774a9439592a1918e22b233ac675196d04669508118a57309cc7e4519982764662393c55f079e21844338863100223143db86f30d0216ac2f48726a517031c656511d90b6) (ReplayFast.packedGroup 6 0x16248fb53b98962482a9dbc65b01fa11e29dac10702614ece462880aa7630e6c1ce82e305c24ebe29e801b22594eb632a8680a7572f7c1898c98a7534ea4189831916594ea6586831517b54e9e0238246a74b0e741cf93a380d2097a9d0c3930dee22f29cfc79f273b083c9745313a62608ea9a2c231045e0b12240c481097519ae3359344a69303349a4539b8ede1dfc3215399843a0ec29cbc03904ea15ac9cac08322fe08f29c9c05b0076020c9c8c7c307a14e3e0ce870f09c937b63c98dec811f033c06880328113023c0448032a5df4bbc1d4538d8d660c3a9c5c79309de1492888c77122220b2259cc21108ba2ce29c4c6a3027a0bda9c3c2c90c421dc488d538589fa06b29c1c13b0d3a12aa9c0c4fd18354dfe13a8fc8a6fb15b41ea472786e21c9a9bdcf2920ae09e47dc5195814e08c48ca537989ee13d469d5377840e060c27892e4a6eb0c7409c869f05ed31869ba8c6109e22dd29bac4ef09fa2dba9b9c14f09754dc610681628217043c08581fea63b083498e536f873606440ff51b583220d82695c1930842139a693c76d0e121c34890855695d3346422e8ae895f3117467c4af58532187c8da4adf95be352457c845d1a552b7e56f846108be349a56fcaf508b62b7a9b6c62701be115a9b5c34926d61a5296dc28306ce1bf40c592db06924dae4238854a6d3029c9afc5d905312086308836705060aa440e88212376216415b81d125a94a361c0928ca6bb084c96d531f8a0a4c7a9a9c19124114d1e3318690996f1bf465b48d9917a236299bc0c7040611748ef9330a65f1e74108935ca5fb04f435181e1107e0bd23fcc7f901d14bce02180bea5e3016c12b4ccd8c4e3332962c2c303ea0c3a950c5e105351cae37a872a8fd71fac41f527b89f208346f651a1820a0b826f6d2a525421ca266ac8410ed533461e583c909c5333606f82c8996f0a0c8ee8cb70691331e22a91fb0fe932b6656816291031f7444043af875e06b265bc847104d1c9e0c086f70e4e06b2656c7e90fb532860ba812e987b157c1e94b8780924512561c049017d20ae0c184d4868f07bc2734185830a0d1a3fac0df2589199e3db8862823332b4333811919a9199e3338dec82331fd4663882b023230f41ba9343194120ae5c38667198e333408c8ac3105633543d28603266e1df43a9482b999a2b0c108882b19424b6c42d88b3196e13e49294cc799a24bcc656cac3170f02ec3fa46678fea02ec5c387f50a163354333927b1941324e1cd934697d3011495880328ccf199c3fa8ccd15861184668811926852e1e66684eb10564bc2501c3e908a120ae3fa8ccd023220ac9a18cd093ff05c402288dda5620252415d2fd0ccd1fd66668a0319aa46845c388dd1942081408c8c3d06e64b6c42d87f5105633443d286030ea64cbc3829335192520ae46e8ca1170e2fa461e8373016602e45018cd50f424684102866708b632b406a882b23fa13c4663841d18e220543b889fea3434684666533383de03c28d0c8dd19421e848d084eb170e08142828cc7187a060c93cc37323f946d62f18814a3432e1c46e8ca119aa0ddc27592789bdb04649798cd10f4a180c3a987550ef21bfc3208c8b8ae21a42638c70323692fa68d08ac311ba32843338ccd08c211746688cad0f4a180c30d93370c820e7c1ce85b918e2322c19a826117d20c4c1258deca34333546668a03970e2374650820523424cca46ec8dd170e333408c935323b233524ffca0313fe13c49978cc7085e065c22983ed00654d4e08c91d319a230f41bc85ef26a6046421b906a82cb081c08d8165246923765c38ac326be237466a535fa5e633443d68399199a4cde3338119140627fc22e8cad0a3a186c30186410b7216fc8d9874f266e1e2a46ed2f319a2080c333935f03ce333422e879309fa32b446e9367914222ac952535fa5e633443d68119076d4bce97986678cce02ec9af8c3ca6cb14ec2a58690a6c715fc8de535fa6be2e1c333811923b2418c1b98ca0a6bf4d7c66a53618af644b29afcb87023230f41bc9062a673226445752d3914622b2945c07b01d547f634a81ad0fea216a59cc0c701d1199e08c8a0313fe2ce46508c3d1c7e38ec831837306ea0d9c5c38cd51926064438291fd2412029c945829925a618743d2917d0c921e2c333859524c54b4e59c8ca115864b4c66852dfa6260f52969c119187a418c1b98b8706ce324c0c8837519aa47f4053928b053233343d0933925be02f496985e7085e1154656935d8c1e4aa606392a8a5a7418c84c8755054a091c7e1528b8a7617648de9229a1320a947e14b39958604646668b390432476c9a183b719aa33443b68c3d245217bc8318c7121320dbc649819106c20a4c303857721361c849454b3982322ce466887ad076e078c5c38c3d0232418c1bc836d19aa324c30191fd22fa191c053861705312ce65c38119199a1e7461e906306f20db466a8c93233e1e9c59c83b70766078c18891fd228a010c0248f331ee605540d392d321294a2e99c91d5212a22c4216912908aa4a2a9adc25b05b200ca8e9c7ad23a54d660c6818f00654d5e0ca81fea6ab04e40b151d9843e47629a9c4fd06f2419a3fcd1290ff1236646c8638a51b06448fe4165a51a05929a8c57d0d2148a610891e1245247529a7c76f0eee1d4a9a6c28320394b7e275850b25be))) (q (q (ReplayFast.packedGroup 6 0x1e4c3964ba9976213bc5d451778e1e06741b05175843a0cc48d4513f8a2213e433c8523246e1b12897c7a522e93be633385ae9dcb09c42d84edb82164812764c5971cd1224644888369d0b0a642a182629ceb054c2624e7382f205ac0ff4e71832613a2737c2790ca603f49ff94069cdb162402e83e49ac316246b04e6985f2099272fc58b25e1394e2c485b09c5f0be41724e198d6a4dca707c0fd05ae0a2c11f4db3a57e0f5266bc4d9243931d6020937c988723142d6c2d7114a0dc434143a58f360e9441c86c4849f093c71443898ad6195411e82d5051720bc402424f8b5a36f46ba824e84a31b8c8f2424f84a2093a144c5710cc21b7c34842519b2e126c24f825084a708148fe42519cb20e24723424f849e4f8c701424f9c36365c12782531cb1093e07c856d00820ef4122822707360e7c32a92df11b608f4621824f04a2092c63a828905161eea639c1ad0d9223bc3f842538ada01041cd83991c32094c1ea886b101e385c15083870e8e36ca129c09f048a0e7c7078e2f01f2310c636856d00820ef4113824b04a645da621c39b073a0e7c66b8c730506310a717c39b073238bc7394e199ca615b40208e5f1c323b2272fc39b073238ba729ce0f085e394a70cc2a127e1367607e8d9c9c2f15b4020823e9c1f0a84703c56d00824fc21c4c39b073207243a483889b3b196c23d45ad9c4a36f46ba85ad1c5136564348c818ada01041e945ad8b5a0e6c1cc8c69991e32641b38c348b5b0e741cc8c691b3a127c73a85ad1cbe1b8c19a45ad9b3a127c73a84951cda198424d8e6f0ada01041228269047a202440388d30f6e320414f85ad0e261d147398d6f8b9a17da2d6c2450d1e1a4c35c86df0aee39c4739858b0b5a18c47344c81a7c6381a634c24507360e741cc8c691b2a125424f849b1ade0bb46408c8306ce30b26b7ce0f0ada01046b782a527d9384e1b58c309c1f4cac70c8e0f1c2615dc9e44d6f9df23a147728e170cc21b8c76d8d6e9dd71b8c3484edb8a761a4276ac6e30d1d36569f18d9498d30d041cd839d190209141cf8c6904962f6241cc85d11e91ffe16b88390ffd3b4693786829cc314eca0a4e2f8e8e0e1a3dfc7bf10d535d66ba93b11b79379e0ae90129aeb0b346ba856d0ad639826bace291bce365c6ba86b927ce38bc24f915f10ce231434086531c8138be7178e589aeb4f9c6ba8495093e38bc7754d759da24c646ba82449da30e741cc83349d77016c13593949c5f0e6c1ce93dc9bcf0e6c1ce91a09aeb09a47104d6f87360e7c14b4d6b8d821a02170c58900ba16bc040845f07c909161228e1b05c2379a2fad1710be9358602e943c848b09148978561044a1df40f88d6b1ac235d4214843309ce38bc1df85891ade08ec4028809100e234c3db93fd26263aec76a85cb227e2004389871d0c9a196c76d8ed10afa120c25e868aa7fb50cc6b04d6fa25e09146f382791add4c4e2c48d878c6216ba6bacd751ac135ee04092030b5d35d61e6940f048935867148d611ad6091489785611aea09e4989942e9aeb379c6b7d3a51ac935866f393a51ad638a46f393f9048a44bc2b093fd07a62184436943f1ade35841508d87085e35d46bd9441813e174421e8416a87f21ac4078d6b048a44bc13c88d6a81f379c21a8429281e50d26b5c245007201046f3943f274a10d46b5543f9bce4e941228039008244bc6f393fd1ad635bc6c384291af600246ba543d887a0f92a1dc435081150be122803907a54f961a093e4a26710a4204512fa85e3932004c43d001244cc8974e2f9bce4ff471754398b1216ba122c2451b7950de8998416848b379c117839f073a0912a1ace29286710d472954318cc24812a17cde7073a0e7c89b542d80760f543e18080a79f4f3c11d542b82a6404aa14c8730ff9509e13d803b10d6218c3e587b701060c748fb53f987360e741cf829727f20a52a12c7c9283521fe43f889aa84723cc0b054218aee1d14345541f89b2120a9d4d3a917ad507624f8f62a77701049dd823ca837017404154198d820462a0bc03d02ba09d49ca54158a961a329e1c1532785504e330920aa823005c0118130a6774cec2d653bb900e1edc9dd4ea380ba057404142e187360e741cf82e305c2151401182669cc30e6c1ce8ea327ba3982a07c77d07361e1c1ce839f281e150c2f2826700420a52a07c39b073e0a8414b8e02a81b203443488eaa817178c057829ca813227446053ffa7fe11e2a03c03911ad501699d85aea807174420b51778f6245da99ec561267a235aa00d17f04752a1e1ce839906651ed643787b4950b2a1418b8a86a7ff224440653fd873a0e7c9fdc5a100ea099a9fcc5430042099a9fbc1c30ea14fd62b3823f22e244fa9f9c56d00824fb29f8d2df047d0f862c483e0a7df193423d53eda79e08fa33ec80b118a19f29f5c6610d154fa63c78908a7cf0e6c1ce81110cda0ba22f9c8d30be54f960018005051e206c16b4cdf9a160c7466f53e387360e7c9e2532b87360e7c99553e18242499c34053df887a32aa9eec66305c54f6e1b48c94a7b30d0464a53d7873a0e640ba93d58dc60cda9e9d3cf04794f463308c8aa79f20349e6c86907a54f2e0e2910ea4fb49f49c453c98cc21d1434953c796fa2dec1b58b88a78b029c14a53c38d720cda9e0c589277f01741f353bd807a04848a9823ca777) (ReplayFast.packedGroup 6 0x1624064946107ee38ca064c5890b163ac4064849f092a364ca2f40c99d6200fc2c4858b02ae35442c385290a5e14c429985830a36143c28e85a728be1b8c1ea886110d622343f28d5524aa1b9c1ff80551ae64c546f593ff113e03ec23d84792026048c3d88183027612b40ac949f019251326aaceb1007e14a40ab85890b16169ca2f86e307aa2184417852f0b0637cc6aa93151cca198c172802304c94c5628d80f91cea404a6aac2eb05f2399407c82d48b4f3ac401f85890b16055c2c385850a5214bc93886bf0b4e37a401f83d510ce231434192710622354428d850f0a3a49546aa88bf107a3adc73282f305f22f5a75bc03f07aa218441780f905aa4dd48094d558a321bd45f14d518a3614746aa92551aa13ac62c4858b02ae14a4297947f1b3651ac96f8d250082227ca2f849324e20f542d393149d534ecc11e4d93a552227a409c86502b7234c2f841578b161624a488529292a4ffc0ab8d7302b6204c08a815d2442227c6c9946116620fdc7584d9381f612546f3489f8a3614746fc92551d59204e0ad858b0b1252440ab8d7304f65254294877b0ee61694a3f8d9b28d6204c0828833009200e40a982eb026608f40e181c51016210c19486b90d1e4f7c3a9415b8b161624a4881571ae609eca4a93ff0a52160ca2f86c102b651fc6cd946b102600e40a9823d1d5220344058eb70f92231421a9475293a51842498eac82b71dcc3c085a50dda055c28d8115244213120abd4950b12526c6c9858b29221014a3093ff0b120ffc7569497293203ec6aa85870a5214bc29885330a1e0f54809886110d6056c0ab888d0fca11ec23c8123095a060c44f87dd0196527aa50c2770479527e28e8ca4a93b14a42978d6aa92f1254a4b549b82e6204aa4cc03f292f1014a3054958b161624a4894951b2652646f981f90f020c2c2c192130b161624a4894951b2635cc0ae949729321dcc3c085a5242e1bb45988eb18b124aa47568495092251842198eb0a933162c29485830a36146428e92550dce0ffc6f58d5f07ee008c07c815d28c2404c24a84851bf1525e0fc8781061616242c5858324420ffc9098df2a92b07e43c0830b0b161624a4885290b060454a3f946b04ee204c0a981731ae600e411e880d0f9251d46f9808300aa0992a3ac6e700aa020a6b9c51b0a3a35cc92a8d5e9027162c2c494910b4a0454a3f946b04ee525490b86b910263adc7548041007251d4a304ea98b1214a411e880d100e21a43db85b50c62525ca3083f71d51525e29483d2a92b16943b9851b0f02524e37684c4a923146c28e8e7b24aa37baa47c279280d52360248130a8d7146c28e946aa7bf204c9ef548b814e0a629efd47f1b8134963719464906309e46b348139b36394440988310d724b7c2178435086e3a5474c8e9b099234942178e9528c2158428d851d1d2e10f474992551be209b42d888d1101e08f401c83ff1ad9349628c851d194d302668984f91a4920c64098d9b25be394428d85190a3a10bca45827704da10dc725883124aa1b8c73d8e811cfa39fc21e848d0992344a418c6e31bdd204ea46948f27be366c7288c0907ee158496f81f90f02518474c8df128ca0c3473c88331cc6196c07e82ed05aa20c441a88131016095c000823c98134f7c6cd92df086a302474c548f9b364b7ca46948f086a3a62a47c51d0a364954a4693df1813146428e842f086a3a5474984371d363a5c264843d181152369ef8e5129171584a44c04127a5521e264843d194d4f7e728826d1bd210bc72881190b52147428d92550f0a1dcc7198e3f0c924f7c71b54858a3214740548422a90707f40f580f0a90305cc90b4e8f9df63bd43918e8ea8ff497c6cd547d9d9a132477447ff81fa196c3ff51f789fa34ca3fbc7f70ed5199e33391f69d6f146c28e858b0b123adaa3dc46d1a2951e6082812aa8ef10146ae54759ace0fec719547381fa0b5aa38c43d28a951be2c5805b04e609528b7c56122dd3ade75b92551bfd50be0e38519285d51b62ec829aa8d7162c2c48db924aa373aa34c3c3092623f288ecbc31b4f084c3d0911d0751364e28d851d0b1616246c992551b4d519e21e8d12a8cb05d490b48819102111aa31c43d1ba9518628d851d0b1616246f892551d25517e28d851d1c02495475c4eb18a3614742c585891bf64954758545d8bb2181aa2dc4f9199136762648d9ca8b31b0ca2bc8ef117d5156031858f07c9514e28581caa2b7194c933915aa8a3146c28c84852422008c2a286e6a89f071c097544d91321f6aa25c06b0dcd512643083ce8f8b132438e8d348bef1f043e287b311a60f9429485f6a88f1ee44335445a86604825d8c519176234d42788d3aa887146428e943f815e178c211543d8cc60b9aa19c7e110ce0f42a17c7490a19503e01080be8197032406587b09da3124c76853ff8a3614648fe53fd80a204c29f8c10502614fb61359392a4cf499c34152e988ba084406392e8a79315a4809533f819a4cfa9d8c4c30d1d4e569658524a6fb1e143b98642a5bb4b741d453738f3a11848ea92cba59618ea96ed2dd10b1473643587cb239a506a96fc51b0a3249ba954c661242149be08384849887195407c83d510c221ac433882f0fca310a8fec3cb2391473643187b710d61f2c43087b30b120b84736805d0b5e02043078209255146862bd91cc8e5b)) (q (ReplayFast.packedGroup 6 0x3484691887508c21f2c0404831900600244188e3e906f130c34848318ab61b9c98988c90f6639b421e84291c6d200e20292a90dce146428e85a51afe10d4219842926fa362c6c18d791afa18c421e84c91a4511be029846e8f8b301c60a845b182d11be0078e2c8013003c00480531c5910465d48baa8013003c0048dcb04f21f146b64009801e11bc401815725521b9c2148433080a10d4418855b106e37646e98dd51aba03ec0048410906f1b9c28c851d04f239146c18d79290e35f2418cde304f2362a401cd9b1a4a388a3e2c4051c5911be13b827b28ee372a0fed1e30245069e0a99216801f003c9548e44801f1b9c2d2800f26c6069c6cd93df1a4a378c743827708dd069e0078e57007e1b9c2af815707aa2184446886d01f64d8c0d381fd086e37720fec42f1ba6132423d853528c6104a0d3c42f001e4d8c0d3803f0abe055c1ea8861111a11cc13b8831086e38dc7258e231b3a1b8c0fe8e1c834f00fc2af815707aa218c3db886b101e1f94430888d019216c435c81a70abe00fc0ab83d510d6203c11e8de2834f10bc07d8123047a374c21b8ddd034e13249f791e688df157c28d85a51b364f7c6f18041047a4eec40686b90f9213140a981732836362a007c00f1a4a366c07d846e8f131e649bb446f9a4a366c01f855f02ae0f5443587e50dc6146c73a8120834f37740d38dc8801f003c711827704f611ba238cd171a6e1174573446f9b824e9c6b3400f8dce157c007947f02ae00fc1ea88630f6e4c4c71f400f8dce003c2af93190abe0f3c43187b726263752007c6e702ae12346cd800f007601046ae8ddd02e60f9e0e2812e801f157c1df80c90a321e243e287b308de200400783e708da27ba237c51b0a3211bc2388cba8f8b21841e947898abe171c2e594851ba64eec11e86b9281a52046bc44738dce0efc06481f90f021694239947f1b3636e496f82250ac237e43c487c51a4a37bc1868277106637ac32d88031be220dc9ef823d1bfe20146b9880090071694239947f1b72366c96f8df90f121f146928def04ee1e143b98519085210cc21a8df51bee19046fd8dff099218c460f47c59c02124c2478eb11be11e262398d9b28fe36e496f8df90ac2200c70087890ca6054c3e28df1106e364c93847c59c024b7c6fc877b0ee614642148433086a37d46fd8dff0e9a1f12401c4731b3651fc6dc85611a4a37bc13b88031be220dc98b48038b4a11cca3f8db91b3634946f782770f0a1dcc21a8df70c8237fc3188c168f1316942398d9b28fe36e43b987811c021e243768def04ee1b0460c478982ea2cc2239c8031c02055c2398df1106e157c1ea886b0fca35440fc877303d61e0428c90130246054c0d08789242e37ec371850d0e9237bc18683b510df4eac642478990061e24700480382ae11cc6f888370abe0f5443388c519c237e46a8865320261a040a98d928f13055c37384731be220dc2af83d510c222344368ce11bf235444018df5099211ec29a87890825200e0ab84731be220dc2af83d510ca234c43187b7019210bca428df71bfe171c29d854b0c6217c42d587130d721a32239cce11bf235440ab86e70a3214742028d5f1bee00dc2148df5087a1044689855b099237fc2188dfa882301741df80c90a36146428e843d147634446898e6d08e621d443780150822200a670c157022a1b9c0fc851b0f02146428e85a5079611ac8e4830f1b6e37c42028df7255248442428df30a9600a418884231bea10f46888ce10d4604f493e84aa9b6f146c6a881570abe20dc95492111c02193493890130d7239d26a8c51b0a3203ec07c8df923fa37aa41bc03f008251fc6dc4789887a37da0fec77303d601a417c8e69066a151417183b705f21e240fe8d5082af055c3738e83106e4aa4762803d0ac23a6c24a8db71d0209dc9e94e9b906e4aa4762803d0ac2055c06481f90f0237c474c84911d3636dc73c8277047a201c3db92210d723bd418585af1d2e198c3188ed6a443201c3db8561019216c277ac069019216bc74b82650c62151476bd4211d4136de28d86e302f6131241bc1571c5a3b1401e856102ae045428d8519093e36dc70083cb239212149088e7701e6008c2a2864d106e0b541758264906f4f3441b4ec582ae3b1476b8ef51b96127c6f24ef5822a146c28c9221093e3bd46db52218a36146474c8ef5890a4ebc9084ee18a7a44b276bcec525524d8c6ec4ec582ae1b9c24a84971b963a949d38e8387ba37a62d284089aab15fc7754157880a1b9c029843302ad23462b080c902a608f440387b71b2616c20abcec51dc235542488dd91afe3b4c2b0827900720174468808302a605740ab8e8091a31f043e587b311a239b4989843d1dd2109c7604d559dc237746c18ed70ac209e401c8d550f9623449898de89aab360c02e8e831aaa020a770d2211dea125c7705221893a12447764ec58a36146428e92a9090a4844014854b08463b1424e8de51b1a3b3c9108edc9d8b37746c18ed71d8a488613c843d280e39b4439c87310193ac62198dfa9d073a0c6c18ea3806e3a8a6f9c7730a361e0491094929bd310d47794d938d72485a6b9c5c70b9652146fa4d5582a6055a373c6e71c6535461a582c6913f501411e46e78a3a146c92a8de88b4f070c561458390c20f52299c4970d0114c601182e482af146c37184c48193) (q (ReplayFast.packedGroup 6 0x41c0955527806200bc16f923ca8470c74a1151598dee0dbc8ac5525826e0c3a9ddc511277625528abc4f10306455a971c3cb271e29c28b7c4fd25c645baa3ac21128e9548e2ee8296a8471e3c100811b0cf2508aa90cb5702362f7aa8fc405087154763bc87710e9e10dc3a8551b857a0d8a962c231045e08cc96247eb8fd64e22a8cc24b27111fae3f59370a28f451c9be5517842211742935515886e1912a89c5450a9618a2a11c1390d3e508aa88c6632411543e5b48369185d543618583090296098aa85c199053154260fa80f0aa0f1de43bf82db2a07540c18748739d6221cc9e055058c0619128d5d1ab08711ffe11587feaa0707b41b15501841a44faa7fc5d30c0d53f61178233061148de2ee948a835748dc363416184024a9445788ad0fd21fbc0d581609abf188c6af54fb8f1e19e436254f9829e3864336830ea9ef53cc70c54f5809204b2a79c233079619b42ab49bd937626f42ab54f1862e4df2947c20d02364a3c91a5317846208bc98b53afa75e2c7a365c6610d211b1e365875b0d8d53be07081fe951f081c54754e58a7216fca728093097e15e493a840901a20fd2a76c0ab053153ae27481ed09754c2e09d930aa9d330c41918b1ea9cf16fca6e54e58b7e191294bc9fd252d538e08d81ae9047064c28384e68a1314244115423a8461b12a70c34b052d537e3eb884aa9bb180432252f7829e0c3a396c2010f1e13f497b872ca80f024ca0354db827a12aaa6ccb85023632d29d7d3af16d12a9610682091549535e2178452a9ab1e6461354d380d6114aa68c79d299533561ca86a319aa4e22a67c79309f24a92674c323062a33a2a66c4fd06ee4fbaa65c139263953260f6830e85eb04e417a52c1840e0db496054c789ce13840cb9204a98b0dcc5c254c38f3a149a924d2490d05530692a8408a97f50340ff54bd8b124cf2a5dc04107a952e602e93d3287150160249404a96f02e489254b58d3e0c7436454b387d218a2a58c10d03fd52be391871f21b552b60ce8195091152ae0a7830ca953476c34754a787021d4a9e7c041279d17ce2f988088e570434a3343af88b62f220d8c183075e1caa0d7c1af039a06c23fbc5110fee45ba0d5c1d50355529624f8e06a94749548e182c2995713a42864ac199562b04553c45d19952a865538aa1293f116c552549d864a2d1aa4dc07104c94c2e105930aa8af0294a2b444d889a10e2a4ccd1706fa4512a4bc06709755256282874ca92706741b1549180ea098aa43c6e306791f0e3e18086a89b01c4a26548180b64d6a67bccf708ba3412a3bc8390d9151d634f913ea81b07bca0682c2a8d706740c9838ca8cf0d3417354638d3e04e4955546180d2019c187545f8f320834293540f802e503aa2bc1b5017d4e160249384a89b0bfc132542199c20e3a990c21326413c3601b8f0ca81b0d440568620a80f035493a54058f0e1e140e19401820604aa9f7d2532336217a990c7a12642217a9e9d20301014f3610f91a8a7771bf495a53af823630d29d5cc3f023219e461a5385838604ac9bfc029017d4df634f86c8a6b700ec9ad5379a56e457a62bc45d18ad4d6e04093358f8623aa998d4570d914c5e06982c2a62b0af43145313842e03c297ec03f093e4b3632a9260a507195407c82d69df33be41e9527d8b1616ba93dcc0506f22d6a93cc0f9106149c65e78b5506ee2f0a298c2f90a6239a2910c18d022501f601c807c8fff0f0c3ff515b892e456a707c65b1c1d379e2af8de69db74aa476d51e78a2a4bf2693c7791a4d4726119935aa30b15448c24d6b8aba35aa290c4ed0a4145d62af93189b0f156c6c3513f8f1e44fa8b7c207270945663c9927a9b934e948ac45938b2637224aac20712a935761088d5ca2ab00f411e512f8abe4a0a891c39b225d44462ad93129deb13c49bc4ef381b6444276bc4f52599243e27a890e8a47144429149098f322422762c7ad23513ac601c916e9cbf09cc72f44818d5a1202695c5071a553a6e103933098e3141463848ff8e1a23fa47ec3bd11f9236e11288da90bf1e8442f4e8781aa4a9a6fec519224511ce2398dfc9d0708cc11883871ceb0e3c0c883629c03157c4754875892e21d26ffc56907a937ee08181329bf313b49294df78b2616543c542f58d3e0bd26fac0a7014644626f9c4350c8937c60c984e49bdf1dfc3bc866f247937ae383819308fa141c2724ddd8bb6108a6e4c5d30ade155a6dcc06f03fd36de13d937e84ab162c12a407d84d6500403e4d93848a09ac6b24d8b8cd60b9a6c1c51d01aa07fa6bcc22f078e16848d9495589e24a924a9c95312aa155a6b9cb7d1932046c5964d5f8c3e155a6aec0c508c2477c8ea4d51840e1e8493c490b8f42242a691c5ef0f2218e268bc0a7053533863b887790e9932ee3d59174983f08641da4521920e4b4c2904ba9840e06aa573c205266928ee18b831516a127be45b885d232d21d601e915a9063195416a480383862e1a237c6630d19003e01e9155047900260078e2d00121b9c3c287730a3a1694401805d08de055c01b88310bce156c3208e3f262618c44678d171a6e1f2422e8080906311bc9548831086a3b62418c1570dce146428e8433085210d47798ecd28fa519a237c6e71006017423780092552146428e85a527be4df44188de31db200e421984291de63b34a3e843d1cda) (ReplayFast.packedGroup 6 0x3ae97780eaa59f01ec9b892cf232d56e63d593ccab6f16ecadb53078f3a4c1aadbc5c1236556d63d1874cab670fa49b6530784224c1aad8c323232d021e12582f6810b021c0008084ab0f561cac4d58904ee09c47d4459d8b3a1e2aad7d05520b21c7482d418f8252049c1cf925d03fe063c99255ada68a00cc92e8069059156ae11782caab5313cc236910681d34bbc07455a7828605f28a9d1530239569610786c6a82b15dca0a8606ab470f241e2854d0a7e181c21c55a18cc2120aacfd073212a126c7b9559daaf641dc854849f1eed566e24d9074ab3314e42a18606a73f117c9cf5587a0ae561c7dc559789e619e49184e13985e384c61f5595a8ee0ea2ac9d077213a12547bb55918baa181aac7c7790eda190aac6c5b90b7e46ca9b5d11320c5209e3bc876d0c8d07462de85b7236507360a1833c824b0d9c141879f0c22049415b81d103ae4daa092c8272376211c4298349039a4b52004c0091ca1047e3d48648800b0494002811eab1715bc2a185d50daa17129cac79d040e4e52ac2c3c72b0955a615e922c9a1b1e743c98d0c976b13ec2768bb4983b307461284f716c52d8627d8b6090eb15ac43a52db84264b6a8b5c4ed22d54c562ee93149fd715b47f55551838a55a2a7cc5e72aa133a63cb8ce885eb0c7417a54ab8d6a53e2224c613089114263818508a9231ad4a5544818b4252420a4c149090134ae3858d2aa6a70e049a948818a2e2202a4bc06b292d562680182691f91561e1368ff4ab0b16642ab55838be245941e75175a0ae3ee48ba8ff4ab031414241557f808e4d82abec26d200955ae5338a6f08da2972a44cfc31c0e41ca8bac26d22e948b603492cc9fcb1de43bf84bb03da13927adc56d29110ebe1d78bca9eb33d647f28f5a9eb3124c24f8f589f5715a401f849f1f5547c6ab591f12459405e80b9068aaf755ec7be84991ed955ee24e849b20f955e67e1909704da3ffa80bcfbb04da3fda5a8c32116a13e2e18b8bee9e433c847c5827904d6405aabbc59b04c155d670c84c4a62b166c98a554d9e52415c1398ff4a807158402e9180a5af2f0c5e68317178140368558fed9e7609e47e543af875e2f12676cf3f201209cc8604b91972233b2470c8e125a93f566008bf5062e308a470c8e12a993ec604f94029f5f09ac0404b6d989a2db41b48c469e433c84788826d1ea12d862768b609f574b5c1e947bb80c61eea7c5cfe704e63eba62acc5d18b6116c62a4f898ad23fb27c2cf851f16124c7c44f4586420c6c6204f2384ea3c5278bd55522153c4e07d849520253c2e219874c9e0f3eac78b8f131e0e09c47854f179e2e09dc1348f229e2f3c5c7a24fab9f5609ec13782751f613eae8068fab04e63f52806c27904d640327f5c5650abe3faa87ac5610ace15b487a52cd8b36098a8ffd0af093e3dea86ac04125993c5e1368f169e9f162c7a4c26d26793d1e01d92609e0b47fc2b5856d20f93c0e781849f092a4352781d0cd092e4322780cf471e023c0c2498f049e8f3d1c24f84951e9d3d1e7a484971e8d3f9624a8fe4aabb09acaae55738c623ceaab8c6550d0555be1508f64aad30124a9452b9a5723ce4ab48f08a57355bc95c8fa8aadf09e41359002aadb3ce413b8f08aad748b424b849f20e955a613c826d1e29559e3298682882f21dc20b4fd99fb23d5c24b8fdeaacb3cec78482a11e4955661359558aac73fd4794826b1f71558684c82a12049557e2d486c6a01709e48c04fada05641a414f8fc880fb016c03e4ce786d2339a78fd00b1f5a3c7c7874fad84de09d47d6500ba0163f441358f409e3f09a478f4b3b862e2ceaaaec05b2301556602d9558aab70af4a9955598ace460601c918104791f0e475803b0f854f3e11993ceaaaf00fc24f9260aaab017402d8ffa958f19b45635553807a3c02aa8c56521f133b66768b96aa7b2cfca9e55419f9240ac15090aaa21b407c1508fbca0433efc1509020967f4434816829f1f952c1e5838b3eaa7b407483582a11f753e868dd933e99db33b41b68c4e99cf06041294cd9863a336259fd5412a791b1e3cd86c7075128ee51d8ce706462cfa7c9cfa109263e4a5d4c18309e22ea2a40c56d2901553e3cf83a885e71a7c179554d8f3e18e28f8d1f11ee94b463ce92d0a647084c3d093229893235431b4b9198922e441b38b70aa97107422955498f3e18dc47092d498930dcc1b48c48a96f02cca5b550ba482542c90454b38d3a12a2583d541041608145834ce79476339a6f6c599296520e633c84f91bd91b1e41c86c6a3af1e3c8eb554587d212eaa7bc2130a4d4f3eaa280329597187c1f494f6958f04442444a8b8ada4f3a542ca8b150a0c8c18e8ac695172b64545831515950bee17d8362aa8f46a40f2830ca8e71954a3954eb8ef21dfca7554678f0e1e143bf830f03fe519caa2c7870f0a0424a5855438b320fd2682c0d508a533a63cc879b1a092d1e2b6935a96832d0418b8b4699bf33a466f55418426081c1068b0282c31e740b0553b8a7254eaa9fc9e702320c8c4a5550983ca5422a9ecb4504022e5aa9dc53b0c5154e62b2935aaa5b1e1c3bc87850ee254b2a9bc7870f0a54d605280a303fd52fe3c38785057a0afca5f51678f0e1e14a9194ed22cd54ce2ee8298aa63102425f83f4aa5f02b40ff552da41e099aa95c4fb27dd4cce0f19332aa53))))) (q (q (q (ReplayFast.packedGroup 6 0x22341f084770359106e2c88e2b085e10dc71a85170a22396c2ae875d079e218c44284630c56219c453886110da005428984130836171c2ac86071c2a1c4c280475d8aba126424f84931d8636bc76f80ff07c23abc9dc854b07fe15646c08e1511d621dc20d40ff8a2e144c07f4591886a39522acc5170a26144468b948b25f2115469044659d863afc6bb95f91b51106e28b8513013e174420d42f58c62145c28884631116203ca4742d38a5a17c213fc5170a2257d423181d3910a21e200ac3d9002902861529130802b38ac72d853d0ab2005405081d305a600fc17a8499079e218413f888d08ed0bd629e85591de236bc0ef8883110a1ecc43183e1079e3abc24993b91dbd0b4e0e9853d0ab237841e9827f90c2218c3d9888507c2077c7788ee71d6a126425884830a2e145421c841d1a21077e28b85112bdd074e2bd85590a2e144c28881dd10c2218c3d9886d110a0f8423181d3081610542098003012e027c29a81df1c6215646f08e430a7a14ec258848325f20a6c70a84991eb616a493041df8af636fa0eecc81079e12646ed41d39c6215642bd8e3503ba077c7f181d31bad077e0208de11c850776258853d0a72120c9028023083a0fd20ecc4b10905028672d85590142124c0e9c477111e219c1e740a1886e028207fc8710f6621ec430841500060f4a050ce5b002a13ac28b85150a2203fc1f080a1093e457c431888508c618c40d6cee71d6a12c469740ff8ab2145c289851110e21ecc443887b10c2118c1e986310006105476540a18a7a145c28880a108c618c47738db527723ad2050c53d0ab2145c2898883110a21b443183d300061054050842d1d7e4ee475340159cb606b4727856f0aea0bd4430827f10da00546c495f5085a35da00ac863110a218443685170a223954afa846508c600542168dd0802b005403c8f5a814310b46d44015807621ac407917b09d61f942ac876703b2074c3ae801511b6505c7ad85ef00f63eac63987ce802b145443087b30a2e0f8c071886d2bea00ec43587cb002a1ef49cb808304d6028432a87d119ae1f4c05480a71c15028642485150f66145c1f1880f22f6089441783bd0ab21da43b3876303b207740508e17054217ac1a4880105a6164442082f6814314543d9851707c6203c43695f50ab237841de8e17044a1da43b381d903ba077c15085eb014220043d880ff1171005607180150f7b01ec7ad40158a2a1ecc28b83e3044a156401d8de1101e1f2c1de87690ece07640ee9397010609ac45d8e170bd6200432a87bd002a025c3e98cd79b4a36846cf91c11b211f4e0e28ac28fa321ac4078eb28f9f127c00242d38caa0b4a17ac55911d636246ad804123a109fe43388a705ea36246c0849904fd0bd643087b30a7a156428b85150076378417a8499093e3b7c6d793b92bd63aba17ac867114e395413f8e48856f136476388eb10c221b4afa84371ded06b672d8e4f1bbe14f42ac85170a2a0adc02a806b05ea0f3c43088670f6621b444688a707c657d423b827f1d563a9c7578cd703590bd615b806b00aa15d46ef85170a2a126424f849305ea21843d983e31b6257fc75542f59902376c6c795f91bad0ade2ba8ddf1aae0bd44308c8123a2457c01a82b71b1d0bd66ab81ad008a0ade0b98094835b15d40d68dbe84ff144c28895fc835b377caf495cf00823204435880f22f6219c45388c50fca204403b85590ed2144c0ec81d303be144407387d30f9e1f4440b883d23761fbc75982b7257e17bc7ad8d99093e3eac2808683035a14bc32a8123000a0bd4006832504b209fa95fcc8110d6203c46d8d989d670a8470b4ddf9bbe57a4ae780770ed2074c0ef875d0c6e237c3eb80e69bc3124c95f4ddf9bc23bdc2bd8dde9aaf038c6ab805500d6145c28a85112bd2119444187b307c636c675985751b99355e071853d0a2e14542888db1093e124caf395e908ca220c44287b310c647440008d5707c615d46e68d8f2772375aaf3c0e30ab2145c28896032bce0f4a6d8c0e30ab236c295fc3d5257e11da765cef1085a3b2a23bc5130a2a194c23b56038082355c6f0c56f0aea37826d8c5170a221194ae583ce9aaf00fc01a85410a7e143c6ab8db101de03b408180b3006558060548032abff010428985112bf60f5c430886710da229cafa8ea7085a3abcafec71d0a0157ee24c849f1d5e3694afcc1732aa157de0548814abeb145c28985cb082557ce04087cb11150f8628b851507c157c613b9154abdf18c423155ed820e00caaf5c05d07c557a628b85111902579eae58464ab9f145c28895ceabcb196c16a54278f4e0eca978c58b00b62184a13881125e1578e3ce8524abc3118422f8ca8a817548ca058814abbf1a1c3448d5eabbb0e74355878a8b7b16f42db8556a5430d4c95055d18c3a452cae882c4abb719ac17155d9940e57544f555d78042035c132914aabab19e408c55d38cd219943c546ad8d5a1e2c33484ba9fc712642498fe2aba3035c14d55cf9902572c23155cd8b2e0992ae5c88710c9572632f865d0f15479637091e4ab8f15fc34955c58e0a0d8aae1c6f509e61c9234ac20f06ea1a52ae0c7a922f956fe10783670d294b0e06692c28d4b1a9c3528556a59f0c7c96752638f52498c35286870dd903ae10780eaab7b083c063879f0c1e117c3ec55bb8d3a1b22977c32f2349) (ReplayFast.packedGroup 6 0x29929dcc9251c3224c253fc7990a3d0ec64f383b1273d29e69dc8a790f3a29fa9dcc7970f3229d2968c21125a14e1e10c8383240d0ec69f091db19a208642a88031004e14fc2a3801f270e09941dc868b27720ec419593daa77333449dc5387843200b42a6938723520ec43b8837d28154e1e01693870a7e476c9f08cd10aa21a4c9dc81ef043200c400f81cb02ea04c2a05c29b05894f8633891db00620f1400f95d9197604c4ace89eaa773070c9dc53db82624ee61e283c90796567484890a92146132452a539f805a007c05f5305a60a29f29abc9671c3225ca9a5c76d076d4c162788a70a5ef183c96852efa5de13dc27e8a6ca5df25ec2778976a5cb4b9427f84fd14b54b964b884f912f54b4e37784e888ef0f241e5870308ed4b2e2838cd088b3189c1e383c901be116295fc1ed03ca072a93fc5c30811478630d845099a3064c668517b878e0f2c09c813b22611d5e06f8756a263283c70c8a52a1eb0cb4355830b03ca0ee286fc669090542d688f8ccc9fd708549b74fe386ee4f1a7eed3db278d3eae10e87ad065646a260ec32506422d225b0c36b107106e600d80190372067a39fcb6118391cd639f87350f153e2610f83b89f0b572c2334711aba612221aad46b06aa1c427c1c32b247517562e985d50f153e0609c831d26e13c8ea9a94ee952b118454a4f0385764d5ca364ef78ede46a2778d1f30aae176488c4eefa9b22cda631d359042e07fc058912498af174c2ec92ec95632ac462b8c629dcf4a841d6878a9dc7303422e8c209dbf322459b8315193d3b2e01481309d8f19842444ec3a1ea3fac7ee855b1fb53afe34386890aad3ad63b892ec9d671d24ae34eaf85320a542f0835e9d57070ca7a4ea98d560c3a383c7a90e0d396e2ec8e5a9d4f15a4a0e4e9f8caa0b5a74ec55f0b163be2748c76f0efe192272dd46d052e02ac1644e558c36550a727c0d30591392630186469c87176468b4e358f52170c94d4e318636320a43fc6030f4a49ca223c69d0276117c30780c7088e21fc2554e2b8286526a138c65504e1385693f80049c171ad497b46678cce38026fcc3e905e937c6132913700da44626f0d4251019377e870849f21bd376e35592ee836313dc0d84dd7852a0364a054dd18a76152c3494dcd8a9612226dfc21d02f646a26dac51b269536c6097959c9b5f0cf48b04b538ca603ec9f04a4f99be2d4a518ca3113220c845274da9808a57b26d2c39502721f726d0c795030613dc1294d9f818e4e7a6ccc6af1b230cf41864d8f88ba3ffa6c4c7ad07653616acc92ae9b031eb49e64d778abe50b26b8d577226e19226adc2eb06710fce3d583f29aaf0a54055952e9a2309a41358f289a173c8c7fa4cd78ef21e143b88df7234d31ce308879d260e11849654c71a60e11848f044db89b6120a53dcf031f0929de5638e1894af11b49c14a0381fa5792145c0fd05165792483c55f1f1122ee190949c91732d4c18f8d0a9147150c29d85c4912f151c29f85c4911f15242a085c4911708c4ad54883873a051ca5888798d560c2a43bc7a90c8d09c62c582ed04e216c44648811105e095c00682d49057521421c47bb844e1eea20bc41719011f462b58ea92acd1f3e07d84970ca611ea3dec7bd1f06124c7c047bd893e125485a4769a60e466caa7476789da37e496989068ec713cc483475d89ea20aa3adc1e523511d663ad875908da12ac26a870b9146225a312c39f0c4a1e2a383d23d0c91066e10392e4802b144428b80151951065e0cd81968cbf010cb004591897a1a4223fc7a90f4a1a2a227c21f07610fce1968c1e87c3197c3308df083bf0674280848703bd0ade0ce81df8e1e0d7a00ac2b703be005420e8a02802b12f43bf83f303ea113c25d847f002a19841e580dd01b207bc63883e10d1600cc2be8571008610221f9c1df07d2552a1f0c5410aa61a2a0eec3c903b90ade28a85111979065e0cb803284ff108428285fd0871077620f8556802b144c2888015198500d622884530efe07d425d401583ba00d472d83e1002a09fc22884530ef207bc274401587c2077415b845103ba0f8415b83470a0a005215bc3f3006a396c1fe83f707fe3a746c2856909320adc777401587c20fcc00a8e5b0a2a144465e83cb08fa12f46af8a770cf229ea2acc70309d10d1e22884530ef20d1a280c19d260911de28284e087e7077400a84770a2e144c2888d1514ae34cc52d83e907e653ac23e8d5e88ef14542888d2e87e7114440a84b107e607bc27484658e0e1c2c2ab441b8c3620521f0c5170a2232a217ac0d508ad09fe1fb83ff07fa361474e8ee3007615a46f041dd83ba077e28985111985077628b8511083a32a20d6c01d005e04b207fc7a50c8d00d60d68e5b01fe00d471541ad87ee396c07f80350c62145c28881dd035a3a420eec0ff0c62145c288840508c6220c3d983e11ae20bd40298dcc835b0f84438888708c500d6318855d03be09fc44188850f66218c1f0915f079e47444758499092600d423283cf0926126447581ad03ba10b476f41dd81520f241e7849911d6457c21681dd1b5e3604116810700d600ca0d6c4931d5657ec6b840ff9cb615742c8841b1d3e06b424c849f09263bc46da8ee708ee12c475a83e101fe3b2a23bc1070a2a144424285051a86554426186791a8106b62ae8e9f0a2a14441e788610f66)) (q (ReplayFast.packedGroup 6 0x259c42e83b113730c5c42f496792ce276a4adc523041a12fc4ad497387920f2c37786fd1ce229c24b3c6130c2229441f98a80927f24fc4f54961947e1884497493f8aa214fc0cd868b078a0f2c8f881a125dd066e23b819a8fdb082caa7452182320f1c1e591308337046429087ed14da26e43cc83c50792180c1f98a43127e24cc05d843912ee13ac0c0836d033524fea8b88ab116e46ec42e95bf07622754141933e8fdb148408c893f27b6180c37e85130f4a0cfc1c983c5079210e4275850b12c21e6c57387ed258e22f24b0c3c9078a180c21c850b14b61e94016801f0796279c05f93cd23a632843a491f0927f046449f896112e257d427888ad0fde4b044da49618c060f141e48a00927f180c1e283c9140213b408c916b0f320fcc30186fd0a261e941c983c7079627049ab896d12e638644b389d30762258430988bd1156148c10684bf127d274e3cc9253115e22ac47788bd29e218247a549c1938240441d849c1823245ac1f989cb02321e641c989c1141a184ca0293ba93831e641c9869f2776184c4f4452182320f1c1e483cb14f2148452e8a7514de45ac2768a671c3228644e989c10762276430980351499270618b93ef06ce27024e9c3c7079645ac5338e1914321a7c37e851109da0e4c9dd88bd12fa22ac2918211017624ea290c9f30a4227da35ec46d29b5148653c81190a421af431089d30c1e184451f89cf22d613b41d88a0d062e369a4e9c9d313d544c634e869f2261274e53c85210d7a274c22d86fd0a260e4c08c84ed0a3e22aca0288bc93a718841c98119147e45ac506869f277602ec4b646bd8dfa144c1c98119078e0f241e5892f22d613b449893b90d3e1af445e88ab14fe116c01a892c8d7b183c308892d08b2247a290c18b0dfa144c1c981190422118498388ab0d7a1a7429089d28d7b4c1c455851302320f1c1e586bd14a63864507869f13a722f43078611296228fa35ed3071156144c27691350d7a1a7c45e860f0c22290422c89d28d7b4c1c45582112a1622f49b986bd0ed231c41d89550a26b4c1c45b88ab04220f1c1e591352a1622f434b84bb026e1f7406280c729ed542e307861129ef283422c9550a26b4c1c45582110d3e22f43078611226a0ec418b8768a26b0f1c1e483cb006a273a7cfc60f0c2627627ced1351ca518e623086389f370f141e590e9093e440a7c7cf9f09263e3a7cbc3c707920f2c7cd8f9d087a3e5a4f7c9ef29ed4ade2af912f0b124ada9c3d38713cd481e2a880310a9a0dfca85920706560b929cac611272957d63cc8954abdf0c44a1355ed8f4e4f32a9fc311270e54fa52fc3c707961a7452f55eb86fa3f8aaf4d01b1f720a8482c4c71842231c2af3c3c907961bdc37a89e30a0227caa02c3c707961a7434f9404abcb154429f854d0a8e0f1c1e5869d0d3e254c70c894cab9f0c9408c49ab805a1534ae783b10532279c1b28551006226ac1b7837913c625940c891b506b61db4172832b183d573e1ba89aa8d2b1e4c34a919b2a2d572e3b791a4ab8f0c84a6653db878e0f2c34e869f27b5298e28a851314c528361e383cb141a386452053b9878e0f2c9dc55ab8a0228ba52fc69f14bd55461e383cb139a38644e95357878e0f2c34e869f26ad54be1bb8da095cf25ec5738a28a9df3ee4545904aa9d70e441cb83b113ad53663078611148e11644eb54b188b22742a4eca6723a624c2a4dc611149950761c883970762272aa02c9df1c3227b26d9c0410ada36cc6ce539f86220b3412482ed13164d9e3558308a3d30ec44e8481b81fa0d0416b881b23d10f3ea2383ce9fc706441ad4fdd9fc63f7299ac79322ad4c16491862113d14bbe018801f02654a2e01c85670bea08ea8b7c79322dd0ece3d583b2a3c34cd40414f4b8b4a190a76bc50b269d3ad63d28d238c0645f252fca1b1c3229a2500c50b0871225e1ca83971399192e7a5910b21d118861e383c91a0915661e483cb0ab1155627e82070f264d9c76b43f3878e0f248f043b187620fcc2aa89e707960f2431085010c961a36977930512fd192e310864b25da009c06982c90a8e09947c4821f073e1a343d68ec5268228048be932906020d4c725915c8d1b0f2c1e4850114f2259450389ab13e627dc1bc93768c97034c10f801f0f0a0e7c3b893cd0c420edc44b83510c9652fc10f8031004e1a3465d83b9097a0542346c53f0aa20f141e5868d13f747c44f54897843e1dc41db93cd0c3a14fca7f83cb003e44b4069839f0aa2009c1e28547058626ac1638e691f123bdc3468897280a47c4aa0899514ba16a452f4621843e00b42a6838d05363ad41db455587e60ec44f3847723b20dfc016854d05364bb43c280d30c421e9c9e6821f073e00c42a3819f289a07fa1f9c0bb076311644f383b112464e7c1f9855512ca27a44fd845f2516237c4fd89e90c1e26ac691850b140d4a2e27588b323aa27da2aac2eb12ca1eb42a6911b0aaa57428a7c20925151f663cb87d887e74e7c4f383f307611f66063845f0c1e16a43ec43f387e62594a0e914ea84b0c04132541d93be0cac4a5514f839247e21f9c3f323b625921f9c15312460f1c1e58965140e277c70c89ed243626248a7811903920fca8a7c07b04120f141e3878f064a37a48a74ef7843a0cac0a18ef70615502e25f89eca7c30de40d8539f83424e7a9edca151c32) (q (ReplayFast.packedGroup 6 0x135437c84d30b9e224c1dd84a5094200fc2af83d310c2244c400403593ee0f1c1e581871c32046401a89eb140e13e453f88ad118e57643cc95e7098a26ac3944187828a278c08c803513d6281c27c8a7f115e23bc4598799099e145c0c383950d3e53ec18b831b07621034af388c0881b184c4c2418787960f242808119006a27ac50384f914fe22b446395d90f32284c37a8729030e0ec41ba89ae830f154429f868b2bb204643cc8a0713d600d427c8a7f115a231cae186f5115621f44578893116622dc2678517004e0eec2a383c70796225c13389cd0c2603349a484491182103c20686970d3a1a6434d8a11097e12ec4a68137041a1f7426881870942129480a8565007e1eea283c46d0956075495e44cf93d600d42a8853f0d1605141e283c90796133c8759103091a12548828f8f0a26287c28085068a270f1c1e483cb08a611440f7877909d2141e0e2850c899f27ac0a2811907920f2c33c8a2f14a229f428084590c420fcc53889db127a2a042768d5c895b2004a2444458cee19cc9bc434787220e5c8f44035828a04641e483cb002a00d42908a2114c214043c78a550dea296c2228a3f068e25c49bb83791369111622c8967072e27421a3c45d017624ba01ac347099e12542568445006a144c2a8853f0d16051408c8031078a007c1e383c907961434280896914521c2c50f843d1f3204b40b984bf0812288c2d2869d2471133e25685510a7e1a2c39244ad806a046433c83cb0792051451785010a1a1116aec80350aa214fc34584ad0796111488344ad828a0f241e5868d25ca56aa222c3470aa214fc345848d088900d6283885d2bb2334428985510a7e1a2c08c83c5078e0f241e5851f29d629b421c84f32b2e56a40e185e7220e299426780350959147e283885d2bb2334428985510a7e1a2c08c83c7079613e487f9107087a147c256c4ad08da290a42ec0bb127a568c53e845d07e62942283d5d90aa214fc3458507022a1d8e1e583c523e11c961e590a28a0f154429f868b0796141c0e28fa48a0f141c1a385130aa214fc3458119092a1c9442e846d0ec51c961e3843d038a3e62267c43f002a133c236872514be29f45348799256a256a392c015078e0f2c3c795c3120623ec45988bd0d3e4f6c22e845b24a64ee44f391d3293a386450c4347868e1c9428395d90aa214fc34583c5079643c41e483c721ca217423681190ec71d8c1f984ac8ec704643b184ad94a228345208a47095a12fc4a84763878e0f241e58621006a24c43b18a6490bb0f1c1e483cb148618841f9803514da24cc3b1c4612ad51c961a385130aa214fc34583c5078e0f241e58cd12bb243cc87290f10992290c28fc3f32b450d1e28985510a7e1a2c08c83c5078e0f241e5851f068e1c943b1867912fe4b8c27a90ed21c611b421e8a69006a29423b1c3c5079643cc87884c912ee13fc97147258aa214fc345814502320f145178a250cf213cc87943478aa214fc345814502320f141e383c9079614041a38a2f143e19e4872451f8aa214fc3458145078a0f1c1e483cb0a3e43942868501143e28a4385c62107e6249c2308a2c8a3f051408c83c9079619e451785010a19144e2a8853f0d160f24aec9090895b1a7c25644d78aa200c41729352888b0f141e590a9213a124c83b42e9878e0f2c5118e191411066e190955e828b24fc4b289f7028a27ac66881190a26154429f819b0d160cfc018802d0a9a0f141e5867909f21d8c918844507620ba414e90b7206e0d040e190e0895b0c74a80414589d60464289878f0dee0e4c2838445095a05142908a5b141e14443858967076228fc4e88613118222cc952820d097e2cc20a2c4eb0a0e12b422281190a260f1c1e5867913ee135c34b869f09760514af29159135d135e3b183b10a0e13ac28f84d713aa184c3088a4307e629ba28fc76313ce144433c878f0dee0e4c1e383c90796230445f88bd28b222cc47788fb0a3e53ec394872506220d941b78631006a307c3d680bb1561135e3b183b1078e0f241e584d7006a3e7ca4d89ce89af062c3b189e7043213ac37b83f309ae0d949a044d78f5a19e43c788390e520844480890311de22cc42894fb0a3e135c188843f279a24b23b1c6f704262d82385c36b062e4fba256c4450a260464256885d14ca4f6c5368a150d7a1c2c3b1485d888a2174256ca630232144c3c786f70726148452d8a5514a6283c4b3818b147e12b442d88c10c2627441d8836b1371111608c85130f1e1bdc1c983c70796386453184450a42296c52a8a530316259c51f84ad10b6230430989d107620dac42f8321132912b6459889d10a24a9428f84d7039e10f4256496788b218841f989d1125e29749838611256911161e383cb1c32298c08c85130f1e1bdc2a8853f03361a2c1c983c90cf2259c53293db14da1d8c2368851220243ec460844529b2291c1f98a7492cf0f1c1e58e1910bb27b408c916b13e5144e49f819b02320f1c1e58a6112fe144c70c8a6914fa45ac9658a708a27066c53e8513033624fc4bf89730232297c53083930a221e6442e8a7109da45ac534895b115622f44e08a5108b2259a4e0c61313b60ec41b389c68a27066c49f897f2596144a42ec19b127e4b2c4bf4513833629f40cd8a710a26286c49f897f12e6046452f8a6107261e64276916b14d2256c45588b7117a) (ReplayFast.packedGroup 6 0x130c4a540cd804e00b401a879d29964c7409b813b14220cb40b24087948218844984027810e033409680270776151c132802d030e07540b183b113ce0bdc0a2892505d224c448f8917027a092c3f54145806a1ea401883c5003e0f2c9e6840d0dc6051217bc035126e285420680350f5200c41e2801f07964f344eb86e30496296c0988f5e82c70754013854704ca0f1c17b8e87249a0ba41a38a1513ae092c0b14347805a084c8cb88570fd220f41a38a11198225321a3c02d0aa214fc2a68547068e254ca8c8946868f00b49aa42f7806a170c1e283c705d20d1a0b1c02d006a0f1c1e58a47258620a43f4883d2712299426086a90976255c09b820b02c5061e1dd8a19019a04b401681d505d2299c4ac8a750d4604f49b887e70fd220ec42b818705ed021e071808705d2486a0c3c24b13b222d41d84087830e0fcc01a84c303aa0334096802d14ce29d44ac86a3027a4b3c9b883b10fce276441d808687e700d41dd83c5078e49fc50c40cd806a130c01383bb0a8e099409689a31316033490d83f2819b0e5401683c71d0e49344c889850a2e03340ea82e91332250c4ce813b0d464dc410689950fce1fa444a87cd115e1af40bf94cf133615644d3412d806a130c0964449805a0f22206c7a906624f32096c07707e610340c3803514ba00b401883c5003e0f1c1e584090dbe1bac53d80bb02591036206895900f624ea206c077030d0fce01a83c5078e49fc4d143bb806a0eec1efc6e305d2007c01881310ec627aa1e4c7a113dd0eee1e383cb1c320f2453382e912b204ec4d183bb005a297453a87a1259e4a3c49d80bb12f90f261dd80351c6a170c92b816503da495c92c80350f5200b41e483cb0c92561c3bc8995133a13a46d384ed13350eee01a89e70f560ec492b875b02c90d1e90d8408805b00b4174c4c3006900b6016894a830f00d41e283c724fd00b60168311006a56e40c341d5897a00d20c3c18713cd051609889fa805b00d425e81d5028a00b42a6829b0796263448d8983133226544ce82e908b20ec44c892510ece1a544ae899b1bfa269a174c98d006a15440189257130a0a0c7f8939f05ce40620eac311006a00b400f831f13ce1eac8d48219017d073e6888d0a83531de43a84145828a061e18f898882cb1aac18641458622279c01a87ab030e05944b889e7062200d43d5818702ca06a41e583c90a020f1c70c803513ce05143d583b1140e27cc4e589ed027646a4a0e821f13ee248c3c980c522ad06a650783191311061e1be8c1e82cb0c440a283cb079214041e381651c32281c4b289f313da15544fb41658aa20c440a2853f0d2600c40a9801f025a0ec401383c50a8e0f2c17282671ebe277c17689650f7a046c7bf4145839e279a01ac16512ca051401a9353030e054c2a88031078e0f2caba82e4828b05144f14165823227dc3cc8187006a05140b28a21246a11dc4578a25113206a4947831d14ae0ba20d4c187028a04e409d82e882cb0f2c1e485010232061c0d4832302ca04640c3832313ee295427893ef06e626d20d4c3cb0792140408c89f70f32061c1d881a902ca0d1c52a917b13a2455c06280cd12c1059608c89f70f32061c0a983c5078e0f2c91a88af11de4a3c0b2813700ee131425d86971bd21b220d4c03513ce0dfcaf74187806a046423b8187017607541dd8a5b12ae25ec53681a907be060c3cd85510a7e15342a389bd06e6094a1ddc94b13d612fc1dd89ec87bf086c1d8920713cd0eee08c803508ee061c05d879907be0eec4f943dfa46a25921ddc46d02321a740c380bb078e0f1404984090b4a00c400f88af113223bc25586c9026e0c44099924483ab061c01a86210176038c23b814502320f141e383cb144228a44b48a25129e075450f8799246a12fc04988af1156288c204889911421a742d284a9121e48e41ef843d0cf6192a0c3c14513c627dc01a81870a1600b42a6928d05320ec41dd83f32a7e369a1f9ce4b005a153401a928d053206441c087050736154429f821509ae072c0a1869122d21d4415d81752b950eee01a89eb08ee13b44f94187806a11dc0c381a914aa25c42788a5a835306a427684fb12ed06a64bd84f514d9061e01a84770232061c0d489f70f32148c91a8211123106a608c8a5512e257d452d418793d60eec0c3846d03510eeea05894a83ab00d423b8145144228944a7846d097e288a0c3c1871295073e1bf9426830f502c4fb8187035300d423b89f2830f061c1dd88af1132046434e84ab03aa22ac45084d3081a127c3cc81cf026e129c45687ef11de0f141e384c503521b242d283f302e610220d4c1190d820f2c26281a9080e05cc7d141a9862200c400f81330351103e01d91e083530f1c1e48f9702fa079c22981a912d9103633881190f32226434e84ab026e12a425388ef11260f141e383c90796128c26281151f3610f41f986c921de0c44203817d03ce08742298a3087e719c41e283c707961694360840902f629ea1ddc8ab114222bc44c81190d3a12ac0ea84d50df20f141e5892f077643a4230845d14ba0fcc51f43bb806a1c4c2b483ce830f22ac45088af1132046434e84ab03aa135437c84d30b9e1e6425488ef07761b0c2c48187122a10342af84ac881b154429f83c507961a44878418782321a7445788ef0f32226425486c30b1222ac45084ab03aa)))) (q (q (ReplayFast.packedGroup 6 0x204e00f93088fef007caef47ef803e56322dec01f0b791fae00f93ce8fcf007ca5b47dd803e357a3e6c01f1bdd164e00f85928113007c044408f803e023a3dec01f26491eee00f91948f2b007c8f94769803e349a3b3c01f23911d8e00f8be88eb7007c4884729803e48f2392c01f22c51c2e00f91ce8df3007c8c546c3803e46ca346c01f2249050600f81408aaf007c8934033803e00ca29bc01f0aad088e111812b845a08bc95c9587055e00bc00e853702561a3229bc22d045e4ae4ac382af005e00747ae812b82e2070c09542238d2e08b411792b901d608cc111823107fe101429b824b1f52400c7f98ff1200e3fec7fc8655077e381c14392b68a6f08b411792b9080a1a5c11986f90a6e3f247db8fcd0d863ef237cc233045e400c7f990071ff21b0e93c9233225d14de361822d0d2e08bc95c84051e0a0ffc0758233044609341369043215a420c83c865524f20efc7038835050e14da34bc22d045e1a5cac346c3845e08c481586bd84da3fc234bc5530a823baa346cf5504da3de21ddc7a907751a2e2b2910a8a9303ac1568233045e152411883072a1a07b43bb83628cf72214233467784963fc22a8c7790c911286119822f066a12842a84673846608bc754464b840e45ba31dc48d1b65188e1d08fdc8c431e1c66b461384de4bc22e7c2130ed115662b094a08aab52fc28a45519d060aba269c55309a50ec60ca83b089b719a426d454d9b2636f22a3c56d120d14fe2b095f08a4b1e846864523814e4a82290c0151c79147e00f82ad01d6497228bc39528c514562ee91668a27188c56545118a2a335226bc6611db513561ca91e689a71abc8c244d184f2500a267c20123ad1296a0394e489471fd4a5144a18eee0c3a0e7c1cf1f523ee41378f0888ef55847e143df84664d4c1ef83f381d6278414189a887bf08b411782311f663fc4136826b20560f2e2038f24855f03ac11882af07964d344d44331831632da158c0d510290abe15882af23b60cc21e5c23304620abc92089e0866308cc11882af248227844f2836713510ac64d482b1046608c4157924101d60a0c513823304620abc92080eb05060a1414383f3046208b4a9e8233055e4904250842f086a180c830905d1456418c22d8416856308cc11882af24820fcc15842f18c221e748ee88250c710ac6118901c855f03ac15782b1050608c41e5901c85632784119823106b606440188a050562128c17842b1846608c41ad8191055e0ac4502879502fe0d7437783cb045a094c19885e72a790cc6993821312f10bc6252897485630ac41ef82ae856308cc118835b03220cc44b58a05006228cc27b8477141605fc1ae86ef079603ac1cb822f086e42cc81a900f146a0bc415887930fed0f2e50282af066208cc118837506f20f2c7f1896a894308b47dd43458176257a157c4a1066226cc4e28981136226ec3ca836b0a22084c9ae885b10a603ac1cb8233045e08c47fb901d2076092c15882af068a26b49d081e10d2e5492260d1df0a4912b61fe82f489432814119823106b606444b184a106620ddc4d944a98cb64f9470744a1846608c41ad819100620cc425044a589e625ba251c4fd09ee29aa250c9b3136e36844af4477846608bc118835d06b61ddca6443318a82153c19891d30c0e26a41efc22d046254f2198c9f5073203ac11685410a9e08bc11883df0c0e54f44c089c5123a26fc3c980c50422184423088f723aa3a6c9c584eb12be26dc10c91f90a32064c19881cb13fe4ae222cc233045e3e0a1efc987135211641ef8a0488b31eb422c43df86f2258c11982312bd60f7a22cc025045a08bc00e92691f763fdc04a844984d63caa1f9c9a913c20db44b143df935227841b78a0486631694447863b0662237c4a287d7229d00ae015801d017d03ae0758986878f40f41a0902481d727241178231238a03aa174d5c5070903ae4e483c7262e0fcc07583df1272117452540eb939208c4117822d003a55e444780eb19764a248d640eb87e627249a2877f258a08c411782c301824c5c11682e9127228dc50b87a1062646b403b80ea85d30fcc3ce822d045e55e42d289c904620b0c0609317235a3f0c7ff807704d20ba407589e487e7272498b83c7045a08bc118801d148a29cc49a83df235a3f0c7ff957900ee4a24136888f197656f451a42e993920f1c49a892b05d224a21efc9c9078e0fcc1ef893487e727241e3846108be29121efc45b12550f2e4d98a3906de28721e3c0df0c4e222a1e2c3f908710eee2e19200833b0d6c0f1934b06b900c60ce803087630b641b143918f324df21b8c56d2ab90d1e2cb921285ef0d7c1ad85e129150ba6109845b004f183c013420587221e6c34e94092965075636786db0f15061e296881282c7162c2b0826d0b6105162b6855f1f9104f66598461157104de00f87090e1a16f2096c96313ea13c44f840cd89ea13fc27d8d46810f0dc46514035840e08141018ad4806308cc118870f06c500b660a8b5f17fa533460d40278f3e4b7200fc989010e04b403d803503aa009c4fb879d025a054c0168551006214fc1e2801f079627b44f58131260a04ec9478a7b08b625943498449270d00d61ef8034810f021c1d8925713ce04b44fb802703aa033422d84612609021e09689f7041a009c0168449232e1da422d885703aa4664043412d806a) (ReplayFast.packedGroup 6 0x4d8c48a46139ca200243098e0087ab0f140c5887525523b4c21483d51d8107ce0c58875078a4aa440d81f31d32109c7608ed307ab10f41fb8eac83e70f14954881b0316126c6d6910f0ee607ac1ea83c50e8e4aa440d849b1b5a34941da92a31bb23a342fe818b0ef607cc28c8029020a0d7c14d8b911c2213b427d829f16dd206e1ea85fd078a1d1c3bd81f30922123421788a10052366c951810506be0a6c48c8e891d2a372c7318e090cb6206a450c491078a228448cc40327bd2286248848d0316443c6d143c58ee61dec27583d50e9a10bc1e243d583160f544968bb087ab146406683d509da13cc5dd43d58a3203345db84f917650f160c58205078a0f54450887590ea13d448c43d59d9e123c1ea49198a3214745cf84fb1a41228621e88a1091e123475c83f71d490f5676092df07a92286450849907aa4b7c75683f71d31228677694511d7121d628c851d174213b45cf43c5878a3b4c96f8edd07ab12746cd43c5891e3b72102c18b0a3232cc65884f11701062e28e80bb040a062c45083c51966329455c845d1d790f160c588a1123e02f448d81a1288610bca4284290a76152c8969211078a0f5443a80fb1c220a8477443d589d602f4a42853b225a062c3b9877b085e1d3445080bb07aa375243ac03f03fb15b40fe94ba878b3a9474c8ea11b961c7443a418b840a247c954818b0922126c76084291d31062e1e282050176062c21787471d7a0f5648c8cb283170f149548205017602f448d851d125a32cc49483d5125e062ca3e94851ba23b641c18ad1099b1174678418b92521474150818b1ba23404a4294991c19062e1b28381070633ac5688cf10dfa062c1a494df16710f569b18205123e374c6f19485085214ec2a58dcb0d2200fc2b286b907aa1b7c37188631ca200246e387b701923b92102c5191262081427c891c840b247c49880bb078a249c1028ccf07063272102c205157e0d943c284cd018e367c9ce879b199e24cc66544cd8a3a32a2102c51d157e32a428c8cc3087e10f424887850a36143c2668ccf197a009410289338c0621dc08c4927926202ec28c84ed157a13b428c851d194e0f141b280c708ba249c27683c50a3233241c18c9a926324b405d83c50a3a32cc4978c99070632e2497c3650f4232949748ab8925b32cc28c892b89de32c2494c3650a3214746898ae31a6a031c22e838319fa249e3d0939c923f247c6cd4925807a3d22491c1f903d61b7c90b840702f9228648f851b0a32366c24e849109363bb475293ff090651442148435080a39dc3268eb908063b3c76e8efb1b1a08ac1df805d1ca2172c21e855b0192228248fc1c3078924762798cc2923730e461a851909da30da481c6eb06790f1648183c5123613e427685191991246e48183c5123613bc65c491b8a3232c21e2c903078a246c48f84f319650f161e284eb03d607cc0e592df1da50f1648184eb03d607cc0e592df022a02ec48c891d1d1a247c1e28cb2923f146466143c58a3a13cc6948c6515ee117c6a5891f1d8210f475683c5086a3a6424c89251dd90f1627587850ee60f14320491fa88610bc70882a31dd1247605d89031232146c28c851d123a3484a3d8d1c923b240c0f984eb017624640f580b5039632cc48c891b022a1464279848f091a2bc422f8d45123e247421e8923086a3a94749892587fa4f7a491c4eb0f0a1dcc3208921880610e248fc4eb0f0a146428e842f084621dc7308e8e923b3a2c74a8723086a3b3248dc51b0a32350c6a3846d1a75246628e891909da13bc68d845d15d5246628c851d122e1174604491795c613e4579490389d607ac0f981cb0ef61dcc3a88753086a4a8c2178903122a181436f934706be322c721864d1c4e38146e08e371c3a206e14f881a922b4b7c28d8e991bb215b402083d31a4a0ff436f840710d63a0475684c51afe1f2c02e815304ea020a481c77b0ee604549ef93f69203016c02e86e68913122433086ff0ea1141e48188511202226428349138bf6180429b491188ba117c69b48dd808623723ffc3111b0247ba250d347020a20cc6ed813088f3041475543f3a78209ec7ce428782ba2d4a126c0fb092a11e211bc56d00823b42018c56909321c74a2383d6805715c4370846e804b117c553401d846208bc11680eb130e00ac50289a9003a27741258ff11f520fcc1508031200a27c421b900109de27d200ec02b046608bc705801d244a116491d8143094100764d4898701d624842a98233005e0094116822f0462007404a894900f63c9c7848f251e2a08dc1f98283050e09343ff803109163cd21efc6112a9100ae4c3802b07be258a487c713071d07360e6830e920f1e9472448fb8e06525247bc233045e26b491d89448057068401548df936200c44db46938ae21a4a463c56f0c0d22de0398db8916b17042dd8536815f02bc2f18298915f03740194839842220e2456c36303fe0aec94a48ab88be527a000c001001a0482450d42907c911ee07d847a912f4e3c21685008e0f15a48e345b58efe1dc437645b380a24ed2294c5b50a5216ca2cec5990b39007e00f8706912b007c7784893803e318a445c01f1d7d21f600f8da88cbf007c32f4465803e119242fc01f249d065e00f819690bb007cad6483b803e4d6241ac01f2b6d074600f81d0904b007c93146a5803e1a920c7c01f031d)) (q (ReplayFast.packedGroup 6 0x21c24b9c0b3006525c63d68dbe924f185c493496f8f9a191a4b6c5df084525ae23284e6833f1c0c0cf4137873604dc0994969987e2da46188c392b8e2efa4b3c195006525965f28bdf28ea2f5a4b0c367264525760f3930e92b70e740a180c892b339d41ae4957a8be466cad849538436034c064419985220664996911892a301c403680c8929f04443368e2e85ab127c01e8dff10ce2314430882f01f219544a383c527d20b524a6c27926350936329824c9297019c04580650a1d251e2b68f62928b127c98d48a5893e22948f18dfe8dab1b5448dc1b301911646a0986610b210116022891a9287250c4a28fa509323e424a2c48d091e3e524a1cf931f4d24fe06f92a691e71e64a5a88f31f0124f61cc830105fe234449dc0ad019124be7e690ad04f23cf2496c0c91076246a494cc9d06fe3242456cbd702320c5c5ed4009801222b245bc009116d237600488dc8b3b00242ce41d580120752491c0092bb5246e004940092330024781490180123c8a2eac0090ba91c46004871091f300247f5473580121cd2468c0091dcd224e0048892910700248a147bb801239ca3c5c0091aad189600486248f0b002444146ad80121ab23c0c0091b15063e004818e8ee70024a9a47638012574a385c0092b911c1e004958a8dcf0024aee46d5801237ea345c0091bed19ae00491228c830024335461380124dba2fbc0090f75042e004810a8b5700243b1451d8012324a28dc0092561146600491868a1f00248b44473801223e2222c009241d10560048dc887cf002436a420580121c2a0ffc00922a107ce004915c82af00248c841038012040a099c0090f15032600481fe814336dcab640798642369a030c45515e9017e21e805d2be6119a023c009045e1cbc39d85fd241e14da004c00900f205cc09983e71c9500260048d9a801745b4a38400980f2101c49d8e371ca2028403c804700121b9c13683ff1b9d002602f8047001238fc496803f1ca230f4431888510d61f9443087b3019201e4a38843d08e6055c1f2846700d2000407181532525002671f892d007e394461e88630f6e21843d980c9014218c42d48de302c61b9c0048157087a3bec1f28707001614d420b404780be01e402387850ee638fc320892d007e394461e886511a6218c3db855f01920ef428e8e570c62172c2f885ab225a14e42bf944b1cba38cc222843d1491017e71b926d0a1e394405081f31a9e38fc496803f1ca230f4431888510ce2314430886d0f66157c06480a10dce00240ab843d1bca0f94102800b001a018402f95570d0610543c085a9266a118a287ce3f125a00fc7288c3d10d61f94430886d0f660324050827704da1b9c0ab843d07ca002c006806100be000420a87810402060c03c80770a1e354c65640a1925a00fc28c80a1187a394228cc0a10a32218c3db851b1c6638fc72891111b82395cabf80788a370ffc03c45199eb624b211bc0692531069e2308c0a8143101c03ccd670266392c21b8079125e09d47ad89291d2e00e40d38ea50ad608f440488d3101a1f240998e4b1d4224ec3458e951ca2172c1fe80a11d263a24a0d8ea30392054c0978da283f3194c11b41a79232069a0f5c6df0d1d069e497807904ea069c0f581331c9650bc28c893b038a143438981f91ca2184c3458e9683f300e428d83fd0dbe13140a98f5b1d123a8474a8e931d2e172c152843d00ba17dca0d41eb8072100c72888d11235069e0f581f900f20c440be892f1246485c72880091b361ae4064892480f301e46be80790266392c2198e230482069c72880c912023a5c6ea804104f2523c99e880d0d721f248bc9216834f37540998e4b08663a5c2b686eb28ca36ac0d38f131da64aa49ff8edd1d4e39aa03cc0791c6e24ee099842d1c9501e60998e4b0866090428d851d00f239442049255257224bc7ad868a925f09046e0468b819204cc7258d6d04f2523c40387b71b0e10dc75040798266392c2198e2d1ace0ff471982411c46520c3458dc1190221ac3f288610f663d6c03c807b0ada00ec0998e4b087a0f9429684170022025c3e98d9b024224bc24f8e5c8d171bac49d868b07fa38ca49dc1331c9610dc72b468b80ba069c3454939900e1edca1c42d78cb60b5a49bc53d0b8924d601c933c926700e475d491b9ca2002448d948e926319541769279227635aa497d2a90dc6391490b80fb092a50aa496ce2d125304cc2198e4a924f17ec323491f8a8a1a420e3c1c7194106260c484d4923745fc48a477b8aee1dea48cc133086e392a48ac03900b609ac0414911802e098a450c03904ea1f4243ac02126bd20ae1508d6e89530d04254481b807e38523c0c03f2866048a3bdc5d90e8e181a250c6eb02ea0cea1eacc37187213bc61f43c58ad655c2102c6530caa37649ff8dc283e709b46e0418b92223452099c20503e6100c1e281f307aa12440c588751b3651fc028812f026600a400482490f0207e42be805109420c3c28c851d080a34941fb84c31e0e1a442a584230ef6206c1768e7d1cfe10f473d481b9cce39ac21e8e648ef7146c28c8bf108da2fca0f9c3d5091a12440f983c5031607e43c08da31a4a04bc73c81731ada1dec728800904e6092418688331cc60bb45eb477b878a13ac2b886df0d22152c41543d5878a4aa40c583d51d32126c6d68d25025e3a040b98d7f0c26) (q (ReplayFast.packedGroup 6 0x1bc495588bf013622643d8847509552e4e005867b826a101cab243cb801604d40718b9b00160a841e5400b8016324c2038c3d07fa493405781350c56038c02fcfbd1f7e2fcc7e0400b9926002c1fe924d015e18ac07180390cf62e4c135906f00be41c233dcff91ff62fcc7fe400b9926101c1fe924d015e18ac071867b1e5a3cc479780410016474233dcf191e363c74020867b23a1324e09a8477026a3f0c09a924d278a522c2e38c9301c63ccc7ff826b00b654e48394c93814e08c402180ef01da10040458fc320e63ffc83f8b91006608946408567077a163c1a5887d10c2200481e865b2125324610f9296987b04d478445d18ba230f2631c56509321c74ac14c3d813e10f4a1b9470981710f47c28c80981340cc14f90c297370a847f88bb11727016c135953897233f0c83182a521312e365c88b93171a0dbc5cd4bf3887a272a5a8c5e102652d165a88b4497e341247dc82a520b12fa636987a904624f8c09b88830bc2345a456c8ad02320c847184bb1a21a41ea5b0cfbb20d23cac13c8b60973f3eec83482791e552e4e1b3837517252e461b9837906da33ba5b7c7a50e9d2d867dd90691e56417c2b08039297126f67dd8ff71e56520482e49259f763fdc8348f6b0b1624924cecfbb133a4172133c9bd04cd2d4e7dd8f5b20b92d26701829f1b792d067dc829f20352bce7e1829f20492b9e2fc85ff0d86256256ecfb91eb6412a565c55f0ab641ea553c03f1ea92a062b5800e94ff0c2c53c876f0efe4482448d09b207a22448494a7d9f864c6483945a78ee6169a53cca0d061529d650692fe94e7101c4ae4965953e25945f548a9808649944544a7183ea45041644a49853657442cb95d6915322a45244a6f85260d2c536ca0d061d29ae24f93c894d308647624a678bca14da532c1e903ee05f2531c53705be023a45ac799040e06c2386c70d0e1222d2530c8352b69297e2b78a4e94bb022c96c434f8672087c1cc93690c060e342dc9297080e5424999834f03e60bf41b140898112023c93a46c98f2e1b2252dc5690ada53e47f74a1d86c61c2450e4a5794a20e1a52ad48b08ed294e16f803290fb21f4127810a94a30e6c0998a2582ae2892448d47311224eda4fac9f50f1528169958a0513e1293e2ea8606852f178414b4a4d8e1e524a525c7a50c852926021945711b9259e30285fd1419153e10f839901da1f9c05980bb12ce03222a0c54f0a82181a50ad369016628520a8c9f726be5384a768297004200a4064813302a212d43e64a05a6be14540108a04852f0d4c14b4a478ec64812522c38d043e537405980b92666154499480f106c6549c0688233006515463b6855092cf259c1c64a4385b2023a520c02901c128fe4a8825e869f1ddc1a7830e942b0ec401947398e72285251cc5f90f4a17fc39b8959941a04ca1a8c38705b62562148c39f058a44640368a2c84bb01b4132400984ba0ab4075839f06960a441a8868d00112176010885c946f143421c493d875624f251ac0b7139928ce20484bd2a8528c63d186e693b344f48de801713b128be15d830e945b11141324a2b860204ca514c49b1285289e4a1849f24612896384853690bb005c42e46b19b6a1ac429b4a238a960a6a41cca9315a22b94a668aea8ebf084441c875f227d27be66e89ef1a0d28866639254922f245c27684ef15d5287e44585b487e71b041f94a1d8e1a14da50dc39f0b3a470a50ccadd08b62b9250bc10b240928563a18132838307041104a1383924512508d36d287d283e69c8d3f09fa2eba506c6b30d5e14da505c2ad01d60e7c14883510282032236ec19709cd12de25b92548bbf177c09946d18da21b740994a09817200ca4d5c2ad01d60aec14889aa940f396c1624a0580520542500c2ad01d60e7c2ec82bd13a527fe09983630c821ada4fdc6050a6d27de1a880ad28d927d61a880c893e71cdc3a0813293e31b5c374813293df0c745a249ed86f22d224f5c1e903f603c24f4c0ab01c1279e933812282b7056c46649e58d4a1bb24f1c16902de0322138c6c10aba09c24f0c4b90811277e20484b1098927760538eae814b029405f49db8af651724ecc53904c9275e2cf942493ab12fc24249d3935a181a4e8c7a30e9d273e0ca80c8939b099441d868d01912176011885c939715947c288ea939307bc0f381ca938f1ddc3b686ec912b06fc0db80c88a3b0abc06988950c3a4b84999851d1c852706a628c9e937f10bc22a93332a1202cc05c840900ea495401984b10ece044a2fbc0a70bee2b0a09ec13d196926f630e8df5008621741cf82af1c8624640ca868d02120d1c1af876d0c9126e605385e323f6225c21149b7a4f60dcc1ba8b66936b1eb493445f7814e143c0dd80710bed26c60a880c88cf7218c21e867a8ecf02e421a8767135f447c20449ad8d4a08124d5c14111f1269e39d870a932b0abc4ca49a38abe3be24cec5610b5e3654467499b80b6162c6bd4267808601a413349998f4a1a3a133d48b014e150c1338294932b1da41b04267855e00cc133819505b20bda4c8c105006526368de857529b916f630085fb0b7a007a4c5c71d0e4641b24c4c06529a5261655c8a8302362a324c1c0230915138623284e093031dbc3bf864692ff337c5a08a4e92fb33e418a8ce292f7408484249799f8e40a415090a692ef15ac8aa497591a6) (ReplayFast.packedGroup 6 0x1914926833323a6087c93692b9097a28143018237001226a211bc091097a0ccc10f91d30c32185c3c394e7122608dc05d838d05be298c1a6851a846f539c25e86e323a61f3411b80bb0719092e1258c2c94932d841d08b6706760024590887f0f4a16fc20391bd2ac6348c6b8487f8f4a21fc6b88b48826f1ea41178d7125c21874ae08c572536448409b8a4896cf1ea41d085c31c6a35c41998b4896c30024590800914292d26322926d2b0d2c8618f831316412ca63858c8a964f12042044aff864204621bbcb7306ee319a529c37716d1285661f8c39186a13e46d349bd8e0604ca4cec31f079126563bc875292d32ca41bb8afe87471a743cd947707451ade4b4811885d30ba41c74269848a1adc13782691ab1264e7a28c510626311235bc2451ad209ac6e245af8b5e314418f8b268b5f0c841928b228a3b2f0c5858315178111169c7848714991006124826107f70914222436d9c16120470c41578a86152c35b815684cf0be47428362846f2934a93848480132634004412d99d60db45ca40098012180c00483fb046e4ccc31f856f025a474c2dc851d26d226544ce8009025a0fec2b782370c7e16e428e93690c56038c80e90630b5e3cac7dd83f9090226f41358ff6846f0fec13392e1046e0024021812d23a60abc04585b9080210bc3b380bb0166244c5298b8c8ecf40748318ff720be174483043fb87f604b400485512666264c2ec93691a2e029c926876706bd264e1fd93330aa204b48e9862b01c64b847d683611326267605d8b8c93273eec7958b610ac200e424081d31fed0fee1fd826781de04b4004936904ce49321fdc08b0aa203b4021812d23a60abc00492e107f62d244c982c7142a224c5c6499387f64b8404580930aa2010c09691d3001202ec15789b7171a561c50a833287f704b47d692e1001218ac071901d20c60fec24085af885e417c005906087f704b47dd856120c600243158ff7202e162c2d788c90f660fec82f842f28e241821fdc12d0c560fec4ce491185b60cca271c19709c51fae9c08b5e8d2f2df41ba8b88895f0db45be440d86ce0dcc5bd4151873a1a3401980c9021a0c3a096c009025a1fac257840d02a202ec21a843710ca1a5c4c348659b6216f6111899282a3002430187eb0f5212bc10f812d001217ec94d815101e253b44884151895e1fac09680bb0f520e3474893292536022c04880090b7a151430085fb043e0ee43d493cd081a0e64371815114c602cc4324b65a0024254814908b0ba242025accf4321ae09e47e94a458f264aea00fc7a91d22007c2bb86ec941f2c64600831517e926c65fe831517dd146e28d89b08fd704b400487eb0c0612bc99491b1246e24424e5c4fb09f22d9a4cdc79b19cd254e204859d2a610286050937a922302ec522490f8f5a0ce49e648bf82320c941908b2c879f151c1e747eb812604b43f584af26521874916463ba096413c82a903920a618ec7dc47eb801202cc05d80ed01de010c0968e910aa2180c9269369095e4ca43d693cd01161fac19c9503071921963f5803302161f32378c363071911f67fa90571f720a1c825412d8b8604b209bc6a5026d04b605d80090de211f4257809324ea03448d8929926d210bc2b780e3071a10d405c84370bf64be42dc8a63025a1a82378c0bb001212bc23e86f1236218fc1a793cc90bb3ff47fd800b1fe1005600a8f088de302ec004863f0c7a010c10f93cd14ba0ce41a793450a9d1a8683b8f371f8e0dc480044af817612ba33dd1cb1e59159680d90511fea413c2e8904c895f0e3c23ec60300130024322431796ca2d6418b8b5a88eb13b45db4443a0623f3c15090c28883497c9214347895e3ea2143c0410b1609b44d140898ac200e404441d384e6266a04dd1bd227a14e4488408984f252e2004c5c30011018e01b828680ab3e148e8400987fa0022005c43d08ce074c7d84009801242147438403001204d47e590990b7e16e42d2862b01c641ec6408863110a119c21e908f0016092402a92e122fa034c91389b90f4a19d4216866d017619848539045025e42bcace8a0f05aa3dea02ac009026a3f2c2b685b901c608dc94c8c91015e4a5c79d805504360d1c9ad400b80124264071862b026a3f2c6408863110a119c21e908f10d61f2c020924d200a02bc0318faf0cf500261fe84030016022400492e1046e16e464881350c563eccab28fbd2a7a02ec2e6856511d62194469890f0be102262018e870b7e16e404d8009026a3f0c31580e300be101c78440098806002404443cba466280a044c00b25c24a64011802100aa005c2dc8c91046e08bc09a80e3176255940449539068f09d419e95e88013100c004422992a64a5a004ce870b7e16e4004809b815e26e4a1f922701a611f433a84c48013038c31582a50012002c2038015013602ec053955b0c8e1e94472838e8137417c8308bf320b900567988f2f18163cb2004c00b014e556c47285670b72038c00490731e6641fc02e910b26b6054c13a833d20a10026053955b11ca0924122822f026a010c07780ed046e0d1c42e88270c8e2e440048a350f4a0e2a005c403172604d41e5800b192618ac0718fb317623ea46dd85cd0aca00ec4e588eb00b6218443188652216221446984690be21e4c10683fd0f662ec41de8229002a25ec2c784430882460c400813b0d42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c6312944d0a3122fe45f8b0d17b60c8c08c4a0f94620cca18acedf062a116c5074b2f86f20dcc6514025965e009454149bb8f561aac4dd431b86362caa556cb4515592e266e8860696f72ac4af08aa896e70e7435585d496d7150c62b89fc93cb1e8c4f24b678f461d424acc39d12b12c8685a936c93671e7c4d94a3b9546305c60a8c7117a522ee3fa91fb0ead1476590851c917322e458d8a3b180522e645d88b896c318c482b4b219642310418c8b2296ab3dcc24e909a969318c4abe8fca968b316c2308c5c8cdf1dfc3bc866f0fb92cf68368f6b093e417254ecbc9153a11845e54b0ba2da515249bcfcb27e641ea252c545126d0c565898bed062a2fea224c4a50892336c18c8b309543416c7b4849f20952a668258f69092a414a53fd05d20da3dac97e903a94fb14f43034a79834e29f2533cfc920f242b486a904294c72f1c5e78b0b179a2f04a118b5491572e8c54c845d1771069e5508ee3154222ac0d34a538f2a0b22524cfc327e641ca51dc323184d28a67dd93f320b9289e839903d213622947b94a1591ee4fcc83790711ff241cc2e8901e9413121c8f84a05a0f24fcc7e442c7a74a01a49d180d3058d27be82593f31f7127168419003212e40ac2e8908c938712042d084a293770cb4aa345f7a7f217da4a5c0211295011e3028046926b09e449a4063892e018a4d9c3232615141e2798506831f08540c7440d881a543a452c03f114920ae2b3882a8e4b23443924199840e47d206bc0d70331244e48989b180120072468d317003917fe2ff85f90012007429b43fb84920fea383c39911a118e63ce86388ba7174c38349699ed2412c7dc94a520b5237622a8480837f06fc0db88dc902722fc409495f80324992487c37718a1242607080c8920f00fca2248f79f7e3f047d48fc30ba23eca1b1c009003a0d8a479c7ad255923968638f87093e4342325cc151836192c5af48df861a1bac6c848b5993a2cd418f8be48d6f0c2ca7e868c8d631adc358487f94f208bc18345838f62160a42ec491145243c2409cc1917fa0c8c58a47ff86420c7c5a546b7968a0c7c1928d068d6330046118323163119d639486e68b6f53f440945af947627ba28dcc9d166a0c54643451598323e2c5fe410d821a0322252c9b11629112618f831316790dae5f2932117b5021e0438c8c86c71ca4533434f9e6e40041358fc685bf48c4513924b128509a6a7481188453191430c85b5104a1d1c15741378b86191204dc6b10265024661f8a531861005661f836b185d002600a8009177d005604882df026e00542cb8e2b0451005616f8015012204dc09a82691b02026c0a980092ac6264c17588f7043619d4539950914ba1dcc0248991060d005609b82df012200542cb914104530924122821b266608a202fc7a50ea5005609b809100be050c1ce924d0136086c16f82b90012038c99987730176005217dc39d0c7e17ec4898a0d0c820c3a00ac40307fa12fc09a81430c5646b417d877f0ef218f491b830f002a121c6ee842d09c90bee4838fab0d6d090e7dd84491fed017e09b8135069e0b7c2a6924d026e026c048821b057218ac0718675094a16e49999509104e1dcc17d87ad23a6239428a8617235a02e405d8363071a0ff420180151bba10b447d93d10485005642e801504d6017c7e5436394c608cc1b1434fa49a0b7c09b9369012249d42b785e7013600242dc82fb23a60d9430180b90bf602ec1c6833f14c6237c4e289c3137622d44af42fb81360cd209bc2df012249dc17d848105be146a04dc09104360d3c04d85b7026e187494b4137813604dc5f492e0826f026c2db834f0122086c94b409b869e1ea416f8137014249b4939809a865f1874abb4137869e02441978136869f170c17dc2df0b5e4ae216fc093012108de4a8826281230bec2df8091046e0b7c3ff9509120e187430c86170efe0d3c6488481067a0c2ca799574869f0bec2df823705be02443ff9509120e186430b877f073a0d3c187821f046629743b9853705ba28223ffc40705f75414048c091046e0bec43f861d246e542430c877f23a6087c648824114ba0c3c95c82330b7e1ca4a8382dd016e0e321a7c77f1b210d162df853685f7024430e922d0ef21dc411b834523a64f3410f80ed246e02ec1c6950728ce07b417d434585be08dc004834f068a1f9a1a7c0910c3a48b43bf82df046e3664187823329ce1ca2048c2df01221ffc43f87ad23a64f348d8834f11c921fe16f800901761ada1a2c9b3138a270c4dd95c7068902de05880b700651ffe2038090869f02ec1a745afa4da191228dcdf308110246048864524da0b7c99480090b5e0cf49bd40918a36150c00493290ffe0b7c11b839d0116024407780ed0fce02cc0648033021a0cf453f451ba652146c4fe8237012200243ff808b073a034c44982df0d6d20fe4b48b228fff0abc4d989c5044626ec1b292848a370b7c994833d16910b7e2e186450c061ea42e186490c36191425e82df24da10d4a6092b885bf002411b8e350b8619143d486491f1248b4abf9589142a30c211bc2df046e243a16fc2df046e1ffc52480091646310419d8c510b4a00242df91bd1f72313c479826b12110b7e11b890f046e29240048b2318820cec628887f1692314c12480bb26ea2dac41f88b3099e313a11bc5c30f52192409b8b490aa2) (ReplayFast.packedGroup 6 0xc4e18993a88be71174659423b8be608ea46ec99325ad22c61fd823691532d04824489f843a1eb41da4897958600a4887489395fe30c2442c1330d1618a2432c45701ba4a6242ecfc31e6609d48284799817225ca3c2c68b0a6d1d862cb8df08e7302a44b6472d801a241a36cd50d226d1b5e01d807e85470a8c1528fb48d9b15c42e246bd98123f5a342ca21090119fe79d82751f9514ae342852b0cfd1a4e46e92548c27433c7a082791fa1133e2f7820d0f3213f426783790e5a291445886c10ec2312218cc58b0ccd0c4e18c8b2d06262caa18cc31f0632320a2d1c7dd056115262e085488a9f254494c45498db21b34102870b0d25009e0138d148a1f2fa45df44cd81a653b223acd89117d119e3d68c1e821b04341734415843e1eac1da43cf8fba11421dcd54f075233a46a44359819a13e423a43478a9629f218dc36f14890b1e7ac8fd883bb1584136858b113d06fe56884cd19fd06b62a781ad15ee117c69441ad88b6118457041958ade16ec4e9415188b64bda095c6110c1e2dda087c73b0e5e2562081c3eb03b903be22e8c4a816f262482b4045880e0112045c2af038606b2033c347200901162028067008a04acadc80ef04820c440458399020602dc4dd80ed0d72010c03b84bd07fe1b8c1cc810f001202cc019810d021647c45ef8cb514ce30b45a494d7171904ae202812a820703b4077810282570544022806701da03bc04580b700860904ac380b30256261c019412b8f0a04aa0a8c04500ce03b4077808b016e010c19986ab017602cc0a8823104660abc3398385071e07b4ae2410f8aa616f450b91f0812b18c47bd406b837a06d40644067816e0114202806b2432010c04a806702ca043cac3812ba7522b72035c045021e101405b83330dae1b8c1888043012a0194087895f25e6019c03586b9073a0c3c28788a9037e0904492959d18d20b6c2d1812b06b227c491b8627032a07f65fe8ba3079230520cacab72af104ae979819100ce01941ce850f06c21de435e410f92be4bcc1cc87ab043222a41db40b7808a010c034809501de02dc3d583b9076e105429182c6816f01140218069012a03b40778009274a08bc20284bd07fe02dc9d182c724264db405395690a72150c2a2859f00660a6c50b810d032a225c4dc80bb020210e4286873924110406a2e89f3241102de080804300d202da080c04300d2025407680ef274a1b8c199822f0d72224c17c82ff10ba1dcc0648033032a043c1c291f114fd02de04a80ed01de08bc3c28972808b10143098549011602dc022805582320c6c08c8bd7063a2c32022c339279a1dc412095ed073203b4077904b017601140958055134a042c54c917480ab412c1208fb900824144076800901c6447c9d1921308ae37d4acc898f20b201544f785ef195d02de45f86130a920ce482b80ed01de022c004804304823ee41e7904912860abc82580411c42068441d80b7019203cc080810b1ed22a640fe43cf8a920ce445f82411f72184c825808b016602ec1c783850e0a0f3cac38f5a879f09047dc904b1902218c4428e2120a2415c071822f131e0f3c4c484668c27152419c88650c2521f655b905090cb0e644af88a923f24bca309c8bf0a920ce48258043012a01a412095871eb63ee2111ca77098904ae4c3894912c604ac08d82228a9f2bec6a5845d1a59152643280430c26022c2a493cd2bda113c3b794fd0a9d15260768241073a010c03b887d045e0abc2a4958706ca24dc1c2487d917e090482b80ed00120e74021889310fa41244a1c1191f72412c7ad89ef0b52270243ec39d01da03bc0218893070a02cc3f389cf00650f3e389824120961d043a587471b62416c1e791750c9a2dac1fd89fa8c272194120839d0086257c04a92f30c2601a44a581bf117e3da482a904b093645d2081c103008a070c15780b690cb0cf43098009048221f44328231023226a44c389f90b525502432c2af0a821d2c3a391db10c921f619e8613011603b40778241136600a443e8943098926ce19e861301162692309c39d008600744af809511524bcc346806524d60864309876f28c246fca4b84c4934b010c4b94997807e4a02086c1090219263e21d905101da03bc021822f223e0b1c019904d021610f44dc904e931318c482c494387fe38624a0cf5b1f9524de0049491112626944cf8941132e26cc4c745d1a10e401c81785d121211af6032806b08ae1af4217953d126e2814524863115611af6034806b0ece271450a8b6511ee0a7c2b0901f1eca126c35e492d9ed6417483688a520751af6034806b131223dc50a89c514f20a7c35e45a38c8a3a4448986190b45217611782ff12590b7e16f8943093a217218dc325063531162bb85d50e5e181a620c103026130f65ed83c917c930b66168b30985f3db42468f74985b32cc64294d11969306618f8b30981730c458f831f177d300e97c91be97eb15dc5c44bf38f461bb25f6c747284d2fa6ae78b1e979f129464549bd8f4e26f22efd5130e15176e2ed85de884737342114bcda34e1e9c397868a97832a7c5f3846117c92ee68f88bde976f12148f84ba3982a305c2308aa2973732cc6d38c9889b313642424b93ab3a04f2560c455156f2b04af08ab708b62afa5c8cbe517ba116c5f34b8d994a32cc22d8cb494ff31a453f4b45a0e63f0c84d94a51ee5)) (q (ReplayFast.packedGroup 6 0x239419c89570732007421b80191382131435a81310c0a06a43d389bd0ea2122436183ef1c3104c62628019138253d49438435086e361420483e909620b7c2578118803310bc21b88e50672255c1cc801d017a02d410c868d098a129c35a883b03662b8400c8131276a03744848919156e0f1a41dc4c5017a10d421b81cb032220ec72183f112be48fc0348c4a91cb255c21b8435085e2b044e094f50232131459284af156e0b7c47284b115ca0152560d1f912af49b419e88bf209204644ab8b41085e4da4560905092af2c8c4ab44fd987e2da427e8c3895cb1314572916098a3175c4634c4b817a072c41d83f108112c9697a83e903ce11443b883b4964730ec5548af388c230e253cc13d14f12b9657284c49123445c86641f983f23f0a1e3c3c71656224253fcb2307922c923eccaf320c50b1e1638a7f1e0112be5c08bdf15722cc465a8ca504061f62206c40d191a12bc61842bf857e53b2624d2eb0551255e58f8c3912ae30c2357c5450d5e543261ec51f0f2a44621e3c3c720c5227e3b7889e985b2c9c78347258b0212943924c1f808a02825bec8bf18792a3e1088a8e96032df41918b0096ab2d5484a40dd88aa120406e4c0f81b21f7440a4c0988a2114c036952c980742747bb8497215125ae937819312d5245e79e8f37091e3cd2279c91709e521ce7998fc320fe21cc84b4b2ba1364254247909294cb2cac19a454794ca151c7ef855d1fb52fa60bd804497af036422b4bb39eaa3d6c7b64ba1892a41ca56bc03301b257da311c62315ad08e632a867d04711ebe0498044875b0eb43d7473f8e7e19a2384d59d03f906760ce83610e120b9257bcfcd200e09ac79e41f9a13641cc0fc909295ab0ff450a4a8b95163c224afc95f0671188e3118ad4935f26bc95c47d980f61f62578cb83151a11845c249cb939619a2572ce191806088a279cae515ee13cc5784b77a3860b225b5d07520fa123c83b410f821e0cea5b2d5930922566a5b1c03b007e3bf25aec4bd06792d467de907904f23cb25a4c5df0d212cae50681cc81bb114c22880dd259925ae905926f0a8a25aa584c4b1090d2c0e64c9321196524264a882ff12112bee258925495c305d49f84319a0d23cac82e83191fed1efe3df8e5e95bb3bfc7968f27114a3cf2567cfc3212e09e47994ab18a3e4462557cfc7214a09e479b48c19fee3cac9c9905c80330064098868d020a0c3a311c45b08c22b3a043c623010e4f1a22fc45f19e922be30888c08c5318a409940d981b222ba548c2db248106a63b881a89513116c54841cd839a0cd200cc0191d95257e2628e0b12be3862314c3fb0c5129fe4998f5e94fb1a2c9574a79966232644ab8cb294cf1c0c86f4a658a8e15ac2b090f6925724ac65c47eb89da516a334c7eb18290d768bb8ac706ba0d6c33494ac9493377c7c64a45977613cc5d949f5982a0f245fe495f958e45dc8df495397822f9c5f28a9f17a21844968492591562a5c22f8ba0913f1ddc3bf87830135224e2ce8536831f096c0c747ff91262efa0c7c143031e48323c6c7ff19f20c94492419f84c20fec3828249048a098412f8a3f07f60084011819e8a2b09d413d8fe686d32f645ab836917b5119e2338bda89d32f6c4b08be488cf4c8c5f2431788ca13a2114c317098608a218bc78d0a2a257c2338229062e002400e86010bf6291445681c3113d119e18b895f038627d428a831712be4684783862b08ce27e44a9495f80120074114831710ea48324a9cced12bd2376010946c8f1b27d4a8245078a0e570a2a8d33926050c5e28a86030a2a27d4936822911e6261c5338009281e1544748842f234a29e4911895d14ca139c20d8a4911ba254c4db878d062d29e60048ac302de05a4a9b86ed0eea192228ac9f50c890c5e18b8fd50a2a4ddc9288bfe94cf27d4a8a4a4d9a5637ac29b49f5826a27d2522ca0d234927d611488f313ea46943578595122626024fac1cf115a2b724f6cbdb17d62d5ca978be2939f0504906493b815624ea4e0c01b26fd264ea7689f490eb02f405a8140904b05a4376c7731585140652680af0a011a9e35389cf16051a9e1b989ec88fb1ca432342299326270411493670f521aac37686630012007400fc01f0c8908a64e0862b148a49b4114831308f908a652289c11326002400e83991b1221d411488250d4e27ca43ac9c1148a36244c987a9235208640f3914b03c60e343d48009003a3a44324801f0dda186c8f6887514652926315847c948b27043224a21a40a29ea502c58b126927ee39981d493f3252c5df49d3a95e437439090d8939f0dd458449c597920f245e149c18b86264a4ddd06d20d61c7483349b39e663f0c84b894d20e5264e4c98055292213124c9c9930c5626ccaa6926d20963ca47fa90571f7200e474e49b393260ff44d9842f0ac926ce4c9863d0c7e16e430085fb0012007472d932b0ed226a604d84c49327264c32249a5a7c62d4468b4993826a558c56e498f95560f24557498996ba0de46074987a4da3c1a4a5c94b17d525ce5b183791849258e382838492bf430479f90b9201200ec74e4695978e306c5fe8c1515461a54603494b86ea2f6a4a4cbc326462f220c3c3d3030e268a35ecbfd1b4e3052221c20315110a8e35e82a30885250e9b383128beb159c2fa823e926f1d8c24149258ffe2d0a483c5cb2515) (ReplayFast.packedGroup 6 0x102425e810f043204bc18c8311270a07043d18f6117ca2f6c5f184ed1b4d0c6693692b90d0a47049a94219862208640e081fd97ca2f6cabd8da68383180c0fe40db808a043c19982eb01b607044fc926d270a0c6218dc499091a428a18cd05d1f7641b4a46804101e604141c4903a8383036c03784bd081249b40e043179862369c61c42fb956a369c55f41c1a57249544e1848101be17da06dc06f097a043c20486e9043227e41998a870d720c4417d8387071e06440d081c12b3a1a540fe83ed01b5070627581c10d7a22dc8f884db090e1b9c5138e5517810bee18d8318843349b418d92b8821f01bc374810f025e4e14935410f821e10dc48e410f881201bc196911f021d052e65285f31571043e93692b880df2fa40a5857700de00749a3810f114648fc5058a64821f10240a58577021e4d1c0b584bf04321d1c8cf8691066a0c6c32e830e821f08640a5857700de007417d88a30c42282c08742fb881201bc93684c507d22adc7e18f33212e09e4098421980de50540a5cbe924da01bc10c814b0ee21de43c38a7d0812166417d8175097e05e40b584e50e960c5c2aa959d2572128c51d44e58296547410c42fb80de052c3c387710ef229f4204821924da006419e874b070636c426283e9031626ca0a5c21900de49b4188814b02ea12fc17d856f255e48fc25283fd0b2a13943a589f32b3a0e642a681fc89cb49b4188801d233e073424391f103fa46b40c5842f079d0bee037814b02f212fc0ba821924da102417d87410e961cdc27292b909e6567451d44f394360b22272c48100ea270c4eb89f714610bee204806f029612fc0ba821924da0c4400e919f0bfa181419a8a0d073a0c6c39a92b90e11052e10c806f003a006419e83390e821cdc1cc814a843301bc93685e72b32361420482fb0efe1dc410c8175097e05e40b584e5062e155495c84a312a513960a9926d24d20cd418d88c114120c3a18bd44d0aaa270a17dc06f2b3236142048219097e49b42f3831b25722ddc4a9421980de00649c2806f1b0a1024acc926d0bce086495c84c509620fa48f88c15153e069c603932f182d086620480751cd2102426284a709620fa48f8818b21363f0c7999093207a39bc84b414b92ce04ca037c01d00de15dc10c877f0c3a18f4394866317d2102424081cd02960ce44da87472761052e3bf8e0b061e052c72a421980de00743478747043101be301806e84331e9432485b911560cd48cf833882af2e945dd845d1535036e72a864880df2fa4037407396fe2e0c22e8a8c80df174431e85b90ade01bc00e817902d601cc06d815705f60cd20abc01d00de17442dc817900e6036c0ba816b097e0ff431e863f24da054c18883990656055c0d0911b1246396c56e8a27023208644b241578c7a18fc2dc856f24da179c00e838d0ed2055c52885370cca1904280893f281a0c5c27282df09e60d3c2834501871a055c1b2926d13261404495850d02fe0b7c32587eb069d036e31e863f0ade036c195830114ad036e31e863f04ca35c43b0802101b651b2039c06f02ea05ac2e8863d0b7215bc00e89b5066a0bec1ce863d0c7e15bc188830100e604cc29b84650ec61fac334d1f117351746037840902ea12fc0bc816b24da179c74885d10cd24ae435681cd090e2ee2356c3992652395445b946b0a0d19a62d0911f09021a14195838f238623e22e8ce9124da054c4da831b257207344fc84871fee3eec795905d23e24fb218dc42f0d250866782854d0cf646e440d91f12b3a127c3b1941f0ba103be0778c4e80df0074037856f0b7218fc31e8339098a08640a782fa843315bc124944d00e6091429b83fd0d5901ce12482450bb21754180876080df179c204926d067a0ce41cc866904321f341be93290c36187424092b900de39544f084b11c1601cc6f5831b270a47c218dcc151836304c277831a80e70b9c520946680df01cc037806a8f9b0cf49a186688def028c070450782322fac5f08be317be1e3caea869d0a0d19a6650833d067249b42048437098a0fbc25882df0bce007430089130dee382c16d92b90cd20c6a37bd1c10f9a4ca218dcb3117f230545e38c1b154a1bdc18d48c1a57227e44604a0b87322f346c240db8672099400b802301b6282c5584a6f96762d0a529c1ad0cf2062a522c7f5146b2adc42e4a1981ba2ada13bd0971f8609dc82849ffa3e2062a4f4cbc12645272e4e58be48d4b1874966462591161a9431249cd87ee114a4dfcb01023125f684e849321512476ace8bde92330aec4f446138c2624647a682771e1d246613d82751fc1145628a8f5104ee3c4218bc42b062e1432484c561001d1fae48487eb123a333a455c39d123112a6455897c853f0a7c25447578eae30224dec8d114a5267e1cc89bc857f177415f4991846626424b5c01d0012267a4afc435137d255e10b8a3485f726c417d426784ce097a495c39b13fd249611789cc92331e9457346d5846229ba208c0490da90d662088359148913ce27984111dea344c69a93371a6518365c08c9906e62c0a305c60b0c1a2002484c92b196511c66328c5f09ee2dc20c5c4710316286241dc83b15ad23964b5853d241522ae1918cd890770fb45eb468d86ce2e3a257c1a929fd1226455892508c222ac5448924878f2ed427d84ed1529062e230818a82633f0c7ad90728033))) (q (q (ReplayFast.packedGroup 6 0x28ee22d878c8f3709d45a345338ca614ca190c79b06425652515c5c30679159645685649447573446e87609437016c0719538847b15ac01c82750479111e72994391cda4f04223941a8da315dcac894ff0da25052396c16f0e5924e62b0827912723ac2412c6ab17e51cb603e882488b31cb422c4a0da70a070c0b681670dd9282e004840300dd282609981d526ca1be24fbcc1f29dd241e3188906858f0b1c52549f5824e48824a9c2af12a527ae43f82650451279e1ce93d7080208a24f0c82716dd270e0e8958e8477159c11d49a78e0a529a4cac7f5186a0cc655c8c6d196232d41988c8e92fb12d4064431b96d60c6c4be498b938e1d324c1d2a1057e04ca33ec56b0cfa08f23c2c6e3268d0bc614182f0871b0e3453483868a6314f429c85308bf31e942b8872f0bf218f44d387848eb304ec3ac496d8caa03e44f343a9863e0ea24b2c07d008a03c24b1c9630f3a53524b1cc210f2e308a4b0d4a9025d092e614824b177d22162ed888492a720d44e849478ba6231a4a1c943117d248e3b88994835719e40d594ce85fb04cc17e8922828308c40a0829b0532147c47c492b838641b248fc00900dd247621884ae92273d6c83c406580ca0382460d0431e4e09e47db411383de044a455c95113ad224e8ff907a903733343138a2a8f9b142c3aa420d841a2cd41058c9c8f8702ec03e812e8ed3178414c473f85f20ba22eac0d5199a1752378c43508661d52342c4351e1517560538af486f3127465a437786ee343c1bc8b9881371d0439b809a89a3425c7e18f3309a241fa106c20d04262cb22e8c7790a464bb22d8cb8302362cd225ac4b5142d13fe390898b215d13ce853871f2151139e2b1855b215911064c183f484af162c12b43b191f625b43a6435ba7a616c2195c6df179d0c1e61b84ed18710b1e3b887790e9d01f605d807c84cf041c9e5421b9c164e341fa40938cf22faa03ec09300f907f660a8bfd12c22fe20a2ca7722c101f6261807d028a5424220414580fa086c00481452bda4f34227876d01e246bc99980cf01a203544ae8049132207f416395311146099a163c54304cf53b437841fd80fa4ccc10d91af028a0e6407880d1279a1db4227876f2bda257402483b1147e073c07184350852100c21984e70e7e0fdc342414580fa086c00480f113d646bc9999509019e03444ae804913220c1c51f81cf028a099c45181fc84cf051403e9333043646bc4f5950901e2257402480cf01a226441838a3f039e0354a98854303fb53b41ad414580fa086c078895d080646bca848049019e03444c8830707ee038c45690571e523ee4268904c80fb086c07880d101aa01f402991bd026a14e4a98407d843603c406a91af02ea00240fe807d08061294645814518aa2d1203ed333043646bc4f5807d065628fc0fe92b9177d01f610d81fd01e2035406891af02ea0c44004807d08064a6413391ad18aa05162528c8b2af6175203ec21b03fa46bc0a980e3058e0514593807d25721f0c54542c7843607f407880d501a2033c99991af13d6002421a84330622099c95c8aaf046e3a1419a8c3505f213fc32582e90ea9099e1d789c483fb086c07880d5266646bc4f5817502a6002407181fd065628fc1338403094a0ff425f8c8b1e0a0b1c8d6867b171a47c42438f1709e5099e999821b235e27ac0fe832b147e03c406a80092572099c163cb910261099e999821b235e27ac0fe832b147e4ae407880d502ea002421982670d1e17448cf426797be2e445aa41fd82ea0c441338403097e086c8d780f10012228ca7684a501a24a6406a815319161da478281fd235a2e3416395812b3907f60fe86c28d0b1a147e38f372ab24002133d333043646bc4f580f104ce0cd410d80f101aa03440b581750622002425f84092a6249549c6864b2572121c8f886c284cf0cd405c80d1019e10d4219881b071e0e143e6870504cd206e157953d011e277416c93c48f9b0cd406a8009071e0e142e8922f039a08cc521435b86b60ba42068b528ed3231c39ac38f2a7913fe27f84fb09f22dd20adc55b0c62056c888470989ba10e236bca5b21f11b0e3e289f48d7b10bca8e88148d5b08bc03a803289ff319427f8b708d2f2f6c9158be48d0b3d4c7f490fd09a24422332c42913990d6e174835a8cbb1d344b187548a2b14545ac464b8a72247a311c2af0d862d9a310cc5b264631322eac5d502322da461d8c2918722efc2d49394815b02b41ab8a23021917ce64f922b1995177e44f84ba8bab30cc61c845b1875174639e85df26a101f67de8f2d00fa3fe2121cfbb20ba090c98d44f19ed63eec82e89472075116601d93910dad0cb62788d5081230cb40484307860e0c2c2cf92968763033c22c91a5011e3a141d8838c8b3315a4a2345558eee1db4622437786ee0dd41b98bbc853f173414f447198c211c22a6d07b26363f2a089c1f502260362221c2010885141e3f7958e8a0310e40548ddc89e73c9c77f8ea71e79076e8dc8efe81cf076c0734145828a3ef42b0907889cb3f2498d9078894741f498d8fcc891b10dcace445f8e6e17f430289590a6e1b54a834389a0e64c6c7e1432d965e1a5a04dc5fd01350c661f483ce8433188c67b846108bd036e577845d1a3d01be03786eb00de1b8c06d41c18baa224a087ca9f17ba11745f240db80de130c022806f01b6) (ReplayFast.packedGroup 6 0x3b4ab2847701a6079c0f780e30a9e019c02d80f307f225ec21488f7007209ac04087c10f6651c481182a1211d03ce0b180ed2aca034c0f381ef0a9e019c02d822700fa00240718bb1077a00ec05c81f706e23f2c7d986eb07fa4744447897b10c2023c2c7881101e61ec41428d5b04b107de0e783fd2aaa54e49ad856d1f9507a69a8840882fb12a45378b4a82c7058c029817c82c72a2c710839d0732058c35c833482c72a2c71081e91cb2058c370811882c7058c6cb8dbd007a09147a78e4c83d336f40b18d97007a05f4122856b03d2393413688d7101623140fb8e4127ce386c32a824f0d0212742198e46849f09146de856b15163884127815302f624cc6b2424f8d722a2c710839d07320cea0fbc2451b7a07a4726826d02c6365c01e88d7101623142b58a8b1c420e741cc80fb092e14cc9e193bc83d3100c0bec2451c5205f40f48e211aea1dec70d81631b2e1ed49b18e5883d32fa4122817d0b1638a42af839d0732359402d82730cce4f0c207417d82c6093c0be871b1c9905f60fb81e9073a0e647268e21248e05f418947b5893e24c21adc05b0076157c2c5835a8ef7058c127471b873a0e6437583348db3165c36c469f845e1ca430e86af065d18b625894308c2b1b0413d8e528b9305749e442c78c060b1a2c1c0d908a5145e0ba86e312c20cf21cac98103990d2624f856918850ace1de805d0b0507864c7807b1389026624f83bd0caa00dc07c822b114a3a9c8af95570b320564430878f105e026493c928303021dea065c5630caa00dc2cc915f2aae1c6c38a88610196218a09cc03f093e1662065c8a51d4e08044179283030249e432a80f90456127c01f83bd01960d242e6880101321dec2c285168133015c04c87b081971a7c1ca813901f208ac01f83bd1092212c423883d11de07844618eb7296a032c2c2862d0b920acc30a42d385a6361a3c3c2731d3916b624f85ac8f0719543ef477d8cf256923bdcda511ea52d2013c90b004d16b62b480f90caa16b22ccc5991bfd1dd68fd80af056e28423afc2ff147d1d4622d945e8e5b120494c84088ddb0e7435a84728d4f172c0ad429f8ace0a7a208c163082107ee1b79296815707ec055468582c61cb233dc16314190ea610583a88cef1e0c4554443827e27d2103c207088518ae0368918820300240804625809202fc0dd81631235169e1098b0700fa2a3a25bc22f12ad061e2ad81868773465c1dc41958b86065222fc8d1187908e62b5823886c7058c376428782c6169a141c6a7107d092e20e82b0843b14dc2108362821f0a1c322840300120a1c3d6914d050623cc4da813508be191c30b8a55021e3eac89b824b197608741cc868f029625c40b581750cf62bdc4c9849f2372559222fc287236d0a0e1258cbb023226d41b288f30622002461f8aa918721d7c61a424b8506002455482870f5a3eac61c914d0c8e45f4619832f0496363a141c9b5026a0dfc8ed82870f5a3eac1d0845f0e920024323917d229a185c197952314aa25e40a5810f00e613ec4948c6f190e0a0c33b445f8f5a002400e87ef0d0a0a1c00488f3136a04d48ed87ad0732191c8be914d0c2e29540a58a0d138247c447d89d4873f01448954287850e23cc3d68a0b0c910a1e31e839f1f560cbc30d926d0c56117c7ff90971f8610d4143907288bf0024087439fa4da25c43d68fab25720cbc324410184624da41cf87751c86029c21a87af26661c143bd842f0172115422f82bd0c4a10244af8075096e26440804625910648fa22fd3690c4a1dd43bd842f08aa10dc11880bb1c8610d43d791b12a1249b403e87511c9e15146d887712a3a117c1998b8d1e3e2f7a3bdc6050eeb276c2ec88c728ba15e43ba8437214a41dc7e38c8110d6203c3d7948f1e6d1dd672185d9118e276c9b480bb04621ebc03e89cb257204bc4af444189621102312c7af0aee51743bd82310c4a4da472193332a221e52312c57728ba189439d872f265601f42ec823113511d4606989bc8c4b08c42bb87a30bb21cbc31293688e9f10dc4e447218aee181a27fc05d0f6a4f0225ac661096913ce0fa830b04b9128694c8228873726ec27f84f285d30ba444890da85d30ba4869849321950ba688b848f219107c60e2875482e31dbc3bb877f1411058e174817104ce07140b1877d0eea07c421684370e9e32aa0b8c2e927c605c46ba81631c8e1dd43be87510736396470d8e031c4a1c849ec42e982e235d417443cd82e601120b8ca8702e2058c2148e59079a1df43c381fb0eea1a1421994351c762054723871d035905c63c387750c920914124839d0732101c20184a10451058e951824513a6297c0a98a8b02e236f47268e211aca279c35c8163240624520b8ca8b14be05c47104a8b94be0e741cc84c311592a1e03e8a5f950e0e741cc83131c41279e1ce8833048a09243c183990399274e3be8775073e101c20186df13ce2f3a37dc43500dd0ba69f181f10732070c17442cf93a6431485f871d2185061637d82cf0309260e261934692cb1e1c3b8877f0c7a297a1b7c0d312c90d9e1b78ca3187e0d9c64a436f8e26384c1b78375191902ae0558982951306441c0945294ef01f400e887494d3114415f845294cb1b943698a5e94b731fc69d8d3d18e22baa52bc7a70769294603e8c1e948715a43414a41a3b20cf21dac21f0769)) (q (ReplayFast.packedGroup 6 0x216c4288d3b261a092c69940cf804e01f41b78c35108e20fc3cf825310b622cc067817f0336066463f417f86de211c0678c3500fa009c129885b116620fc3cf852708b6066468d40cf804e0dbc61a884704fa033c0bf427d804e211c3d78c3506de035413e931316f109f603e8253107e1e7c0cd42538f3e0ea41d38b4e8337216c45992a501764c04066417f80fa05fc1ba932282ff26745a740cf88b602ec5ce40279966033c05d80270f4601f41b780eb00120e846368b8d26da115431383eb083e222c2d586050cba13ac60c8da6819f30d41b7807d183202ec1d0860c804f02ec03e836f001230d442387130742204c41f83b910ae23bc42c88d5019e13142d4802710b622cc40b879f03361b2433887650d321a6c31b85e70bda17ac6708df9166205fc52c8751147905fe9248225044e09f2067c36f074201f4409884718fa131469c95b31a32116c1e4402789d60dbc1d0807d1026002461a8847107e0ee442b88ef023216a40bf81e7004e212c21692f4804f16a427583a100fa204c41f879f004e033c282837304a6060c6d38d3282ff13ac0bf484b9b4e1b2434e8d2e82ff211c2d4836f074201f44098009186a20fc1dc885711de1e7c2628da726fa31ec5d58ce501a60dcc129814f02fd212600580f082ff05fc0644847801232d241fc21304162d3241ed53d186920b62858ce08d1b0e845b683730d1920a650f85aa86df0dbc63646218b3a18821b7cc99043e0dba40ecae91a71206e5498b9d08ba2eaa077c0ef155520665e787a50d151fce826905920a23ca482b8fb90c6224e23efc3db2289123e60187df1eea123c7be47f192b218a42cd93150f2a0b6c50e47efa91e00e46f047e98f164a823efcc030922127485147bb957232d464c8d9f19491d7e6038c1717fa367c551416382c61d7a25ac163096905c60b181708f6b058c532479382c631023c5c16312751e060b18a088da3058c368477b82c6251a2fcc1630bf11dce0b188848137058c04d42fd82c60bf23b4c16310351d8e0b18b48815b058c05641c182c6070211bc163046d1c8e0b18a388e37058c53e462982c618a2388c16313f51c2e0b189368d17058c594468182c62252333c1631161153e0b1854e8a93058c2a4465b82c6291a086c163021919660b18a4e8aab058c2aa465782c6285a035c16300d5176e0b185da832b058c0ca464182c627ca25bc163096d18d60b189e28c43058c51645d382c627c22e6c163147d16ae0b189ac8b3b058c4a8458f82c62492299c163116d135e0b1859c83ab058c0ea44d382c62402266c1630e2112a60b187ba88f3058c3c5447382c61e02234c1630ee510fe0b18762881f058c38543f982c6174a1fac1631b050f9e0b1868a8783058c26b439d82c61902085c16302150e660b185aa872f058c239439182c60f9a102c163040907fe0b181fe83e7058c0f9413382c604ca064c16301910cb60c1832c86f7058c4be40bd983e0abc05a80bd017610bc1bd89f7209241445a0936908aa069a1bdc6010bf608a420480750b42447c269853686b3573411440cd86b23bd406691f71a690dc602e840e864b54f45df404782c6011a16ccaad0c410afe79d815d1ef50ad60b1941101c23102153cfc9054a42aa14ac16311050a3e3bb8a2484db006c16c86b684b3058c25884d6849f130c0224245835e0114120817b2b0d086e25f848683ef0cd4087833883a719846aa41afa572012c89e92b882bf05d49da40038682159c39185cd06f62134427881910160a3c001823e81e74db40578a6881db186c9b6886481cf18c45e540d1840606bc3f887f30fd244a4073815e819f2eac5d7807d160a2d7c1928009175a16a43cb8b950752215c47795bb174e116c1c88b9d067a2e2c1f480d52a960512047c397115d020684b858920fd002e12080090102002c26680d3057e033c3b481630a76150c44185c48103002c266854301a603b406781e703de02047e18fcb1f9218c42ad808f1d5e07ec0768f091f92034406780e31f52074c05c803713223d52047c0cf01a60344079828101aa00241b282a7103a2f547d08c0c8103022411280cf01a603b4068800b01e613342e380af052a0a0429080d50012038c0408d631e763ce47998f31054a18c41e08f2b069607dc7938f1517aa30342c5927d267e10fc46488cf119a20b4400888911a6196432b84690be21e4c3b540898ace15848554081801613342a181e7011e0224040805b03f64012040c081011d022607680e3011207dcaae8ffe81130a9401c84cd0a86079c071863103a6022410d81fb1fed086e06780d301a203cc2668543052a0a0406a81f5018201f4004834b03ee3fec10d8b1b17aa0fd45fb82b5105220f49ba84bd184d07de266854303ce07ea047c0cf01a603b4068800b01e613342a181e7011e016c0fd900281e73a1495c408f81c64602040c0e32015002e07680d301c611dcab280f32a82023c240897b00ba002c01c82790ac2022404086350c621f048e687b31ac2423c64084291761002e07680d3011e12044bd847701e655040718fcb1f6618c400591331f81023e076956508ee03ccaa0953d00fa002407192b900ce089c2c5805b03ee3f2c7d995390c62156c6c385cd176226844b581d311920134400808f006e3d5423c81071f6e196c7e241f781c61584aae40f382c6) (q (ReplayFast.packedGroup 6 0x62c23b82d880cb01945538fbc80cb010401e8f6c803308543c58140801f07fc3454007800e030400c800f0176476c3018c31155230e42078c3b0f4211840744007800e06cc0c24019800e070c03c8065001e001c92f80bb003a06cc0de80490146180c109946d11521f6400c8ab7024e20ea109c04926a64a34082851f26d106f600381858c6a01240dd879280f301e40e1800682c7146433340798a1606a2032c3c9001f07c4003d1db08160e0403c8007026a003c032850b245e06143d287a3114612940de8d1702c506162058079000e003c032850b0e9a1c0437f922f026a0e0405d801d23b606f468b883502c757a409288bf14e60432032c00708161d2c1b280bb23b6180c201959d1966326409e9322801f001c8ed8903042a001c20580bb003a476c0e481b50df6003c4ad8a610669003e03c8007026a102c1c0800f278a02ec37d8215036a153c03381c9245e33840a991db03ea028c20186d72b3a2ec40b1843b09a60194011956527261bac8d681cd03161e942394163880e0ff4ab2897b161623aa007c40b039202ec37d8ce1000e0e041b291db14e201ac06f86fb19c21bac07f88a31a2e1c942b9959d0f75001e03c840b06ca02ec8ed80070ede1e943d187410e8609040de81b5001e06140928335067a256c0b180df0f762adc5aa41638176001c3d191db081601e43b787410482003c0c28125067a06f40e681b502c608dc25f854504264c7c24142138816001c1c08743001e1e941b280bb1bfa123c4ca4125824a57a20c2d1db08160e0403c80070e86003c3d28365017646fc6fe848f06621fd43dd400f881606d40de91db0702001c3b787a30e8609043d280bb23f64f1468b85091de6150c2a5800f237e0b8c086848f03ea0aec06f8245061a0c44361400f801e0c44092c8bf01574bfc456400f814e06f41b2800f05760994055806b0036013417f814f091618ea007c245001d02ae15d858e801f2f041b54007815601e420583810176476c0de8241039206d40928007001e16743bf8779259a0b04518895b183d003e05d840b0156007400789670c81003e05d840b0392476c1c0800f06ca1d3432187030a4626543dd400f803a123cace843519c21d343218b55087e299c55b842907b20c62003c079015609048ed80bb08160e040e482eb06ca1c4c0d08bdb17ca2f6410987a126ba214c4228297001e001cace843519c2190c4f44007800e03e40c28fc7150242a2003cf7d1eaa3de41e288e311d220bc407800711ad061607c8185215a24247e6418581f219544188783105e00f4471890d0555003e8238f671f6e41042b5849d12ee003c40581850f710a5e1c08bd906ca0b348df91931bfa2f8a092c245052e33843a686430dde148c1628bdb17b22f9c0928bd0852f09141b2801d0bce2f6c5f28a9f17b20b241098a070e462f445e0931117cd02ae20583650176476c0558779052e179c0de81b50c420914164c60917b62f9454f935d10b621643eb88d5167218e45ee861b17cd0a5e41680ab80f2102c1c080bb23b6192417884ed0e061c04279824501560b145ed8be517b22f8c96d8bd081571ddc14b80ab059113ce205838100f2276405d81bd036a345c2e687f5156e11da276c0bb08160e0403c864905e2142c3a644b78b3a0992178c5e70e6e19041488245140e2f9454f8be717b20bc45e842918802167c13288dd052101e620583650176476c6188aa9177e30e49ae885b116612dc08c8c3518721e8403c84ed2a2e30dc98f8c32896f02ec554850b177e1c4c35c84b724da130c0228b1f00f63bfc79e8f091e6e127429593b311b512de3d1840b06ca476c61880bb1552142c61c935d10b622cc109801d0e9a1c0c4e18c3718761184af184ed1869103e2798c0a8817476c205840f096e13ce26187fe896f102c3e680bb23b630c45548c390426465c42d88b30c0630ec23094c2881f102c3e680bb23b601146058aa9177e2c7c03d8f290de201ba205c7cd0816103c00cd1db117e0c4418988250176007c00c440b8816103e3e6926d0176007430188750e9e1af447c8ab71c861f62205c7cd24da02ec8ed80450a16180c21a874f0d7a5474ace8ab70fb226cc8288e43067a1c141c840198ade00642dd850b0c450f2605d86fa87732d94617959283e3070c0f843a99f86425c83f89391e650e9e30e86af2aee08a21bdc16702da104200fc37b0dbe0e9c004801d003e0dec2bb87a9086a0e9c20786630d3e093c11443a780121bea0b1c1630b3a134a1bdc4350b86002408f806f0b690dd627991190db10dce2b8840f0a6d0dbe0d0800486430a9470b431f8aee1cec2fe84d70a6d0b2e26e837a855315a46ff926110c614bc465427d8ae21b7c2e2425383fe092e40c868e8417563c8b9419b841e0c820ccc2f30f1e451a0bfc6c126761562076c03d22a608fa074c20f01d1034e0138c6d03161da459040cf89020912058c3fd080603b42038228804f0dbc61a802717a602c41b980bb16bd02c60048c1700fa2c5460a820b25aa216c459879f01621f1429340b181762d7c60a930112aa304a013cc3500120dbc03e8847107e009c0678c7b1a760dd42f780b11a2a183c5c688e0816301f45a6831f0fda215440f8d3b0bde0dd4069936d08aa189c1f583ed081605fc5d580b1096e0aa414082ca82ff01f45a6831f0fda) (ReplayFast.packedGroup 6 0x243d780e10a7615c4344840913be13146f682ad0772009a070c66304661f743ca87850f5e54243bf8009061a0fec8d540d380fa04bc0048663046615f40268405080610a43c281710f02168c1fb80a101664f342db87952ab618a42e380d3081e22d44bc954112f611dc3e2815b09f60afc57e40d3abd21fca051c7470145006e33182e500364f74123837f06960e044198747014601f4189807d27aa57a49d78f688183107c1e740bd90ee1a42051c66300062704172873d0e6608cc05180bd0d1219d205ec0a30cc6539c34840a38006028c4e08749221e02f4060857101a64bec56383b901c209145ef40e18006028c1a580d30fea030429c940f04c5034e06086890ae202f400180a31382443c33182e5281e0dfc9b1874906ca08cc06982f901c202843af83b915f607a2070c65f0871034e34485711382443c33182e506fe0d2c3a48365048a034c15586b5240a0ee43af40d38ae209144e0910f06ca1dfca9d82c303ea1d7c6c883b9097e4812060c0bd0cc6000c4e082e5281e1d2439e873304661a4435586e70fee1e5421c865f0ee628ca05ec00301462704887866305ca503c1bf834b26c61cac39e8733046615f4214804d0d22117c60786e709860884269814f0606550c47b80bd156e558205ed3af16f63dca051c0030cc627041734079801200743944007855a03ac3ca4003800602f40de80070176476c03c83810182521c32280450142034c45f90510146069caf48cc71bad034e1b2801d0d121a1c38887f70f2a069ca918477129103068ed8007017a000ca4380790e921ccc39e85710dbe0f9c20185c50c8e02c40844079a3b6001c0019487008a02f40de80bb00f222fc5f88f2903c2028c2b884031916198c25288190d3e08a2051d0590142415c32280e680f302f43d180790a16269a03cc003008a476c0039487037a1b7c0508687017a1e8c05d801d0d12217c5df8bd9178213a2001c193042a02f400380bb23b6000c3318079251a50f49ee91bf021a00a4011818d027e130c060850b0d22322c4e4857d0e7a1ccc1dc80ed0efe028c0b180e1234a471412282ad0622034c5518bfd12c603a2076c1930176001c0018079251a142c8df866327ba130c348857d0772085408689c90e661cf464580bd037a476c155864305fa0c14ac381fc80f3064c10a800709864d945448d168007001c05d801d26a6050c0018d170a8614ec2ee820526c9000e05e81bd23b6000c3d280792a7a468c207829680f3050c00183970f4a064c10a8153017a06f400380bb003a476c0d08733036a0aac30e86190cce222c0e691a5024a22b482c90391f723da42b380f901d9000e0a1807926a6064c10a8153017a06f400380bb003a476c0e0873d0e6607240da816b0afa130c43a86cb00060b04202895c82d705ac188840f098604920b5c2132bd2130c0b582c084272aa461c8c3b08c2567a0e0d53d081e084a0a1c0bd1dae001c9a981431a2e130c9b241438efe1ddc05e8007017600740a1857d0852179437c414383921dbc05e80070eee1dfc007864300f2064c05d83b909665684acf931f156d01e69a98215017a06f400380bb23b60704330823700f2130c19a8c8b028620f439e8733036a0b04180939b048a07f65e38ba303f90b060b181cc846f001c33080bb003a47ec68b85090a8614ec2ee936509061aa41024079817a06f48ed807910de037eaf48c3480f3001c0e0866123b64d4c6348193042a02f40de80bb09864bfc8b095a724761acc645877f0cae27f452580df00f107068ed935318d2064c10a80bd037a001c6fe8443038208dc43784c325fe569c91d86b326ca1dfc02189fd1a2e2ac211bd04920a6072461a8cb120aa57a426491fb209d070600386e30886476c9a98c69032608540a980bd037a001c05d833526ca050c68b8003018207bc0e086770ede1ddc3bf800f0c8609145d18aa317fa258c9ce41c183de192c0e6875b046e013416082ab09e1000e0d0868100d6000a0c9c50b02d202f40e1934f0366070c0948127042a02f40de8007017600748ed846908221ef41cc851f0b3a064c94684c326ca00620c9d3c5287a0c940e782450dc2073205ec0bb0df602f400385770326260c9a94193886a02f410a80070aee1d1c3a281bd017600748ed81c1257e487c0e584690086064c0c68171085e3b1ca1e86b7077221bc31d41c1817a085400380bb024e05a402485770e76007420886030a3e03642618762817b01140038747037a02ec00e91db0792070418c88bf086a02f20e0c045000e15dc397873b0176007434386cf0dbe10d40e0840886331cbc39d85f90e35017e283805e853f3d547bd82a51ed507860f08a7e800754f414f83191f8a4194850903f0006409a18cd53d06820c647aa8fbb1f660cc47db43419ef641ac822902d066312441a08c468633159c18c8f671ed6000c7b2431981f603b214fcfc7213a429c8149067053e4102047c521011d02662908098862f148499840cb8a42032a183c52125550bfe29088d885e314843fc42e38a421f6a16cc5210ff50b26290876a858b148445e42ab8e7a1ccc0994297862e0c1c61a4213955230c461c85cf187506f69b18006830b1ad42624141838654f2084c007017600743b8877f016a10e42ed8ddd07c214da051c627246e4a3417381090a16248c226806a80f3))))) (q (q (q (ReplayFast.packedGroup 6 0x219c41787e5118a041c7b981150ce209c427580c5207a289c32a92fd1d4e4a0c2d6813901961afc1008726818b23f443587cb10c222344088311007616941de82cd2382093c7ff82452126089c074805b28de03ec3e7824d1aee1ec404180c504120622138c5a50812015c00090731e6623f4430888d020e3dcc08a886b0f962044188803b212a09c416691c1049e3ffc122909301d2016ca3787cf049a35dc04180c50996082426a4271a12a3dcc839903d0caa012c1878138849f46348e082eb1cbe3ffa08ad3632135041e02b8001020e145c84d410780ae00040ba90731e6623f443388c50abe013c0af90930ca604bc0e29095061e1a0a02bc5a5081208b483980571ee6013c951909b0932124c84a909302be01662588107090a137426c8b09207a426c2d2905104e23ffc57d80d90c6a20542da84c480af16942048f3320e6127c24a909b2126074c31690510222061481e805900ae0bb47ff4001a0e63ccc01d90510b4a061447e886b0fca1f2c08a8f7302ba000404141158b4a41447999073030a00ec08a92a3213507e600193b0833341441279418822b1b0415440e98f7e23f203dc40700c61b7c2b890732126125407d8fc30ada404c4cb931b02a606848d685810012282ca079299236e521a031d0732126125407d84071e66169401f8115213615a432982d1026a3f0c11280630a7615bc03d907f29124c6c7a380e90566558413582d520c6025c14d834b207901ee84d81351f86194c8398495080e3ccc2d2807b04d646b48e08f4705aa40f203dd073092a0e22031d09b2126101c79990730ad2018c16881351f860c44329849501f6169498d81f91e8e404c135807b235a0b542c0903d0332002417c8ac885a341cc849849501f63ccc2e4905080c71ae4375806320a1069684b886920e6380479941a3a83641fa08ec3f720fd0216219909480b3425c799815d207a03e408a90730abe379c75384952b3e426c849866100ae0bac02c837120fd016657d84b127f6507c22a4057a07a03e48398de7022a567c0ae8ea72136125484986611d66418c24d80371c72015c08e87e110ce380202bc15d006e03e40d281a300ae1f043e3882f10860b44194899b064d015e041808500ae0164178430f8e3a4d8484c430dab3a487418d43058df61d1ca1387470bfa0c1430285fd003a1f7429b9189033d0c1600180f30c0a198c8f5842f08a607d443f8757081a1d9a181c4270811067e397819e85fb1f0c37d412b8c1e1844013812b185631dc9288c78849301f426287af07ee37b4156802713be29ea0d7c5a7006a2e5a0a3c12f275e09a47b440df8ede1ddc3bf91b508e502660d788708047008cae64071826a165c038809904ca0c0c0a782eb05fa45040fa81e5049216947dc90390b86100c82580df078232041e5905281bf40e47dc8f6920b60b5408c40998b2e09f403880990606573204cc40301be15bc203914105fa3da403885970b4a4a6491f8a0120363ca482d90390132412a06fc407026a037c1fe80f32a12450443e40df85fa450406f86df2bd2100c4b440df8806165c17e80712282099436684a5029e051c51080de85fb012417e81f503ca1e4a17ec5971c550b9e7dc904b15324c6a125c597045e152412542e580822d8a01ec03f007a3c3216ccab5193e31ac6398c9c858704149fe42c199c20bd214cc6e907590a5e3098b7c848f1204790412d8d1a04b211bca0f067908ce1bb890e83f726dc93841ed997601120d7c5cb110e21ec4698463082613bc2f8419f8e7604ca0cec1bd0c91047e3248a0b0c8d035e65d804501ae06bc3758cbb008a06bc09a81ce81af035c3d5811f0756067411b8003033d06760ce811f0dd6035c1d589d919761eac0f683fb0ba6189c19781fb008a0a5a0f6c1ef03da1de43f49118833b27643d580d7023e0eac65d80450dd6447c31085cd0ef217440ce88bb052e1bac324419d81ae047c1d587ab0c421c3c1bf837d1976011437589d90fd6091a08fc9d9223e035c65d80450f564f348d480a103c6079c89b819d023e0d2c9648a44833b32ec02280a10f564f3445d8232823f44dc08f877906a61d8208fd51b0529035e0ce824513b2447c06b87ab076e087c65d8045023e0cbcabb88bb052d047e3d5819d048a276488f83b7043e079c65d804508ae047a06bc0d7033b1bac1d940d78f560edc0f1824501ae098412f85430042008c14c819c81af09144ec87ab076e087c0f18cbb008a035c59082c104ca008c0ce955b023d0b06590824513b21eac1db821f197601142cd811f823e0a5e55b8ace848f1434557423784c217341aa84008467170c51a4213a15e1b04855420588ba325a0fec45d02f907a660e8b1d064630120f0c403045107068c782d8837b282c058419382024bb20c6c48523fa1c2c0118147259a0c3a0c2d09704f63cca0b8d29f0ae21e942fc847c82df2c8412f416b810e28a20b1d5211619056e03686f6828742bc150902e827f00e4aa94125a0ea4c6c7e2410da1323f0c152867b20c5042625884e081db137c38440eb82d205bc234801d0d0a189403687bc81d3424c7b9922917425222073c0a725e5038600d807d23b21e14344833c81a7459441540a3a34a011200dc7330e7a006c051807d01a61b9c0c282aa81a71cf43a480a30e261ccc3a3801b01764d8c069807d025e) (ReplayFast.packedGroup 6 0x4463d1898a8137181404d410d845e063a056c1f5096902ae0f180ac81472a140fe85ae811b04f40094069821a028c034957f080e1ebc2028be9008a004c74881730986023425f8115022247c4550848701550446122815302224bfc0b7814a8223151c2438c9915fe044208ac119022a4bfc24391f105ce139436084a2822b22b45508bde821b101c3d7840517d255fc0348045002605cc08687af027a56742158a1882270b7c01341119ed2412c7899052814755fc0348be9008a043c9cc8cbb1b7e1d046c29599008a05cc6df876f00fa043c1ff8405097e004c0519213021b561c5e040a3808a01f408780a31dee27f4243936d13fd01a62bb810d1712101c022810d00d201f41228013034e0ffc182410d808a180c9d840698aee01a4022817b106e08bc2a282650a96198c53a410781ba0912082c40703c103e6001838481ef186c0ce914c81eb17742f0839081d307d451740c78b720d12062cd05003a160a061c6cf0db6196204ec4bf16b9025eace84db23e1021635585b681032dec06e8245153901fe2a2853d04c629b2031c4812aee115a02cc2a720d1015e2288583020a19ba028c3cf08a619843318112804b122408d8024809f01041eb401380a20004002840320e6004c84a84990239004e0288267000a100c839800100a23dcc24f811c800b001409880c51e66425c7e1948f101a0fdc0d24005800200140988f73212e3f0c2b08225018a2b3c799907f00ba0efc01b805108d638e4a4784d10fde201440688070412045c0aa87b30f921edc3d88447018602741784005a12e01440628f33000a3f0c56780390026414402b907307ee41fc04286c129790016028804f02be4a8c0009051000a426c027822d212e01441fb90730932016484a4005a546426c84b80c50aba013c0288f3320fe0fcc2538ee12415000603f800100a600147b9807f0002425c0288fc300c641440408085a13615f42c840818ac201440628f33047a1b044058807118a1edc9d68615207a2c2483f4001a12e031400089b280ff018c0028f7308064acc83980c50271018e0028f7300270144024815e800b004c09a80c51e6600140ae905100261bac0288fc3080641cc98d91ad00fe426c03180c51f864c6c8d68e0700a23ccc84c92290196253c81e407f8b2e08bc330929f0d9a15c423f85ff08f9004e0628f33000a0564028846b212e02147e1801320fe0204a4784d1126a20143d993c11cda4e0c06387d51135004e06283f71365001602880c51e6600dc04b87e1000a048407c903d090e004c8d6894f10b9004e25f8b14800b0144002866103a615fc02986910dbe0452002c0c51e6600dc84d8053021a21ac3e5886110da1ecc00090970aea21a4839822d00a20ff4753907f020e40f402e81110cda01fc0028e2f1ffe048c8c1400580a2426c8398ea7207a19b40628f3307fa41fc02e8569077a025c3f088c5006e11ac71c90510b9209bc0028013002203dc07a8fff0406165c29b85c701d2290c93087fd0f1e1aec2c6812307c6031c18388810dea1062091c4a7090d03a602e852f0c9e4efc1f284ab018e22641714097812e03a208ec289213503a6433880b018a3ccc7e1811d291e03a208ecc7520e504366ff9072812f219c0628f33006e014c1e8907280f714c42c04063923e48fa028d093018a3ccc03d909b0ca609047e180390ad601447b980fb092e018c402880d101622343f18869118a11ec091956709ee42546ff843320e5018e0288f7304823f0c03d909b018a25dc0318ace80a3031479982411f86043484b948f021a425c03d909b212603147998805101a21a4028946920e50146446882f012e05d4849807b0482043402880c5159e3ccc7e180392136194c1e182c3207a280ca39811d212a2cac6ce87d121121c742139098823b05d4161903d0622031456790971f8615ac1128431038e426483192290e3e0d0c11c86bf07ee21cc1d4860b0a21025e03d8241021a425c84d8fc30ad60314799905100ae08f483988070f6e185408e4051818a2b3c84b909b1f8615ac7998039044a194c1e18e390b16016c0c28051012e2b84828823d0d8205fc402867d0c161e44408880104ae1bcc2f482ef05fd025e02d858b21363f0c2b58039044a194c1e1903d291e03f440287b1102220bc400809704aa51cc2e3828d055a0cfc14e9024830b031484b909b1f863ccc83984931299043606282411f8601ec84d9093080641cc249810d235a4c6a086c24100f6424c84d840320e6124c7e180c5030a1bac703810d0012009c91f88a3055a29520c2d073092604e67e1885d263504368398fc32636381c42e806f021904b60968b6c80c7100c0314131818a425c042c053000101ee849807b02624a8c0424131830a424c062885d0272100c0984139818a3ccc7e1803910ba414484b805720e615f41fb907f02724d1c81e88d7297a06243f7418580f6424c28b80859ee61254248808520e501ee0628bdf030a145c7b99363159e100c03d418597be0314799905110ba061413786df1ffe06643318c8a833315fc2c0869f0495062618e828a8273031479980390d7252f208ad073018a425c0008056820f068c79940e98806425a062cbe9080a101c8398057018a4e9c84d40c5880e066484b405784ee3d6c7e14001a0e63ccc2d2840900ae23f4000886110d6)) (q (ReplayFast.packedGroup 6 0x40169415068e003c2f38047001e1ebc004802f011656442bc8409005a01f426283f113be150421780b909c5022e3d78009005e15041a3800f011615e42048437013610bc05c94c707e21b7204dc437001e022c2bc857b000200bc004802d282a0d1c2f38046811700240178541068e566430385d7086a026c8de808a8137003c3d78409086e0424a63408b801e10d4004802f000200b4a0a83470bce10dc023c7af00fa002405d830d004e0ab46168113023100b60178009005a15dc061402d886a10dc00095b9005e02ec3d78001097a0404023838b088a03340048347001e102403e842f017202cc936830d0d26021428a84490059011e21b926d0002105405d800f0f5e10244e384bd001200bc1a3842f0d26531c78389ec805f003c02384bd086e01f404d802f0aa60abc04585bd240a1d1c247409b8f4617f43028001001e1ebc00489e51052155426b943a808f000c00095ed001e1ebc03e84c5008e03541f4830325e9011e000807d098a011c0678b07001e1ebc00485e7022e03e404d822f045a3c1c5c8829681f3011c3a3800100fa17f400787af001204bc124943a819f1cdc3a085fd0c0a000400486b522c25244a7e86410a260e141a687f0808f10dc03e804701f203ec06783f7025e0b7c409411780fa00240be85af02a225fa07cc0f9008e0abc000843700fa13142fe8605020203ec06783f707de0ba429b8a91025a412207dc00f0f5e01f407d40f9801e1ebc03e80f901f710d44ef40f9800210dc03e84c5008e06a46fc800f0f5e002406783f705d2009c15693fb130e1b0a067c00f0f5e50ea023c001086e01f426285fd0c0a0abc44f84a7001e1ebc0808009033e04bc34881470cc2198c8f5840d22c23dac8f790bf21823cfc85e90b1206200dc24880fb0456009c15682851bda045c85d40018002087c06787af008e003c03e8009236210dc21a8409090236c499980132a1209140954001886e000430280f90f5e011c9368311001e01f400481a9085e10d41588409046e1c0c37f8d79061a4ae436140f9819e01f400087370e821ebc0078101067a0ccc1c2823716e61814a8493330ce6571421a89112b0a1022067c003000302ec3d7926d001e033c21b8aaf001e1ebc0238435081210bc936843705fa000406780e3029a03e415684810d4105360048541068e566403e85e72b2253fc2d185d30882046416f8113982e2d7c60d8b1518262f1c3cb820127c103e600482fd068e011c00787af0af210240ec8112800310dc004800f0f5e011c21a8409019e49b408082fd085e4be407c821f2362091ca8493332b3a0004095c3f50f8903e6188838f01f2021c524802c819f003c3d7943b019a1ebc936800f0202272c07c91b1019d03e61c79177010e2e7a023c0f901c21ebc03e86e30256011c330833d067213148d8836c825703e43718747055e03842bb807d0bfa0ce43f38a6c81f30024368400f801e00243bd80f9001e00243a087370dd61c6a07cc00f02561b8407c868e8257003c00483f9118e003c07c800907f20abca8e819481f3003c03e8a40801f056c21b80f9085e003c0d482b10256000c21a8a57020201f4004812f081a1c141ae8b6705be051c5c688130c1904ae21780f902b610dc00781a90562295c2d2807d0bce02ec0978f6b032604aa007c00902b603e415784370e761cbc1f3800f242a164c44584a481f3056c07c837f00fa10dc1c08b070e8e05341b285a50f5e040400485e7085e10d497c93332b8a2b1c16f8113196a0f7c64c40f982b603e4af6815b92ca00242b79591052a3612095c07d041a00247778d73025655220a6c07d252105060a68798824f10bc21a806f08a2187c09388c70b6a1de43b880690e361022093c451024e10d4009845303ce1d2c0fa82871725049e09385791239049e00e81270b2604a60348408824f14f421b84ae81bf15ec32c40d9803208540e5409380fa05b40b3836280af1e9c1d840058032024c00284c50dd602d2002c0930032131405d80930dc601240e182af038a001421483f707b2239402b8172800b06ec0e183c9038a006421c86e303e21bac02480450736001420481ad08961e4a049c7c3097a024a05ac01f0c89024e0e18049012606ec06c80b5076e1dbc00c82af0aae4ed4aa282b481b3070c12081b300922b8404989dd00321beca9e82f700060abc0e281bb016a4ed4a08817f056a1074271409380922b8400c84bd01261bec0018517038607140dd9341073656cc0d68012812736bc19b4019824e04a410a807d003a497c0b4801902ea000c06f8191098623e434780d902b606140a0878b0c560e640e7894b02321a54049892a830b1a3c9d5840f20b5056e1be939881bf070c0b48215024e04a40d980c90a3e11e400181750032497c9cc83672092050420740198032070c06f401982d2049c09485d90031037e0b481270252085403e801d05fa06cc217841108d2147c06c87bd2732056c29984c301be15920bfc3670d1e4eac1ea90e081bf049c91d80df234905ce55b8012807700ec0208f088287050c7e6416f98c614d4018415f8eaa0e6c61f40eb80fa03aa0acc76d051d0556139835a82a700ec3c3413f8f5e4a1a09cc01b08dd04c6020813e805300a413641238aea1602055c1ef015504864d8821c823b0b5497e4117877e13fa08ac3111285) (q (ReplayFast.packedGroup 6 0x4c03e8029117e02da014c7af01aa199420483ed07d6000407886b9016602e4004815f17ce004c3d780e30052044c0848b608053098c13286ad198e1aac014410983ca1ae43d7807d01c605942ea851d048204220b4d25b29c5059e03e800904d208cc35888b9137e0a0c26781e882bf090452840bd864602f2069c7a910bd0106020871d0932034a0adc0eb17cd053e3188809100e234c3db82d2827f007c3d280030012056c2828433281e0074283813f2a0a16fc0a78eb5253208a40168b6f229a1bdc00489c1003a007c25f84a9090a02940dc834d12dd053e2039504827f03ac0ad80090006141421989c1281e16fc2e1813f07fa053c19c8358829f13143d28009003a38640a786ed044613343528a6c82b7007c004801d0a0e45cc01680ea82b31ce421c41558cf21a741d24151a15642b438e90a4829b17bc65c405b81c6016c50d88932859052657e8b1924a22c42036c06d0121026604c8d608253057453540d381a60f5a082ccfb15b6117468440fd9a062b4c22e8cf281f7007c4c68bf08197127c06540f9880e03ae00f864481af130c0974055886a17f40948747055e1cbc39d83e711160c6200fc4350bf61804004801d001e007c31e84070c7e04142dc81bd018e00b41ce843f00aa29d47158265015603ea02ac00f003e18fc2fd8009003a031c31e839d005a180408285b9026a10d4782843f0b86101c30180550eee0564511838d08ea035a02ac63f0c7a17ec3008009003a003c0f989590522015419f90391e52412c82988eb246603f200fc0f9003e10d403480ea81f310d409440eb87fa003c21780eb098a277c25c83e90bf61804004801d001e08a42d0853700ea180c4f5826508de0b74a4680f881d70ff411480750b4254c4075895d0835051e60a8c0708ba2a8a0a0c0130f5e2ada09cc76f0966196a08ac3130efe54342cd811480db0d9403689d0825b16c4659412b8ea601b47b54117979217bc6124113a1563cec802815520f50426033956517620554aa041018ab644e411d40fd81fa0b5a06bc0d7061103fe1fe80f281ef001409740bd8f1a2fea02fd56f1ea900f601e8f56805b0a2419580ff003a1b7c2dc802d0632259431f85fb06e500b62dc8403080e03fc00e86df00be152c331802d074e26641b9402d87fa100c01680bd087203cc4dc40bda3ca005202fc57100f202f2016c1eb01fe007436f8319005a16544c0827c805b03fc00e86df0632101c02f832b072e031c33086630202145c01682510771017e07f801d0dbe0c6407b85050872107402f818b0025017e07f801d0dbe0c642828439083a09fc00183fd080e15c433885a50f4a017c063868b027219847f28101098a0c4408780131036207408481be81ef03fc00e86df0632101c2b8832b0b72209c3d2839704a603dc29b8663020200b41288500821300d436341018a8a08a41d3898106e903fe1fe807d0dbe15c43489365098a154c33081490282177a07dd19d01f3004c8f8814a81eb2adc1fe936c81df0dec09740df801200740e881fe81b345c411f40d780e20c2a067c7f7055503260f68efe8187084426040ab8032483204ec6f9033d026e2d98019073d022e5cf8b5280ff035c199406d881a1c1404840639642097c036806280e713d4661406f8cbe547a023d5731e7100be29d854b0bae0f3a015c5c3016245343d6833c802b011c00a8135005e00b4505802b13020024a07929907fa100c20386eb026a131427e806f124e1eb419d814f1b2101be004940f25320074063948b29562854531842d069d00b630185a5005900be2d2802f0c0600b601689e0805f04d408786eb062200242d2802e808f1694004831100064d0c3758135005f282c0158c3102322aa49d595a4802b04d4505802b00260ff449f8827236e0024077861d0c8e1e942018a29002a452c964806f005d00560f7801506c20a4c017ca0b131a002400e8047005d01be15d80091c6a029caad9141131a1764149802b01fe46dc0378d2b0d0205fa037c7df02d5011e15d80091c6a029caad8597228200ac00e8d17008e3b244eb866b00de1f7c8db802b012228a2037c681222a0dcc0af40478012005c12d940f13564d0c19d402b801254f4015948b1a2e187471a8a71236e011c1ab806f05763b2419e80c9042a503a037d53d0056002400e802f805e031a023d53d0056345c15b948b0c3a00244c086470cd644543ef8a3707fa1dd2015d53d0012150c29d80f50c2e178c07f802b008e450432380dd0f5a18ac2fb829f00de503c3ef826504c60bac47f8087207641747dd8c8110c220bc501927920ca4fac836406f8d022482015c6172a7a03fc01585430012191c3d68073281e1f7c5c380e71cd201bc1498087167a090a039c6172a7a03fc00286470f5a00ac07a83111a562b1c19e80ab0fd60364219866880df185c32387ad2a7a4f1407f85e300121f7c21c850d013a077a023d53d01ea029c0238eaf03c64d041ca4047aa7a26048a581e7268203d40e6402f801200742a2854b0a7a522c68b914b1c6a05640f781e706be4d0416d8334805b002400e800f00be1e940018009003a1b84007867109d6004c4c0917d229a05c41cb866300e600b408783b706720794a07807e805b046418880350d8e0bec1028c9c801f10d40378001886e0024017808b2b2215e43bb876d01be) (ReplayFast.packedGroup 6 0x40a0b0c009079d057e0008b8682b30004a074149800206fa09ec001035904ae0008ba2824b000455b411780022f02089c0010279042e0008a128213000441c40a580020292078c001130900d6000803481df002423240e380021f4a070c0091069036600487f681ab00243ee40cf80024bca05fc001158502f60008ade817700048a240b3800202fa057c001044102460008ab2811f0004562408780022ad2042c001157501fe0008abe80fb0004541406d80022aa2030c00115d9016e0008ae280af0004568403380022b32014c0011519009e0008a96803b000456c400b80022af2004c01d000302ec000807d0012002c19e401185420364415400b8f5e000412080090016004401380910dd62e7a013c0110f5e4ccc00082410012002c0078027173e00b44a940278002003c206806d01c24822008c00100fa00241c2838f0e0a08dc19986ab0f5e5424999800b0166004446f82448023556c39f40098016000403e80091f1201fa004c00104821ebc10f91b1004e4ccc2a7800b00220d3c219842d001e212400488a329162b52013c0110f5e46c410f800b04821ebc52e8aaf048a10cc39640118016009c014801100021ebc10f800f10922da462f84f518b500a63d387af2362087c000800f0e0623ec01682452666199a013c7af043e0004007884909f9004610f87af0572087c000800f0f5e2124009800918aa13ec5b4400b804e004c0048b910016000412080b3001e1ebc03e80d500222efc216843300c20374a9e95651762019c3a4944f1e0a016a008c7af2a12002c06a8001001e01f40778333067a058c33986ab0f4604ac067865c801701f4583800b001200041888c25180a14948cb885b1166272c952400b8e26272c000800f00261ebc0048011014e002c10f91b1015e54cc15880f08017002c0048be700020c44008828100fa2c1c38981fb005217bc88e400b80122f9c009800106220044140807d160e1c4c0fd802908b6029c3c8800f00662d6c5e18bfb0362002c030841d17fd00ce00083111b4d00a63898c011792045c62488f080230044013c21f00122f9c009802708b6000400787af2a124ccc42483f51789009e3d7821f0002003c4248bc880232f9400087130012004c120800f00221cd41d740118e2600245f381fb00020904007831100fa03543328da716222d6c5e18161023617bc2a64001804e04d401383fd0002021400880f32bd2009c1fe801101e60214016800108061b5c019808e802302143d78027005a000420186d707fa00cc009807d00124ccc424821f042e004401486d30dca12f404780570462021c386835f025e121c8f88b8c811f1ebc00980e3176225ecab2897900760f4c02e842d10c21e6c4368fb328823f02043c027000202143d78849043e004401485c10dca1b4ca84801300fa0024291829500ae48dc98a86d5039e0c52014c029017900463d78027005a021400084030dae0ff401980130012038c82a904b20b22fc47dc8f2920b657a4826803b07a6556429188611fea20bc98a8295114610b468b904f067e0d2c2e5843d082e40e40088e9e810b009c20189ef081e01f4adc850e80670004019836509d6009c0168755017613f401987af004e00b41b284eb0eaa042404780bb0216002409a8b3f039e113c20183fd262a059c04380850529042e009800917ce0ebc4b9845b1311042605d803306ca0424013802d09d61d54047806d02cd042601383b50ee212b2047c03306ca13ac013802d026a00043aa82cf011e2fc40098009017330ec62c845b18c9023e01383fd000204d4019836501e60a8c047408589d61de438782f502b1015e68b85dd134900ce2758085011e00040138403017610e401680b30066015c27e4033810a13ac009808f004e02cc0008403087200241d7802d01720ec437280328173021405d84fc806700a4019408f804e0ff400084eb005a0bd467080d50f5e4c4caa58470810b00042758085011e1ebc4248217043e009c016813508060ff45a9942105e9023e3d78849042e01f4013802d026a13ac00980090172100c21c808f2a5255ec3e2408f89d60c6c09289b90a9a128c3298bb1007600c2042c027026a1ebc016840307fa1b5c424821f0066023c084867f00760212084cfbd04ea3cb2042c3d311ce0212047cfcd04ea3cf2042c4eb00fa126438e852b0d7207a416080288067009c09a87af005a1b5c27585a50026387c82590592b5e3ca482d803b11d61264433859902de231432786510c6618bc18b852a8053004c03e80090d6228ec45c4027816602e405d800902be2f9c3d7807d005246c408480d50cca10241ee83e90902009c2628415010a0d94019810b011e2d5a085c15f17c9023e3ce84fb02d100ce58c8afd162e2c3c3ce85512469009e05d815f0066009c5af403382be3052013c00902be2f9c3ce87af005246c408480d50cca102424083ed07d20f7410f80b3017201f401384c50b7a304420a808500660d945f7810b26ee4c0c3518c13113a023c20e819725a504260af80010052087c3d78013001203c642483ae80530004004815f0f5e004c01483af001603c4009800902be00a41d78001017202ec5f387af00fa079402380b7062a02f443c87c528f2052415f815d0c623de205ec00917ce004c03e81190d62116c05e8b1280530004004815f17ce)))) (q (q (ReplayFast.packedGroup 6 0x5c79d815d0a7e015c842880d10d20fdc00a401d802e3cec7bd815d005a42bc9cb805d07fa421200bc0451ef610140bd8407098641648558119042600549d3886b1f96203c29f4015a0f63dec01f915f215e00b48558acb07a50026855907b026a2502000c0f90002007c0758009021e005a000c0eb0b860294004813f004600ac00a84bf06ca004c18885a5005e01540138001035613e49f7801c80030004a95815680ab0c442d2802f00aa034c0138c9d0622055408c405581fa01540308d410efa350a02ad3ef09f2036a017c193028e06440a4810903361a7469895c71a5d00ae0048a2b01d5008e00480eb0b8600ac19e40219f963eec38f8fcc801300242e180b50011006602a80b2801304fc00480eb00421312004c009003229dc055401982b203ac20184a0801318746fa8009003202fa004c10f027e2574004914b030a008c07d88ad15fe04344a589cb0d2d008e09f895d021e0e1c1c78a7711f100766838af90039006e0508b90801702840ad4009993a004c043845d08c2327c0528c96800f130c25e802900120d9400387a300360e841c1813f06fe0234009816911f6002c03184eb00461bac017400b81e201fc042809100162ea437e846d120a1d72031c16902ea0d94031812d197a2cd449480d102760e4c0c080e50381018e23080b1166e32fc0c1875926ed00ce61c803300d900be00387a30e9a038408840238052001c3d184eb0e9a02bc381807302d1006e00984c3000604bc014800906ca001c3d180350046049408b816911f6006c1228063104a0c440178073835201ca017c12f005217cc0b8809508c204b200dc023006a130c25e85a50da61bac20180f5033a47c4550957b2456063428d40098006001c01484c3097a028c4e88755025e0b1c37f80bd012e0fdc21283d9002605840924007805a002400387110dc60eca003c6890d0e035400387a30ef20024060802f1246031c03c800301861b8c261801b0d7243d40508163019210047aa8f79140a3d72004c6cf001200bc06c819e8013031c03c86e30142030c06086870d12000c3d180090ea6075400d80070986058c08a8f688013002406380790dc602845f380030e661c141b4911308cd031e34491bc8187000c06b407980f2075420280c1017a000c25e84c314ce04bc1dc40798d121a1c06a80790281030634486870182035403c817281632ccc0058cc5023611843ce80b081831cc40ea40098d0e1a2403c80df001102f609f808c815b02b40654009803e0022057c01f041502b601f8348814700a44a94093812603da04fc77f0271024e00c8092813b0064342406983ca02b202dc05d282d015e13c87ee80ab00640c7402b88060064016802b00aa000c0d0959d23e212fc26d81c9036e24b41af836680ab004c01ac14b014a044a015c02d0806000c00c821b002647c40a5802b022500ce2308c3a804f00d42d38027034500be009801f024900a60098029014610d400f80330ade0ff43da8c51118e517401780bd0b8e05f483e90e7212240bc04f8417026a3f32019c01f0066003c03491a10142045a019c029086a00cc051848c806700a400f834700660ff40098b8d00aa040c5c6810702550156019801307fa0ffc00f800f0af6028409540338052004c00f8b8d005f049c0178720805310d421b8033005232ca019c00302ce069cace83b90c5a0152014c0030066004c02b84610051015e001801f170900ce0078437086a000c00f81a7002600cc5f6959d022500ce0018013034e10bc21b8435015e007c01992512b3a0ee404e816c8067007c2f38cb5171a118402b8455065a31b402d882125f600ca057c0c100d90276057809c8183007c61d8af3002502c68a481d70185027600f8577282a198406a85fd0139015e02b846119fd02be343872f032a0662051c01f17e9025604a8f7880e31bac371892e8047007c09b40218806101c11485b9097e028c05882650042007c13091b704ba008c03883fd0b7e02944c084bb015e05942118681087102be05784b701da143406690548163100c203822907fa007c2df85b9014a45840a28e1929e619b407786170c8e1eb4210812102ca10e40b580af0595028e201840704520ff400f84bf0b7e16e425e80a50146458470c94f30c2e191c3d688be8147004c00f8261236e028a052d2e701d600ae058802b021e007c1dd80ff104e005419a83510b7e031c1fe80c08057007c0158644802f16fc2dc81050dd60cf43d68015023e185ca798827075646dc0fb84c51c16199c94c81b5002e0292082c6eb07fa55d40fb40d39a1235341d18d42812b02540094027841e009a01ec2e5026200f2004c00901a50006000810481fb000407e40db8002036a012c0010049051e000814681eb000407a41a980020f1a017c009005d01be004806e82e700040b9409d80120272046c0010119028e00080a2834f000444b41278002049a040c001010101460048050818f002406340c1801203020d2c0010fbd068e00081ae833b000416c419980020c12073c00101cd065e0008802832b002418f4193800220720c8c0011035063e00489ce8317000452d4189800219ea0bfc00114f105f60008a5282eb0004103417180020bea0abc00102ad052e000814a82db000410c416b800218aa0b4c00115e1059e00089c082cb002452641038012) (ReplayFast.packedGroup 6 0x2c00e8495093600544bc806903920004067817708d100761208029000600b4aa0801d0011000e12080290006550404e8009001e00345d88143093e0072001c0290482050c04e80290012003c120800d1762127c8af88610f6600a400480170bde0904006840707fa004c4bd814b08761fd4a2a803100ce000c0ac872c801b0034202801a803b004c3188016801f090402f400b848200a40048013004e0164318800f0016101400f93b10039003e0bd800e803b004c01480090482009c02c8631002e007c04e8b3d054a008400e40278482004c014953d004703fc013401f80260904014953d013a000c0d2816701ce006c3aa8505000203fc25f8bb70295006e0168000803309040af953c802b3f141509026800f00540148003000e046400c8755245e33841b2801b1b62003602984050806003c006401b970232cc0178789133e32c200cc02d00060054014815902ce01bc0004015802600542168433000604bc0098027006a00ac08d82411766011406e81da802b2cd403e8461003d00460018ccf0022004c001846100390046001808e800b2d4424d8aae8003004c0088005097e027400d8015001a10a41ed83d907ee014c0288000802b00440148439002a02a4050804b0031006e219842d081200543498244800b00a400480110026006c21483f700a6002c05b80470c623f24841856700b6025400280388037004400a8241183d005601480090022004c120803f0c6200547e440118482003e01e8013001e00240088fbd1e123f2431881531f5200ec8e888630f6e36ec76183110036061c4d185290f1e14bc2c38585008219c40b787150cf200847e382c9038e21047aa8eb71f6e0bcc17c802280831e3c6dd800f00120c447e686c511da0b1438b87191f8e09447dd401b803600f4009800f001200447de8f091f9218c40a98fa90b4200ec8e88861105e26bc8e0848105d623045018fc509621a4c8e1842d1f8e05bc7e6807104b205e4262403d803600440078009012600f4024804d054a013c8e88f5b10c2022c1228279135e20bc8e085a10902513477f8f272aca0bac18080e9057a029c291927902661c1c03580411e79013e00780090022012400986311d863cb45a8948f100e1edc0a785290e26013c33c8016809f3b5483e404d801e002400986311d8608fc406880710d21edc8e88b511b0e14b42fa40498022024c01e801b001e002479c907923a221ac407832120d2024c7bc800f00124fcc7ad9541048a029c29191c100ea1684240911f2ab6410c4eb944d057624f4056813300d642b4020c73d071d006e2048011802600441ed857d07ee145c2148051004d0006000801a8067000401940258002009201fc00117cd00e60008080806f000414c40318002062a017c00102fd00ae0008168804f000409240238002322200fc001166d00760008cd2802310cc214800d00a6003c00484e70022101400e801f1f9242b484690a51e72024c01c8f7927ea1274aa08523034a208c0d0915b12da427c5639042803f00042198013001a003c0048631003e3cf479b809306f23bfa00fc0010026003400780090c620074219842900a6139c1fb8cb5003e009c0119081012612747b74027a116024c24e8f70804718c42e58d6112ea17c200fd091125e1a9c843401d800210cc2148013001a014c007800909ce0544318802307ee007c65a8589003a439c84880992151007638e8679126a3f1a008c00108660034007839b0de210a40098053009a0fdc04980110176059ca9e80c50171004600089c9139a04f2006c405003a009c82b800d086a0022006d0ad1e7208f440687e3007215ac2f3804d085210cc0a890a5002200348158f79017612740ae836e804f000400e823501422f9c00984350c62002200ec0530026007421a80090c62101400540239e7a1c7479b401fa10e1c74840401d80a63f2200bc001196900560098235001618c4489400d801a100c11a80090026001400a8f37155e4294483908a800b001404e9290802b0004004871d0026003420185630ce200540238cb50136245a00ac039047e4fd4403908d0f6e09e43188100800b08d4152800526d6002a006c009001a005483b871d1e5a00e42b186710022407c0cb905d0eaa0a9461f400d801a00560e281a6801b00242b1800d0932005411a803b047e203443488eb1e6d005611a80170011003600082350076002465a800d002a381c00bc2a512f2065c8334015809e00c438e88670c9a229c90e81a7098e0684281400d846a00ec004800d006201047038653204e0a940cb9064801b002484e8f371c0e00142f788a120a900260048f3b079a0032004c241001a024c03b8009201a00340d3809d2522000c8fc89f920d5001600280490482062405d953c8013003495984030b4a00247e5827520b2024c006c001002e3cec00a800d003a42ac01690af20f63dec09a8fcb128a09ac802811d0dd601ec822401d802a41ec1208fcb002e3fb47ad401580a6005c7e58403201a02248558f7b1e7600dc46b8805101a201c00987b30f921edc17083f7210900360008f7b002e3cec82c815d003a003413d826f2156401401681230986100c83d88930026116465a84611699003600e905900a63dec00b8f3b02ba00dc83d801510d61f2c041800d02524d8c857401da0b23f2c00e90ab1ef6)) (q (ReplayFast.packedGroup 3 0x407f8024802f004c0e480090006090401682510002307c07383ff12f64444aa0400580060054948824100ca0024ace802d002e4744435880f003a126c7e38f5b008a001200ecf551ef2523c0228efe802f002400b80130a46029c00a800325225674016824100ca001c7de90790c6207747fc955b03aa1a3a00bc003002a4a440048241001e25e424d8bb0802b002400180070017053400b40038006002c0a580128007000c07f800107fe03ca005c003001a027400a959d0016008c0094015801a0274016800b077212fca1881f902cd002e001800b0216010c0004003800600b40148241001a2ec404e8009001e) (q (ReplayFast.packedGroup 2 0x4120829f00122cf4152929c800300340018015252200240038241000a07240b380171eaa003c5d980a70a46039c0008eff005a46e413a91f12ab63da404f80370265005e00281c90026000c00a8241002e00745d84017800a07240098003002a4a4412080650012474424f88630f6e005c0a1801d81ce) (ReplayFast.packedGroup 1 0x980330052000400180448003006c12080012a7a029c002801901c60e6c0084005801a002400180070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32650 : (runProg 6 (evenMask 217) (s32650,get4 s32650 0) p32650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h70 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R (R Z7316 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R (R Z4415 u26 26) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),(R (R Z5264 u84 84) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2791 102),Z6292,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z164 u36 36),Z3688,(R (R Z7535 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1023,Z4728,Z1023,Z1023⟩,⟨Z2125,(R (R Z5509 u26 26) u90 90),Z2125,Z2125⟩,⟨(R Z2989 u26 26),Z6472,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7807,(R u65 Z434 65)⟩,⟨Z1376,(R (R Z4907 u26 26) u90 90),Z1376,Z1376⟩,⟨(R Z2369 u38 38),(R Z5737 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3152 127),Z6738,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4190 u84 84) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2577 113),Z6015,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3258 127),Z7101,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R (R Z7402 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z810 u112 112),(R Z4488 u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1905 102),(R (R Z5307 u84 84) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),(R (R Z6354 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z218 u6 6),Z3733,(R (R Z7555 u24 24) u88 88),(R Z218 u6 6)⟩,⟨Z1083,(R Z4776 u84 84),Z1083,Z1083⟩,⟨(R Z2157 u44 44),(R (R Z5540 u26 26) u90 90),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3030 63),Z6564,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z3994 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1412,(R Z4939 u86 86),Z1412,Z1412⟩,⟨(R Z2476 u44 44),(R Z5828 u112 112),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3196,Z6775,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4243 u84 84),Z671,Z671⟩,⟨Z1606,(R Z5168 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6123,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3274 63),Z7159,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R (R Z7497 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4628,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1983,(R Z5341 u86 86),Z1983,Z1983⟩,⟨(R Z2906 u104 104),(R (R Z6378 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,Z3774,Z7640,Z300⟩,⟨Z1174,(R (R Z4823 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2278 108),(R (R Z5575 u26 26) u90 90),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3086,Z6608,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),(R Z4054 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1452,Z4988,Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z5858 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3218,(R Z6822 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z713,(R Z4304 u86 86),Z713,Z713⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5195 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2687 100),(R (R Z6180 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3351,(R (R Z7207 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R (R Z7514 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R Z965 u84 84),(R Z4672 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,(R Z5411 u86 86),Z2050,Z2050⟩,⟨(R u113 Z2946 113),Z6410,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z3832,Z7729,Z349⟩,⟨(R Z1282 u90 90),Z4882,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,(R Z5625 u106 106),Z2342,Z2342⟩,⟨Z3112,Z6660,Z3112,Z3112⟩⟩,⟨⟨(R Z588 u44 44),Z4132,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1497,(R Z5068 u84 84),Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z5970,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3238 63),Z7062,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4374 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5229 u26 26) u84 84) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),Z6227,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3417,(R Z7275 u104 104),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7332,(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4424,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5287 u84 84),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2806,Z6312,Z2806,Z2806⟩⟩,⟨⟨Z172,Z3694,(R (R (R Z7539 u24 24) u88 88) u104 104),Z172⟩,⟨Z1031,(R Z4747 u112 112),Z1031,Z1031⟩,⟨(R Z2134 u106 106),(R (R Z5518 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3002,Z6496,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7849,(R u65 Z446 65)⟩,⟨Z1389,Z4920,Z1389,Z1389⟩,⟨Z2384,(R Z5749 u112 112),Z2384,Z2384⟩,⟨(R u127 Z3163 127),(R (R Z6750 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4200 u26 26) u84 84) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1549 u90 90),(R (R Z5114 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2597 49),Z6023,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3262 127),Z7112,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,(R (R Z7407 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4500 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨Z2855,(R (R Z6362 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3756,(R (R Z7563 u24 24) u88 88),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R (R Z4785 u26 26) u86 86) u90 90),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2210 u44 44),(R (R (R Z5562 u26 26) u90 90) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6576 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z496,Z4006,Z496,Z496⟩,⟨(R Z1418 u26 26),(R Z4951 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2509 49),(R Z5834 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3200,(R (R Z6794 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1631 u24 24),(R Z5173 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2665,Z6139,Z2665,Z2665⟩,⟨(R u127 Z3295 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3593,(R (R Z7501 u24 24) u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z917,Z4637,Z917,Z917⟩,⟨Z2002,(R (R Z5359 u86 86) u112 112),Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6387 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3793,Z7646,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),(R Z4831 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2300,(R (R Z5580 u26 26) u90 90),Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6622,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4066 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5011,Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z5869 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3222,Z6847,Z3222,Z3222⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4314 u26 26) u90 90),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6192,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3357,(R (R Z7212 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R Z7519 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z972,Z4692,Z972,Z972⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5419 u26 26) u90 90),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R Z6422 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3849,(R Z7748 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1287,(R Z4887 u106 106),Z1287,Z1287⟩,⟨Z2347,Z5650,Z2347,Z2347⟩,⟨(R u108 Z3116 108),Z6668,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1503,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2549 49),Z5982,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3244 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4392 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5233 u26 26) u84 84) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2755,(R (R Z6240 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3434,Z7288,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7356,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4448,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1891,(R (R Z5292 u84 84) u106 106),Z1891,Z1891⟩,⟨(R u63 Z2815 63),Z6328,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z180 100),Z3704,(R (R Z7545 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z1063,Z4760,Z1063,Z1063⟩,⟨Z2143,(R (R (R Z5528 u26 26) u90 90) u112 112),Z2143,Z2143⟩,⟨(R (R Z3015 u90 90) u106 106),Z6535,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z4926 u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5817 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,Z6760,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R Z4224 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5134 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,Z6107,Z2619,Z2619⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,Z7423,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4524,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1967 102),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,(R (R Z6367 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u70 Z275 70),Z3761,Z7567,(R u70 Z275 70)⟩,⟨Z1142,(R Z4796 u86 86),Z1142,Z1142⟩,⟨(R u108 Z2217 108),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),Z6588,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4028,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1439,(R (R (R Z4972 u26 26) u90 90) u106 106),Z1439,Z1439⟩,⟨(R u49 Z2516 49),(R Z5842 u106 106),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3209,(R (R Z6798 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z697 u6 6),(R Z4266 u86 86),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1653 u88 88),(R Z5177 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2671 u36 36),Z6159,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3317,Z7185,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u65 Z70 65)⟩,⟨Z926,Z4648,Z926,Z926⟩,⟨(R Z2024 u104 104),(R Z5371 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3800,(R Z7672 u104 104),(R u79 Z331 79)⟩,⟨(R Z1256 u26 26),(R Z4852 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2313,(R (R Z5584 u26 26) u90 90),Z2313,Z2313⟩,⟨Z3101,(R Z6630 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z562,Z4092,Z562,Z562⟩,⟨Z1481,(R Z5052 u112 112),Z1481,Z1481⟩,⟨(R u113 Z2537 113),Z5890,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3226,Z6878,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z728 15),(R Z4344 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5208 u26 26) u84 84) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6203,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3393,(R Z7231 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R (R Z7523 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z979,Z4708,Z979,Z979⟩,⟨Z2089,(R (R Z5429 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2965,Z6438,Z2965,Z2965⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,Z7758,(R (R Z404 u88 88) u104 104)⟩,⟨Z1356,(R Z4894 u112 112),Z1356,Z1356⟩,⟨Z2352,(R Z5725 u106 106),Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z6695,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z605,(R Z4164 u106 106),Z605,Z605⟩,⟨Z1510,(R (R Z5084 u86 86) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z5995,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4402 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R Z5241 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2774 u38 38),Z6256,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3454,(R (R Z7293 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R (R Z7398 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4460,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),(R (R Z5296 u84 84) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6346,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3719,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),Z4765,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2153,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2153,Z2153⟩,⟨(R u63 Z3019 63),Z6548,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,⟨Z1402,(R (R Z4933 u84 84) u112 112),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3186,Z6769,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z658 79),(R Z4232 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5146,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R (R Z7489 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R Z886 u26 26),Z4550,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R (R Z5336 u26 26) u86 86) u90 90) u112 112),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2883 u24 24),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3765,Z7633,(R u102 (R u70 Z286 70) 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),Z4038,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z4977 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3213,(R (R Z6803 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z707,(R Z4296 u86 86),Z707,Z707⟩,⟨(R Z1657 u88 88),(R Z5187 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2679 100),Z6172,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3324,(R (R Z7203 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R (R Z7510 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z943,(R (R Z4659 u106 106) u112 112),Z943,Z943⟩,⟨Z2029,(R Z5396 u86 86),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,Z7683,(R u79 Z341 79)⟩,⟨Z1273,Z4857,Z1273,Z1273⟩,⟨Z2326,Z5600,Z2326,Z2326⟩,⟨Z3108,(R Z6648 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,⟨Z1491,(R Z5060 u84 84),Z1491,Z1491⟩,⟨Z2541,Z5962,Z2541,Z2541⟩,⟨(R u63 Z3232 63),Z7047,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4360,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z5223 u26 26) u84 84) u90 90),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2733 113),Z6212,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3399,Z7251,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z147,Z3663,(R (R Z7528 u24 24) u88 88),Z147⟩,⟨Z986,(R Z4716 u112 112),Z986,Z986⟩,⟨Z2107,(R Z5484 u112 112),Z2107,Z2107⟩,⟨Z2977,Z6456,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7768,(R u1 Z414 1)⟩,⟨Z1369,Z4901,Z1369,Z1369⟩,⟨Z2360,Z5730,Z2360,Z2360⟩,⟨(R u63 Z3136 63),Z6710,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4174 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1520,(R Z5095 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2573 113),Z6000,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4410 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),(R (R Z5251 u84 84) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2781,Z6272,Z2781,Z2781⟩,⟨Z3460,(R (R Z7310 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7317 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z4416 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5265 u84 84),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u102 Z2793 102),(R (R Z6294 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z165 u36 36),Z3689,(R (R Z7536 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z1025,(R (R Z4737 u26 26) u90 90),Z1025,Z1025⟩,⟨(R Z2130 u106 106),(R (R Z5510 u26 26) u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2990 u26 26),Z6480,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,(R Z7822 u104 104),(R u65 Z437 65)⟩,⟨Z1381,Z4910,Z1381,Z1381⟩,⟨(R Z2373 u38 38),(R Z5739 u112 112),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3153 127),Z6742,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4192 u84 84) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1542,Z1542⟩,⟨Z2594,Z6016,Z2594,Z2594⟩,⟨(R u127 Z3259 127),Z7106,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3533,(R (R Z7403 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨Z1923,(R (R Z5308 u84 84) u112 112),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z6356 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3735,(R (R Z7556 u24 24) u88 88),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1085,(R (R Z4777 u84 84) u106 106),Z1085,Z1085⟩,⟨(R Z2158 u44 44),(R (R Z5541 u26 26) u90 90),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3037 63),Z6566,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z3996 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,(R Z4941 u86 86),Z1413,Z1413⟩,⟨(R Z2477 u44 44),Z5829,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3197,Z6776,Z3197,Z3197⟩⟩,⟨⟨Z677,(R Z4244 u84 84),Z677,Z677⟩,⟨(R Z1628 u24 24),Z5169,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨(R u127 Z3291 127),Z7160,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3585,(R (R Z7498 u24 24) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4632,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1984,(R (R Z5345 u86 86) u106 106),Z1984,Z1984⟩,⟨(R Z2907 u88 88),(R (R Z6379 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3787,Z7641,(R u15 Z302 15)⟩,⟨(R Z1176 u88 88),(R (R Z4824 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R Z5577 u26 26) u90 90) u112 112),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3092 u44 44),Z6615,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4056 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1454,Z5004,Z1454,Z1454⟩,⟨(R u113 Z2530 113),(R Z5859 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3219,Z6825,Z3219,Z3219⟩⟩,⟨⟨(R u70 Z714 70),(R Z4306 u86 86),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5197 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2690 100),Z6184,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3352,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z4676,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5412 u86 86) u112 112),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6412,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z3842,Z7737,Z353⟩,⟨(R Z1283 u90 90),(R Z4884 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,Z5630,Z2343,Z2343⟩,⟨(R u108 Z3113 108),Z6663,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4134 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R (R Z5069 u84 84) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),Z7067,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4376 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5230 u26 26) u84 84) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),Z6228,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3418,Z7279,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7336 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4426,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R (R Z5288 u84 84) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6319,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u100 Z174 100),Z3696,(R (R Z7542 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z1032,Z4749,Z1032,Z1032⟩,⟨Z2135,(R (R Z5519 u26 26) u90 90),Z2135,Z2135⟩,⟨(R Z3012 u106 106),Z6504,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z4921 u84 84) u86 86),Z1390,Z1390⟩,⟨(R u102 Z2394 102),Z5750,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3164 127),Z6752,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4204 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),(R Z5120 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),Z6024,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R (R Z7408 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4502,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1958 102),(R Z5319 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2859,(R (R Z6363 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R (R Z7564 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4788 u86 86),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z5563 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),Z6579,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4018,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1426,(R (R Z4966 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u49 Z2511 49),Z5835,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R (R Z6795 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z694,(R (R (R Z4260 u26 26) u86 86) u90 90),Z694,Z694⟩,⟨Z1644,(R (R Z5174 u106 106) u112 112),Z1644,Z1644⟩,⟨(R Z2668 u36 36),(R Z6144 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3297 127),Z7176,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3595,(R (R Z7502 u24 24) u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨Z922,Z4638,Z922,Z922⟩,⟨Z2016,(R Z5365 u86 86),Z2016,Z2016⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6388 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,Z7648,(R u15 Z318 15)⟩,⟨Z1181,Z4836,Z1181,Z1181⟩,⟨Z2302,(R (R (R Z5581 u26 26) u90 90) u112 112),Z2302,Z2302⟩,⟨(R Z3097 u44 44),Z6623,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4068 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5034,Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z5870 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3223,(R Z6863 u104 104),Z3223,Z3223⟩⟩,⟨⟨Z720,(R (R Z4316 u26 26) u90 90),Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5205 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6196,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3359,(R (R Z7213 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R (R Z7520 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z973,(R Z4694 u112 112),Z973,Z973⟩,⟨Z2083,(R (R Z5420 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6424 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3854,(R Z7753 u104 104),(R Z378 u24 24)⟩,⟨Z1341,(R Z4888 u106 106),Z1341,Z1341⟩,⟨Z2348,(R Z5656 u106 106),Z2348,Z2348⟩,⟨(R u108 Z3117 108),Z6670,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4146,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1504,(R Z5077 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2550 49),Z5990,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3247 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5234 u26 26) u84 84) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2757,Z6244,Z2757,Z2757⟩,⟨Z3437,Z7290,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,Z7361,(R u1 Z15 1)⟩,⟨(R u15 Z768 15),Z4452,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R (R Z5293 u84 84) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z6334,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3710,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u100 Z185 100)⟩,⟨Z1064,(R Z4761 u106 106),Z1064,Z1064⟩,⟨Z2144,(R (R Z5530 u26 26) u90 90),Z2144,Z2144⟩,⟨(R (R Z3016 u90 90) u106 106),Z6536,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z455,(R (R Z3918 u26 26) u90 90),Z455,Z455⟩,⟨Z1399,(R Z4929 u84 84),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,Z6761,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4226 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5137,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3267 63),Z7133,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z7432,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4534,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R (R Z5332 u26 26) u86 86) u90 90),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2873,(R (R Z6368 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3762,Z7584,(R u102 (R u70 Z277 70) 102)⟩,⟨Z1148,(R (R Z4814 u26 26) u90 90),Z1148,Z1148⟩,⟨(R u108 Z2218 108),(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),Z6591,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4032,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z4974 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2517 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3210,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u70 Z702 70),(R Z4270 u86 86),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1654 u88 88),(R Z5183 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2672 u36 36),Z6162,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3318,(R (R Z7188 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z7506 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z934,(R Z4652 u106 106),Z934,Z934⟩,⟨(R Z2025 u104 104),(R Z5372 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,Z7674,(R u79 Z334 79)⟩,⟨(R Z1257 u26 26),Z4853,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2317,(R (R Z5585 u26 26) u90 90),Z2317,Z2317⟩,⟨(R u108 Z3105 108),(R Z6632 u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z565,Z4098,Z565,Z565⟩,⟨Z1482,Z5054,Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R (R Z5898 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3227,Z6879,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z730 15),Z4348,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5215 u84 84) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2727 113),Z6204,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3394,Z7234,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z980,(R Z4710 u112 112),Z980,Z980⟩,⟨Z2095,(R Z5436 u106 106),Z2095,Z2095⟩,⟨Z2966,Z6442,Z2966,Z2966⟩⟩,⟨⟨Z406,Z3863,Z7765,Z406⟩,⟨Z1363,Z4897,Z1363,Z1363⟩,⟨Z2354,Z5726,Z2354,Z2354⟩,⟨(R u63 Z3126 63),Z6696,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4168,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1514,(R Z5086 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2570 113),Z5996,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4404 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5242 u84 84),Z1808,Z1808⟩,⟨Z2775,Z6260,Z2775,Z2775⟩,⟨Z3455,(R (R Z7307 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R (R Z7399 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z789 79),Z4468,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1897,(R (R Z5297 u84 84) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3721,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),Z4767,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2154,(R (R Z5537 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u63 Z3023 63),Z6556,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z472,(R Z3984 u84 84),Z472,Z472⟩,⟨Z1403,(R Z4934 u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3188,Z6770,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z659 79),(R Z4236 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5147,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3271 63),Z7146,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R (R Z7490 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z887,(R Z4621 u106 106),Z887,Z887⟩,⟨Z1977,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1977,Z1977⟩,⟨(R Z2884 u24 24),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3767,Z7634,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1167,(R (R Z4820 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2241,(R (R Z5572 u26 26) u90 90),Z2241,Z2241⟩,⟨Z3075,(R Z6602 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z519 15),Z4040,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1445 u84 84),Z4983,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2526 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,(R (R Z6804 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4298 u86 86) u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1659,(R Z5189 u112 112),Z1659,Z1659⟩,⟨(R u100 Z2681 100),(R (R Z6177 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3325,(R (R Z7204 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R (R Z7511 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z960,(R (R Z4660 u106 106) u112 112),Z960,Z960⟩,⟨Z2038,(R (R (R Z5399 u86 86) u106 106) u112 112),Z2038,Z2038⟩,⟨(R u49 Z2932 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,Z7684,(R u79 Z343 79)⟩,⟨Z1274,Z4858,Z1274,Z1274⟩,⟨Z2327,(R Z5601 u106 106),Z2327,Z2327⟩,⟨(R u108 Z3109 108),(R Z6650 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,⟨Z1494,(R Z5062 u84 84),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z5963,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3233 63),Z7052,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4368,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5224 u26 26) u84 84) u90 90),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2738 113),Z6219,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3405,Z7254,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z158,Z3665,(R (R Z7529 u24 24) u88 88),Z158⟩,⟨Z990,(R Z4718 u112 112),Z990,Z990⟩,⟨Z2108,(R (R Z5490 u106 106) u112 112),Z2108,Z2108⟩,⟨Z2979,Z6460,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z7786,(R u1 Z415 1)⟩,⟨Z1370,Z4902,Z1370,Z1370⟩,⟨Z2361,Z5731,Z2361,Z2361⟩,⟨(R u63 Z3137 63),Z6712,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4176 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1525 u26 26),(R (R Z5103 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2574 113),(R Z6002 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3255 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4412 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),(R Z5260 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2782 102),Z6280,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3462,(R (R Z7311 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z7318 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R (R Z4418 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5267 u84 84),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u102 Z2796 102),(R (R Z6296 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z166 u36 36),Z3690,(R (R Z7537 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z1026,Z4738,Z1026,Z1026⟩,⟨(R Z2131 u106 106),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2991 u26 26),Z6486,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,(R Z7829 u104 104),(R u65 Z440 65)⟩,⟨Z1382,(R Z4914 u106 106),Z1382,Z1382⟩,⟨(R u102 Z2382 102),(R Z5747 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3154 127),Z6747,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4196 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5112 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),Z6019,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3260 127),Z7108,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4496,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1955 102),(R (R Z5309 u84 84) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R (R Z6358 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3739,(R (R Z7561 u24 24) u88 88),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1094,(R (R Z4780 u84 84) u112 112),Z1094,Z1094⟩,⟨(R Z2159 u44 44),(R (R (R Z5559 u26 26) u90 90) u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),Z6568,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4000,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1414,(R (R Z4948 u86 86) u112 112),Z1414,Z1414⟩,⟨Z2478,Z5831,Z2478,Z2478⟩,⟨Z3198,(R (R Z6779 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z683,(R Z4246 u84 84),Z683,Z683⟩,⟨Z1629,Z5171,Z1629,Z1629⟩,⟨Z2647,Z6135,Z2647,Z2647⟩,⟨(R u127 Z3292 127),Z7162,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R (R Z7499 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4634 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1989,(R Z5350 u86 86),Z1989,Z1989⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6380 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3791,Z7642,(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),(R (R Z4825 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R Z5578 u26 26) u90 90),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R Z3094 u44 44),Z6616,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4058 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,(R Z5008 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z5863 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,Z6826,Z3220,Z3220⟩⟩,⟨⟨(R u70 Z715 70),(R Z4310 u86 86),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5200 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),Z6186,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3353,(R (R Z7209 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7516 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R Z4680 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5414 u86 86) u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6416,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z360,Z3847,Z7740,Z360⟩,⟨(R Z1285 u90 90),(R (R Z4885 u106 106) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,(R (R Z5634 u106 106) u112 112),Z2344,Z2344⟩,⟨(R u108 Z3114 108),Z6666,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4136 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,(R Z5071 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3241 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4378 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z5231 u26 26) u84 84) u90 90) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,Z6232,Z2750,Z2750⟩,⟨Z3420,Z7282,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7340,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4440,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,(R Z5289 u84 84),Z1885,Z1885⟩,⟨(R u63 Z2811 63),Z6320,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 Z176 100),Z3697,(R (R Z7543 u24 24) u88 88),(R u100 Z176 100)⟩,⟨Z1039,(R (R Z4754 u26 26) u90 90),Z1039,Z1039⟩,⟨Z2141,(R (R Z5521 u26 26) u90 90),Z2141,Z2141⟩,⟨(R Z3013 u90 90),Z6512,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R (R (R Z4923 u26 26) u84 84) u90 90),Z1392,Z1392⟩,⟨(R (R Z2397 u106 106) u112 112),Z5751,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z6754,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4208 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5127,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2606 49),Z6028,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3264,Z7124,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R (R Z7409 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4504,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨Z2860,(R (R Z6364 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R (R Z7565 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z4792 u86 86) u106 106),Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R (R Z5564 u26 26) u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),Z6580,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4020,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1427,(R (R Z4968 u26 26) u90 90),Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z5836,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R (R Z6796 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R Z695 u6 6),(R Z4262 u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1645,(R Z5175 u106 106),Z1645,Z1645⟩,⟨Z2669,Z6148,Z2669,Z2669⟩,⟨(R u127 Z3299 127),(R Z7181 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3598,(R (R Z7503 u24 24) u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z4640,Z924,Z924⟩,⟨Z2019,(R (R Z5366 u86 86) u106 106),Z2019,Z2019⟩,⟨Z2912,(R (R Z6390 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3795,Z7651,(R u15 Z320 15)⟩,⟨Z1235,(R Z4842 u106 106),Z1235,Z1235⟩,⟨Z2303,(R (R (R Z5582 u26 26) u90 90) u112 112),Z2303,Z2303⟩,⟨Z3099,Z6624,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),Z4072,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R (R Z5038 u106 106) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R Z5871 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3224,(R Z6866 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),Z4320,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5206 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6199,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3365,(R (R Z7214 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7521 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z974,(R Z4696 u112 112),Z974,Z974⟩,⟨Z2084,(R (R (R Z5424 u26 26) u90 90) u106 106),Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6426,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3858,Z7755,(R u70 Z380 70)⟩,⟨Z1343,(R Z4890 u112 112),Z1343,Z1343⟩,⟨Z2349,(R Z5659 u112 112),Z2349,Z2349⟩,⟨Z3119,Z6672,Z3119,Z3119⟩⟩,⟨⟨Z603,Z4160,Z603,Z603⟩,⟨Z1508,(R (R Z5081 u86 86) u106 106),Z1508,Z1508⟩,⟨(R u49 Z2551 49),Z5992,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3248 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4400 u26 26) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R Z5239 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2766,Z6246,Z2766,Z2766⟩,⟨Z3451,Z7291,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7387,(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R Z4456 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5294 u84 84) u106 106) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2829,Z6335,Z2829,Z2829⟩⟩,⟨⟨(R Z188 u84 84),Z3716,(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z188 u84 84)⟩,⟨(R Z1070 u86 86),Z4763,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,(R (R Z5531 u26 26) u90 90),Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u106 106),Z6540,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R Z3946 u106 106),Z459,Z459⟩,⟨Z1400,(R (R Z4930 u84 84) u106 106),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5819 u106 106) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,(R (R Z6765 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4228 u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6110,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3268 63),Z7136,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z7440,Z35⟩,⟨Z864,(R Z4538 u112 112),Z864,Z864⟩,⟨(R u102 (R u70 Z1969 70) 102),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2876,(R (R Z6371 u24 24) u88 88),Z2876,Z2876⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3763,Z7622,(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1150 u24 24),(R (R Z4815 u26 26) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2219 108),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),Z6595,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4034 u112 112),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z4975 u26 26) u90 90) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2518 49),(R Z5846 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3211,(R (R Z6800 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4288 u86 86) u106 106),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1655,Z5184,Z1655,Z1655⟩,⟨(R Z2673 u36 36),Z6163,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3319,Z7190,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R (R Z7508 u24 24) u88 88),Z88⟩,⟨Z940,(R Z4656 u106 106),Z940,Z940⟩,⟨(R Z2027 u104 104),(R (R Z5390 u86 86) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3820,Z7677,(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R Z4855 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2318,(R (R Z5586 u26 26) u90 90),Z2318,Z2318⟩,⟨Z3106,(R Z6638 u104 104),Z3106,Z3106⟩⟩,⟨⟨Z567,Z4100,Z567,Z567⟩,⟨Z1483,(R (R Z5057 u84 84) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2539 113),Z5918,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3228,(R (R Z7039 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),Z4352,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),(R Z5219 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6208 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3395,Z7235,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R (R Z7525 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z984,(R Z4712 u112 112),Z984,Z984⟩,⟨Z2099,(R Z5447 u106 106),Z2099,Z2099⟩,⟨Z2971,Z6446,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z408 1),Z3864,Z7766,(R u1 Z408 1)⟩,⟨Z1364,(R Z4899 u112 112),Z1364,Z1364⟩,⟨Z2355,(R Z5728 u112 112),Z2355,Z2355⟩,⟨(R u63 Z3127 63),Z6700,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4170,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1515,(R Z5087 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2571 113),Z5998,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3252 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4406 u26 26) u90 90) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5243 u84 84) u112 112),Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z6264,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3456,(R (R Z7308 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7400 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z790 79),Z4470,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1899 102),(R (R Z5303 u84 84) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),(R (R Z6352 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3722,(R (R Z7553 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1075,(R (R Z4768 u84 84) u86 86),Z1075,Z1075⟩,⟨Z2155,(R (R (R Z5538 u26 26) u90 90) u112 112),Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6559,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z3986 u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1404,(R Z4936 u84 84),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3194,Z6771,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4240 u84 84) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6118,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3272 63),(R Z7152 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z43 1)⟩,⟨(R Z888 u26 26),(R Z4623 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1978,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1978,Z1978⟩,⟨Z2886,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3771,Z7637,(R u102 (R u70 Z291 70) 102)⟩,⟨Z1168,(R (R Z4821 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R Z5573 u26 26) u90 90) u112 112),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3080,(R Z6604 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4984 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2527 113),(R Z5851 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3216,(R (R Z6805 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4300 u86 86) u112 112),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,(R (R Z6178 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3327,(R (R Z7205 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R (R Z7512 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z961,(R Z4664 u106 106),Z961,Z961⟩,⟨Z2039,(R (R Z5400 u86 86) u106 106),Z2039,Z2039⟩,⟨(R u113 Z2940 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7687,(R u79 Z344 79)⟩,⟨Z1277,(R Z4876 u106 106),Z1277,Z1277⟩,⟨Z2328,(R Z5604 u112 112),Z2328,Z2328⟩,⟨Z3110,(R Z6652 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z579,(R Z4124 u84 84),Z579,Z579⟩,⟨Z1495,(R Z5065 u84 84),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z5964,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3235 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4370 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R (R (R Z5227 u26 26) u84 84) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6220,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3408,Z7255,Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z162,Z3680,(R (R Z7530 u24 24) u88 88),Z162⟩,⟨(R Z992 u24 24),(R Z4720 u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2121,(R Z5492 u106 106),Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6464,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7792,(R u1 Z426 1)⟩,⟨Z1371,(R Z4904 u84 84),Z1371,Z1371⟩,⟨Z2364,(R Z5733 u106 106),Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z6731,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,Z4180,Z612,Z612⟩,⟨Z1529,(R (R Z5104 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2575 113),(R Z6004 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3256 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4413 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5261 u84 84) u106 106),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u102 Z2787 102),Z6284,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3463,(R (R Z7312 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R (R Z7319 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R (R Z4420 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5285 u84 84) u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2801 u86 86),Z6298,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z167 u36 36),Z3691,(R (R Z7538 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1027,Z4740,Z1027,Z1027⟩,⟨(R Z2133 u106 106),(R (R (R Z5517 u26 26) u90 90) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2992,Z6488,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7839,(R u65 Z441 65)⟩,⟨Z1388,(R Z4917 u112 112),Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R Z5748 u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3162 127),Z6748,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4198 u26 26) u84 84) u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5113 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2596 49),Z6022,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3261 127),(R Z7111 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R (R Z7405 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4498 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),(R Z5310 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R (R Z6360 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3746,(R (R Z7562 u24 24) u88 88),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z4781 u84 84),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2189,(R (R Z5561 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z486,Z4004,Z486,Z486⟩,⟨(R Z1415 u26 26),(R Z4950 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2479 u44 44),(R Z5833 u112 112),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3199,(R (R Z6793 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z690,(R Z4252 u84 84),Z690,Z690⟩,⟨(R Z1630 u24 24),(R Z5172 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,Z6136,Z2656,Z2656⟩,⟨(R u127 Z3294 127),Z7169,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R (R Z7500 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4636 u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2001,(R (R Z5356 u86 86) u106 106),Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6386 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3792,(R Z7645 u104 104),(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z4827,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2295,(R (R Z5579 u26 26) u90 90),Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6619,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4064,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5009,Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R Z5865 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3221,Z6842,Z3221,Z3221⟩⟩,⟨⟨Z716,(R Z4312 u86 86),Z716,Z716⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6188,Z2700,Z2700⟩,⟨Z3355,(R (R Z7211 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R (R Z7518 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z969,Z4684,Z969,Z969⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5417 u86 86),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),Z6420,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3848,Z7747,(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1286 u90 90),(R Z4886 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,(R Z5648 u112 112),Z2345,Z2345⟩,⟨Z3115,Z6667,Z3115,Z3115⟩⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,⟨Z1502,(R Z5072 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2548 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3242 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4380 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5232 u26 26) u84 84) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R (R Z6238 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3432,Z7287,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3496,Z7349,(R u1 Z10 1)⟩,⟨(R u15 Z766 15),(R Z4444 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R Z5291 u84 84),Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6326,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z178,Z3703,(R (R Z7544 u24 24) u88 88),Z178⟩,⟨Z1048,Z4757,Z1048,Z1048⟩,⟨Z2142,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2142,Z2142⟩,⟨(R (R Z3014 u90 90) u106 106),Z6532,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z4924 u84 84),Z1393,Z1393⟩,⟨Z2401,Z5752,Z2401,Z2401⟩,⟨(R u127 Z3166 127),(R Z6757 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4210 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5131 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6103,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3265 63),(R Z7130 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R (R Z7410 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4512,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2862,(R (R Z6366 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R (R Z7566 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4795 u86 86) u112 112),Z1141,Z1141⟩,⟨Z2215,(R (R Z5565 u26 26) u90 90),Z2215,Z2215⟩,⟨(R u127 Z3057 127),Z6587,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4024 u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1430,(R (R Z4971 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u49 Z2515 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z6797 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z696 u6 6),(R Z4264 u86 86),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1648,(R Z5176 u106 106),Z1648,Z1648⟩,⟨(R Z2670 u36 36),Z6155,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R Z3316 u112 112),Z7184,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R (R Z7504 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z925,Z4644,Z925,Z925⟩,⟨Z2022,(R (R Z5369 u86 86) u112 112),Z2022,Z2022⟩,⟨(R u49 Z2914 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3799,(R Z7670 u104 104),(R u79 Z328 79)⟩,⟨Z1254,Z4851,Z1254,Z1254⟩,⟨Z2312,(R (R (R Z5583 u26 26) u90 90) u112 112),Z2312,Z2312⟩,⟨(R u108 Z3100 108),Z6628,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5041 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2536 113),Z5886,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3225,Z6873,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z727 15),Z4340,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5207 u84 84) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z6200,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3392,Z7227,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R Z7522 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z978,Z4700,Z978,Z978⟩,⟨Z2086,(R (R (R Z5427 u26 26) u90 90) u112 112),Z2086,Z2086⟩,⟨Z2961,Z6434,Z2961,Z2961⟩⟩,⟨⟨(R u70 Z390 70),Z3860,Z7756,(R u70 Z390 70)⟩,⟨Z1350,Z4893,Z1350,Z1350⟩,⟨Z2351,Z5662,Z2351,Z2351⟩,⟨Z3124,Z6691,Z3124,Z3124⟩⟩,⟨⟨(R u108 Z604 108),(R Z4162 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1509,(R Z5083 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2568 113),Z5994,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4401 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R (R Z5240 u84 84) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2768,Z6248,Z2768,Z2768⟩,⟨Z3452,Z7292,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,Z7392,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4458,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R (R Z5295 u84 84) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6342,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3718,(R (R (R Z7549 u24 24) u88 88) u104 104),Z194⟩,⟨(R Z1071 u86 86),(R Z4764 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,(R (R Z5534 u26 26) u90 90),Z2146,Z2146⟩,⟨Z3018,(R Z6544 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z463,Z3976,Z463,Z463⟩,⟨Z1401,(R Z4931 u84 84),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5820 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3185,Z6767,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z657 79),(R Z4230 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5144 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3269 63),Z7139,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,Z7485,(R u1 Z37 1)⟩,⟨Z877,Z4542,Z877,Z877⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R Z2881 u24 24),(R (R Z6372 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u70 Z284 70),Z3764,Z7629,(R u70 Z284 70)⟩,⟨(R Z1153 u24 24),(R (R Z4818 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,Z6596,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4036 u112 112),Z512,Z512⟩,⟨(R Z1443 u90 90),(R (R Z4976 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3212,(R (R Z6802 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u70 Z706 70),(R Z4294 u86 86),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1656 u88 88),Z5186,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2678,Z6168,Z2678,Z2678⟩,⟨Z3320,(R (R Z7202 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R (R Z7509 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z941,(R (R Z4658 u106 106) u112 112),Z941,Z941⟩,⟨(R Z2028 u104 104),(R Z5394 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7682,(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z4856,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2319,(R Z5591 u106 106),Z2319,Z2319⟩,⟨(R u108 Z3107 108),(R Z6640 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z568,(R Z4108 u112 112),Z568,Z568⟩,⟨Z1490,(R (R (R Z5059 u26 26) u84 84) u90 90),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z5943,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3229,Z7043,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),(R Z4356 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5222 u26 26) u84 84) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z6211,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3397,Z7236,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3661,(R (R Z7527 u24 24) u88 88),Z141⟩,⟨Z985,(R Z4714 u112 112),Z985,Z985⟩,⟨Z2104,Z5456,Z2104,Z2104⟩,⟨Z2976,Z6448,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),Z3866,Z7767,(R u1 Z411 1)⟩,⟨Z1366,(R Z4900 u112 112),Z1366,Z1366⟩,⟨Z2358,Z5729,Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z6703,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4172,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1516,Z5094,Z1516,Z1516⟩,⟨(R u113 Z2572 113),Z5999,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4408 u26 26) u90 90) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5244 u84 84),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2778 u38 38),(R Z6268 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3458,(R (R Z7309 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R (R Z7401 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4484,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1900 102),(R Z5304 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),(R (R Z6353 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3724,(R (R Z7554 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1081,(R (R (R Z4770 u26 26) u84 84) u90 90),Z1081,Z1081⟩,⟨Z2156,(R (R Z5539 u26 26) u90 90),Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6563,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z482 u26 26),Z3992,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1411,(R (R (R Z4938 u26 26) u86 86) u90 90),Z1411,Z1411⟩,⟨(R Z2475 u44 44),Z5827,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3195,(R Z6772 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z669,(R Z4242 u84 84),Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5167,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6119,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3273 63),(R Z7157 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R (R Z7495 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z889 u26 26),(R Z4624 u106 106),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1980,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1980,Z1980⟩,⟨Z2896,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3773,Z7639,(R (R u70 Z294 70) u86 86)⟩,⟨Z1171,(R (R (R Z4822 u26 26) u90 90) u112 112),Z1171,Z1171⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5574 u26 26) u90 90),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3082,Z6607,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z539 79),Z4052,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1447,(R Z4987 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z5852 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,Z6818,Z3217,Z3217⟩⟩,⟨⟨(R u70 Z712 70),(R Z4302 u86 86),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5194 u26 26) u84 84) u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2685 100),(R (R Z6179 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3328,(R (R Z7206 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R Z7513 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R Z964 u84 84),(R Z4668 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,(R (R Z5408 u86 86) u112 112),Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z6402,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,Z7693,(R u79 Z346 79)⟩,⟨Z1280,Z4881,Z1280,Z1280⟩,⟨Z2339,Z5605,Z2339,Z2339⟩,⟨(R u108 Z3111 108),Z6659,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4126 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1496,(R (R Z5066 u84 84) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2544 49),Z5968,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3237 63),Z7058,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4372 u26 26) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1783,(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2743 113),Z6223,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3412,Z7256,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3684,(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z163 u36 36)⟩,⟨(R Z995 u24 24),Z4724,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2122,(R Z5493 u106 106),Z2122,Z2122⟩,⟨(R Z2988 u26 26),(R Z6468 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z429,Z3875,Z7793,Z429⟩,⟨Z1375,(R Z4905 u86 86),Z1375,Z1375⟩,⟨Z2367,(R (R Z5734 u106 106) u112 112),Z2367,Z2367⟩,⟨(R u127 Z3151 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4188,Z618,Z618⟩,⟨Z1530,(R (R Z5107 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2576 113),Z6008,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3257 127),Z7097,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4414 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5263 u84 84),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2790,Z6288,Z2790,Z2790⟩,⟨Z3464,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32650 ok32650)
