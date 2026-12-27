import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s16256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 801715506838388744) (lf 57349) (lf 57349)) (node (lf 64325255864341) (lf 107763280150566) (lf 64325255864341) (lf 64325255864341)) (lf 7047274567) (lf 3178841)) (node (node (lf 1122436) (lf 14496292952) (lf 1122436) (lf 1122436)) (node (lf 565315) (lf 8117540277710028996676) (lf 565315) (lf 565315)) (lf 16577880243) (lf 13087146008)) (node (node (lf 14429642899) (lf 97865662087176) (lf 14429642899) (lf 14429642899)) (lf 102158438020455122562727954) (lf 8389615675) (lf 4832034832)) (node (node (lf 319523) (lf 120956211920916) (lf 319523) (lf 319523)) (lf 138003407855771) (lf 3522833) (lf 1134992876326420508))) (node (node (node (lf 1597575) (lf 882782499154460684) (lf 1597575) (lf 1597575)) (node (lf 135802102669491) (lf 127555697705016) (lf 135802102669491) (lf 135802102669491)) (lf 8121098345) (lf 3260781)) (node (node (lf 1155211) (lf 1062958370959122502) (lf 1155211) (lf 1155211)) (node (lf 98531217821735768226848834) (lf 9002983996548232970314) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9298276040563618513076) (lf 981891933365026870)) (node (node (lf 6107144219) (lf 127552476479496) (lf 6107144219) (lf 6107144219)) (lf 46734814781461) (lf 14020102025499227619420) (lf 136347495432208)) (node (node (lf 7046897703) (lf 9003056024455457079316) (lf 7046897703) (lf 7046897703)) (lf 14832853149) (lf 3522847) (lf 98961684283444))) (node (node (node (lf 13221568645) (lf 990873288258060308) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023607) (lf 9003002001051137835064) (lf 66524816023607) (lf 66524816023607)) (lf 1941613) (lf 3219847)) (node (node (lf 5570453523) (lf 1098999263142838335) (lf 5570453523) (lf 5570453523)) (lf 48933166948361) (lf 16577781943) (lf 5637734467)) (node (node (lf 10478164982626875768844) (lf 7969939270536971042824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 135804250415315) (lf 2105595) (lf 98963563118616)) (node (node (lf 15839084684) (lf 13288128548) (lf 15839084684) (lf 15839084684)) (lf 876645) (lf 3375425) (lf 7516782656))) (node (node (node (lf 13356032135) (lf 909818390569893926) (lf 13356032135) (lf 13356032135)) (node (lf 16644513974) (lf 127557845188696) (lf 16644513974) (lf 16644513974)) (lf 13577380161132323242088) (lf 13086916624)) (node (node (lf 83418980732527781374738436) (lf 828737101985251336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 13624713357) (lf 141303956283609) (lf 136352529055828)) (node (node (lf 86441664369572614215221262) (lf 972858889278357524) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 66526426882073) (lf 3162371) (lf 138546787188760)) (node (node (lf 102816485367955) (lf 1044943972181000228) (lf 102816485367955) (lf 102816485367955)) (lf 8929278100447367282850) (lf 3260743) (lf 138546787287112)))) (node (node (node (node (lf 90119) (lf 882780300131205128) (lf 90119) (lf 90119)) (node (lf 134702322573461) (lf 8560235097389424853030) (lf 134702322573461) (lf 134702322573461)) (lf 15638257863) (lf 3490139)) (node (node (lf 9597722763) (lf 891820484734795844) (lf 9597722763) (lf 9597722763)) (node (lf 1614019) (lf 9003002007648207601732) (lf 1614019) (lf 1614019)) (lf 2007157) (lf 85766739091484)) (node (node (lf 963870385950048390) (lf 7305739390291907379208) (lf 963870385950048390) (lf 963870385950048390)) (lf 981902380672499858) (lf 16980599003) (lf 119852807421968)) (node (node (lf 1466531) (lf 7969876226739257507860) (lf 1466531) (lf 1466531)) (lf 1126020317460381850) (lf 3326229) (lf 1134992876326518812))) (node (node (node (lf 872488965) (lf 1044912086343999500) (lf 872488965) (lf 872488965)) (node (lf 828762948696850582) (lf 7748515317645549535288) (lf 828762948696850582) (lf 828762948696850582)) (lf 15638249700) (lf 3457393)) (node (node (lf 5301739535) (lf 990902975072010314) (lf 5301739535) (lf 5301739535)) (node (lf 98531217821735768159698950) (lf 9002984000946279481426) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1135043461982748852) (lf 107214866546746)) (node (node (lf 12550643867) (lf 7748515291257270468616) (lf 12550643867) (lf 12550643867)) (lf 51133264076821) (lf 9445872513900345131228) (lf 138546787188752)) (node (node (lf 7046733833) (lf 891803990382395428) (lf 7046733833) (lf 7046733833)) (lf 1810589) (lf 3309861) (lf 98963563380788))) (node (node (node (lf 882786900221427845) (lf 101161445556260) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 35737953542169) (lf 120959433146436) (lf 35737953542169) (lf 35737953542169)) (lf 16980484331) (lf 3506557)) (node (node (lf 14161191059) (lf 5460866824533992112136) (lf 14161191059) (lf 14161191059)) (lf 1663051) (lf 66528306077753) (lf 13087146056)) (node (node (lf 8117288054694580748428) (lf 8560262102494514708488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 118211661586583) (lf 2056431) (lf 100061195714584)) (node (node (lf 1368207) (lf 14764703780) (lf 1368207) (lf 1368207)) (lf 1892581) (lf 3506497) (lf 119852807864384))) (node (node (node (lf 1140924423) (lf 1062940778773078054) (lf 1140924423) (lf 1140924423)) (node (lf 138001260109995) (lf 129757942218856) (lf 138001260109995) (lf 138001260109995)) (lf 8255348851) (lf 136352529055760)) (node (node (lf 99516339626117) (lf 972852292208590856) (lf 99516339626117) (lf 99516339626117)) (lf 1613965) (lf 136905641107641) (lf 1117010368419266646)) (node (node (lf 1269911) (lf 91269397528596) (lf 1269911) (lf 1269911)) (lf 66526426767385) (lf 3227907) (lf 136347495596056)) (node (node (lf 8929043885775664726162) (lf 1098993765584617508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7852630117) (lf 3195211) (lf 136347495825480)))) (node (node (node (node (lf 1106053) (lf 972852292678778888) (lf 1106053) (lf 1106053)) (node (lf 1098979476296319124) (lf 101167015591986) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16577781959) (lf 3342685)) (node (node (lf 1155085) (lf 990899676537126980) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 7969939304621831503942) (lf 1613893) (lf 1613893)) (lf 112434676557187077582389332) (lf 1116999920441557020)) (node (node (lf 48932092846089) (lf 8560117987306438590472) (lf 48932092846089) (lf 48932092846089)) (lf 51133264076883) (lf 16846119099) (lf 85766202163216)) (node (node (lf 12282290311) (lf 7748524305053594992660) (lf 12282290311) (lf 12282290311)) (lf 68725718605853) (lf 3490073) (lf 98960878862388))) (node (node (node (lf 1409392645) (lf 801722103908155412) (lf 1409392645) (lf 1409392645)) (node (lf 1107986125593821334) (lf 9002893914660080746552) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7315742795) (lf 3277173)) (node (node (lf 18143082815497) (lf 1044950569250971730) (lf 18143082815497) (lf 18143082815497)) (node (lf 1035945575395639430) (lf 9003002018643323879512) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986667575) (lf 107214866874426)) (node (node (lf 14698373275) (lf 9002893888271801679880) (lf 14698373275) (lf 14698373275)) (lf 64327672045637) (lf 1139548161054703836) (lf 85766202163224)) (node (node (lf 1333122668064718856) (lf 882803388063301668) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 778319) (lf 3162411) (lf 1116992771199598646))) (node (node (node (lf 4765048839) (lf 111057050353700) (lf 4765048839) (lf 4765048839)) (node (lf 66524279119897) (lf 115462009143366) (lf 66524279119897) (lf 66524279119897)) (lf 1941733) (lf 3506559)) (node (node (lf 14161436819) (lf 81372987424776) (lf 14161436819) (lf 14161436819)) (lf 12175328519691862294538) (lf 113643749955258445950812216) (lf 117660831105102)) (node (node (lf 990879889489035404) (lf 666609713080860684) (lf 990879889489035404) (lf 990879889489035404)) (lf 1108004270018969750) (lf 8658067569) (lf 4832362520)) (node (node (lf 1466419) (lf 891820483057057828) (lf 1466419) (lf 1466419)) (lf 1876131) (lf 3195205) (lf 117653516173384))) (node (node (node (lf 40133852274697) (lf 882803389875388466) (lf 40133852274697) (lf 40133852274697)) (node (lf 137451504222362) (lf 7969885260326791331908) (lf 137451504222362) (lf 137451504222362)) (lf 7986896947) (lf 107214866432024)) (node (node (lf 98966046916740) (lf 6789149491433807593480) (lf 98966046916740) (lf 98966046916740)) (lf 15906611397) (lf 9445854497302812360920) (lf 1135026965952036954)) (node (node (lf 2214830105) (lf 7231952420594004721684) (lf 2214830105) (lf 2214830105)) (lf 16644776150) (lf 3326211) (lf 810733700471226396)) (node (node (lf 31339638579237) (lf 1044956066809085988) (lf 31339638579237) (lf 31339638579237)) (lf 7852564517) (lf 3342667) (lf 138546787287118)))) (node (node (node (node (lf 1597573) (lf 1098953083654496264) (lf 1597573) (lf 1597573)) (node (lf 93694038668630720082395158) (lf 134152364916786) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1908841) (lf 3309923)) (node (node (lf 1206980094170578948) (lf 909835982755938374) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97926681115941660810297348) (lf 9002983994349209714758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104933028069) (lf 107214598045750)) (node (node (lf 84628054252200188107210760) (lf 111059801817096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 51132995625029) (lf 68727732019293) (lf 98961684070416)) (node (node (lf 3825524773) (lf 9002956945263654748180) (lf 3825524773) (lf 3825524773)) (lf 12839492372788973043740) (lf 3490077) (lf 98961684234292))) (node (node (node (lf 4630683653) (lf 891794096455729172) (lf 4630683653) (lf 4630683653)) (node (lf 31339772813337) (lf 7969939296925250109496) (lf 31339772813337) (lf 31339772813337)) (lf 16846266603) (lf 3449251)) (node (node (lf 1204243) (lf 1062968266563772504) (lf 1204243) (lf 1204243)) (node (lf 57730333745223) (lf 9003074078436385194076) (lf 57730333745223) (lf 57730333745223)) (lf 16712130743) (lf 119859854393408)) (node (node (lf 10477894764999764770828) (lf 8117459179931387346952) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1761367) (lf 1007727) (lf 819754091852234776)) (node (node (lf 1925291) (lf 891813885987192868) (lf 1925291) (lf 1925291)) (lf 2105561) (lf 3424567) (lf 102259413745722))) (node (node (node (lf 13355786375) (lf 127550328922148) (lf 13355786375) (lf 13355786375)) (node (lf 8120639513) (lf 120960372670546) (lf 8120639513) (lf 8120639513)) (lf 1958119) (lf 107214866432016)) (node (node (lf 46731190542357) (lf 8117233999950018412552) (lf 46731190542357) (lf 46731190542357)) (lf 1663173) (lf 136905775554745) (lf 138551552344142)) (node (node (lf 778273) (lf 127552744914956) (lf 778273) (lf 778273)) (lf 66526426882133) (lf 8657969217) (lf 117653516124184)) (node (node (lf 63225878470707) (lf 1044942872669356068) (lf 63225878470707) (lf 63225878470707)) (lf 1892515) (lf 3342661) (lf 117653516222536))) (node (node (node (lf 9195012228) (lf 1044936275599810616) (lf 9195012228) (lf 9195012228)) (node (lf 1441187619047669792) (lf 7969939303522319876164) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16846332147) (lf 13086916632)) (node (node (lf 3691192343) (lf 8117315064743311228936) (lf 3691192343) (lf 3691192343)) (lf 12322920488879339913230) (lf 9445854497302006923448) (lf 85763786211344)) (node (node (lf 4362346521) (lf 9002839851673342902292) (lf 4362346521) (lf 4362346521)) (lf 104576584825608357357895706) (lf 3326221) (lf 85767544635420)) (node (node (lf 64324987412517) (lf 97867675353126) (lf 64324987412517) (lf 64324987412517)) (lf 15638241477) (lf 3227987) (lf 630578720997998600))))) (node (node (node (node (node (lf 90117) (lf 828737104602660872) (lf 90117) (lf 90117)) (node (lf 64324987297813) (lf 127554489745446) (lf 64324987297813) (lf 64324987297813)) (lf 6912794663) (lf 3211609)) (node (node (lf 2885787659) (lf 14764728412) (lf 2885787659) (lf 2885787659)) (node (lf 581699) (lf 8560262135479863541828) (lf 581699) (lf 581699)) (lf 16846315731) (lf 136352529055768)) (node (node (lf 12282159239) (lf 9002812823478508863496) (lf 12282159239) (lf 12282159239)) (lf 102158438020456222074355730) (lf 8255135803) (lf 5234688016)) (node (node (lf 352291) (lf 127553281785876) (lf 352291) (lf 352291)) (lf 1126020867820241098) (lf 3178773) (lf 85767544750108))) (node (node (node (lf 1204363) (lf 909804096918732812) (lf 1204363) (lf 1204363)) (node (lf 101717107859607) (lf 129754720993336) (lf 101717107859607) (lf 101717107859607)) (lf 7584161865) (lf 3285391)) (node (node (lf 10537246853) (lf 1098987168514957382) (lf 10537246853) (lf 10537246853)) (node (lf 98530627489893313900199942) (lf 9003002010946742485066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1135043461982863540) (lf 107214598438966)) (node (node (lf 6107389979) (lf 129751499767816) (lf 6107389979) (lf 6107389979)) (lf 64327135158293) (lf 139105067245805) (lf 5637734416)) (node (node (lf 7046750217) (lf 828753594659684388) (lf 7046750217) (lf 7046750217)) (lf 16980353243) (lf 3178789) (lf 1116991671688085556))) (node (node (node (lf 10000375941) (lf 1044916484390510612) (lf 10000375941) (lf 10000375941)) (node (lf 3825655833) (lf 108864805060676) (lf 3825655833) (lf 3825655833)) (lf 1639371844329750628) (lf 3375485)) (node (node (lf 10134659219) (lf 1062977062656868447) (lf 10134659219) (lf 10134659219)) (lf 57729259970569) (lf 16577650871) (lf 13086916680)) (node (node (lf 86322065875085) (lf 8117513223126915891208) (lf 86322065875085) (lf 86322065875085)) (lf 119311441748119) (lf 2105591) (lf 1116991671687872536)) (node (node (lf 1400999) (lf 13556596772) (lf 1400999) (lf 1400999)) (lf 942181) (lf 3408193) (lf 136347495497792))) (node (node (node (lf 7305658333200028598407) (lf 972868785353195558) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16644513972) (lf 134154915053656) (lf 16644513972) (lf 16644513972)) (lf 1657395039200723052) (lf 117660831105040)) (node (node (lf 83418980840614172431630340) (lf 9127100424) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 15906463885) (lf 141303956283577) (lf 138551552344148)) (node (node (lf 1319067) (lf 990873288056274964) (lf 1319067) (lf 1319067)) (lf 66526426865737) (lf 3187075) (lf 119852807864344)) (node (node (lf 133603213615283) (lf 1098987168514752548) (lf 133603213615283) (lf 133603213615283)) (lf 7315726437) (lf 3293511) (lf 117655261069384)))) (node (node (node (node (lf 155659) (lf 891787499385962504) (lf 155659) (lf 155659)) (node (lf 134702591025301) (lf 8560280133385698639910) (lf 134702591025301) (lf 134702591025301)) (lf 15638257831) (lf 3178845)) (node (node (lf 10403029131) (lf 909834883244310596) (lf 10403029131) (lf 10403029131)) (node (lf 1630403) (lf 8707908145663846449220) (lf 1630403) (lf 1630403)) (lf 68727597867093) (lf 107212853280796)) (node (node (lf 13745439023113) (lf 7748461248061741924360) (lf 13745439023113) (lf 13745439023113)) (lf 1089988771729391762) (lf 16980598971) (lf 7516389392)) (node (node (lf 3557072901) (lf 8117450179329202356244) (lf 3557072901) (lf 3557072901)) (lf 1810525) (lf 3375385) (lf 819754092523339828))) (node (node (node (lf 1409359877) (lf 1062926485121916940) (lf 1409359877) (lf 1409359877)) (node (lf 1107986675685277862) (lf 7969876246530466807864) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 136355080093924) (lf 3482023)) (node (node (lf 1171595) (lf 1044946171204460618) (lf 1171595) (lf 1171595)) (node (lf 126458200121538) (lf 8560280157574954451026) (lf 126458200121538) (lf 126458200121538)) (lf 2023543) (lf 107214866595898)) (node (node (lf 14698127515) (lf 7969876220142187741192) (lf 14698127515) (lf 14698127515)) (lf 64327403610181) (lf 1153060609606975724) (lf 119852807864336)) (node (node (lf 7046897673) (lf 990883183660941348) (lf 7046897673) (lf 7046897673)) (lf 16980353181) (lf 3326245) (lf 1135006070466052148))) (node (node (node (lf 1105927) (lf 778276) (lf 1105927) (lf 1105927)) (node (lf 66524816023605) (lf 127556503011396) (lf 66524816023605) (lf 66524816023605)) (lf 1941739) (lf 3359103)) (node (node (lf 14161207443) (lf 630578717038575624) (lf 14161207443) (lf 14161207443)) (lf 12175328519692063694914) (lf 66528305946681) (lf 136352529055816)) (node (node (lf 990879889489084564) (lf 8560280116893024223240) (lf 990879889489084564) (lf 990879889489084564)) (lf 1108004270019068102) (lf 2023663) (lf 1116992771199516696)) (node (node (lf 1958055) (lf 15570108452) (lf 1958055) (lf 1958055)) (lf 1925349) (lf 3522881) (lf 7516880960))) (node (node (node (lf 1677795335) (lf 1098969576328912934) (lf 1677795335) (lf 1677795335)) (node (lf 102816283967642) (lf 134155988795496) (lf 102816283967642) (lf 102816283967642)) (lf 7852679251) (lf 138551552344080)) (node (node (lf 810733704834072708) (lf 990866690986508296) (lf 810733704834072708) (lf 810733704834072708)) (lf 1941725) (lf 141303956185305) (lf 1135024766928781398)) (node (node (lf 1269903) (lf 8560036929110215540756) (lf 1269903) (lf 1269903)) (lf 12691900403601495457864) (lf 3285391) (lf 1117010363385823256)) (node (node (lf 8929061900174174208146) (lf 990910671452045348) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7315693637) (lf 3244363) (lf 138546787516488)))) (node (node (node (node (lf 1138821) (lf 990866691188293640) (lf 1138821) (lf 1138821)) (node (lf 134152566751380) (lf 7231952437086679138354) (lf 134152566751380) (lf 134152566751380)) (lf 16577781927) (lf 3318163)) (node (node (lf 15944059559947) (lf 1044942872669577284) (lf 15944059559947) (lf 15944059559947)) (node (lf 11953940565910847266882) (lf 8117513257211776352326) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 112434528969722038816768052) (lf 1135014318951071772)) (node (node (lf 84628054144109948558278664) (lf 9002839845076273135624) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 48933972369477) (lf 9298289549712696230074) (lf 85766739034128)) (node (node (lf 15503646887) (lf 8117459186528457113620) (lf 15503646887) (lf 15503646887)) (lf 68725718556701) (lf 3375389) (lf 98961684168756))) (node (node (node (lf 2483134469) (lf 828743701672427540) (lf 2483134469) (lf 2483134469)) (node (lf 1515577) (lf 8117459206319666413624) (lf 1515577) (lf 1515577)) (lf 7315742763) (lf 3309941)) (node (node (lf 1224988445433233416) (lf 1062964968028889170) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 48933166964805) (lf 9003056061838852423768) (lf 48933166964805) (lf 48933166964805)) (lf 16712130803) (lf 1116999922454822970)) (node (node (lf 8043618171440365453450) (lf 7453376393276635529224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 51132995510293) (lf 1153060609204256988) (lf 85766739034136)) (node (node (lf 1342130965958639626) (lf 891810587452260388) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1810649) (lf 3309867) (lf 100061195862070))) (node (node (node (lf 9597689991) (lf 115455096930340) (lf 9597689991) (lf 9597689991)) (node (lf 4362543129) (lf 118760544075846) (lf 4362543129) (lf 4362543129)) (lf 2072813) (lf 13086425104)) (node (node (lf 1220629) (lf 7231790284410349322248) (lf 1220629) (lf 1220629)) (lf 99740291233317385788735498) (lf 113643749955258445145505848) (lf 119859854393422)) (node (node (lf 270363) (lf 9395535884) (lf 270363) (lf 270363)) (lf 1108003719927611542) (lf 8658067521) (lf 5637668888)) (node (node (lf 32439284441139) (lf 945863679390810148) (lf 32439284441139) (lf 32439284441139)) (lf 1925351) (lf 3227973) (lf 119852807864392))) (node (node (node (lf 4899086345) (lf 12348809272) (lf 4899086345) (lf 4899086345)) (node (lf 532543) (lf 8117459212916736180292) (lf 532543) (lf 532543)) (lf 8255332403) (lf 13086752792)) (node (node (lf 810733704834072708) (lf 91268592222216) (lf 810733704834072708) (lf 810733704834072708)) (lf 1062970471896088716) (lf 9445854497302812360888) (lf 136352529055856)) (node (node (lf 2214830097) (lf 7748461254658811691028) (lf 2214830097) (lf 2214830097)) (lf 1794139) (lf 3178765) (lf 810733702350274588)) (node (node (lf 31339638579221) (lf 1098999263142838308) (lf 31339638579221) (lf 31339638579221)) (lf 6778560549) (lf 3490127) (lf 119854284357710)))) (node (node (node (node (lf 1138823) (lf 666609717040283660) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 107764488110136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7584161895) (lf 3342691)) (node (node (lf 1206980094371930116) (lf 945864779774967878) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11953940565910645915652) (lf 8560280150977884684358) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104933028021) (lf 107214598111286)) (node (node (lf 84628054252200188107194376) (lf 115457848393736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 64327672045651) (lf 68727329366109) (lf 1116991671687872528)) (node (node (lf 2617548809) (lf 8117540251321749930004) (lf 2617548809) (lf 2617548809)) (lf 1567320846287716380) (lf 3359007) (lf 98963563282484))) (node (node (node (lf 4630814725) (lf 909808494965243924) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136309) (lf 8117513249515194957880) (lf 66524279136309) (lf 66524279136309)) (lf 16846250155) (lf 3506553)) (node (node (lf 3422724115) (lf 1098997064119550015) (lf 3422724115) (lf 3422724115)) (lf 48933166964745) (lf 16577880279) (lf 13087146048)) (node (node (lf 10478164982626875818004) (lf 8560181037701221892104) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103367511432038939215151126) (lf 974959) (lf 98960341893144)) (node (node (lf 1400973) (lf 972878680487821348) (lf 1400973) (lf 1400973)) (lf 1777825) (lf 3359035) (lf 102260219117626))) (node (node (node (lf 13355835527) (lf 129749620613156) (lf 13355835527) (lf 13355835527)) (node (lf 136901614297269) (lf 127557442535506) (lf 136901614297269) (lf 136901614297269)) (lf 62129856946281) (lf 13086752784)) (node (node (lf 46732801155093) (lf 9002677715489687502856) (lf 46732801155093) (lf 46732801155093)) (lf 1810635) (lf 136905775456441) (lf 117660831105108)) (node (node (lf 221207) (lf 9932406804) (lf 221207) (lf 221207)) (lf 48934106603545) (lf 17249050873) (lf 119852807815192)) (node (node (lf 92487031301390908245950482) (lf 1062957271447273508) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1990891) (lf 3162439) (lf 119852807913544))) (node (node (node (lf 9195012228) (lf 13154115652) (lf 9195012228) (lf 9195012228)) (node (lf 1441222253865320504) (lf 8117513256112264724548) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16443662547) (lf 117658683621400)) (node (node (lf 5838675991) (lf 8560036922513145774088) (lf 5838675991) (lf 5838675991)) (lf 50033618231379) (lf 9445854496202495295672) (lf 98959536357392)) (node (node (lf 4362346513) (lf 107762072190996) (lf 4362346513) (lf 4362346513)) (lf 138003542139091) (lf 3375377) (lf 85767142047772)) (node (node (lf 64324987412501) (lf 101166210285606) (lf 64324987412501) (lf 64324987412501)) (lf 16443613413) (lf 3277139) (lf 666607518017028104))))) (node (node (node (node (node (lf 155653) (lf 9127321608) (lf 155653) (lf 155653)) (node (lf 101716973740181) (lf 134151559610406) (lf 101716973740181) (lf 101716973740181)) (lf 16040927463) (lf 3277145)) (node (node (lf 5033271307) (lf 15570108479) (lf 5033271307) (lf 5033271307)) (node (lf 614467) (lf 9002983993249698086980) (lf 614467) (lf 614467)) (lf 16846315699) (lf 138551552344088)) (node (node (lf 14429642887) (lf 101164197019656) (lf 14429642887) (lf 14429642887)) (lf 133605361377491) (lf 16980599027) (lf 5637341200)) (node (node (lf 417827) (lf 134150351650836) (lf 417827) (lf 417827)) (lf 990912328639266970) (lf 3277077) (lf 981870486714220572))) (node (node (node (lf 1597587) (lf 945832893937762316) (lf 1597587) (lf 1597587)) (node (lf 100617327796375) (lf 134152767569976) (lf 100617327796375) (lf 100617327796375)) (lf 136355080093924) (lf 3375473)) (node (node (lf 1155205) (lf 945866978798223434) (lf 1155205) (lf 1155205)) (node (lf 98531217785703672605851654) (lf 9003056054142271029322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1117027414004498612) (lf 1116999922186387510)) (node (node (lf 10537361555) (lf 134149546344456) (lf 10537361555) (lf 10537361555)) (lf 51133264076869) (lf 139105067245789) (lf 7516782608)) (node (node (lf 3825508361) (lf 11140382756) (lf 3825508361) (lf 3825508361)) (lf 139103053766813) (lf 3227941) (lf 963869282075836468))) (node (node (node (lf 13221601413) (lf 1062930883168428052) (lf 13221601413) (lf 13221601413)) (node (lf 66524279136281) (lf 111063828348996) (lf 66524279136281) (lf 66524279136281)) (lf 1639378441399517284) (lf 3391869)) (node (node (lf 10403094675) (lf 1099005860212703295) (lf 10403094675) (lf 10403094675)) (lf 57730333745161) (lf 2039929) (lf 117660831105096)) (node (node (lf 88521223348365) (lf 8560235080896750436360) (lf 88521223348365) (lf 88521223348365)) (lf 119311441649815) (lf 2105583) (lf 100059853537304)) (node (node (lf 1400975) (lf 14093533220) (lf 1400975) (lf 1400975)) (lf 942187) (lf 3440961) (lf 138546787188800))) (node (node (node (lf 1122313) (lf 990883183862710310) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957909018) (lf 127558113624156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1657395039200723048) (lf 119859854393360)) (node (node (lf 83418980840616371454885892) (lf 882780298319003656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1810629) (lf 136905641238745) (lf 981902379597906006)) (node (node (lf 1319063) (lf 1062930883167944724) (lf 1319063) (lf 1319063)) (lf 48933972287513) (lf 3195139) (lf 117653516222488)) (node (node (lf 6863008549520194945170) (lf 972892974139195428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7047258181) (lf 3375433) (lf 1117010363385823304)))) (node (node (node (node (lf 286739) (lf 909801897895477256) (lf 286739) (lf 286739)) (node (lf 101167217918100) (lf 107763548586026) (lf 101167217918100) (lf 101167217918100)) (lf 16040911047) (lf 3244381)) (node (node (lf 13624369291) (lf 945863680263340100) (lf 13624369291) (lf 13624369291)) (node (lf 1663171) (lf 9003056050843736145988) (lf 1663171) (lf 1663171)) (lf 68727597867061) (lf 107212853329948)) (node (node (lf 31337759285257) (lf 7969822176946659196936) (lf 31337759285257) (lf 31337759285257)) (lf 1089990970752647314) (lf 16846315739) (lf 136347495104528)) (node (node (lf 10773348927598900822020) (lf 8560172037099036901396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 68725718605909) (lf 3408153) (lf 9150404814656219037748))) (node (node (node (lf 2483101701) (lf 81370236092436) (lf 2483101701) (lf 2483101701)) (node (lf 1107986675685277846) (lf 8117450199120411656248) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16644907238) (lf 3539313)) (node (node (lf 1171591) (lf 1062960569982378058) (lf 1171591) (lf 1171591)) (node (lf 117661100425350) (lf 9003002015344788996178) (lf 117661100425350) (lf 117661100425350)) (lf 8121147479) (lf 107214866645050)) (node (node (lf 12550627475) (lf 8117450172732132589576) (lf 12550627475) (lf 12550627475)) (lf 48933972254741) (lf 1153060609606975708) (lf 7516880912)) (node (node (lf 1333096278577676296) (lf 1044926379994693668) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 778331) (lf 3424553) (lf 1116991671688364084))) (node (node (node (lf 2617319431) (lf 107758515421220) (lf 2617319431) (lf 2617319431)) (node (lf 3825639449) (lf 129755526299716) (lf 3825639449) (lf 3825639449)) (lf 16980484325) (lf 3383707)) (node (node (lf 12013756563) (lf 76974940848136) (lf 12013756563) (lf 12013756563)) (lf 12175256455500754599946) (lf 66527500640313) (lf 138551552344136)) (node (node (lf 990879889489084556) (lf 9003001974662858768392) (lf 990879889489084556) (lf 990879889489084556)) (lf 972895731106496662) (lf 140754267586798) (lf 102259413696536)) (node (node (lf 11476983951) (lf 15838576676) (lf 11476983951) (lf 11476983951)) (lf 1990885) (lf 3547567) (lf 136347495596096))) (node (node (node (lf 1677795333) (lf 882798991828877354) (lf 1677795333) (lf 1677795333)) (node (lf 137451504287914) (lf 7453376426261984362564) (lf 137451504287914) (lf 137451504287914)) (lf 7852679219) (lf 107212852920344)) (node (node (lf 85771907383428) (lf 1044909887320260616) (lf 85771907383428) (lf 85771907383428)) (lf 1810573) (lf 141303956185273) (lf 119859854573658)) (node (node (lf 1237135) (lf 97866467393556) (lf 1237135) (lf 1237135)) (lf 12691760790363645214744) (lf 3293443) (lf 810733699129049116)) (node (node (lf 8929061901273685835922) (lf 1044953867785797668) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315693605) (lf 3260747) (lf 119852807913550)))) (node (node (node (node (lf 1204357) (lf 1044909887320743944) (lf 1204357) (lf 1204357)) (node (lf 134152768102548) (lf 7305739413381651562546) (lf 134152768102548) (lf 134152768102548)) (lf 15503777959) (lf 3514795)) (node (node (lf 9887580933094851559428) (lf 1062957271447494724) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11953868501719538221060) (lf 8560235114981610897478) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 139104933028083) (lf 1135006070465912884)) (node (node (lf 84628054252200188107210772) (lf 107761266884616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 64327403610195) (lf 2072701) (lf 98960341893136)) (node (node (lf 127005875298439) (lf 8117513229723985657876) (lf 127005875298439) (lf 127005875298439)) (lf 1567320846287716436) (lf 3391773) (lf 1116991671687970868))) (node (node (node (lf 4630618117) (lf 9932890132) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558581) (lf 8560181064089500958776) (lf 35737953558581) (lf 35737953558581)) (lf 7181262891) (lf 3252619)) (node (node (lf 1224996691971784712) (lf 990910671653404760) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 57729259987013) (lf 9003074076237361938520) (lf 57729259987013) (lf 57729259987013)) (lf 16712130791) (lf 13086818368)) (node (node (lf 1286173) (lf 7748524298456525225992) (lf 1286173) (lf 1286173)) (lf 64327672045589) (lf 1056863) (lf 85767544340504)) (node (node (lf 10994736881380117200906) (lf 12348489764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 2105565) (lf 3326251) (lf 963870381587365942))) (node (node (node (lf 10134560903) (lf 118753631862820) (lf 10134560903) (lf 10134560903)) (node (lf 8120705081) (lf 127556637229126) (lf 8120705081) (lf 8120705081)) (lf 7584211023) (lf 107212852920336)) (node (node (lf 29139004465171) (lf 7748299118475156291592) (lf 29139004465171) (lf 29139004465171)) (lf 15772377291) (lf 136905775554793) (lf 13087146062)) (node (node (lf 270359) (lf 101164465455116) (lf 270359) (lf 270359)) (lf 1777753) (lf 8658034801) (lf 136347495432216)) (node (node (lf 32439150206995) (lf 972885277557686308) (lf 32439150206995) (lf 32439150206995)) (lf 1990887) (lf 3260741) (lf 7516831816))) (node (node (node (lf 4899151881) (lf 882806688410271800) (lf 4899151881) (lf 4899151881)) (node (lf 516155) (lf 8560181070686570725444) (lf 516155) (lf 516155)) (lf 7718199347) (lf 13086818328)) (node (node (lf 98966516703364) (lf 7231871349203642138632) (lf 98966516703364) (lf 98966516703364)) (lf 61028197556295) (lf 9445854497302812229816) (lf 138551552344176)) (node (node (lf 4362346525) (lf 7969822183543728963604) (lf 4362346525) (lf 4362346525)) (lf 51133398278219) (lf 3244301) (lf 819740899725983772)) (node (node (lf 64325255864371) (lf 1062977062656868388) (lf 64325255864371) (lf 64325255864371)) (lf 15906709733) (lf 3539279) (lf 1117010363385823316)))) (node (node (node (node (lf 1204359) (lf 76972189581324) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 118759604551736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 66527500755017) (lf 3178861)) (node (node (lf 10537246859) (lf 990900776048754758) (lf 10537246859) (lf 10537246859)) (node (lf 125357547602052) (lf 9003002008747719229510) (lf 125357547602052) (lf 125357547602052)) (lf 139104664461493) (lf 107214598160438)) (node (node (lf 1946378259) (lf 118756383326216) (lf 1946378259) (lf 1946378259)) (lf 51132995624981) (lf 114852675792889672658419804) (lf 100060390408208)) (node (node (lf 7046750245) (lf 8560280123490093989908) (lf 7046750245) (lf 7046750245)) (lf 1810651) (lf 3440927) (lf 1116991671688036404))) (node (node (node (lf 9463472261) (lf 945837291984273428) (lf 9463472261) (lf 9463472261)) (node (lf 4362543159) (lf 9002956965054864048184) (lf 4362543159) (lf 4362543159)) (lf 15772246187) (lf 3539321)) (node (node (lf 5570207763) (lf 1044956066809110620) (lf 5570207763) (lf 5570207763)) (lf 57729259986953) (lf 16577880247) (lf 138551552344128)) (node (node (lf 10478164982626875817996) (lf 9002902895471056437256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103367511432038939215052822) (lf 909407) (lf 98960878764056)) (node (node (lf 1941675) (lf 1044936275599491108) (lf 1941675) (lf 1941675)) (lf 140752254075040) (lf 3391803) (lf 102262098165818))) (node (node (node (lf 11208417415) (lf 134148203995172) (lf 11208417415) (lf 11208417415)) (node (lf 12416630964) (lf 134154512400466) (lf 12416630964) (lf 12416630964)) (lf 70926084186217) (lf 13086818320)) (node (node (lf 46732801187861) (lf 747672307484622856) (lf 46732801187861) (lf 46732801187861)) (lf 1941707) (lf 136905775325369) (lf 119859854393428)) (node (node (lf 778263) (lf 882786895388770324) (lf 778263) (lf 778263)) (lf 66526426882121) (lf 2105597) (lf 7516782616)) (node (node (lf 102816619602099) (lf 1098986069003108388) (lf 102816619602099) (lf 102816619602099)) (lf 1925315) (lf 3211591) (lf 7516880968))) (node (node (node (lf 9195012228) (lf 13288333382) (lf 9195012228) (lf 9195012228)) (node (lf 11806492703664705568800) (lf 8560235113882099269700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16443662515) (lf 117660831105048)) (node (node (lf 5838921751) (lf 93467615510536) (lf 5838921751) (lf 5838921751)) (lf 102158438020456222141603906) (lf 2056315) (lf 102258473893904)) (node (node (lf 1319069) (lf 108861583835156) (lf 1319069) (lf 1319069)) (lf 121510733439131) (lf 3440913) (lf 85767544700956)) (node (node (lf 31339638464533) (lf 7231952430489609371686) (lf 31339638464533) (lf 31339638464533)) (lf 16443547845) (lf 3359063) (lf 74773166325768))))) (node (node (node (node (node (lf 286725) (lf 9127583752) (lf 286725) (lf 286725)) (node (lf 134702591025331) (lf 8560172046994641551398) (lf 134702591025331) (lf 134702591025331)) (lf 16577798375) (lf 3391835)) (node (node (lf 5033517067) (lf 15838576735) (lf 5033517067) (lf 5033517067)) (node (lf 680003) (lf 8560280149878373056580) (lf 680003) (lf 680003)) (lf 16309182643) (lf 878304192388087836)) (node (node (lf 14429905047) (lf 7231952413996934955016) (lf 14429905047) (lf 14429905047)) (lf 1089990970954113218) (lf 16980599019) (lf 117653515730960)) (node (node (lf 1368227) (lf 7748515297854340235284) (lf 1368227) (lf 1368227)) (lf 1126020867820175514) (lf 3293461) (lf 85769423847452))) (node (node (node (lf 7158066364012550996100) (lf 990868890211549196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135801968418983) (lf 7305793459875714990136) (lf 135801968418983) (lf 135801968418983)) (lf 136355080093924) (lf 3441009)) (node (node (lf 1286285) (lf 972888576562495562) (lf 1286285) (lf 1286285)) (node (lf 98531217821732469624815622) (lf 8117540285406610391122) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1135041812513980596) (lf 1135014320695902262)) (node (node (lf 10537361547) (lf 7305793433487435923464) (lf 10537361547) (lf 10537361547)) (lf 64327672078421) (lf 141304224719085) (lf 136347495497744)) (node (node (lf 7046897701) (lf 882796790993436708) (lf 7046897701) (lf 7046897701)) (lf 2072797) (lf 3260709) (lf 981883680853753908))) (node (node (node (lf 13221666949) (lf 91265840758820) (lf 13221666949) (lf 13221666949)) (node (lf 4362543157) (lf 118760409858116) (lf 4362543157) (lf 4362543157)) (lf 16980484331) (lf 3416479)) (node (node (lf 12013707411) (lf 1099005860212703327) (lf 12013707411) (lf 12013707411)) (lf 12101532535098123534344) (lf 66528306077785) (lf 119859854393416)) (node (node (lf 121506572181645) (lf 9002956938666584981512) (lf 121506572181645) (lf 121506572181645)) (lf 135804116164807) (lf 2056439) (lf 100060390408216)) (node (node (lf 1958059) (lf 14496235556) (lf 1958059) (lf 1958059)) (lf 106994141370981130044981282) (lf 3473729) (lf 5637783616))) (node (node (node (lf 13745036271623) (lf 1044926379995160614) (lf 13745036271623) (lf 13745036271623)) (node (lf 11585104751532957843482) (lf 134155183489116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1990771) (lf 13087146000)) (node (node (lf 99516339626131) (lf 891787497707962376) (lf 99516339626131) (lf 99516339626131)) (lf 1941701) (lf 136905641238713) (lf 117660831318102)) (node (node (lf 1319055) (lf 1098959680723779604) (lf 1319055) (lf 1319055)) (lf 66526426865689) (lf 3219847) (lf 7516880920)) (node (node (lf 8929061901273753084066) (lf 990907372917112868) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7047258149) (lf 3162443) (lf 119854284357704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 945830694914506760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152768102578) (lf 127554758180906) (lf 134152768102578) (lf 134152768102578)) (lf 16040911015) (lf 3277149)) (node (node (lf 13624500363) (lf 972885278027612228) (lf 13624500363) (lf 13624500363)) (node (lf 1728707) (lf 8560199086184591867974) (lf 1728707) (lf 1728707)) (lf 68727329169461) (lf 107212853379100)) (node (node (lf 48929945329673) (lf 8117396129536604045320) (lf 48929945329673) (lf 48929945329673)) (lf 8929206034056095482002) (lf 16846315707) (lf 138546786795536)) (node (node (lf 1368103) (lf 9002893894868871446548) (lf 1368103) (lf 1368103)) (lf 51133398294557) (lf 3424537) (lf 837768492375031860))) (node (node (node (lf 4630585349) (lf 747678908379611156) (lf 4630585349) (lf 4630585349)) (node (lf 1107986675685179542) (lf 8560172056890246201400) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16644907236) (lf 3178869)) (node (node (lf 9346855575561) (lf 990907373118521426) (lf 9346855575561) (lf 9346855575561)) (node (lf 126457193447558) (lf 9003056058540317540434) (lf 126457193447558) (lf 126457193447558)) (lf 8121147447) (lf 963877535123947578)) (node (node (lf 14698111123) (lf 8560172030501967134728) (lf 14698111123) (lf 14698111123)) (lf 64327403610133) (lf 1153060609606910172) (lf 810733698323546136)) (node (node (lf 1333122668064718884) (lf 11945787428) (lf 1333122668064718884) (lf 1333122668064718884)) (lf 778327) (lf 3457321) (lf 100060390490166))) (node (node (node (lf 4764803079) (lf 108858027065380) (lf 4764803079) (lf 4764803079)) (node (lf 8120639541) (lf 134153572876356) (lf 8120639541) (lf 8120639541)) (lf 16980484325) (lf 3441023)) (node (node (lf 14161240211) (lf 666607514057605128) (lf 14161240211) (lf 14161240211)) (lf 12175328513094792527882) (lf 113643749955258445950943320) (lf 13086916686)) (node (node (lf 990878240020267148) (lf 9003056017858387312648) (lf 990878240020267148) (lf 990878240020267148)) (lf 1108004270019068054) (lf 8658067577) (lf 102260219002904)) (node (node (lf 130853293572238) (lf 16375513124) (lf 130853293572238) (lf 130853293572238)) (lf 1876163) (lf 3178821) (lf 5637783624))) (node (node (node (lf 1677860873) (lf 990885382885965866) (lf 1677860873) (lf 1677860873)) (node (lf 137451504287898) (lf 7748524331441874059332) (lf 137451504287898) (lf 137451504287898)) (lf 7986896979) (lf 107214597963800)) (node (node (lf 98966516703378) (lf 1098953083654012936) (lf 98966516703378) (lf 98966516703378)) (lf 1941645) (lf 136904835801273) (lf 1117012567442522202)) (node (node (lf 87971266216078) (lf 101165002326036) (lf 87971266216078) (lf 87971266216078)) (lf 16711885015) (lf 3318163) (lf 810733699665920028)) (node (node (lf 1482805) (lf 1098997064119549988) (lf 1482805) (lf 1482805)) (lf 7852564549) (lf 3293515) (lf 7516880974)))) (node (node (node (node (lf 1335429) (lf 1062924286098661384) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 127555295051826) (lf 1499191) (lf 1499191)) (lf 9076870068535266164902) (lf 3162467)) (node (node (lf 1206973497100812292) (lf 1098986069003329604) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11953940559313576148996) (lf 8560262136579375169606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104664576181) (lf 878304194132918326)) (node (node (lf 84628054252196339615170568) (lf 108860778528776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 48933972369429) (lf 68727732084845) (lf 98960878764048)) (node (node (lf 1035927981061849222) (lf 8560235087493820203028) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1567303803656110108) (lf 3473693) (lf 98961281581108))) (node (node (node (lf 2483200005) (lf 882786897200971796) (lf 2483200005) (lf 2483200005)) (node (lf 3825655861) (lf 9002902921859335503928) (lf 3825655861) (lf 3825655861)) (lf 16040960235) (lf 3424633)) (node (node (lf 1224996691971768328) (lf 1044953867785855064) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 40136939708425) (lf 9003056064037875679324) (lf 40136939708425) (lf 40136939708425)) (lf 16712130775) (lf 13086867520)) (node (node (lf 51129237020685) (lf 7969885227341442498568) (lf 51129237020685) (lf 51129237020685)) (lf 64327135043605) (lf 1007735) (lf 85769423388696)) (node (node (lf 1532075) (lf 882806686598234148) (lf 1532075) (lf 1532075)) (lf 1810593) (lf 3162419) (lf 100063074910262))) (node (node (node (lf 11208302727) (lf 120952655151140) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023577) (lf 127556905664586) (lf 66524816023577) (lf 66524816023577)) (lf 1958123) (lf 107214597963792)) (node (node (lf 29139004497941) (lf 7969660047360073564168) (lf 29139004497941) (lf 29139004497941)) (lf 1053962173196812426) (lf 136905775554777) (lf 136352529055822)) (node (node (lf 270351) (lf 107761535320076) (lf 270351) (lf 270351)) (lf 48934106603593) (lf 8658034753) (lf 5637734424)) (node (node (lf 32439284424723) (lf 990899676335603748) (lf 32439284424723) (lf 32439284424723)) (lf 1892547) (lf 3293509) (lf 138546787237960))) (node (node (node (lf 9195012228) (lf 891813887665029176) (lf 9195012228) (lf 9195012228)) (node (lf 516151) (lf 9002902928456405270596) (lf 516151) (lf 516151)) (lf 16577896691) (lf 13086867480)) (node (node (lf 1237015) (lf 7305658325498614562824) (lf 1237015) (lf 1237015)) (lf 12322920488879339945998) (lf 9187586568371679461560) (lf 1135043458626453624)) (node (node (lf 2214797329) (lf 8117396136133673811988) (lf 2214797329) (lf 2214797329)) (lf 104576584825608357357961242) (lf 3293453) (lf 837755298235498524)) (node (node (lf 29140480991253) (lf 1099008059235991588) (lf 29140480991253) (lf 29140480991253)) (lf 16443580645) (lf 3162451) (lf 136347495825492)))) (node (node (node (node (lf 1335431) (lf 9396019212) (lf 1335431) (lf 1335431)) (node (lf 101717107957927) (lf 120958627840056) (lf 101717107957927) (lf 101717107957927)) (lf 66528037642313) (lf 3244397)) (node (node (lf 10537246859) (lf 1044943972181205062) (lf 10537246859) (lf 10537246859)) (node (lf 47834058006599) (lf 9003056051943247773766) (lf 47834058006599) (lf 47834058006599)) (lf 1135043461982863588) (lf 107214598209590)) (node (node (lf 3959660571) (lf 120955406614536) (lf 3959660571) (lf 3959660571)) (lf 64327135158341) (lf 14020102025499227619436) (lf 4832362512)) (node (node (lf 3825524745) (lf 9003001981259928535060) (lf 3825524745) (lf 3825524745)) (lf 16980353243) (lf 3490079) (lf 1135006070465953844))) (node (node (node (lf 10000343173) (lf 972858889748545556) (lf 10000343173) (lf 10000343173)) (node (lf 35737953558553) (lf 8560262128882793775160) (lf 35737953558553) (lf 35737953558553)) (lf 9224444023324234301610) (lf 3187075)) (node (node (lf 3422740499) (lf 1062970465587028060) (lf 3422740499) (lf 3422740499)) (lf 57730333745221) (lf 16577781975) (lf 13086867528)) (node (node (lf 10478164980977407000588) (lf 8560199052099731406856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 119311441748167) (lf 115457138689183988937637950) (lf 98961684070424)) (node (node (lf 1941645) (lf 13153894436) (lf 1941645) (lf 1941645)) (lf 843877) (lf 3350935) (lf 5637734464))) (node (node (node (lf 13355901063) (lf 882796792805621798) (lf 13355901063) (lf 13355901063)) (node (lf 136351858475188) (lf 120960775323736) (lf 136351858475188) (lf 136351858475188)) (lf 13577380161132323242088) (lf 13086867472)) (node (node (lf 83417800140907063963435012) (lf 801715503818375176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1663117) (lf 141303956283625) (lf 13087146068)) (node (node (lf 778255) (lf 945837291111481364) (lf 778255) (lf 778255)) (lf 48934106505241) (lf 2105593) (lf 136347495497752)) (node (node (lf 100617462112403) (lf 972886377069330468) (lf 100617462112403) (lf 100617462112403)) (lf 1990851) (lf 3227975) (lf 136347495596104))) (node (node (node (lf 1122438) (lf 13556768842) (lf 1122438) (lf 1122438)) (node (lf 1441222253865320480) (lf 9002956971651933814852) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16577880275) (lf 119859854393368)) (node (node (lf 12282159251) (lf 6789203534629336137736) (lf 12282159251) (lf 12282159251)) (lf 102157552558725185994768402) (lf 8389615707) (lf 4295163920)) (node (node (lf 303139) (lf 118757188632596) (lf 303139) (lf 303139)) (lf 120410684874907) (lf 3490065) (lf 85769423749148)) (node (node (lf 64325255864357) (lf 8560118003799113007142) (lf 64325255864357) (lf 64325255864357)) (lf 1892455) (lf 3424599) (lf 747672311309844488))))))
set_option maxRecDepth 524288 in
private def p16256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d456dc55904fd2b462bf85c893fb0fdc21548c98c521192316c5cb0c5916362ca858c8ca3094c13c45918b221722163c29f058d191605a864508c9193e2b585d48c9b16d42d0464b80a601540b746478ada167a29fc1610a7d19162c0862c8c830fbc595463f815202d231cc0d1090e07aa079c011003a03ca31ac58f023118c61408ada81eb0d8407a409b8062026a315c3e915c90dde1d68376847f00bc11f461584e62bf22d8c2810b61184e1408af48c1310d44fe45cd806e2b42169c28505a50a8614182a0854f0a0c153421d84ee0872167c285059d086613b8218831b05fc0c6427d84e609f213dc27304f509e61398278852f0a0414b42fd80722322149c28105250a6e140829a85470a0c15142a585060a92154c28305510a1e14382fc86070a1c18142ff850e0bfa1bcc3ad06f10bde1d882f68b3b17342ce45cb8b9a172a2c0c5cd0b01058630a81608b3318542cc45f38c2a17ca2dfc6150c1115fe30a857e8b2318542c8400f8b7e003a2d5c5bf0b5515e62df85788adb184c2b645778c2615da314c62b0c5116be31585ae8bff18e42ff46238c8e1912303c6470c0d16f632385bc8c2f193430b45718c9a15c22fec64d0bf916ee32685ba8c37188c318460f8c46183a302c6230c09183631a860c8bd718d42f545758c6a15d2301c6410c050f1e31f83c68ac318fc2b045f78c7e17da29fc6510a7d1866327853e8c2f192c29f43c78c2e0f1a2d0c61b078d167e30c83c682c3167c0b0459d8b4205822cdc59d02c115c62cd8160801f15c4007456d8ada003a2b4c569001d15962b2800e8ac31584007426584ea0992133c27504cd0cee1d7833a867b0ebc19e42f987620be2166c28505990b4614282d085970a141654301850e0c02465c32d11950a76144829c96330a3c58c4af3882a2bca57bc48715ed2b7e1f68ade95c301645704aeb84ea2baa598c3f915910b5e14682d68477062411d4307851e0c1a0cbc187032d07960c481e483d306240f4430f851e0c3a184c28f061107b60c481ec83cf06240f341eb831207aa158c28b05610abe14582ae85570a2c15542ad85160ab2186c28f061913ee0c484fa8447061c1114b2f87ee12822c7c6390b1d16b631c85ac8b7318e42dc4b2d836e09aa595c4930532175c3194b1b81762c6a056c5870c6502ae05680ab004d0a66140829896172cac1298b0a96571d4412187ae86170a3c1854b2982ea047c09d4b27864629ea592c337064629f2591c3f508550dde091850305f60dda14ec041053918de31c8636884f102c2134b2191a2233409b891e963f015c5844b1d933e2a241908aac96370a0401c80e316060a62185c487061529764c28a5d0642293a185c0d106151c9e3af806f0e4d16d62df85b49633032418640778032008403b4b17803a01da58ac413081e1532589c317064224aa588c28f01920c2a587c50b04dd2c36147830a96171d1c11e8750961300fc03e4a97851610241574a838252053222cc45908ae0f8214ac28105291e363c68a83057a29c23c6c2c3056e2a5a11fc2c307ca0a6211ac235161208fc3c582570f1908fe11f82450f292c2611a87430e72090439d4b078a8e150427c4b05806a16c61f5829a836b0fac21982810306020c01a81b50b620a6a2ebc6130bad161e3098586960717642c4c5bf0b1125364a1894d063e24b2580c3d307aa144a251c41509452bfe2a48547032608c40b681ce95fb154c13e41b387da10cc0c1808315be06cc57dcacd0b452be6578855b0a99136e26d84ed0a9927f604381b28b6f18fc2db49a793fa06940cf89a693fb27f40cd89b695ef0344187421b84ee086a57ac02f052d2bce10f84a28b2b191c2ca4af18a0e14141f044a3830e128a577c3f709ce109a576c509074a14ba575c50302460992574c5110a9913ee24380d103d1054623b83e1096a12920a7c14f02c6054227bc4fb0a8613da573c61f0b492b9628d844495c7158c2e74ae1879e0f241574adf82fe00cc0c64add8862110a56dc297088a2b562e9861f8c6a187a2d8cad50b612b6601e807895af130c083822c8bcf179c56ac63f0b9d2b4e00d801300f12b461f8820303192b3e2618107069d16162d386230b0918ee26a84df0a99026e09b809a81eb03ec256811901df134c2c886150c75020607a801501dd01fe040801100fd088e205822300ba065a0edc53301d5001e2188444800b001c00281da8a670314061816e8a6314c42a08532958706241048ac283b711b40ed45e38c26178a312c53f08ca192c32686248bb718fc2f345638ac6176a566c63f0b6117ee0038003086606ca2b5c56b0bf5177606480ec8047008c07645678ace1772565c5eb0c6a17e2564c28905392b1e2228ac58bce18fc30e47b18aa211922f7c0c701e515be2b785ee8e97032407944a9820204140134103820603fc01344a380c2065a13fc27304fd08ee10280c703d108e625483cd094508d611a823904a208ec3a24239846a1ec411c8754846b092c11a82490e952b0e063847d03d12b060b2816902992afe0b3816b02992aee1988319147924de15a82c3057e24da4a8c9511576273c55ec1f114312aee0fa81ff135d25464da8a1103f22892467c04301e5232e189832513292326140832d052900b646588c9005200b44a848c99196233c01988c8919700ac01880371195) (ReplayFast.packedGroup 6 0x3640bc83930c2a17142e4858f0b3204520adc187031208aa08ac15b02292ffe2a7848b09a12ff602180ec820b0d3c1a58105055d2fee147828b06952fe64f082b713b12a3e254835094db11ec252493392662a3c1618a6c8a3f122c290438787460e1a080c35102020d2a246c6370c46123428f4b39874a2ce2495c1dd15ad1e1e0838230867703f419d477392561e1c3b9492b81ae03643d4478781b61e1a28fc51f0a6e134222fc41f08bd1fde49587e906ca1fda495c36906ce1f72080c101061904be1c38383025e2c3209cc171027204523c6c78d1255274616182bd13a1134e257824509a5145e28b86168807100c154412d826204b41864607820e08ba0aac36f09f1054e0ba86148283181c2e1413f89de10b208dc13f02a6050208bc11b02aa045a0adc15b02752fde101833717351d9602e819686bb0d741b18764929f010403c40ef895e03bc3a1493782f2172e13e85cb09a524ae4a48937125524f649e894f056a24c24f1c071129926e625780f90a7d17964db89b911c10cf647782b713c50b1e14f82c7067a17f42f249b9856e26e222fc55508bd2fd602c8a9688bf12bc22f84d30c4f18dc313464188da190204cc0e500160262318c3eb0c610c0601a8300976300d45d8474382ee1d0a5cdc3f3173517360bf85cc97e700d414d4bf187d6001a328c1770ca12f4e1f98bd2967705d459d47a382fa1e8a582c281160908fe140823e8c13060c304456f87ca15ba5f7c3f306662e6a5f6c05916111636261858c97d70fdc272842697d31014203854c97cf11f410384a497cb06dc2db4be387ae0f3c2124be180be0ab23bcc40d055d1db602d816e83d72d540f5467d82f2045233dc67b0cfa0f82314c17502f605e437c45f98c1a17e22f9c5f30c521e4c06b87528c53037406c873a8be71cc43b680db0ef10be622a80a90b92171c2bf85f30c520be405a4b9b80762e6a5efc20703d1128623e84a0976f0dd45db8b9695f705fc2e68afb0c11178e2f185a897bb015c56c4bdb843e07a400e8bb497b3082c0a3808097af08145eac0c701e3010c0784bd380760a5a5e8c04515912f3e140833117322b545824b3d85362cf404c459d807e2c5c078456f8586184a180c2bf052d0bde2ce82f6801b0dd41428b970bda15bc2b5859f001a0c025e6c0c703d52e9e1ba8ba6979711f4063820903d52f2610f8ac2975f0fcc5d7461996f62cf42d844cf899e18dc30c443d87fa0f6e0238ac8861f0f6c187408f811e10f416b4bc79696147a5e2c47d094d180e177852e8ba30db430185d08c8f02f423586469787156422a817b1783232413e4bbf8ab209ea464c8c90b8d2ef65a585209777087c12e4bb981920c2257bc28f15ed18ce02c82ac8c5f15741d58b708b6f14440988270800b0fbc31786330b6e175c0028298888710c41f58442966701845994b97810a2e5a5dbc3c5060103d612c80f4812f021404b438982560e22167c085059d0a9620082bd009e0a92167c431059d2ed610f819695730ecc55c4bb3843e07a25d8c2b3052d2db62618b6c975f00ec0c64ac7810a10c456382ce96d308245b44bad8c9e0a6a5d5c03b07e60a6a5d4cb3b0ae2170209ec17502792e9e060847506012e961fd84a697372e6c0c644458866111231ec4e90471172e2e5863c9747155c268863d0b9609f25d0c55704f92e7e1ea83cd0855110e14d8ad508852e762778260807b00f45c14b9b8b52175c14d4b99886618aa5cbc37505a12b9e5738442972b11ec5864b93818e07b25c8c011003a03c25c7c083012d2e360f7825c8acb159c2b24b8b8f2a04ea5c4c3f708512e1e20082a0970b021404c4b8380b201e25c0c47b093d2dfe068848703d915d60238b3081c715d404b40ad81c602b42494b7d88fa079a5bdc083013115d62ba85a4854f0af4200804f054d2de619f8b10853b0ff414e45a7831a124c30d85a696ef0fe414e4b1988f62c625b7c36116dd2d562428b5496eb157c27a4b738abe2dc2568cad104f92dc60be83bc843b12c407e821c96df03ec256833a83bf0fcc14c41038206009c0ef822c8b2f18a42cb4b6d820e0d4a065c0cf019605ba5b5c12904e11d0e03887428b7b011c078426784ce16f42e143798a060de2587c129161d2da623e84a4885f0eac0be8a82885b10b41e4842e96cf06dc1384b6580e204625b1c0a71505074e0e98aea96c3074c132458d820e0d421c2c28f051a0e1209cc58d027116762ce85f48b37163c2cd4b5f812e2cf62bc85d881ab035459e4b5d94c625fc19b8a468f5b163c2e2827c8f4704ac1d0814c87970f2c1ed84a48f3b0fdc252413d84fe04f43cac5990b91049e21f8298824b049409380268e8703e408c471b8f5a1c6c2ac87948e371c6c3ce81770e851e7638d87a301521eb422a879d0c8b108c039864496b7150c2a3852e96b303240784b57897615325aac4810a992d4e01a809896a314241cf852e969f114c285855d169b0e9c2974b4b8c46170a5a4c07101692d1e06981128afb163c2be443f8b5617620dcc1b9087d2d1613e8b438b2204625a0c103045d2cfe2888388967b047409d42f981520be415e846488c718b4231437982460de259dc55304fd2ce60958386966f115417b4b3580e602d2599c415056119262df864896570fb456f8ae708892bf60988511070d2bd62a5835095cb)) (q (ReplayFast.packedGroup 6 0x2a9e5538a81063e2ac232ac66d00420a2400c865500f201c44a18c6b125a0c8446c4c6b863a0c64469494385120a3c46a8943066624a21c2c12b070931a6144828b150e24b415e8a7298cf0a2c14780f901f6319634f8b6d0db5318e241830683bb07741314c61811a0b5a21bc4370872153262fc3fb08f6129a3a0c45108960f8239bc7730e6e03743a049e593aa27941908960951711ec18649f58a96151427c49db951627d44ed83e313b12d765ae8c5f12f60cac4c24c5f865a0cbc52742b1882212dc1584c5d896e0d3a61ec039052d308e0db81ce95db2b8c5e9478789861e1a572c47f06192b1661e85e0953f102c214496d83f2080c4b64a19930a07dc50c4a9194ce0cdc5244603958a0b4222fc24506d2117a0abc33117e502de0f78b9a815b11ac05e80ac816702cc0ab80b6885f142c2ae8603085d099e572811f04cd28e629b8264874b0f241ea84a685c704ac54f83a515da0b8c0a64a2b897213e247dcc2311f5045e08b87ad82f21eb24baca2b14720c844ba4a71952229c25afc3f91533102421549fd89ca27f20c1c18301061582309cb5f0c2512362a9824b0c2a171424685c295232a6418f8a9098b704ac0be83a1029531661c68376974310241554b4b8c1a0e5a41ac88310f60ccc41a426f8a422d2c5d04131826214441374c5787ee127a25dc895053a205a082c30509760412077c24501dd1e563ca827c807f00fc2ee4b3f82622cfa62ac3b1075a1fb2011c0130045000e1d883ad0005314e19888b498a330ec09b85ed0c1e0e5a627c0351876179c14b4c31987e30c46214c4d896e13c2625c01d01d931265bc88b2891f2b1c2478ade8007177c2b185eb0b9e0b34001829698770ec41d68c3a98870eb46214c47875a0ebc23582868bf30eb41d7846b0636311c2fc8286988f0eb428d831b0729311600e8b0c9887146c1ca4c418c0a178261fc3b1075a10c41654b8787620ebc5c34c3d8c0a0db261dc0850599193e3278c36987304dc1cb4c37875a0ebc05e82fe986b0b34618c5db0c1530be02782a285a310c4168464d830619325fcc4b90a9903be1b480ee81eb05dc03780f489a70da4269406180c230c24e8cc2f13a22fe2619c73d00de1c5a618c415055d30be47688e5056a239a37dc07500e61bea2d3c4bf06a10fc61f885a696df01bc399447f890611fc2a64b3589761534241835293cf0c6c4e94595863e279a23cc40b032d11de23c84770a99147627f838d0a3909e60bd8b34827704ec2ca85c304f12b4625a84b307c1113e224844e8c4f05ec56844658c4e1192568cad1016917fe07d84ad0aae09f42e2858f0bfe18dc33e8b6f064613425b2c17716c916462c88c10808b0114598410187920f340828101061a007415744638fba1f3c23187be985b0aac6048c2b8822153260acbe9084928de60a8a369853108c5e14c2787922b2202dc05b05592abe0bd827e954b05ec2ac82f904fd16165528ab706ea2aba232c55508c9037e2c280de934326845464c0187b23002231c45508c530963e787df0e461f743df842117853086229853088c71564231827a983f1ea43c9871917861e82605c337024d0c061f2830097630fac5d849f587e627d259cc147183d1c460bb8710953f142459c46078986181a17bc3b105ed06c60d885ad0b89282e08c859104f127c614d83950c1b18342e949a1955e0c844d049a9935230844b349a9863e0cdc4af48eb91d626a40d4819b141526ae4d58c10935b27ec482819b1369193621a864d0c111fd660587f4935718b4230494785860adc54f48f986620c644a348eb91f223ac0ce894a935327c40d189aa92c7279c4b1832313e5049e5d783f30076049a4d1c04d009e26a247dc97112f20c7c4b9443f975e10fc5e94641805e190246ec215043e084a0d0c9a311e223b446e81a111c123c647881a7033223ea478c8f11221268e4d181ab033e06944d649a393fe268c0d189bc93ff06a40cd89fe93eb0fac1f289f495170f9c1f683f3151523c60ce88f09847308c19b83211479308e51883231451236e61188d311aa0c7c46d4c2398460cdc1908946984724c4191892898430c844f44c1f80861772501c5cf0bb60b42464c8c91242238c0ce88f2919323244e581a3134923260cd81a914051f964e9895d06462772294c3f508510d86243852886bb0d741b045498a921514297476b8ab223245724465883e11921b0c76b06c21f7c1ad87e49827265418f898a8d33304c12b8698983b031c07644618ab2118260dc10f12dd30660db8b6a982f07b41094ab987f612823a1c3690e850b1e038841f095a03ec1634ab595722ad2201c45308051c460bc81710e2128464b78a1103ee26d2227c44f07c114a6068830c873f0e7c2944c1592260adc5184c0398060d4a201c5490a8a2d32028c0510805304e34c82410cdd30462ac827c981f11f40f445cb8aae172a49bc557126d303605d85609817302c15f82c51229302e52582c112411fd65308a47058624721b0c36706c21f623b5c7570eb20d643af435d86ba0d7c1b483650fe90d761ae876906ae1daa604c40d05551ed607d80f90f692a3e5fd8a8e980f155c2ac87e8980b2a2455b82b51539022e20f894b15360adc5434089811602240b74c0380b60aba3bac0d701b61dd234cc673048a1a62202c4050851300600f82ae822b) (ReplayFast.packedGroup 6 0xd5c1ef83cf093e0bdc245838d058e0bac55a42c784ea0bdc1c68519072609dc245854f06d20ec41ef83cf093e03bc1ab8be309a60a3416386ed08aa107c46284ce851b0a341478b3f070a1a1a13ac2f704ee122c13a84ff07be0f3c24f80ef06ae008414480190516134c5f18079180a0ecc32a427586ae0f7c1e7849f05ee09dc24583dd048a0da41c482f50a9e0ec4077828b051a0a3c29086430c2e12ac25684af04ea2cfc163812316da2fec232c277051a0a3c1d98be30cde16121eec8bb076623021c4c35705120a2c1478a7107662a721c1c28b051e2db41b843698d7e0bdc1ef83cf093e03bc13b8357051a0a3c36a8be30db21aac20f848b167e2acc36983b30b090bde36786e3051e0a3407786ad167e1b7427f82770a9e0da4147828d01de1ab459f86dd075a0bdc13b86df0c4a1b0a1b4c273016909161ab828d048a2a8a120c4af0482134213ac28b051e1abc5b6869684df292418f8a58848b0ecc55040ef85160a3c0918b6d01de19e40b0c59b0d8503be077828b051e048c5b6838504ee091405a85010d3205840bd81790ca50586245854f06ae09f413785c5071a18dc1638bfe81df03bc144824504ee0584347848b07be0f3c24f828f13122972122c28b051e09145b68122848b03bc0b08693070a03bc35381610d2609dc37883830cf602d436c8241048a170413e81790d0909161d6824504ea185c22a86f4848b0a3414784fd0a060e24378416184ee03bc0b08369048a0e0e2aa86f486d30a3414784fd0a061bc41ce8382848b03bc0b086d901de058437a80ef02c219ac1d8827701de058433d827508aa047c0b980a90a7e1ae43424161848a19e4122811f04ea319c0b88277016a1b3c54d83b10b922a4c0b0424584ee04d41ef83cf01de127c012828900320a3c24580ed14b903be63580ef02470d5c010801906e21ba2077c27506d2140c0778be3074e048c1d6827705160a3c5b683dd08ca09142cdc2770cc21b7c339869e88cb1b2432e869b0aaa1154054865a848b008400c807904ea1194054817700e2197c35180f9048a166c3a1465f85120a2c147841f011624bc18c894487bb0eb413b868107ba19d42aa862588aa107c31240ef8cca09dc346865f0c5e0dc433b86bf0daa0ce42aa841f01de1a72332c36904ee0084144828b0d9e0e3c1d386d517c61afc20f808b150e2c244c942f784ee0a2c14782f686d309dc37685550dba0a2c14783a70cca2f8c36386d3083e1ad414f86e516da1a84077867e86770bec19d42f7895a12bc63242c785160a3c25684af06d109de37083df079e1b2c5f18277093e1bdc17b86ef070a1a441c982c7004a0a2400c828b180a03b44ce42f784ee1bdc1ef83cf093e2f8c36586e100420a24145828f071a1a0c1638c05133a2c244f1866884ef1b5c13b82c787661b6a13bcc6b17c61b2c37986bd00420064145828f04ee01e43528b6d058d09de34186cb00420a2400c828b0cd201e40388277125a24e415a894a84ef19a40bb80a901f209dc63586ef075a1b841ab838f0d2210bc359812305ee15c41ba858b168e250a374c0790ca919ee145828f095a2862337c69b083e1a8a1eec3df079e0f741eb828b051e12b4257867b16da19ba368c24d04b21c6a331c67701f61b42163c28905160a3c4998663053e0b1c374893f00e2199c49a8668927f0a24145828f0d061a0449ac41f01160dd454a46e985160a3c49c837512690b1e1ab86650dda19fc16386ee8cc70f7c1e783dd05120f5c145828f0cf61ba433186e70dca01c420f8c6d011524ce1ef83cf07ba0f5c1468933053e19ec37486630dce01c420f893e92670a24145828d12652a6e12b81528caf0a3414786568d3b0a2c147869d16da1b4235cc28b051e03ec07c86b8943312bc35c46db86ae01da2c0c0a7029d0da63728b6d0d410d9e2af83bc86c70c5c53d435b8622261a1abc35706aa0d6c2c086da86b70d6c1b4867886b70d6c50c86e886b70d9c1b1435786ae0d6c1af86c294332a6c50c867895370d542c08a1906d12a4e054866086d31b0c1b486e094330d542c08a1906ce0d943654a1986aa1604341836386c619d236dc6db07be0f3c1ee83d70cf60d9436243578cf20d5c33a4a0397162aba4dcc4ff0aa614824c4c025003203b21f9c03b07e62eb45d3496d897208aa375ca53056a2982181c3af075a0c0a366ca79063a262203bc0770cab0f3c14483d705161954214878c8cab247432a865c8d7b115436b46bb8a8e150427a44358ab2197c329845502f22f02043c087086a280a35cc6a716da1baa35bc96d1431195e33f8b3f0ce1134e146828f0d522cfc36344658cce197420f865f08aa0a2c14786b5053e198c5b686570cba107c2aa865308ca134a35ac28905160a3c54d8a7506322a52345c6cd0ce7155421080ee8cb705dc4dc465580de19d22fac68f0caa1a2a2c0c4b717f5154652d8a650632292a1c2c3a107090e8e25b836f17f502d635b86bb08aa196c05480b50d7a154433986450d6902d6146828f016a0e8c35c40b580ee196c54986bb0d6e02a46378b370bea160405a867382ee19ca637c6bb079e0f5c14783a70d6a10a4211894b18db0dd44a24c6b851a0a3c1d1c50907460e0a549c65b00de19ca4cec289051e264c53d83231315264e145828f133a0ad454983211325267655583211339))) (q (q (ReplayFast.packedGroup 6 0x2412316c8d112d2066c4ad427b8aae09ea313c9bb147e06a448645fd8bfa1d4412a875e8b4f272448f81a914c90da63ab87bf0f6603e41b44533966a169c1c1424f8da214cc123824f0ea914ce299871a808301045c144bf897e105a299c25904aa1cea0eec22f03ba08c2056c53317f900ae01580ac8c4b0cac32045fd84b2094c3e1434580be0d140b745f593da06ac4744545897a08c227ac54b0a8a13d22e3c4090b4d166e22684470979163e3b987370ecd162e25e854c8b0f2c540cb4585866612a22a7c4a9066e2c7221cc4390a1e0e0a29fcb57097e0e0a296c2c3057a29bc53b831b14e511fe23f80cb161914ae2958333066a28c2295ca2d066e2902260c33112ed0f661ec82ae897b130425e8382899b1364271854c899723a44f682c313a908ee5aa823a899314ac2648a6b09962982264c4c9099a298a279c4f314960ae452144f385660afc52a43d187a213ca281c0770a06290a295ca251442131c50e4521866229aa28fc90518362872113cb55044e10dc1c1451d8ab614aa28cc51b139d140e52a82c3122d13fe512820312dd0d161a282ac89c3272c16188e2884b08044e740998062161c2bb8098880f022c11784070849025e019809689af31041b544d38c0a0daa268cb8f030615ca1c0cb5503d109f61c0854c836306c413e40e3810a038a267c63915fa2bda258c91d056e294a1bec5b706c107ee35b81fb12b50dee037817704a62d0c1474347868e0dec1be854d00be1de2257c55d074e0ef2055c3a30156073a243c0d1090e2eca256c3290e6912ae0a1816e895312a425589990662261a255c3190636263a254cc13133d124e1018c0a88db153c28f446582ea1e5459441db8286076a230c05f055d117e2af836f18990e56307839481c72b7c01980e288b30f541e68428889f070c0e040e58176039221ac3d509490c3e2ed85f7176d0b5e12682470ea10a5618782d681cb00e40728b03052910be1f280390535107e0088c4a881b13bc13143f387522dca00fc2550842007a056c201021a02b2043c08717a50fc625b84f487c3266c465898a87bf0fdc253405f80be1db20fdc9cf03f626ba1eec04716b10f662068c2a803300643a043d78032113a092c01902490f4600c8ad0879f00645a041038032040a1d1c01908b10e2600c8af882a300640a8438780322bc21c2c0190951009e00c8026870700641f0421b8b8a17042dc85bb043503b623680ec86d305e450543578aa62aba05ac32701690cee18c83f2820b0f540824279815209e217cc2f911e10c56284838682af0fbc0ab40ab8032005c055431184ae24da17cc1a513fd0bde2ae8b5085eb171c13e42c7806a2dea03dc0a90c4d007e230862d177d005e1e883d90852005c00f807b030e2322147c17b18210a363c383708517029c3d14289814e070210dca39043509de50289cf0336249213ac33f166500162368005092509ce26b84e10a9909161998321147505862a5854509e1052e25a84168233154c5de827a81db07e41f840b586560c5453d4079864e0c941888a7e80ef01dc48a82bd149501de15b82b51241006600c80b50ab201dc03c865d0d7e02a40b0862680f302d400c807700f2108c21a407986ae01e41d18019016a156403b817b1822171417c858f0cc62d9433b402587de0a62010c2bd144d006633382730d460d5c00c802100f619540b0827307ae065c03c824501da02d40a5802481db0d5c00c802100f6195403c84e9016a00961ab8019004201ec03b8079004a0a24147817b074619d436286c30f6a046425888db0b1603b42fe838506761b1a122c3570032008403d865502c209cc1eb819700f20a24145824509d213bc49e827704ea24ec47b819d11cd09de1ab865500f213bc144892f11ea0674472427582c20a3c15a8945063e1b7a122c1610032008403d83d700ee0f3c144828b120e242415a8429122105860b082450ce909ce05a828b051e2db403b83570d0205e437386c901f601d4505416180ea01bc32e412392120ad4488407d856e0b0c51a407784e6048c1ab80770cf2058400c802100fa0f3c14483d7051e10a43408423076624bc4a28319129509ce0918161048b01cc3294161824619d20a5c4e50341048e12980b481df09cc0908ba8811712e41174079848a03bc0128021079e006404586790ce2195c0a583a701da19b45f1838f00f219d44c98c68811709141d3824501de022c5a786a88117048c010801900f20584145828f16da09146358277004a0f3c5f1859b051a052c076827501b2022c3768667071e01c446c408b85120a2c20f808b06322632146c0ef04ee1ac4146865882c309140778277004200641d38be300f2058421786ad0d521ac432c8671051b01c432f41618246008400c824500f22f8c1d3828b051e2db40778277004a0a24076827502c219e432b86810cea0e3c0454275804a006407685f482c303bc0b0828905160a3c4a180d91322261c4ca82b7071e134a0a5c50b0aba0eac587817d025214b45b4814a848b091413b828b051e048c5b686850dea1a9c345866a848b0bdc077827507260a3412282c706d203bc13b828b051e1bb4091845516da195c350845f09a5091613b83690762153c27f835707be0f3c24f82f709160e341ee82c70a3a190c1c4824505ea185c25784ab15620e0c23244ab84ee) (ReplayFast.packedGroup 6 0xdbc5dc835500fe128c281806b0a1a19fc333401f84c60984074812506e206443c34019837a007c00c802d87ea10b42af83bd02ce1014214840b039d006600f8247003e01fc036802d002e157c27884b3096a0062036c213003e06f420f806d0abe19a40b083bd0b0e059c0e7406d803e02d403f82330fea309200fc13f003e01fc03681538d16097209cc36f055901b603f801f06aa02d4016825b00fe01ac2818af3119101ae3d987dd0f7e1d5c1bd8722805b08143468260803f0d5405a807f037e11041198453003e020401681fb0f261ea43b887ab164219dc0ba81a9135614ec29c85cb0c2a1c6c07684ef142d007e09f8213083e114c05a807f037a007c2db813906de01b403585a6827306f400f826d04d605a42a3812d03c6005c13081dd06e20d4c20a801880d71f843be83910fb5007e109841f01a6114c1aa80b500fe08cc00f825b06de01ac036c2ad0a0501ae3d983690fc21f743df87bb0d821d5c3be80f902a6047c280826700de01ac036821b03ae04e200fc0b500fe098400f859484df295c50b8a4b0676272a00fc35508820dc400f833f0a05007e3ef87dd0f7e1d5c210801f0a760c4205ac07f037a09bc1be830480f301e405a437d86fa1a0c343437d840a0df446e813f119109be229807f04de10340408b5c881b02040fd840d0952098c26e836f04ba1a3c241850304ea2f8411844838f3e0e4c3b7426f84de0c16299848284df084c20f81ef00fe09bc182867906de13bc5dc8667055a19fc25b852d06621a4233fc67f0d2206a44f389dc8cff10fc33f469194fa0c6c54646818e8e01bc38e46798426098409f86910aa10c161378213083e01fc1828261173a0dbc33c8b110aa31544333467987aa065c464430584b60c142cac59506e115462a881a90d0116563c3806116d914862908a4a84df084c03f867904de09845ce836f177214364a6859503521432137c67904261a44137459593e616544eb469181920c243c381cb07722b9233cc213083e01fc33c8261173a0dbc34883d5162209ba348c19711d519e6182826e8a1b2adc543831f155509be1378a66860b06f400b83050a1a2bfc00c430584b60dc400b8787060a00641dc8b148ccf23e4494831b126101e603c8667066219e2333c0790cce2a12268c75700de1c8a0ebc1d709a114ce2998325064e293a299ca630662291a1a8c4a306a2150c299412d8b6e0d8409640b5954e02d454483131559120e52f8a6706562922096c26d04d6120c096468f952226020f0c205177502ae0f181e101551a3646e88c886f703e41bd411780de045a345c21f11910df6102837d09511a1e04084a88d071a0c1b04685829e2a0c5e646838b6e18e2340c9bf0cff0cc418c89e88cf70d845f286388a7f151c2a5853e8cf30c6c53c437d86fa2dfa33bc9c912b604dc4a9465786c2195c186452b93422c944cb831f131912de49e894714ee0af454642b1881227f20f5c0c703d5055625b815484971da43a9824b0e7d048e23e896c80fb0ab415881548043008403e812288772c3447d426984d210ea260c52b12e213044bc4021945e00844834675945e241c0d489b68ce7028c04e83ce8ce325b411b465f87da2b9c0c6425584aa094c32f42558dfe0954386466f936207d44ee41f183e207fc0fa88de83e3240c0f888ee8cc7284c4db81f91461189e1078b93042912c62588a468beb0ff45e8443b8876144a208c061082113fe16289268197032c0b744d387f2109a208c60705562f84208822e86c7189c2fa81a706c512f647482bd13bd0e2625e822a84872bf41b0423d8baa131c2694237846e090c39d823d0e71090e12982430f150d3626f84d507110d2e56784a306960d34209876487bf24140cd89fa87130e2423b83de87c30fdc54f40cd819a09c21b1c1a51291039627f89b48133039421f8098829712e40a5435b91960d8c194835a86c7232c1b183e08b67198c4f2843f0d99052e1d1814a8b17072c11840e394ae256407189ca8b0b26a43f2414b82960e222aac95b065a26fa072c953135e256c4df80e513910266522897b149228344ab8609026e02642d9454f8a4e148c2c540f58aaa03d2254c54f09520cd42c2427d8abe157411c424d8abe28aa123c26304ba157c25c84f081cb04dc072414b8326052a065c27d019508de1268247046e1d1232ec7570f32035c3be42d785ae19743c8458797f2161a299caf50a6519b625c81028cd72e7c62b46698a8e1504278466786322aa2332ca47087e271a331ca81087e27aa191c015162d00ae191802a81df05d4077435982f20d6230cc3ed088909062ab82408a1f00d430c41e38a1e078a330c47d17bd077e01d81de8c9b005c1c1413b84a604ea309c173140517fe017861281df0eb4077435986b217fa0adc2850c99040e0ad81028cbf096439045af8b5e25c418b8a288b5f0c4c196897285eb16bc17a465d84a61cf22c2c31d0b0a29fa114c229045e062425e43cf82b60f3a128c2510f99196e12582490ed119665168a33056e243a0f1c1e304d918562a98bc70c29153e58e854f164e12a2065c0cb15c914fe29f854c891b05e4246465788f6084a073c0e701d2009a07dc0fb16891956471843f1229067e32a81a5033e269232ac8e3033223ca320c6410ca7190c4e581a51241190e0d381ab11c5190651089b50352)) (q (ReplayFast.packedGroup 6 0x4ce3c68133057e120a099c13305760ae4497413389fe29d2097c05f055901ae25a8528802712c4009806b0213139c216406b8aba0e9c258801304d2005c035810909ca0dc456b8607098611f4205839e82130e9c2ae83bd02ca2a7c203406b80d612c4009807d89ca10b2035c2e3074e12c400982e9087a2d3c5bb806b16fa08dc1828a110a3e1cba035c49b0859004e174807d08a60e9c2ae852f0a0e0bdc20184b1092e2d3c134801705c607040e28ac9002600540998a8b0386136c20a810900d60ef2084c3bb068901f62588269094a2f445648163062a0b6400b815102aa00540098011092a2d3c22982e3074e157409783bb026601f40dc83a302960e0c0848417038207340b74315894a058c22983a70aba2d6c27c4163896212941348ac9002a125400b83a70aba13a41de82d902c6059418a8a8b18ba10540a5825c894b12c4134855d080611dc25244db96b6105c1cf44b1874e13c2226c2e3010109965758265023e1e12209c7170f2e1e445e1879a84d311341d383fd0a61039e0a180e7028a017a11dc16d180508860bb8b48838f079c28583a30a99040e2098102826312c40e384ed040a136c0f5850b040a031c110823b03d604c413444b1840a098a24ec497093a0e0a1fdc3fb030e11f455c83830a46149c58a44a1897a12821e5c32b065a26121a1c4b106860aec15989148687290c160891680af015c4c183cb12f60d0c5bb88d08687019402b8983079625ec1d5862c80af10641a1895b079625ec0ce805712d10f2e2a7895b00ca0d0c2b284090b0a25fc160819b12d215445798aef0795161609f85508acb01944be82b7034a18b44b7813f08160a445778b5d0796049c10f8b8c87970a445ae83ca8aa306944b7454f80fe23422a5c1770b222d921b4c7ad0cf905ce0b9871106d114fe19f8b94886f299409b895883ab2dbc389418383aa060a1cfc383070e10dc297434d8aba0e7a110c54b044106261fb834c815706240554351830e0d4203eca9700f914ee1d38c208a7310442c6439f8a120e7a299c0470e9505ce0b8817302ea1bfa296c9630a5a259c18e89e88a5b0c6c19a895e8a5707bc1314457809e159415340cf84160204171863c80b7016c067428d88ae0a34520445788ae28ec18f8a2c88af2aec18d8a288373115c0dc41518a86151c2a581508957289450f851b14450c8e01a8b3c83bb0fec0ee405586462b645fe805380aa014c0be84aa832b06544f24517922607e447f4381898a10b2110c54304420e02289cb0713ea161a286c3d507a612bc1de839d0a250f2e0fd812684af0cfc5d04251881614a20edc0f300a600440ed81450c9505462a68273079605420dcc5070371022e25c86731582022a125c24b04ae196c12842578e36095c3c944dd8376073a1d5c3f9153d0b8e1d5858109ba0b7426e862f077615741d582e30a5e0b7c2838c61029913ce306829a89bb0eac22980a709b913c6173853089bb14c421e82f2897f28144d281f913f112f61e683c917b5065625e832d032912f64e9831712b9093e338824e896f0c645d544b389ca19aa242c33f097d120e16082b3127511261be844911d9118e28d87e088930aec4f0426996aa09a42a640fd8f6a1d6407e874688732e7c3ce44358b5e25d2212c2c1057e23b220ac2ad05560044613440f92d628241908a0684d7005c135440d945a09144bb43d7879210d2097c509025d0dfe01089d103fe12da14ac8e5058a2762067cb331812073a046c0cf011a0dfc14a437d897a0b1415c88e686f7116c28b413195d2088409842d585aa0e0a0bdc17902f61c121b4c6290e610d6e18e8a2886b328c40fc8a12832b0c4c4af4103832a040a1a1c8d1130606a44ad434182d62d9a183c467060d0cee12d866c8623095c1ac41558abe055209dc1750275089e0c4822683b7058c0ed400587de0012066c1e9019a079a182c96f143e04dc4aa428d957628c2138c3a9029d0126052804884df14ac2c281a911b503960728267084a256a136c9b5024e286a135c43904e1099e0fe81ff13090066173801884bf00540238c168487090c31c405780ae253a123c4f30dd6291a10dcbb307aa2ed20f1c28d04bd032e1a1834101950786030850283bb148c2938c1483af04dc4c1416182fa0ea45b14125813a028c01340998132272a05ac26f14b502664e384c7139d01b6500819b122901ae0b2806a80330064036809908a62e94175847d09d2136427183bd02ca09742c584768133006403684e909ce01fc0de81bf03de081c10582eb05ba1fd404c86650caa15542d381a90652260a036c0b5085a01fc03687f4816b006405a80e988a608e205ac0190466082c03681ef07f6114c5c082eb184a0d6c2d9406d802e006413083fb17ce0dc43c3806107f61e1c5b6847b17020f5c224840f0a9d01ae29f834e80c723d40ce892e80330bac00c402d890a2daa00fc50918c500660de801f005a091c00c801f16e2150c5b981bf02fa0534560814f002e0814074812504c20644118401f827e06fc00c814f00fe007c0f088c8803f06fc00c814f02fa053456087a300fe005c2208233003e13741b78bb900c609741188b330a06169c2a8846280c70dbc2af8453003206fc0be814d15062afc56087a3029e01fc00b80e9024a01ac0318c2d16020aaa035c25b03de06fc00c814f0f46) (ReplayFast.packedGroup 6 0xca428a84b310a90e8618e8c36812f0ec416785db0c3a17c42bc853d02b2057c29a83ed012e191456e4149874204ac0be8148833b21ec0ce82e5029e207c172840707de04dc441440785ca0b6417383b11082211441d83ef05720e4c41683ed158d076e19481da87df0ec43bd439f8352213a0cec39f033906e61d883af03720a8c404804b16110e7e1cf83ef00fe20221f7c39f004a21340d2819b10ea217c2058aee833b0e7c1f78893109a067458f885e87df101c1cfc43d00490c0e5c381b910290a6e28a823884d310245c48024818311d4060830284430afc1f2829882a30eb4199803907d627c201fc5df0bd630fa019c2bf05710096012803304d200fc1728826807f0094134803f10360884415803302a20cd461882d9104500fe1348025007e2094110882b0066054417285f9104d00fe0198025044209a44158151075a207414d87f905ca0b6441388230a3630fc2f6803f0c1e04d41cd429b804a09a40198575035220a2134c2e90065076e1d7810f05762b140dcc3b1075e30ba019c03310f5014e61f888a8067014c01981510662220a029c0330372014c017829b04420b7c0ed88bf008222a20edc151044209a444341b9806600941108151104222540ed889080a700cc012822102a206e441088951122014c0edcc3105be222a029c1b9101200cc44880251042054419a831b106e014c44641b9806605441cf81db06620c7c0dc8813115e014e5848053007d076e1cf80330442076c45f8857007601041a641db844205440ed803904d2125a0edc39f03b608840a8885b105a1ff46218b09163e182c02c88470ac6014442741db8442054401d8269108a205c5848bdd03b6016443481ef11422ebc2f18050873f05440198025104e0cc414d803b10390d3616f88a884d30fbc134429b82a20fbc01282211056209c134c4f3188508f601780390ff5010661f85e70b6100ce176881f004b08f40198151004a0fa418a804104d20b6c41d82b905360ecc453429b87d20c5414d42b987621f3a14dc2c1056620345f6889884d300d41f4829b0baa183c621888280830544012823d006600d41f4829b0bb216ac2e685d50c1e310c02082db10ad01061f4831510fd00ce11e802502a200cc15c82d905ca01040698268808300cc15c82e505b20104454426990a222a441d8c4304d2173215cc033111608f4012822102a20ec415c88910a36310c3078621173221b4047834d0fe10ae62528033847a0544012887b05ca0ec416785ed0c1e310c2b58c47115e215c1d882cf0be216ac2bc80330b9a2b7c5c2884103de04d4299423d804a05441d8823d0572105c1cf889105b2215c24788a8882f0ae40a8841705ca21ea252c2db1115123e16785f10b560fa4247441786562202028c3b1075e014215cc23d0766220a11ec15106620cd4020c02502a2146c1f4887b05b20ec40208ac7107501061d8857500822b1c428404187622b1c455819d10c22c7c0d4880c804b08840a883b1075a0ebc0128895008222e411e82e5117e0c6c19a88b3108a0f6c16c8575079a22b44618b79010a0b3445085e90802159c15482a700962c2440b423d8442010445c8025112a0ae445082d9115a08f4042822102a20ec41d68157059a21142f680470ad62b2462383cd18910ae611082b91186009444a82e5117e1294110815107620eb41d7808502ae0b3442285ed0bd215ac3078567188e0e5c15388b3026a00fc40b4157810a0ec41d6815685730884012889507620eb42ba884505ca22fc16c88ad010a055e61a834480830884012889502a2055c02088a10572230c16c83f9082e22b215cc3af0572131c26b8b86894b0b64456415784420544193823c80830884012889505b222b40ab8041102d105e0428221004a22541d883ad082d055e0428221004a22541d883ad02ae0b1446183f9082f0b342f6860f07b621141a2823d85ca22fa0abc22102ae0fe420b88c282af08841d783db108a043c1b686010bb630ea012c22102a200d40ab88b9065608f446180250907120c45040258442054419582b3004a173c2b181c5092f01fc40b448387622fd440b82c10f9d055e0a883ef0442120c450815711660234456831506621292046c33f055a02341dd805e82af08840a883ef063e0c5462388ad0ad60b6c2ea8157117d120e01a815107de088424188b3063e2eb462344838442120c15b8817092e12961d988be892f08840a883ad02ae0cc42ea860f072e04d409b803f1089120e110815107620eb41d783b3117e055c19885cf0baa158c30781c505460e5c40b804b026e2c2442244178352216a20ac1a910a908f6195823c880f224c4048403835221321f8c893057a20221cfc32b18a508f61d7823c868b0eb461c433d875a20346288812862b30ec2f38bf2860b2b8c5c3423d857e08f4012422185de08840a842698b561842110c2eb05ba0b9c40f887b1106055c2e785db187621fa0d3c1a70ffa06ac42c41a7834e069440a41cd86de157c1f841b986620cdc420415182a221720b1c03507d60a5a0a8c15102c6225c0dc88a3056e2bb40e241b982a201840dc41c587620ebc02782b70545058e0b188c707f2054454f81b9833621aa0b1c1a902a301fc40c411380e208842be8112825f1d8412987c482530cf44ee40df825e0aac6168129160100de01b80df0319)))) (q (q (q (ReplayFast.packedGroup 6 0x2a5c021801d012e02dc0754097828605142304059802e00cc0218ad3000200cc1d883ad075e0b7c5d585cf0bb617dc17f800b01720b3401380591131023601980430002226c5c1880e800700bc01d80330082000c028c3af0ba2077a020c3af062601541b6402f809600041d78859109e214c204831300a21ff401782c100aa0db41b58111098a0104591856b10b617542d84055875a0ebc30086050bee175414383c3053101460008bed109d012e03f82bf006600941d683af0096203c18987fd03be173c2fb82ff018202e4400820901e1012e15f83e5075e00bc00482990b9e17542fb860506da04440d48041806600941d683af10a6212417f820b007f02e4078400980660c4c001c32505da22ba000c03f034600cc1768001111e224402985e90ace01440ab885f106e076c0a4400180660b7c176808d007e00042ef85eb00060acc45c8c3f114d000e2b185cf0006002445340038bbe17ac1d883ad00060f041654009915a22a41f583250525000601982df007e0ec41d683af038a014402082b305460a840048001077e0a5c2e785db059a20345ee8860807f025c012803f096614540468033075a0bb402582a5117e2fac02a8869108a014419983950bc1012e01982ed0096025c15b8025007e12cc28a827d020a057c02885df0bd630fc40688a900aa054441d415f8ffe219402a8151105d025e012803f09ca0fdc0d180530bd2159c028842710bd00fe0258033007e0bbc0d1815e807f09f40d18097111600fc0ee40978066012c154827d056a22ac61f85e90ace014404b42a985520ad415b88148553068c1f842a583460a940468894854b012c15b808d102d057e0af8894853b09f445282a5053a214a152c03305de22ca14ecc3f0bce2f4a029c03305de0b7c02988948097012c0d18033004a0bbc16f8895111630fc2f4856700a22e1c42f8beb1125012e02585df0ac617ac2e78bd3011a216c61f8bd310a209f616f8032809700cc1d883af0546012c56c83b1075e0a841ff802513fa0c0a0eec05110be00cc1d88893054a05220dcc2ed0065068e174803282af014442f81b900660aec0a4cbdd1011044e0d1882e80ab0154019410597d6009204bcbdd10cd02361778032808300cc4088bdd10c500ce02082db0226025c0468149107e00cc15f82b30582210c41c8bf50ff500ce01983b1075a1f4a019c1130292055c0208097103e0b744228b050b9e158c0198839038a01fc3fd4033804a044c0a4803310860fdc046804118022e84204810505a900ce04b81130292023441f81570065052604681570226025c40f853d076207740a482b90f061f1c14e87ee83bb07740468041012e207c29e83b1075a023c3e987c90fe609f414ec1370ed60afc45a427d82ae025c40f8b050baa183c1d683970a1e21ba0eec1dd04fa0b74020427d811a055c40f8097006a0eb445f88b9118609f45a5822083bb02340ab8041012e0eb416e88bf117209f41cb860f0baa0bf41598482811b055c020881f012e0eb444181dd053a04dc1cb860b0c1e17dc2ea83a1160a0b7402088a1011a22ca14ec113004a20e40308305105e1fec0d182b11085077640f80970082044c01281dd0552210c16e8845160a0a742e742a9903e025c1d883ad075e04dc1cb860b0c22183c2b185790baa2fcc1df82a900122d4a182c3b9004a01643bc8ae102720f6423b8c550a12127a14ec56300a22fac41741dd812e0f9440f8035056a0c1414b41578226025c14888348083044c04b829d0082055c0aec32d064a21020abc81f053a057461d85db0b9e044c04b8bab02ae20b20aec04106aa0a740898097103e0eb4454883b02ba04dc1cb860f0baa2eac4284041853a044c40f8097004a0eb402088a91076229c09b8333072e183c2ea842f160a22ac0ee88ac80830a74089881f012e00d40128c3b0bda183c19e836500820ca418a81dd89ca07742594315812e207c18a83e5022622f41a2884286cb207c14e8c3b0bb6173c08980970736210418c883d07de210c1f2856f189e1fec15a836510710fbe14e809705220fbc012439b853a025c148802506660c84457839b117a0fbe25984e503ba0bca1cdc29d012e0f942b78c3d10260ad444e8365867e18ca19ec113012e207c45a883f06660d12180c321186d0a761ce829d18a90576089809702ba20ea14ec3b30226025c40f8025053a20ec41f8c3b0626176c41e82eb0b9e11ec186884506022ec400e8843152e20e214ec097065a220213ec113103e211409b88be82bf0ad4461415d865a229a0accacb0181044e06983b1075a05640ae815f04fa1d8c3e9872b02261fb213ec0250f46020420f820b161221cc42581a5100d044e1b28112833b09f4226823902722dc40404097903e067443d839b004a0b6417383ef053a025a194c4071089025e012843d065220ec422809710590ca61728329067a06a40abc85702ae2142203c8bf02ae22b2194c02507fa2b2400a83291152215c04b88be86530094194831d080e123c23d8b0d092e0cfc20b82bd0976025c4064497914e025c45c448f914a025c45944179142025c44c4407804a1ff442a8853057a11ec586833f109d0fbe45588c3012e21621cdc87b05b20e6c44382e710f50e6e43d819d103e009421e82e510fe00941d883ad059e025c2f6882d10ae183c09b81570736) (ReplayFast.packedGroup 6 0xec01e8a0f0386014a01ec03d0b6105d60ba827e82471c7c12987008097048c02589d481130854044405f80be015a06dc08101b5063612684b9004e2dd2092c37d024a27b20c4c35d1439061e1b98b1882db0fb40c6416b866a1e220a1c27b0b8a18dc120405d80ba08aa091c3cb12ba0cbc4ee40ab8c9226e2024c07f120e269c1288674808b28744b78317065e28f2019c05704ee080c4714027885a1354084807d07ee00cc013863b153e10a4117816502da073c0db8142804f009c0e58122806701f403f83f70852137c0198a9f080a061c0db8511039e05ac0b3816d165a171c5618af7009201f40c4804503820bc41b34049965a2b0c0db83f7046e02ac024804505ce07020c3c07d00fe0fdc214840908b2061c56181ed16fe0054598818906862c2a0c4c10900fa241421a80a2830f01fc1fb8a9f030e042403f83f7153e26b20c3c3f708521024084807d161604cc106843d068502b6056896e806302f4018405d80ba08b20c1c0810b1e25ba0afc7670e5a1f2c32887dd0fde17242bf827882af0cfc0ab40cb8392032a0aec0a70101050603481828147134403a80730e090276051809d0675006e0a083568023004400d8191079d056631381e682af0aac15683d51889054627b871a8233140408c414987fa29b20a3c28308ad000622e8000828b00fc1ac41438a821432099c233049d04961aa84488197032c23f405180a2132a089c6fb186501ee037807a822308040ff8964820b05f41d48a8281ff11dc5d240f7864e118a07ac11f16c103c602b8a1103fa07cc4d740eb833e0694119864107c20eac48a8233124a07fc5fb8b9b00ae0c7c22c842d1236073458840e7833e0f7a06dc5f300ad030e040896f00bf017c32e40b78abe144a056c40d048a0d6a02ec05d08f2089407f810701860f8405680b7044610642698b9f087608443d4873f0e321e9407a871a818702dc07b80c301ce1cfc3d4879901b6041c3d2835f0f26152c38c40e780ba11e411183e1039a03fc1f080ad044611641d5843a81b7017423c40c387c202b402e82230422089423c40ad881601740e180c302da05940c385290382049405640c18a2e238205bc1ef00ba072c05b840b032e08941118950816f102c0c381890871027e1b783f280cb2c045f4402d83ca00b40f4403f83fe2af2018c031026e00fa02fc05f00ca1cca04bc1330bf9023620583f5044d0226185860709f5019606c80dd0e79016602c8b1312520cb44a0405f81b2036c3b7405991a6235c18988d480ab00d41f585a90b4a15dc2eb861f058e16c41c9844480a701fc4644051884a0a52025c961066e27ba020c51b149d00fe1878573170900f656a861880670fdc5f48428805f125424c8027802e0e8a000c00106f5009600085708047000430b400980fe1902001c3f708ee0e0a000c00104d2000a000c00110f9000e0008003113e0e7c01140038012008c0328003034e21e2001c0030352008a001c1b90006009401183b110b2214c42b82c306321f3a001c0090046000c42c81ab1091000e001802300ca00241b1827505f1009601280228013008c00480258346100c44940098046000c0048415116d002601284e90372033c00488bd108600bc01388b0805f2164180856b0baa12da004c025019e06e42748023004e00cc0048841063200ba019c02305860a72013c33f06e1008e03f880680130c84327823e800700240018039065a008c16083af021e0db430285d505320fac013803305de216a011c02700461ff2013c0270046009401f881507ee00f44018a9f03321ffa01ec03d007f000c004832d0582043c028403d804e008c01281091029009e0118003004e043c4034027800600241968039075e0afc2e88220804700cc01e8001004601fc40540238002000c004832d0582043c028884e801300040198027034600cc004803d101100260d180250046224c426800909ce069443a400980120092011c1a30805000e01980250006008c2fa88368047000c0118033028a01040124023800600cc01f809f004500fe012803f008310f4012803300861774025888d04120102025c03300862d642f7888d008321c40ac8052807f00fc01980250286051c00b805f01ce067201fc0010066009e174888880070d540008033004a000c23d803f00862c44025802700820222013c033004a11ec58880170192010c0138b9100962ce42ee83bd01ce150c547404b82fa1772020c34910f900fe01f87fb05820104000883900060ec41d687d30f9e05741db83b5068d01061d883af0fa100fe0008839007a00ca001c0010066000c41c803d000620f418983af047a1fec01f82c1108601541c0836a807f000c3fd823d107a0c4c15f8041005e0444419402f804a0eb41d7823f0b9e17dc17f80c1017220c4330821f022500261fb8a9880070024012803f07ee000c02c8111058200bc00083af03be173c2ea85db0bee1814307836b098a012c54c889a8097000401983b1075a0ebc17f8287001602e41e2846705a6012c0468876809700cc01283ad04162f644678b2f026a14541cc834c807f000c02c8111058200bc0258033004a0eb41d788b110f20c4c10581df0b9e17dc01f82fe80b3012c02c802e811b102404b4003805e012c00182c100b3002404680b700b2205205bc0590002202c2048033012f)) (q (ReplayFast.packedGroup 6 0xca01cc027124a238c01d842d098a00e448e832b01da24045cd81ef04062f5402b4039885a238c01bc4ef006b03ac482400191c619044648019124600040e188fd086606cc46682e90cbe00ec48a4023922e0ba403b40018c820064491800711c60f9c4648643083610840e188fd006a072c01b871b008e000401c815b009a246414082d91229000600c892308ba116c1f38805004613f426689250a3a11a400086950099011e2bd85c101662efc38a403988e211bc4808487123500de32080070c86232447183e708460064491845b08ba106c21081c3006a233447e803704b6128c48b8283009a011c01c847112010136219817f078e16842d185b50bf605b201cc0070032248c22e845b100a011c480847508e600e448d802303b204b42e08bbf0f71011e47e8205040e015c492849315f6245417089188073096c00380191246117422d880508e6008c2e08bbf0f5d00de00c8923038600d446688fd100a098410f8901006e00e42398471004500e60ad82df123100de2bd85c101662efc3904035836623f2018c5ef120100ae131826115fe1272012c08100bd00560138154801f00ac3f580150f821d740af8253004a1dfc1c9800f073a287a012c75d04a600ac3f58553004a029c1f9872504e20d54069811680570094015849b0a7500ae3e082e30eba00543cd8249030500963f487c10aae00943bf801502be1d742fe87f701b20c440c1836912de1f8c07c87b712562b5c3de8c1d179611940238a1b06622892014c393143d00963f4875d04b21fa400a875d0fee0b8c3f58a1d06e21f040be815f09161d7400a827b02f22e8c0a185c30a6e1edc311846d020e181c1c687e7025607240b74015802a1fac171877f00320bdc3f3812102be0e3c3ae80d902761f0200ac7c10aa61f543ae823300f61c92007c7e70faa1f043bf8171072204842a98b3b0b921c942bf80a90c2618fc08580ee801b003417389cc801b00344e3807f11c6003c02b8047087a2cc400382c505ca273c22080151391003e00689c7004a273c19780d305ca0ba44e4814f0cee003a012c02505ca2722012c3fd17a2034c00689c700fe238c1c58024802b14c407b400f8882122428d85310f11003600682e912a500360158007012201fc47182e705b20b944e689c313920f8c218800f07b610f41e689cf0a62146c00687e1002a0c6c4e280c90f460c32006c2bd13822de44e28b97063611ac2f6800d0c36107424840158a3610c404287810fc20e3c301862a801f0b9c4e682d9138610c4042828505ca272403f88e30052024402b814f0cee005401a89c50ae6160c05e8b97063a025407085f100e2019c344800e805715d4048807f11c600ac178803080570b6403e89cf139a0fa42ba805707f201fc47180290122270c00a8285010a10c44e2802b0856134c5af83ff134a268c0c08646805701f44e784c509de00ac4da4015939a270c4a9808500720b4401b8373000e2cc400a830d06120dbc5cf4039809a254c4e1808501a600a42f485eb0ace00e405d89af06160ce419f89c1054e001c1fc807d153e04fc044404d809a013c4d28275138100e64e182850ad206040c289a5135e09d418589c106720a9c1d58006806f10c4042828507c600a4168837302ae0d844e089af009e10040c280bb0ada051c2cf8339060d00d62188085050a00a42ed8b9705a227141b9815706c227044d7804f030a3032018c677029e015c4e48019136a043439a805706660b9c4df40259392053c33b80b500ad002e048844e800f014c03f8921139605fc01c81a314420064534800b14ca001c5258035050200940188069160a2e6c05885cf0bb2174c2ed85790c3e0b6c52b808508860b3c5c28bf10ac211540cc80d4804b068c510805300fe248401c801914d2272c0058a65000e292c01a803700e601a40b1843f0b9e17640128579170a067a01bc07f119200c603f89210072068c510801914d2001c52583eb0062295c04281e10bfd009603f8921007202c405781ef139605fc0058007149600d414081a31442221409a809301ba158402b80b9023a035407985930436009405f8a168063002c16d8a64801701fc464800b0386283a005c07f0016015c01c81a31442006453480071496232449089cb006a0fac1408083179e01545358adf019e2f2453087f5142e0c940b185ff036a05042e7400b8716068c510801914d200e40038a4b006a0fac048843706662c142ec85890af20c8c04d800b01c201bc03f8920800f00e404881a31442006453482e514ca001c02b814f03ae00c453585310a3605aa018c03905ca299400381d700ae0b6403f89210122068c510801914d200c40f7820701c6272c50b83ed017601bc01b40318346288401c82e514ca0b6452b800700ae00c452d81d70122053c03f8921029213a453080b5821e12b2018c31d0061001e003843d14d5001e01c81a31442006453489cb05b2295c21882e514ca0fa428d8b2b000e07bc30e83dd0bb62e5c52d403992b20b7c01c82e9149500e60dd8a0f05da00e402b89cb14ca0a440d18a210032295c0c8807f1192033c5e487f5016a061c043403994ca283c0d18a21003229a452b8039066616c42e78acd0c11068e03f8652833f0b6c52b419d821e015a0a8c20f099205420ccc5970f6106465348a65052229ac290851b1396) (ReplayFast.packedGroup 6 0x9c0678640804314c400084ab0042010a019c03300ba0adc033803f0099019e09485e503ea26ca02dc36f00b6157c00183bb00ce1e8c06f4067883e04e202dc1bb00b501960e181a080bf01fc000802380e601d4011403b80060d5400b803b00be0dbc3df80450eae1f640bc8553014603ea02fc00306aa005c02287570fbe12343df4035805600d438f806f0ea100d6039803480bb198c0a2866e80b30fe41ed803c80ab083c4a88016807b039410a801680471c2c381845500461be438086ff08461daa011c0a70e0a1bfc00181050f461c3c37e870900460e3404f870d0916095408c402382c21bf437f8707014e008c386848b007a1e8c38440238a2a008a01ec38d01560dda011c7070abe1c0c380829f014e0ea40be85810f462ee438480df05f6294200bc1130055004e58380270d75000e1d3853b00060eec2298b5b0a92157429782f70026007c171837100aa016405080a50046017400f837100fa141c5ad8549039e01fc01e823b07ae005c0d0403d803e0dc403e8549090a055c01e85030049017603080cb06a50166009845305ee01540e0400388a60bdc009800300ab023c0dd82f280071574229852f0a0a141c5ad854905ee14ec00982e300aa00f43268003004a0404155824680ab114c29d855d0a5e007c1eb8017085a0f241de816702ca141c2a480130382028405284dd02060d4402a40178a0e005a02ac371166601fc04b818880a708cc02a404d946e07e450a40458ec204bc394800f0f8a0a3c2e4857f02ee010c31f87d68077099c08889f6806f01fc018403580ea1bfa018c039000f00040d48006805f070c144402d8352281a015c07f0001007e29d8027005e01fc1d3802d0932126c2ad8035003e2c1c1de81650062151c009825d032608c433d802a803f126401a83a7005e00b424a849b09d20dbc009801f015a08dc2088036806b126c00e803a805f126c226402d893600b40178273006a00ee2ad8b4c805b126c17185250a16148c284802d0ee21c643c787a70f26020439f815f00ae156402285c90afe16fc01d81370f3201c4059403b823e04f41bc80910592004c179402d805a16ec2e0849b05c605cc06d8adb02bd00b624c80310a0e1424285852509fa151c24d82e30ab6020406d805700a6013413281d103e60164016810900b900b60af802d09d20ef40b28193007501663ba8748805b001c211802c80a71d3c06b8776809b03d40e98784808b05d43b8400d801a155201cc4e1008d00ce0f880c0805b1d5c12480c2803b06fc0198019003a0bac16e82e708a2114c5e280e5009a090c254401d85d600cc00e80c707760ee4228844b037a020400c8685158200b45aa81cb045100ce02282e7006600e4074801d00fa0bac00c815508a6317c1d282ab00fe044c010890b121e241c18c87988073007401983b908a62e9423b81cb026500ce00e83b9003200e4228844b0066014c1b8805595ae08d2029c0390032114400e83b9089600cc17382eb008a014c02a8157051a057c38c87a118521e4a02ac04505ce006400e83b900721144225803300a60bac010859d09820132029c71b001e1084209404d8f32057c38c87a1154a1e4a01cc04505d60b9c026844b07ea006454f8039046d013620c801d0032307c14684130982095c2ce8659146e0cc4024404580322544022801901e101162ce801d00fa0064320401d803a00d400c804500d62dd2022c42d003b00d400c801d12a2054201ac4530472009c00c89f50abe03fa00ec019006a13ec00e81e903ca303c1ea83cd0902014c5ba8a9f009a05840b4834f032e08d40798044809b0f341ea81bd04d50076029801d006a065c1e9847909f6031c11b834b0032011405b83fa808b13dc022804c80a706f400c807f034200d400c842d08b2009c35d80cc806b0064029824d00b212bc223803500aa05941fd822e80b30064029824d1572015600c8053049a0b9c16e82eb0a72133c03c804c80a70064027c18d085901361258188808f00344df40438ec201bc394402b832a00ac02c4017840e126c00b402b8352066c2074017802e00aa01ec0170939000e00b80028077005c2a24039802e0e2201bc017029500d600b859a8067005c1e84031802e0e1a011c0170709005600a81cc8017113c464400180022334019864111920064005400185de248c4718001006606ec47e82ed05d2247c48a803b006a2494011805701d60ccc5f78905007a07bc0fb88c90a2a1284480402391c60bbc49181bb11fa0bb448f82e9122a00d449282df123200cc01883250632247448d8b19019214fc1b98023010d00c647182ef124606ec47e82ed123e0ba448a8035124a00ec0008b9b006200f201ac03b0a360cc401e403183de0a6a000c0350066005c47188c90002070c0f7818b11fa00c401b8057040607dc492890109c6136423e821f097a071c25340378032248c219803305be246417682e9123e24543fa80870c620dcc1ba851b12362c644924031806600040f788e3006a13a4492820303f2015c0538043006100d601a88e28067238c2168033122a0fe417482e705ca0b6407588cd1246247c48c8429120a10c404281c1021213b40db89250a62019431583730c0500ce21688e3006e00e40138925085a238c48e832b006a009c49288e30076131400c80ed03822e6c48081c30262))) (q (q (ReplayFast.packedGroup 5 0x1c0c78035046618a4004825b003e128c4e8800f182217142d685b90019002602f8009180e0bd2006c007046606b4011868103aa010c10e803506aa08cc1b7802901450026003800f035a00840d7400580fe23240038009002e082c1028005098a096c2518125008e271c00089cf0c4a26ba002c009002e082c102805f04c2085c0038099008e271c4e789af06560012004c00903862322004c007002e0044103800913b601440038047138e003402b89af00262c6a008c001000e002402580a280130ba40e04007801200640088007004e0152004c011003a01540138008803b00740538091002208cc01681ef0066007c0b9803505d2017c007843f008a30442e48599000e042410980d300fe000452681d50082046a019c42d000d00b600e80170022001c084815d03f50076008807f003a01540e0802700c900760e0805f005a07bc0e1843f003a0162016c01100fe005c00381090002113c0cd84be805304543ac40118022007601f8006802706740004011802200b40148013005a004400e844f004e2f5401e4029802200b400e8017004e00a4019813117ae0702019c07f0066015a014c07f01cd004e25e8a9e8023004401a802d004e08140098b5d04661064014818f02be05ec0518559036100a60168027002208140098b5d03de017c09380588027004409f802c802300a4008802d004e0854216845909ea004c0ac8c19009a107c23c40298022013c0164011802200b401383b303de10b400f805f16160114255843f0091004601683b303de01fc216801f002200040d2802300860754014826c802310b425c801109d60ecc04e808b00a607040e5808c805b00b401b8008800f01fc003403780fe054a016c05b006e0024102820716ba00d403f81ef0466074402e815f02f630442e285b90fea049c016818f069603f410c87b2806f002403f820500b60d5401a82070466098401b805d04de05ec0af8c1108be1714051875701fa18d202ec0d10cae2f945bf405b80fe1a2c004402d80b6066c016405b80fe018a02cc07f00d9014e0e183b30115006e00d8c58809b0d04611403f804e10b41fc8059007e0ba412d8459003207040db825f159100fe1d5857516ee0a4400b8057008e00ce101827680431084393400b8766002c02d808106e20cfc5c887790772000c11c802117da058403081eb00a6078c000828d0145008600583db07922e44157400b8102002c17485bd018a0ea40be814c801701fc0108019027e029c0054021807e0ecc03f8017003a008422c804d00662f340db8288809b0b8c00e804505ae12aa010c07f003a00fc1d9801706fe0b5c010403f80fe) (ReplayFast.packedGroup 2 0x34002800b0656028a003c0071379004600389b4801b001c4e7400b800e271a004c007139100160038046800701fc01880050022003400483b3000e07bc00584e903f6316c1b78af7000601144e4852d0a3200ea008c00907e600360038039000a07bc01240098a56001603f88c9000a005c22782e9005e)) (q (ReplayFast.packedGroup 1 0x7c02f8045006a2c2c0918253031a1d643ab800302c20a2c3a6801b0eb5000e01a82530eae0114399839307660022000c019000601fc013813f0002) (ReplayFast.packedGroup 0 0x10006017c2fe800f085a00ac0108006800700040088001002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16256 : (runProg 6 (evenMask 217) (s16256,get4 s16256 0) p16256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96) u120 120)
  have u86 := (R (R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s16256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5979,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1304,(R (R Z7343 u30 30) u94 94),Z1304,Z1304⟩,(R u49 Z2597 49),Z3725⟩,⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R Z6515 u30 30) u94 94),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7759,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2953 113),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R u79 Z551 79),(R (R Z6807 u30 30) u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,Z2108,(R u63 Z3128 63),(R (R (R Z4741 u72 72) u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7124 u30 30) u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2340,Z3399,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6063,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1371,(R (R Z7640 u30 30) u94 94),Z1371,Z1371⟩,(R u20 Z2665 20),Z3814⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z6595,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1786,Z7811,Z1786,Z1786⟩,Z3013,Z4452⟩,⟨⟨(R u15 Z622 15),(R (R Z6836 u30 30) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2145,(R Z3200 u30 30),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u20 Z979 20),Z7171,(R u20 Z979 20),(R u20 Z979 20)⟩,(R u112 Z2378 112),Z3467,(R (R Z5559 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6155,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1401,Z7684,Z1401,Z1401⟩,Z2753,Z3868⟩,⟨⟨(R u1 Z426 1),Z6697,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1833,(R u127 Z3062 127),(R (R Z4563 u100 100) u106 106)⟩,⟨⟨(R Z697 u30 30),Z6869,(R Z697 u30 30),(R Z697 u30 30)⟩,Z2218,(R u127 Z3248 127),(R (R Z4976 u76 76) u120 120)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z7239 u30 30) u82 82) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,(R u49 Z2510 49),Z3614,(R (R (R Z5714 u96 96) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6263,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z7724 u30 30) u94 94),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R Z2881 u24 24),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z481,(R Z6752 u82 82),Z481,Z481⟩,(R u102 Z1957 102),Z3109,(R Z4668 u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z7048 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2252,Z3317,(R (R Z5020 u76 76) u100 100)⟩,⟨⟨Z1267,(R Z7262 u82 82),Z1267,Z1267⟩,(R u113 Z2540 113),Z3647,(R (R Z5773 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z5991,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1324,Z7385,Z1324,Z1324⟩,(R u113 Z2623 113),Z3739⟩,⟨⟨(R u65 Z221 65),Z6535,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7765,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2965,(R Z4149 u100 100)⟩,⟨⟨(R Z562 u76 76),Z6820,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z2131 u106 106),(R u127 Z3153 127),(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7132,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2347 u111 111),Z3420,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u95 95),Z7646,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3829⟩,⟨⟨(R u15 Z309 15),Z6615,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1791,Z7836,Z1791,Z1791⟩,(R Z3017 u106 106),(R Z4476 u100 100)⟩,⟨⟨(R u79 Z647 79),Z6842,(R u79 Z647 79),(R u79 Z647 79)⟩,Z2149,Z3224,(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u20 Z986 20),(R Z7179 u82 82),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u112 (R u102 Z2389 102) 112),Z3495,(R (R Z5569 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z6187 u82 82),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1406,(R (R Z7693 u30 30) u94 94),Z1406,Z1406⟩,(R u86 Z2788 86),Z3878⟩,⟨⟨(R u65 Z441 65),Z6713,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1871,Z3086,(R (R Z4580 u100 100) u120 120)⟩,⟨⟨Z719,Z6875,Z719,Z719⟩,Z2230,(R u127 Z3254 127),(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u88 (R u87 Z1161 87) 88),(R (R (R Z7244 u30 30) u82 82) u94 94),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,(R u113 Z2525 113),Z3618,(R (R Z5727 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z6287,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1491,(R (R Z7730 u30 30) u94 94),Z1491,Z1491⟩,(R u49 Z2917 49),(R Z4044 u72 72)⟩,⟨⟨Z502,(R Z6759 u82 82),Z502,Z502⟩,(R u104 (R u102 Z1963 102) 104),Z3113,Z4688⟩,⟨⟨(R u79 Z747 79),(R (R Z7057 u30 30) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2262,Z3321,(R (R Z5040 u76 76) u106 106)⟩,⟨⟨Z1285,(R Z7282 u82 82),Z1285,Z1285⟩,(R u49 Z2546 49),Z3663,(R (R Z5786 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6011,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1338 u82 82),(R (R Z7567 u30 30) u94 94),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u113 Z2634 113),Z3749⟩,⟨⟨Z247,Z6555,Z247,Z247⟩,⟨Z1712,Z7782,Z1712,Z1712⟩,Z2986,Z4184⟩,⟨⟨Z585,Z6826,Z585,Z585⟩,Z2137,(R u127 Z3166 127),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R u87 Z960 87),Z7139,(R u87 Z960 87),(R u87 Z960 87)⟩,Z2358,Z3437,(R (R Z5532 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6119,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1393 u95 95),Z7651,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u49 Z2706 49),Z3847⟩,⟨⟨Z364,Z6663,Z364,Z364⟩,⟨(R Z1817 u103 103),Z7845,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u63 Z3037 63),(R Z4504 u120 120)⟩,⟨⟨(R u79 Z660 79),Z6847,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2153,(R Z3228 u94 94),(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z7217 u82 82),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,(R u63 (R u15 Z2421 15) 63),Z3517,(R Z5606 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6203 u82 82),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1410,(R (R Z7699 u30 30) u94 94),Z1410,Z1410⟩,(R u102 (R u86 Z2798 86) 102),Z3885⟩,⟨⟨(R u65 Z452 65),(R (R Z6737 u30 30) u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1896 u38 38),Z3094,(R Z4628 u103 103)⟩,⟨⟨(R Z723 u94 94),(R Z6884 u82 82),(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z2240 u111 111),(R u63 Z3266 63),(R (R (R Z5002 u76 76) u96 96) u100 100)⟩,⟨⟨Z1235,(R Z7248 u82 82),Z1235,Z1235⟩,(R u113 Z2529 113),Z3633,(R (R Z5762 u100 100) u103 103)⟩⟩,⟨⟨⟨Z159,Z6411,Z159,Z159⟩,⟨(R (R Z1497 u94 94) u95 95),Z7736,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2927 49),(R Z4076 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6767,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u102 Z1967 102),Z3118,Z4708⟩,⟨⟨(R u15 Z759 15),Z7108,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R (R Z2292 u76 76) u100 100) u106 106),Z3327,(R Z5108 u106 106)⟩,⟨⟨Z1290,(R Z7287 u82 82),Z1290,Z1290⟩,(R u49 Z2550 49),Z3670,(R (R Z5822 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6027,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1362,(R (R Z7587 u30 30) u94 94),Z1362,Z1362⟩,Z2647,Z3773⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6571,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1736,Z7790,Z1736,Z1736⟩,Z3002,(R Z4428 u96 96)⟩,⟨⟨Z590,(R (R Z6831 u30 30) u94 94),Z590,Z590⟩,Z2141,Z3185,(R (R Z4819 u72 72) u106 106)⟩,⟨⟨(R u20 Z972 20),Z7162,(R u20 Z972 20),(R u20 Z972 20)⟩,(R Z2371 u48 48),Z3456,(R (R Z5544 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6135,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1397,Z7673,Z1397,Z1397⟩,(R u113 Z2731 113),Z3861⟩,⟨⟨Z406,Z6683,Z406,Z406⟩,⟨Z1826,Z7851,Z1826,Z1826⟩,(R u127 Z3051 127),(R Z4536 u96 96)⟩,⟨⟨(R Z692 u30 30),Z6852,(R Z692 u30 30),(R Z692 u30 30)⟩,Z2189,(R u63 Z3238 63),(R Z4966 u76 76)⟩,⟨⟨(R u87 (R u86 Z1053 86) 87),(R Z7229 u82 82),(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,(R u112 (R u104 Z2497 104) 112),Z3575,(R (R Z5653 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6223 u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1414 20),(R (R Z7719 u30 30) u94 94),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u127 (R u87 Z2850 87) 127),(R Z4004 u72 72)⟩,⟨⟨Z472,Z6744,Z472,Z472⟩,(R u104 (R u102 Z1951 102) 104),Z3101,(R Z4648 u103 103)⟩,⟨⟨(R u15 Z730 15),(R (R Z6989 u30 30) u94 94),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2245,(R u63 Z3273 63),(R (R Z5015 u76 76) u100 100)⟩,⟨⟨Z1248,(R Z7254 u82 82),Z1248,Z1248⟩,(R u113 Z2533 113),Z3641,(R (R Z5768 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z6483,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7754,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u113 Z2943 113),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z518 15),Z6775,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z2002 u40 40),Z3122,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u15 Z764 15),Z7117,(R u15 Z764 15),(R u15 Z764 15)⟩,Z2319,Z3380,(R (R Z5141 u96 96) u106 106)⟩,⟨⟨Z1297,(R (R Z7321 u30 30) u94 94),Z1297,Z1297⟩,(R u113 Z2570 113),Z3701,Z5955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5983,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1308,(R (R Z7350 u30 30) u94 94),Z1308,Z1308⟩,(R u49 Z2610 49),Z3726⟩,⟨⟨(R u1 Z200 1),(R (R Z6519 u30 30) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7760,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2955 113),(R Z4116 u76 76)⟩,⟨⟨(R u79 Z555 79),Z6817,(R u79 Z555 79),(R u79 Z555 79)⟩,Z2109,(R u63 Z3140 63),(R (R (R Z4743 u72 72) u76 76) u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7125 u30 30) u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2342 u111 111),Z3412,(R (R Z5165 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6071,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1375,(R (R Z7641 u30 30) u94 94),Z1375,Z1375⟩,(R u20 Z2666 20),Z3823⟩,⟨⟨(R u86 Z290 86),Z6599,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1787,Z7814,Z1787,Z1787⟩,(R Z3014 u106 106),(R Z4460 u120 120)⟩,⟨⟨(R u15 Z634 15),(R (R Z6837 u30 30) u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2146,Z3208,(R (R (R Z4861 u72 72) u100 100) u106 106)⟩,⟨⟨(R u20 Z980 20),(R Z7176 u82 82),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u102 Z2382 102),Z3488,(R Z5564 u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6159,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1402 20),(R (R Z7688 u30 30) u94 94),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R (R Z2776 u22 22) u38 38),Z3873⟩,⟨⟨(R u65 Z434 65),Z6703,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1834,(R u127 Z3063 127),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z702,Z6870,Z702,Z702⟩,Z2219,(R u127 Z3249 127),(R Z4977 u76 76)⟩,⟨⟨(R u88 (R u87 Z1156 87) 88),(R (R (R Z7240 u30 30) u82 82) u94 94),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,(R u49 Z2511 49),Z3615,(R (R Z5715 u96 96) u100 100)⟩⟩,⟨⟨⟨Z139,Z6275,Z139,Z139⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z7726 u30 30) u94 94),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R (R Z2883 u24 24) u40 40),(R Z4028 u72 72)⟩,⟨⟨Z483,(R (R (R Z6753 u30 30) u82 82) u94 94),Z483,Z483⟩,(R u102 Z1960 102),Z3110,(R Z4672 u106 106)⟩,⟨⟨(R u79 Z742 79),(R Z7049 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2256,Z3318,(R (R Z5031 u76 76) u103 103)⟩,⟨⟨Z1268,(R Z7264 u82 82),Z1268,Z1268⟩,(R u49 Z2542 49),Z3649,(R (R Z5776 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5995,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1330,Z7392,Z1330,Z1330⟩,(R u113 Z2624 113),Z3742⟩,⟨⟨(R u65 Z225 65),Z6539,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7766,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2977,(R Z4152 u100 100)⟩,⟨⟨Z567,Z6823,Z567,Z567⟩,(R Z2133 u106 106),(R u127 Z3154 127),(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u20 Z878 20),Z7133,(R u20 Z878 20),(R u20 Z878 20)⟩,Z2348,Z3432,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1389 u95 95),Z7647,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R (R Z2697 u84 84) u100 100),Z3830⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z6619,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R Z1812 u100 100) u103 103),Z7837,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3018,(R Z4484 u103 103)⟩,⟨⟨(R u79 Z648 79),Z6843,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2150,(R Z3225 u94 94),(R (R Z4878 u72 72) u103 103)⟩,⟨⟨(R u20 Z990 20),(R Z7184 u82 82),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u112 Z2390 112),Z3496,(R Z5571 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z6191 u30 30) u82 82) u94 94),Z88,Z88⟩,⟨Z1407,(R (R Z7694 u30 30) u94 94),Z1407,Z1407⟩,(R u102 (R u86 Z2789 86) 102),Z3880⟩,⟨⟨(R u65 Z447 65),(R Z6714 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1892 u38 38),Z3087,(R Z4584 u100 100)⟩,⟨⟨(R Z720 u94 94),Z6878,(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z2236 u111 111),(R u127 Z3257 127),(R Z4989 u76 76)⟩,⟨⟨(R u88 (R u87 Z1162 87) 88),(R (R (R Z7245 u30 30) u82 82) u94 94),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,(R u113 Z2526 113),Z3619,(R (R (R Z5735 u96 96) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u20 Z149 20),Z6291,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z7731 u30 30) u94 94),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u49 Z2920 49),(R Z4048 u72 72)⟩,⟨⟨(R Z506 u76 76),(R Z6760 u82 82),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u104 (R u102 Z1964 102) 104),Z3114,Z4692⟩,⟨⟨(R u79 Z748 79),Z7065,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2263 u48 48),Z3324,(R Z5045 u76 76)⟩,⟨⟨Z1286,(R Z7283 u82 82),Z1286,Z1286⟩,(R u49 Z2547 49),Z3665,(R (R Z5787 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6015,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z7568,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u113 Z2635 113),Z3756⟩,⟨⟨Z249,Z6559,Z249,Z249⟩,⟨(R Z1733 u38 38),Z7783,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2989,Z4188⟩,⟨⟨Z587,Z6828,Z587,Z587⟩,Z2138,Z3175,(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u87 Z961 87),Z7141,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2367,Z3451,(R (R Z5535 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6123,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1394,Z7656,Z1394,Z1394⟩,(R u49 Z2707 49),Z3848⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6667,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1820,Z7847,Z1820,Z1820⟩,(R u127 Z3045 127),Z4508⟩,⟨⟨Z669,Z6848,Z669,Z669⟩,Z2154,(R Z3229 u94 94),(R (R Z4911 u76 76) u100 100)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),(R Z7218 u82 82),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,(R u112 (R u104 Z2491 104) 112),Z3524,(R (R Z5610 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6211 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1411 20),(R (R Z7700 u30 30) u94 94),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u102 (R u86 Z2799 86) 102),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨Z459,Z6738,Z459,Z459⟩,Z1897,Z3096,(R Z4632 u103 103)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z6906 u30 30) u82 82) u94 94),(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z2241 u111 111),(R u63 Z3268 63),(R (R (R Z5005 u76 76) u96 96) u106 106)⟩,⟨⟨Z1236,(R Z7251 u82 82),Z1236,Z1236⟩,(R u113 Z2530 113),Z3635,(R (R Z5763 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z6451 u30 30) u94 94),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7737,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2930 49),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z510 u106 106),(R (R Z6768 u30 30) u94 94),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u102 Z1975 102),Z3119,(R Z4724 u120 120)⟩,⟨⟨(R u15 Z760 15),Z7112,(R u15 Z760 15),(R u15 Z760 15)⟩,Z2295,Z3372,(R Z5112 u120 120)⟩,⟨⟨Z1291,(R Z7289 u82 82),Z1291,Z1291⟩,(R u49 Z2551 49),Z3686,(R (R Z5829 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6031,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1364,(R (R Z7633 u30 30) u94 94),Z1364,Z1364⟩,(R u20 Z2654 20),Z3774⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z6579,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1737 u38 38),Z7791,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3004,(R Z4432 u100 100)⟩,⟨⟨Z591,(R (R Z6833 u30 30) u94 94),Z591,Z591⟩,Z2142,Z3194,(R Z4824 u72 72)⟩,⟨⟨(R u20 Z973 20),Z7163,(R u20 Z973 20),(R u20 Z973 20)⟩,(R (R Z2372 u38 38) u48 48),Z3460,(R (R Z5548 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6139,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1398,Z7674,Z1398,Z1398⟩,(R u113 Z2744 113),Z3863⟩,⟨⟨(R u1 Z414 1),Z6685,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1827,(R u127 Z3056 127),(R (R Z4544 u96 96) u120 120)⟩,⟨⟨(R Z694 u30 30),Z6853,(R Z694 u30 30),(R Z694 u30 30)⟩,Z2212,(R u63 Z3241 63),(R (R Z4968 u76 76) u96 96)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z7233 u82 82),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u112 (R u104 Z2498 104) 112),Z3589,(R (R Z5665 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6227 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1424,(R (R Z7720 u30 30) u94 94),Z1424,Z1424⟩,Z2860,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z475,Z6747,Z475,Z475⟩,(R u104 (R u102 Z1952 102) 104),Z3106,(R Z4652 u106 106)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z7042 u30 30) u82 82) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2246,(R u127 Z3291 127),(R (R Z5016 u76 76) u100 100)⟩,⟨⟨Z1259,(R Z7255 u82 82),Z1259,Z1259⟩,(R u113 Z2534 113),Z3642,(R (R Z5769 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z6495 u30 30) u94 94),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1628 u24 24) u30 30),Z7755,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u113 Z2946 113),(R Z4098 u76 76)⟩,⟨⟨(R u15 Z519 15),Z6776,(R u15 Z519 15),(R u15 Z519 15)⟩,Z2084,Z3123,(R (R Z4737 u72 72) u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z7118 u30 30) u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2327,Z3392,(R (R Z5149 u100 100) u103 103)⟩,⟨⟨Z1298,(R (R Z7332 u30 30) u94 94),Z1298,Z1298⟩,(R u113 Z2572 113),Z3703,Z5959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5985 u30 30) u94 94),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1317,(R (R Z7352 u30 30) u94 94),Z1317,Z1317⟩,(R u113 Z2621 113),Z3729⟩,⟨⟨(R u1 Z201 1),(R (R Z6521 u30 30) u94 94),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7762,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2956 113),(R Z4120 u76 76)⟩,⟨⟨(R u79 Z556 79),(R (R Z6818 u30 30) u94 94),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2121,(R u127 Z3151 127),(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7127 u30 30) u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2343 u111 111),Z3417,(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6079,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1381,(R (R Z7642 u30 30) u94 94),Z1381,Z1381⟩,(R (R Z2694 u100 100) u120 120),Z3826⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z6607,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1788,Z7816,Z1788,Z1788⟩,(R Z3015 u106 106),Z4464⟩,⟨⟨(R u79 Z645 79),(R (R Z6838 u30 30) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2147,Z3209,(R (R (R Z4865 u72 72) u100 100) u120 120)⟩,⟨⟨(R u20 Z984 20),(R (R (R Z7177 u30 30) u82 82) u94 94),(R u20 Z984 20),(R u20 Z984 20)⟩,Z2384,Z3491,(R Z5566 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6163,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1404,(R (R Z7689 u30 30) u94 94),Z1404,Z1404⟩,(R (R Z2778 u22 22) u38 38),Z3874⟩,⟨⟨(R u65 Z437 65),Z6705,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1838,Z3071,(R Z4568 u100 100)⟩,⟨⟨Z708,Z6871,Z708,Z708⟩,Z2224,(R u127 Z3250 127),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u88 (R u87 Z1158 87) 88),(R (R (R Z7242 u30 30) u82 82) u94 94),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,(R u49 Z2518 49),Z3616,(R (R Z5716 u96 96) u100 100)⟩⟩,⟨⟨⟨Z141,Z6279,Z141,Z141⟩,⟨(R Z1470 u30 30),(R (R Z7727 u30 30) u94 94),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2884 u24 24) u40 40),(R Z4032 u72 72)⟩,⟨⟨Z484,(R Z6754 u82 82),Z484,Z484⟩,(R u104 (R u102 Z1961 102) 104),Z3111,Z4676⟩,⟨⟨(R u79 Z743 79),(R Z7051 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2257,Z3319,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨Z1282,(R Z7278 u82 82),Z1282,Z1282⟩,(R u49 Z2544 49),Z3652,(R Z5777 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5999,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z7434 u30 30) u94 94),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,(R u113 Z2632 113),Z3745⟩,⟨⟨(R u65 Z238 65),Z6547,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7767,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2978,(R Z4160 u103 103)⟩,⟨⟨Z579,Z6824,Z579,Z579⟩,(R Z2134 u106 106),(R u127 Z3162 127),(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R Z889 u22 22),Z7134,(R Z889 u22 22),(R Z889 u22 22)⟩,Z2354,Z3433,Z5519⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6103 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1390 u95 95),Z7648,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3832⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z6623,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7839,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u63 Z3024 63),(R Z4488 u106 106)⟩,⟨⟨(R u79 Z656 79),Z6844,(R u79 Z656 79),(R u79 Z656 79)⟩,Z2151,(R Z3226 u94 94),(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z7185 u82 82),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,(R u63 (R u15 Z2417 15) 63),Z3510,(R Z5584 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6195 u82 82),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1408 20),(R (R Z7695 u30 30) u94 94),(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R u102 Z2796 102),Z3881⟩,⟨⟨(R u65 Z449 65),(R (R Z6720 u30 30) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1893 u38 38),Z3091,(R Z4588 u100 100)⟩,⟨⟨(R Z721 u94 94),Z6880,(R Z721 u94 94),(R Z721 u94 94)⟩,(R Z2237 u111 111),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z4992 u76 76) u100 100)⟩,⟨⟨(R u87 Z1167 87),(R (R (R Z7246 u30 30) u82 82) u94 94),(R u87 Z1167 87),(R u87 Z1167 87)⟩,(R u113 Z2527 113),Z3620,(R (R Z5736 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z6311,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R Z1495 u94 94) u95 95),Z7733,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u49 Z2921 49),(R Z4052 u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6761 u82 82),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u104 (R u102 Z1965 102) 104),Z3115,(R Z4700 u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R Z7096 u30 30) u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2264 u48 48),Z3325,(R Z5104 u96 96)⟩,⟨⟨Z1287,(R Z7284 u82 82),Z1287,Z1287⟩,(R u49 Z2548 49),Z3666,(R (R Z5818 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6019,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z7569,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,(R u113 Z2636 113),Z3763⟩,⟨⟨(R Z269 u38 38),Z6563,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1734 u38 38),Z7784,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2992,Z4419⟩,⟨⟨Z588,(R (R Z6829 u30 30) u94 94),Z588,Z588⟩,Z2139,Z3177,(R (R Z4815 u72 72) u96 96)⟩,⟨⟨Z963,Z7159,Z963,Z963⟩,(R (R Z2369 u38 38) u48 48),Z3452,(R Z5540 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6127 u30 30) u94 94),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1395,Z7657,Z1395,Z1395⟩,(R u49 Z2719 49),Z3854⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6675,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1821,Z7848,Z1821,Z1821⟩,(R u127 Z3049 127),(R (R Z4516 u96 96) u100 100)⟩,⟨⟨Z671,Z6850,Z671,Z671⟩,Z2155,(R u63 Z3235 63),(R (R Z4914 u76 76) u106 106)⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z7227 u30 30) u82 82) u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u112 (R u104 Z2494 104) 112),Z3525,(R Z5611 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6215 u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1412 20),(R (R Z7702 u30 30) u94 94),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u63 Z2814 63),(R Z3980 u72 72)⟩,⟨⟨Z465,Z6742,Z465,Z465⟩,(R u102 Z1905 102),Z3099,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u15 Z727 15),(R (R Z6971 u30 30) u94 94),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2242,(R u63 Z3269 63),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z1241,(R Z7252 u82 82),Z1241,Z1241⟩,(R u113 Z2531 113),Z3637,(R (R (R Z5765 u100 100) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6455,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7738,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2932 49),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6769,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1989,Z3120,(R Z4728 u120 120)⟩,⟨⟨(R u15 Z761 15),Z7113,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2300,Z3375,(R Z5120 u106 106)⟩,⟨⟨Z1292,(R Z7290 u82 82),Z1292,Z1292⟩,(R u113 Z2568 113),Z3688,(R Z5841 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6035 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1366,(R (R Z7638 u30 30) u94 94),Z1366,Z1366⟩,Z2655,Z3810⟩,⟨⟨(R u86 Z281 86),Z6587,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7793,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3009,(R Z4440 u103 103)⟩,⟨⟨(R u15 Z619 15),(R (R Z6834 u30 30) u94 94),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2143,Z3198,(R (R Z4828 u72 72) u100 100)⟩,⟨⟨(R u20 Z974 20),Z7167,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u112 (R u102 Z2376 102) 112),Z3463,(R Z5549 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6147,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1399 20),Z7677,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u113 Z2745 113),Z3864⟩,⟨⟨(R u1 Z415 1),Z6691,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1828,(R u127 Z3057 127),(R Z4552 u96 96)⟩,⟨⟨(R Z695 u30 30),Z6855,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2214,(R u63 Z3244 63),(R (R Z4969 u76 76) u100 100)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z7235 u82 82),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,(R u112 (R Z2503 u111 111) 112),Z3591,(R (R Z5669 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6231 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z7722 u30 30) u94 94),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,Z2870,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z478,(R Z6748 u82 82),Z478,Z478⟩,(R u104 (R u102 Z1953 102) 104),Z3107,(R Z4656 u106 106)⟩,⟨⟨(R u15 Z737 15),(R Z7043 u82 82),(R u15 Z737 15),(R u15 Z737 15)⟩,Z2250,(R u127 (R u112 Z3293 112) 127),(R (R (R Z5018 u76 76) u100 100) u120 120)⟩,⟨⟨Z1262,(R Z7256 u82 82),Z1262,Z1262⟩,(R u113 Z2535 113),Z3644,(R (R (R Z5771 u100 100) u106 106) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z6499 u30 30) u94 94),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1629 u30 30),Z7756,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2947 113),(R Z4100 u76 76)⟩,⟨⟨(R u15 Z531 15),(R (R Z6782 u30 30) u94 94),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2104,Z3124,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z7119 u30 30) u94 94),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,Z2328,Z3394,(R (R Z5150 u100 100) u106 106)⟩,⟨⟨Z1302,Z7333,Z1302,Z1302⟩,(R u113 Z2575 113),Z3716,(R Z5963 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5987 u30 30) u94 94),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1318,Z7359,Z1318,Z1318⟩,(R u113 Z2622 113),Z3735⟩,⟨⟨(R u1 Z213 1),(R (R Z6527 u30 30) u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7763,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2958 113),Z4144⟩,⟨⟨(R u79 Z557 79),Z6819,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z2130 u106 106),(R u127 Z3152 127),(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7131,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R Z2345 u111 111),Z3418,(R (R Z5175 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6087,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1382,Z7643,Z1382,Z1382⟩,(R (R Z2695 u84 84) u120 120),Z3828⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z6611,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1789,Z7833,Z1789,Z1789⟩,(R Z3016 u106 106),Z4468⟩,⟨⟨(R u79 Z646 79),Z6839,(R u79 Z646 79),(R u79 Z646 79)⟩,Z2148,Z3214,(R (R Z4866 u72 72) u100 100)⟩,⟨⟨(R u20 Z985 20),(R Z7178 u82 82),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u112 (R u102 Z2388 102) 112),Z3493,(R Z5567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6171 u82 82),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1405 20),(R (R Z7692 u30 30) u94 94),(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u102 Z2787 102),Z3875⟩,⟨⟨(R u65 Z440 65),Z6707,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1843 u40 40),Z3085,(R Z4572 u100 100)⟩,⟨⟨Z715,Z6873,Z715,Z715⟩,Z2229,(R u127 Z3253 127),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R u88 (R u87 Z1159 87) 88),(R (R (R Z7243 u30 30) u82 82) u94 94),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,(R u49 Z2524 49),Z3617,(R (R (R Z5725 u96 96) u103 103) u106 106)⟩⟩,⟨⟨⟨Z146,Z6283,Z146,Z146⟩,⟨(R Z1471 u30 30),(R (R Z7729 u30 30) u94 94),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2912,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z491,(R Z6755 u82 82),Z491,Z491⟩,(R u104 (R u102 Z1962 102) 104),Z3112,(R Z4684 u120 120)⟩,⟨⟨(R u79 Z744 79),(R Z7052 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2258,Z3320,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩,⟨⟨Z1283,(R Z7279 u82 82),Z1283,Z1283⟩,(R u49 Z2545 49),Z3661,(R (R Z5780 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6007,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z7441 u30 30) u94 94),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u113 Z2633 113),Z3746⟩,⟨⟨(R u65 Z239 65),Z6551,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7773,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2984,(R Z4164 u106 106)⟩,⟨⟨Z580,Z6825,Z580,Z580⟩,Z2135,(R u127 Z3163 127),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨Z917,Z7136,Z917,Z917⟩,Z2355,Z3434,(R Z5525 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6107,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1392 u95 95),Z7649,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3842⟩,⟨⟨Z354,Z6659,Z354,Z354⟩,⟨(R (R Z1814 u100 100) u103 103),Z7841,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u63 Z3025 63),Z4492⟩,⟨⟨(R u79 Z657 79),Z6845,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2152,(R Z3227 u94 94),(R Z4907 u76 76)⟩,⟨⟨(R (R u20 Z992 20) u24 24),(R (R (R Z7216 u30 30) u82 82) u94 94),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,(R u63 (R u15 Z2420 15) 63),Z3512,(R (R Z5598 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6199 u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1409 20),(R (R Z7696 u30 30) u94 94),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u86 Z2797 86),Z3883⟩,⟨⟨(R u65 Z450 65),(R Z6731 u82 82),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1894 u38 38),Z3092,(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R Z722 u94 94),Z6882,(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z2238 u111 111),(R u63 Z3265 63),(R (R Z4995 u76 76) u106 106)⟩,⟨⟨(R (R u87 Z1181 87) u95 95),(R (R (R Z7247 u30 30) u82 82) u94 94),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,(R u113 Z2528 113),Z3632,(R (R (R Z5761 u100 100) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6335,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1496 u94 94) u95 95),Z7735,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u49 Z2926 49),(R Z4072 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6763 u82 82),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u104 (R u102 Z1966 102) 104),Z3117,Z4704⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z7107 u30 30) u94 94),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u112 Z2274 112),Z3326,(R Z5105 u100 100)⟩,⟨⟨Z1288,(R Z7286 u82 82),Z1288,Z1288⟩,(R u49 Z2549 49),Z3668,(R (R (R Z5820 u103 103) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6023,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,(R (R Z7585 u30 30) u94 94),Z1341,Z1341⟩,Z2645,Z3765⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6567,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1735 u38 38),Z7788,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2998,Z4424⟩,⟨⟨Z589,(R (R Z6830 u30 30) u94 94),Z589,Z589⟩,Z2140,Z3182,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R Z967 u84 84),Z7160,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2370 u38 38) u48 48),Z3455,(R (R Z5543 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6131,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1396 20),Z7659,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u113 Z2727 113),Z3860⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6679,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1822,Z7850,Z1822,Z1822⟩,(R u127 Z3050 127),(R (R Z4524 u96 96) u103 103)⟩,⟨⟨Z689,Z6851,Z689,Z689⟩,Z2156,(R u63 Z3237 63),(R (R Z4918 u76 76) u120 120)⟩,⟨⟨(R u87 (R u86 Z1051 86) 87),(R Z7228 u82 82),(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,(R u112 (R u104 Z2495 104) 112),Z3553,(R (R Z5614 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6219 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1413,(R (R Z7709 u30 30) u94 94),Z1413,Z1413⟩,(R u127 (R u87 Z2847 87) 127),(R Z4000 u72 72)⟩,⟨⟨Z471,Z6743,Z471,Z471⟩,(R Z1923 u103 103),Z3100,(R Z4644 u103 103)⟩,⟨⟨(R u15 Z728 15),(R (R Z6982 u30 30) u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2244,(R u63 Z3271 63),(R (R (R Z5014 u76 76) u100 100) u106 106)⟩,⟨⟨Z1247,(R Z7253 u82 82),Z1247,Z1247⟩,(R u113 Z2532 113),Z3639,(R (R Z5767 u100 100) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6459,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7740,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2940 113),(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z512,Z6770,Z512,Z512⟩,(R Z2001 u40 40),Z3121,Z4732⟩,⟨⟨(R u15 Z763 15),Z7114,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2318,Z3378,(R Z5131 u106 106)⟩,⟨⟨Z1296,(R Z7292 u82 82),Z1296,Z1296⟩,(R u113 Z2569 113),Z3697,(R (R Z5850 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6059 u30 30) u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1369,(R (R Z7639 u30 30) u94 94),Z1369,Z1369⟩,Z2664,Z3813⟩,⟨⟨(R u102 Z282 102),Z6591,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1770,Z7795,Z1770,Z1770⟩,(R Z3012 u106 106),(R Z4444 u106 106)⟩,⟨⟨(R u15 Z621 15),(R (R Z6835 u30 30) u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2144,(R Z3199 u30 30),(R (R (R Z4849 u72 72) u96 96) u100 100)⟩,⟨⟨(R u20 Z978 20),Z7169,(R u20 Z978 20),(R u20 Z978 20)⟩,(R u112 Z2377 112),Z3465,(R Z5550 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6151,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1400,Z7679,Z1400,Z1400⟩,Z2750,Z3866⟩,⟨⟨(R u1 Z420 1),Z6695,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1832,(R u127 Z3061 127),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R Z696 u30 30),Z6860,(R Z696 u30 30),(R Z696 u30 30)⟩,Z2217,(R u63 Z3247 63),(R (R Z4972 u76 76) u106 106)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z7238 u30 30) u82 82) u94 94),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,(R u49 Z2509 49),Z3613,(R (R (R Z5710 u96 96) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6255,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z7723 u30 30) u94 94),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R Z2880 u40 40),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z480,(R Z6751 u82 82),Z480,Z480⟩,(R u104 (R u102 Z1954 102) 104),Z3108,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u15 Z739 15),(R Z7047 u82 82),(R u15 Z739 15),(R u15 Z739 15)⟩,Z2251,(R u127 (R u112 Z3296 112) 127),(R (R Z5019 u76 76) u100 100)⟩,⟨⟨Z1264,(R Z7260 u82 82),Z1264,Z1264⟩,(R u113 Z2537 113),Z3645,(R (R Z5772 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z6503 u30 30) u94 94),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R (R Z1630 u24 24) u30 30),Z7758,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u113 Z2952 113),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z550 79),Z6806,(R u79 Z550 79),(R u79 Z550 79)⟩,Z2105,(R u63 Z3127 63),(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7123 u30 30) u94 94),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2339,Z3397,(R (R Z5154 u100 100) u120 120)⟩,⟨⟨Z1303,Z7340,Z1303,Z1303⟩,Z2594,Z3719,Z5967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16256 ok16256)
