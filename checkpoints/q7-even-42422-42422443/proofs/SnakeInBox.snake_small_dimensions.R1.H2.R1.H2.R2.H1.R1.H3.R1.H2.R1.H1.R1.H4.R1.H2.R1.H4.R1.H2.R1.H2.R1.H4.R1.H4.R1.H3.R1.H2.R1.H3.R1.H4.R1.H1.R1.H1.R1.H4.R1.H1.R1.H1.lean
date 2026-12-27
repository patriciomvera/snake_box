import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 180324806475784) (lf 111057050501194) (lf 180324806475784) (lf 180324806475784)) (node (lf 16846315699) (lf 8560235096289913225252) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122371432583) (lf 14631067738) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142112669538808283150) (lf 95662612480046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16577650839) (lf 1098986070345678856) (lf 16577650839) (lf 16577650839)) (node (lf 8255332411) (lf 909834889216999480) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224996691971784712) (lf 1116971880478834704) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 1135012667535720512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 1062964968028864594) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 10469408796) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 860290892853379092) (lf 33539064504349) (lf 33539064504349)) (node (lf 68727060930667) (lf 9002902902068126203924) (lf 68727060930667) (lf 68727060930667)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 12885491776) (lf 1351843) (lf 1351843)) (node (lf 59929625469003) (lf 8559919828922833928200) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135043461982863588) (lf 9002902911963730853926) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476770955) (lf 684626311687372816) (lf 11476770955) (lf 11476770955)) (node (lf 16174817455) (lf 1135009369000722484) (lf 16174817455) (lf 16174817455)) (node (lf 137453652033738) (lf 882786900220477452) (lf 137453652033738) (lf 137453652033738)) (node (lf 68727329235005) (lf 8707908139066776682552) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 102264782405656) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 119852807848008) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986815079) (lf 882795696850501652) (lf 7986815079) (lf 7986815079)) (lf 3195157)) (node (node (lf 1269787) (lf 85767544537116) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730652) (lf 90166329573412) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138554573168868) (lf 8707610890496253411364) (lf 138554573168868) (lf 138554573168868)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 16912449608) (lf 12282355879) (lf 12282355879)) (node (lf 1071970524325265550) (lf 6789140484234552836104) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130743) (lf 6936804531906789441586) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797105876965343236) (lf 9664102416) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837769598262853778) (lf 138546787221556) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492372788973043740) (lf 738667310877016076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 945864786552963142) (lf 1056891) (lf 1056891))) (node (node (lf 83417800140907063963435012) (lf 83567984410648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639129) (lf 1135024762163740748) (lf 12416639129) (lf 12416639129)) (node (lf 62129454243913) (lf 7305712375291212873748) (lf 62129454243913) (lf 62129454243913)) (lf 3473695)) (node (node (lf 8043618171440365453450) (lf 981870486714220572) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601568) (lf 107763548807210) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129856946281) (lf 9002812838871671652388) (lf 62129856946281) (lf 62129856946281)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 1116982327987077144) (lf 13355835527) (lf 13355835527)) (node (lf 1908901) (lf 16912449620) (lf 1908901) (lf 1908901)) (node (lf 1089988771729391762) (lf 801715506637062152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710125199416) (lf 891810588928819250) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3154239495) (lf 1134986279256490000) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286613) (lf 963870381587365942) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990885) (lf 882808890453360652) (lf 1990885) (lf 1990885)) (node (lf 137455464202430) (lf 1099008064604766316) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 5838921751) (lf 864774696976515096) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 1062924286098661384) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925227) (lf 7305757411287486660628) (lf 1925227) (lf 1925227)) (lf 3326251)) (node (node (lf 86321998758028) (lf 131953073193006) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 111063828521034) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 945863684893851684) (lf 1990771) (lf 1990771)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 104463940632718) (lf 12214501430) (lf 104463940632718) (lf 104463940632718)) (node (lf 58829174317131) (lf 1062964968028889170) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727597867093) (lf 1062939679261425700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268844169) (lf 16912769148) (lf 10268844169) (lf 10268844169)) (node (lf 11745452175) (lf 963865983540887598) (lf 11745452175) (lf 11745452175)) (node (lf 1761433) (lf 8560235080896750436360) (lf 1761433) (lf 1761433)) (node (lf 16980599003) (lf 1062957276547874872) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956877) (lf 6715317487938654404632) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 1116998268757835840) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443580645) (lf 945832893736435724) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 1099005860212703324) (lf 3326217) (lf 3326217))) (node (node (lf 10330428896601853558792) (lf 10469572636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311925) (lf 909808494965243924) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314408036) (lf 9002920916466635718676) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 138554908754148) (lf 6789203553321033809962) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11476885643) (lf 684626313297985552) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 963875879145439284) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398294605) (lf 666609716838957068) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 909834889485434940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 113259898847256) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 981897974504865864) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040927463) (lf 738671708923527188) (lf 16040927463) (lf 16040927463)) (lf 3408153)) (node (node (lf 3959644179) (lf 837755298235498524) (lf 3959644179) (lf 3959644179)) (node (lf 532543) (lf 860280998456541222) (lf 532543) (lf 532543)) (node (lf 7449731119) (lf 765702102780821540) (lf 7449731119) (lf 7449731119)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 15503646887) (lf 14630469708) (lf 15503646887) (lf 15503646887)) (node (lf 16107815056) (lf 7453223270889304653832) (lf 16107815056) (lf 16107815056)) (node (lf 16577781943) (lf 8707691962986127622194) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 9664299024) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 119852807913524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778327) (lf 6936723446222775697420) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 111063828496458) (lf 1007735) (lf 1007735))) (node (node (lf 83418980840616371656237060) (lf 1080947480969248792) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711688377) (lf 981897974504915022) (lf 16711688377) (lf 16711688377)) (node (lf 13282160193960349040712) (lf 8707664924895688933396) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941)) (node (node (lf 33537050976269) (lf 9298140883638609985564) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1098976173398417458) (lf 581699) (lf 581699)) (node (lf 1657395039200723052) (lf 7748461263454904713252) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908873) (lf 136354072559706) (lf 1908873) (lf 1908873)) (node (lf 51132995624981) (lf 828737104401334280) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130793) (lf 8560235103986494619698) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892722831) (lf 864770298393133072) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 1080963973643927606) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990887) (lf 9002857861673805905932) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 1098987168514932806) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429659287) (lf 83567984574488) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109995) (lf 860278797688422412) (lf 138001260109995) (lf 138001260109995)) (node (lf 7181262891) (lf 8707709960891962720276) (lf 7181262891) (lf 7181262891)) (lf 3506479)) (node (node (lf 270359) (lf 12482723892) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 13154115676) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986896947) (lf 1098986072224727076) (lf 7986896947) (lf 7986896947)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3260781) (lf 1138821) (lf 1138821)) (node (lf 2214797329) (lf 138550679928886) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 1099008059235991647) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727329169461) (lf 9003074047650059616292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2885787659) (lf 5637570595) (lf 2885787659) (lf 2885787659)) (node (lf 16040452239) (lf 100060390408244) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 8707908112678497615880) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 7748542339243313807416) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731940489) (lf 702645110390882328) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 1080969471202066496) (lf 135801968418967) (lf 135801968418967)) (node (lf 15906676933) (lf 1044912086343974924) (lf 15906676933) (lf 15906676933)) (lf 3326221)) (node (node (lf 101715094462613) (lf 117658213859356) (lf 101715094462613) (lf 101715094462613)) (node (lf 11658900736126696718364) (lf 1062930883168428052) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 13429788193594314358860) (lf 1062930883168403476) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 138551351017536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 6936642379230459625480) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 882806693443338282) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (node (lf 63225610018867) (lf 1135012667535654964) (lf 63225610018867) (lf 63225610018867)) (node (lf 51133398229021) (lf 6125057699778824273932) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245757) (lf 1062957276816310332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161436819) (lf 131951596797976) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 1117024657037197384) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040911047) (lf 6567788569145960087572) (lf 16040911047) (lf 16040911047)) (lf 3375389)) (node (node (lf 10537361547) (lf 9150449837458353291292) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 107764958674982) (lf 1581247) (lf 1581247)) (node (lf 16175194287) (lf 6936777502612443775012) (lf 16175194287) (lf 16175194287)) (lf 3539273))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 15637733541) (lf 13825114190) (lf 15637733541) (lf 15637733541)) (node (lf 63228026183699) (lf 8707601867903835865096) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440393833) (lf 8560136024794692288562) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79174300680324) (lf 131951059927056) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864371) (lf 1135039055815114804) (lf 64325255864371) (lf 64325255864371)) (node (lf 942181) (lf 9002812825677532119052) (lf 942181) (lf 942181)) (node (lf 909407) (lf 115461875007570) (lf 909407) (lf 909407))) (node (node (lf 702645114753925252) (lf 819738699897421848) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 13154902111) (lf 1531963) (lf 1531963)) (node (lf 136905372803303) (lf 7305739396888977145876) (lf 136905372803303) (lf 136905372803303)) (lf 3162407)) (node (node (lf 85835946946058649289785356) (lf 100067235512366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 107764958822456) (lf 1630403) (lf 1630403)) (node (lf 16175194349) (lf 882808892063973412) (lf 16175194349) (lf 16175194349)) (lf 3277139))) (node (node (node (lf 40133852209159) (lf 12214362166) (lf 40133852209159) (lf 40133852209159)) (node (lf 10994736874783047434250) (lf 138555109113976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 846751502910849032) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 9003056040948131495986) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706439) (lf 79169938063376) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 864793388674187322) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925283) (lf 107761535516684) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560235117180634153034) (lf 3187075) (lf 3187075))) (node (node (lf 14429642887) (lf 83568521478168) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 891789698409218060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906726059) (lf 945863683820109844) (lf 15906726059) (lf 15906726059)) (lf 3309875)) (node (node (lf 221199) (lf 13825065012) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 129755526299743) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 111830139851395719213236274) (lf 8560181053094384680996) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3277149)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 113262180548666) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 6936606350433440595976) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676543674628493180980) (lf 9002839861568947552294) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885902347) (lf 5637734435) (lf 2885902347) (lf 2885902347)) (node (lf 1581231) (lf 1135007169977434164) (lf 1581231) (lf 1581231)) (node (lf 138003407855819) (lf 6124985642184786214924) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 9002956965054864048184) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 9150287705672744402968) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 9298276011418640646208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369543845) (lf 9003074034455920082956) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 10268876937) (lf 138548935098396) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472861) (lf 765702102982148132) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135039063399416036) (lf 6272640672762163413028) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 14362001480) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893165199) (lf 8707529810309797806088) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 1044942877098836010) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559941) (lf 702640712344371216) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031301390908245950482) (lf 131948912115764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725718556701) (lf 6936714439023520940044) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703804) (lf 1044938474623041596) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 29139004497941) (lf 819738698689445912) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308769138242387992) (lf 119852807913548) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15503777959) (lf 8560054943508725055508) (lf 15503777959) (lf 15503777959)) (lf 3522845)) (node (node (lf 14698111123) (lf 963856087936204828) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1044940128051331110) (lf 1581121) (lf 1581121)) (node (lf 16040911023) (lf 7748434241857140441124) (lf 16040911023) (lf 16040911023)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (node (lf 15637880999) (lf 138552290541646) (lf 15637880999) (lf 15637880999)) (node (lf 102158438020455122562727954) (lf 9002776794681489833992) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950943288) (lf 107764085653554) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1171471) (lf 864770297587728400) (lf 1171471) (lf 1171471)) (node (lf 29140480991253) (lf 8855301946572114755638) (lf 29140480991253) (lf 29140480991253)) (node (lf 942115) (lf 7748461250260765179916) (lf 942115) (lf 942115)) (node (lf 2056383) (lf 129755526299740) (lf 2056383) (lf 2056383))) (node (node (lf 85772108734596) (lf 9150404799263056248856) (lf 85772108734596) (lf 85772108734596)) (node (lf 94905178124558541550600218) (lf 107764958429192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16175145189) (lf 8560117993903508357140) (lf 16175145189) (lf 16175145189)) (lf 3326247)) (node (node (lf 103914386186389) (lf 11677564974) (lf 103914386186389) (lf 103914386186389)) (node (lf 13222035588) (lf 105015977672764) (lf 13222035588) (lf 13222035588)) (node (lf 16175177961) (lf 8707709969688055742500) (lf 16175177961) (lf 16175177961)) (lf 3490133))) (node (node (node (lf 9740205138888510980100) (lf 1335372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 95663149187118) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16577650899) (lf 945863683014803464) (lf 16577650899) (lf 16577650899)) (node (lf 8389615731) (lf 846777891189915704) (lf 8389615731) (lf 8389615731))) (node (node (lf 9346855575561) (lf 79170474967056) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796967) (lf 1135009369000935482) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876069) (lf 7453376395475658784780) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 1098989367538188362) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 1116976278525345816) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 738671709124853780) (lf 1548349) (lf 1548349)) (node (lf 16846250155) (lf 1098986071150985236) (lf 16846250155) (lf 16846250155)) (lf 3359031)) (node (node (lf 778255) (lf 16107044916) (lf 778255) (lf 778255)) (node (lf 1035941177349128326) (lf 108858027245638) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662515) (lf 8560199067492894195748) (lf 16443662515) (lf 16443662515)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 1237135) (lf 12214403126) (lf 1237135) (lf 1237135)) (node (lf 180326886875144) (lf 1098989367538212938) (lf 180326886875144) (lf 180326886875144)) (node (lf 16309182643) (lf 8707809048879858073636) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268778631) (lf 16107462768) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594852366) (lf 927837185985019950) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 8707754990291166740488) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 945863686236028984) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 1134986279256752144) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730988573316399126) (lf 927847081589702720) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7315693605) (lf 9002902897670079692812) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9003056058540317540434) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188937) (lf 100066027552796) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860085) (lf 107764958527508) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129722712141) (lf 7748542319452104507412) (lf 62129722712141) (lf 62129722712141)) (lf 3211577))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 12885524544) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 8707493781512778776584) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135043461982863588) (lf 9002920926362240368678) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624254603) (lf 6715299469142098378768) (lf 13624254603) (lf 13624254603)) (node (lf 1581201) (lf 105557948629044) (lf 1581201) (lf 1581201)) (node (lf 120410617757850) (lf 7305577262904345001996) (lf 120410617757850) (lf 120410617757850)) (node (lf 68726792364093) (lf 9003056044246666379320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 131948912148552) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047274567) (lf 7305649324896429572116) (lf 7047274567) (lf 7047274567)) (lf 3277077)) (node (node (lf 1946378259) (lf 1080949679992504348) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198940) (lf 1062939679261188132) (lf 138551150198940) (lf 138551150198940)) (node (lf 1957999) (lf 9002758795676143108132) (lf 1957999) (lf 1957999)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 11745419399) (lf 13825065036) (lf 11745419399) (lf 11745419399)) (node (lf 1974479) (lf 6936714436824497684488) (lf 1974479) (lf 1974479)) (node (lf 16577880279) (lf 882806693980209202) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797112474236461066) (lf 100065222246416) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376620322978) (lf 113255335444532) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12839492372788972978204) (lf 8560027917512914272268) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056887) (lf 108864805240902) (lf 1056887) (lf 1056887))) (node (node (lf 83418980840616371656237074) (lf 927825091356950552) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16711622839) (lf 1117012562409111628) (lf 16711622839) (lf 16711622839)) (node (lf 66528037642341) (lf 7453286327881157722132) (lf 66528037642341) (lf 66528037642341)) (lf 3490079)) (node (node (lf 1286173) (lf 1080949679992766492) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568800) (lf 846774592856358962) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70926084186217) (lf 6936804524210208047140) (lf 70926084186217) (lf 70926084186217)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (node (lf 15637880997) (lf 131955757547606) (lf 15637880997) (lf 15637880997)) (node (lf 1089990970752647314) (lf 9002812823478508863496) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 9002902918560800620594) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 819734302656217104) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 1116992771199664182) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876163) (lf 7748479264659274694668) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 945864779573641286) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893331) (lf 8855301930079440338968) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 1098953083654496264) (lf 138001394393259) (lf 138001394393259)) (node (lf 8255283307) (lf 7453331363877431509012) (lf 8255283307) (lf 8255283307)) (lf 3359023)) (node (node (lf 103364630364308) (lf 136351119769646) (lf 103364630364308) (lf 103364630364308)) (node (lf 47834058006599) (lf 115461875818578) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852679251) (lf 107763146129444) (lf 7852679251) (lf 7852679251)) (lf 3473751)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 117659958689846) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385855918146) (lf 127550328922204) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727597867061) (lf 1098968476817260580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 684626317392527492) (lf 105557613084724) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 1116988373153185838) (lf 16040452267) (lf 16040452267)) (node (lf 16711868569) (lf 9002956938666584981512) (lf 16711868569) (lf 16711868569)) (node (lf 16980598971) (lf 1098986073566904376) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956873) (lf 7084252369413516525592) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 927847081992372288) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638241477) (lf 8560235083095773691916) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 1099008059235991644) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345598984) (lf 10469605404) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 945837291984273428) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429734148749317144652) (lf 8560235087493820203028) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440955))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1315079680977813508) (lf 119859653066816) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12322920488879339946054) (lf 6272559592575707807752) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 138555110105316) (lf 6936777505910978658346) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13624369291) (lf 684626313834856464) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 981890277923356724) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 8559955859918876213260) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 945863686504464444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161207443) (lf 10201235480) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 119852807913544) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375)) (lf 3424537)) (node (node (lf 6107127827) (lf 864776895194464284) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 860285396503117862) (lf 516155) (lf 516155)) (node (lf 16175194347) (lf 8560054952304818077732) (lf 16175194347) (lf 16175194347)) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 16107044940) (lf 15503515783) (lf 15503515783)) (node (lf 1728595) (lf 7748371176069194350600) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 9002839868166017318962) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720901) (lf 113259361976336) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286643) (lf 131948912214068) (lf 33538930286643) (lf 33538930286643)) (node (lf 778319) (lf 9002758782482003574796) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 1044946177378549834) (lf 1007727) (lf 1007727))) (node (node (lf 86321931657363) (lf 1116976278525083672) (lf 86321931657363) (lf 86321931657363)) (node (lf 136902151184537) (lf 1135020364117213262) (lf 136902151184537) (lf 136902151184537)) (node (lf 13282196222757368004680) (lf 9002812830075578630164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260709)) (node (node (lf 51129237020685) (lf 9298239962830412316700) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 1098983324385181746) (lf 614467) (lf 614467)) (node (lf 1657395039200723048) (lf 8560118002699601379364) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162451))) (node (node (node (lf 1122313) (lf 1335348) (lf 1122313) (lf 1122313)) (node (lf 1044936279761125512) (lf 138553095848026) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 64327135158293) (lf 8707691939896383438856) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 1044932977064902706) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222795) (lf 864770298930003984) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 9150666024534118629430) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892515) (lf 891820487754694668) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 8707908146763358076998) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159251) (lf 83568521445400) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 860290892316508172) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040960235) (lf 9002857866071852417044) (lf 16040960235) (lf 16040960235)) (lf 3522863)) (node (node (lf 270351) (lf 12885426228) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 127556503724136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255332435) (lf 7453376408669798318116) (lf 8255332435) (lf 8255332435)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 4362346521) (lf 105565599039546) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 5460866824533992112136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676557187077582389300) (lf 6789203551122010554406) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5033271307) (lf 10939433012) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 100061195714612) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 9003056017858387312648) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 9002920936257845018680) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187981) (lf 7895909108658213191704) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 1135012667535818816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676901) (lf 1098955282677727244) (lf 15906676901) (lf 15906676901)) (lf 3375377)) (node (node (lf 10268893333) (lf 119857237147676) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187741) (lf 1098959680724000788) (lf 106115557187741) (lf 106115557187741)) (node (lf 139104396091627) (lf 8707908119275567382548) (lf 139104396091627) (lf 139104396091627)) (lf 3375425))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 622664) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040714443) (lf 882786899952041992) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7748461266753439596586) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559947) (lf 702640710196887568) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439150206995) (lf 5100863540) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725718605853) (lf 6272631652368769122316) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 1098986073835339836) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7748434236364146507923) (lf 136349643374616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511056563710617616408) (lf 1135043453861691464) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16040911015) (lf 882796796362145812) (lf 16040911015) (lf 16040911015)) (lf 3391773)) (node (node (lf 12550643867) (lf 85767007830044) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 107763280371750) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 882803394505752612) (lf 16040943823) (lf 16040943823)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 3473791) (lf 2617368583) (lf 2617368583)) (node (lf 1515687) (lf 117661569302606) (lf 1515687) (lf 1515687)) (node (lf 102158438020456222141603906) (lf 9002749773083725561864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440295481) (lf 9002857882564526833714) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85771571798154) (lf 136349106503696) (lf 85771571798154) (lf 85771571798154)) (node (lf 33538661834789) (lf 864791188845625398) (lf 33538661834789) (lf 33538661834789)) (node (lf 876647) (lf 6936804511016068513804) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 1044950575425060946) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85772108734610) (lf 819738700165857304) (lf 85772108734610) (lf 85772108734610)) (node (lf 33539064487979) (lf 630578720997998600) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175145191) (lf 7453313349478921994260) (lf 16175145191) (lf 16175145191)) (lf 3211559)) (node (node (lf 85837127663781805736280084) (lf 102266258800686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 107764488331320) (lf 1663171) (lf 1663171)) (node (lf 16175194349) (lf 7305757420083579682852) (lf 16175194349) (lf 16175194349)) (lf 3293523))) (node (node (node (lf 13745036271621) (lf 12483584058) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 819750793317351470) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248672278) (lf 8707709954294892953608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712016057) (lf 9003074055346641010738) (lf 16712016057) (lf 16712016057))) (node (node (lf 13892968591) (lf 79170474934288) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593337380) (lf 102259682246714) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1990851) (lf 1044942875085570060) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 8707809069770579001418) (lf 3195139) (lf 3195139))) (node (node (lf 14429905047) (lf 1116976278525280280) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 945832893937762316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943819) (lf 107762072387604) (lf 16040943819) (lf 16040943819)) (lf 3375413)) (node (node (lf 188431) (lf 688180) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 134153573490804) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577896691) (lf 8707755005684329529380) (lf 16577896691) (lf 16577896691)) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 12482936890) (lf 319523) (lf 319523)) (node (lf 1053955576127045770) (lf 882782501905465352) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187076642734132) (lf 8707709970787567370278) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5033517067) (lf 5637767203) (lf 5033517067) (lf 5033517067)) (node (lf 1433745) (lf 864793387331960884) (lf 1433745) (lf 1433745)) (node (lf 120410684874907) (lf 6567707499954620760076) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 1044936275599786040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570207763) (lf 95667712540696) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 113254932774984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041038983332) (lf 6567779561946705330196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490065)) (node (node (lf 12416393365) (lf 783712102706954268) (lf 12416393365) (lf 12416393365)) (node (lf 105565801365660) (lf 107764958658596) (lf 105565801365660) (lf 105565801365660)) (node (lf 131957302051044) (lf 6936723459416915230756) (lf 131957302051044) (lf 131957302051044)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 14630469704) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714383) (lf 9002677715489687502856) (lf 16040714383) (lf 16040714383)) (node (lf 16712130803) (lf 9002902914162754109482) (lf 16712130803) (lf 16712130803))) (node (node (lf 42333143965709) (lf 9150287701274697891856) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 138546787188788) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718491165) (lf 882795696313630732) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105000128700) (lf 1098981670956793916) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 46731190542357) (lf 837753097467363352) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 131948912214092) (lf 12953526455) (lf 12953526455)) (node (lf 9076870068535266164902) (lf 6789203541226405904404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 12550627467) (lf 981870486714122268) (lf 12550627467) (lf 12550627467)) (node (lf 11806208975238779568160) (lf 1062954526560845862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040714415) (lf 801730899799851044) (lf 16040714415) (lf 16040714415)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 15637733513) (lf 14362001492) (lf 15637733513) (lf 15637733513)) (node (lf 102158438020456222074355730) (lf 6789203534629336137736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 1044942877635706930) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3154255887) (lf 79169669464080) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412517) (lf 9150449851752004452406) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 828739303424589836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 134153572876380) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 837753099212242968) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 107761267105800) (lf 103916399648939) (lf 103916399648939)) (node (lf 16712016101) (lf 8707691946493453205524) (lf 16712016101) (lf 16712016101)) (lf 3162411)) (node (node (lf 103914386186381) (lf 113261375242286) (lf 103914386186381) (lf 103914386186381)) (node (lf 125357547602052) (lf 108864806051910) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177961) (lf 9002857874867945439268) (lf 16175177961) (lf 16175177961)) (lf 3539285))) (node (node (node (lf 9740205143286557491204) (lf 1597516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 1135002771930906670) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134423) (lf 107761267081224) (lf 14430134423) (lf 14430134423)) (node (lf 8389615723) (lf 8707709980683172020280) (lf 8389615723) (lf 8389615723))) (node (node (lf 18143082815497) (lf 963849490866470928) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796951) (lf 105558217130048) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315726437) (lf 7748524300655548481548) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8707908148962381332554) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 9150666008041444212760) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738222026805) (lf 860278798225293332) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772246187) (lf 7748524305053594992660) (lf 15772246187) (lf 15772246187)) (lf 3408183)) (node (node (lf 86441664369572614215221262) (lf 16643981364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 1062958370959122502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880275) (lf 8707773020082839044132) (lf 16577880275) (lf 16577880275)) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 1564823) (lf 12214435894) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 115455097012306) (lf 1663051) (lf 1663051)) (node (lf 2007157) (lf 9002956954059747770404) (lf 2007157) (lf 2007157))) (node (node (lf 84122371432581) (lf 16644333688) (lf 84122371432581) (lf 84122371432581)) (node (lf 11142328850567594819598) (lf 1080959575597318190) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108003719927611542) (lf 7748542312855034740744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599027) (lf 107764488306744) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724190736521) (lf 85772107743256) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 105558754033728) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564517) (lf 7748542315054057996300) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 9003074072938827055186) (lf 3211529) (lf 3211529))) (node (node (lf 10330320810210796666888) (lf 102265050841116) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 107762072412180) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930637) (lf 909808494763917332) (lf 68727060930637) (lf 68727060930637)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 113262583201856) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 9002641686692668473352) (lf 59928551710733) (lf 59928551710733)) (node (lf 138555110105330) (lf 9003056034351061729318) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11476787339) (lf 7084234350616960499728) (lf 11476787339) (lf 11476787339)) (node (lf 1974465) (lf 105558217064500) (lf 1974465) (lf 1974465)) (node (lf 137453652033690) (lf 7453151215494289850380) (lf 137453652033690) (lf 137453652033690)) (node (lf 114852675792889672658419772) (lf 9003074058645175894072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013707411) (lf 10201137176) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 136347495530568) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274535) (lf 7453223277486374420500) (lf 7047274535) (lf 7047274535)) (lf 3293461)) (node (node (lf 3959660571) (lf 1134992876326256668) (lf 3959660571) (lf 3959660571)) (node (lf 138551351550108) (lf 1062939679261450276) (lf 138551351550108) (lf 138551351550108)) (node (lf 7584211023) (lf 6789167521225479897124) (lf 7584211023) (lf 7584211023)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 688204) (lf 15503581351) (lf 15503581351)) (node (lf 1695889) (lf 882795696045195272) (lf 1695889) (lf 1695889)) (node (lf 16577880247) (lf 7305739413381651562546) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887797112474035109892) (lf 105562780467216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089971177395601554) (lf 1135020364117164084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12839492372788570325020) (lf 8707601870102859120652) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1056879) (lf 1062958376864809030) (lf 1056879) (lf 1056879))) (node (node (lf 83418980840614172431630340) (lf 83568521281560) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297241) (lf 1135026961187029068) (lf 136901614297241) (lf 136901614297241)) (node (lf 66528037642313) (lf 801722103706828820) (lf 66528037642313) (lf 66528037642313)) (lf 3178789)) (node (node (lf 15944730714125) (lf 1116978477548601372) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559225) (lf 107764958773298) (lf 12953559225) (lf 12953559225)) (node (lf 13577380161132323242088) (lf 882806693040685092) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 89620667236380) (lf 13355901063) (lf 13355901063)) (node (lf 1515657) (lf 136353804124246) (lf 1515657) (lf 1515657)) (node (lf 8929206034056095482002) (lf 882806691161636872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 7748542335944778924082) (lf 16712130805) (lf 16712130805))) (node (node (lf 9731956875) (lf 9150404794865009737744) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 100061195894838) (lf 31339638464533) (lf 31339638464533)) (node (lf 1876131) (lf 8560136003903971360780) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 9002956972751445442630) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893319) (lf 9150449835259330035736) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 666609717040283660) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315742795) (lf 846758099980615700) (lf 7315742795) (lf 7315742795)) (lf 3440943)) (node (node (lf 103364630364300) (lf 138550143057966) (lf 103364630364300) (lf 103364630364300)) (node (lf 56630687899719) (lf 115461875032146) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852679219) (lf 1044942876696182820) (lf 7852679219) (lf 7852679219)) (lf 3490135)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 131953610063926) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 1062977062656868447) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528305913909) (lf 8707908128071660404772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1006739467) (lf 4832264227) (lf 1006739467) (lf 1006739467)) (node (lf 11745419407) (lf 837769590141796404) (lf 11745419407) (lf 11745419407)) (node (lf 2039961) (lf 1062924286098636808) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 7748524324844804292664) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187983) (lf 702645109585575960) (lf 1187983) (lf 1187983)) (node (lf 100617327796375) (lf 963875879145603136) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638241445) (lf 8707809035685718540300) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 9003074085033454960744) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345582600) (lf 113260167282716) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570810909) (lf 81370236551188) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314408012) (lf 8707809040083765051412) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3506491))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 1315106070263537698) (lf 131954281152576) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12322920488879339945998) (lf 6567707497755597504520) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 8560090984400371990570) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 9150269686876188377104) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1080969471201902644) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133398294557) (lf 8707529812508821061644) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 107764756742204) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 136347495596104) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638257863) (lf 8707601874500905631764) (lf 15638257863) (lf 15638257863)) (lf 3473689)) (node (node (lf 6107389979) (lf 864776895999770652) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 860288695038050342) (lf 516151) (lf 516151)) (node (lf 16175194343) (lf 9002776810074652622884) (lf 16175194343) (lf 16175194343)) (lf 3375433))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 16643981388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 738665111853760520) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 882808893003497522) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702640716170477700) (lf 9664364560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579237) (lf 1080981565829988404) (lf 31339638579237) (lf 31339638579237)) (node (lf 843877) (lf 6789203536828359393292) (lf 843877) (lf 843877)) (node (lf 974959) (lf 1062960575888064586) (lf 974959) (lf 974959))) (node (node (lf 86321931657349) (lf 1134990677303001112) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 1135026961187029076) (lf 16711622809) (lf 16711622809)) (node (lf 13282196226605860044872) (lf 6936804515414115024916) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3309861)) (node (node (lf 51131384569877) (lf 9298275991627431346204) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 1098976173398679602) (lf 680003) (lf 680003)) (node (lf 1657395039200706664) (lf 8707691955289546227748) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3195219))) (node (node (node (lf 13745036271623) (lf 548916) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 136355548954736) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 9002839845076273135624) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130745) (lf 1098976173398655026) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892706443) (lf 9150449830861283524624) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299813) (lf 9298276005921082507318) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990891) (lf 909834886264209420) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 9003056051943247773766) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429642899) (lf 963853888912949272) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 107764958461964) (lf 138001260044443) (lf 138001260044443)) (node (lf 16846266603) (lf 891820488291565588) (lf 16846266603) (lf 16846266603)) (lf 3162419)) (node (node (lf 778273) (lf 589876) (lf 778273) (lf 778273)) (node (lf 98531217785703672605851654) (lf 127556503011423) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255332403) (lf 7748524313849688014884) (lf 8255332403) (lf 8255332403)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 12482838586) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 6051162634893771505672) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582258228) (lf 6936777503711955402790) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 2885804043) (lf 5100863523) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 1080963973643681844) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357961242) (lf 9003074032256896827400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 945857082992246840) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187977) (lf 8043483061248158040088) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 9150666030031676768320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547845) (lf 8707908114877520871436) (lf 16443547845) (lf 16443547845)) (lf 3408145)) (node (node (lf 10268893321) (lf 131951865233436) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472891) (lf 1098959680724262932) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104396091621) (lf 9003056024455457079316) (lf 139104396091621) (lf 139104396091621)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 125355399856260) (lf 13825065032) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893197967) (lf 7748299118475156291592) (lf 13893197967) (lf 13893197967)) (node (lf 8121147447) (lf 9002839863767970807850) (lf 8121147447) (lf 8121147447))) (node (node (lf 42332338626571) (lf 6715317483540607893520) (lf 42332338626571) (lf 42332338626571)) (node (lf 63225878454323) (lf 113254932742196) (lf 63225878454323) (lf 63225878454323)) (node (lf 68725718556749) (lf 6567779557548658819084) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664527037) (lf 9002902924058358759484) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (node (lf 11511308769138242404404) (lf 113255335444556) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16577781959) (lf 9002758786880050085908) (lf 16577781959) (lf 16577781959)) (lf 3473693)) (node (node (lf 14698127515) (lf 927827290380369948) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 945860936248999974) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 7305712384087305895972) (lf 16040943791) (lf 16040943791)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 1368201) (lf 131955220676686) (lf 1368201) (lf 1368201)) (node (lf 102157552558725185994768402) (lf 6789167505832317108232) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 891820490304831538) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771370446980) (lf 138548129792016) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661834773) (lf 864791189114060854) (lf 33538661834773) (lf 33538661834773)) (node (lf 942183) (lf 882806691430072332) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 1098993770953605202) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 819738700702728216) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 666607518017028104) (lf 32439015923739) (lf 32439015923739)) (node (lf 16712016103) (lf 7748461254658811691028) (lf 16712016103) (lf 16712016103)) (lf 3260711)) (node (node (lf 85837127663781805736280076) (lf 105564793733166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 107764958855228) (lf 1728707) (lf 1728707)) (node (lf 16175194345) (lf 846766896073637924) (lf 16175194345) (lf 16175194345)) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 12482797626) (lf 40133852274697) (lf 40133852274697)) (node (lf 837765199679471754) (lf 864786790262145070) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104422856248573974) (lf 9002857859474782650376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1121531563521933496) (lf 882808893406150712) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7600842263877932630150) (lf 1116971880478736400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337364) (lf 1135009369000837178) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990819) (lf 1062957273595084812) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 9002956974950468698186) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 981868287690965016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1044912086343999500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040943787) (lf 1044942875622440980) (lf 16040943787) (lf 16040943787)) (lf 3391797)) (node (node (lf 778263) (lf 14362001460) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 134153572876383) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846332147) (lf 9002902910864219226148) (lf 16846332147) (lf 16846332147)) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 136351925076026) (lf 352291) (lf 352291)) (node (lf 1053962173196812426) (lf 7748263089678137262088) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028083) (lf 9002857875967457067046) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9597722763) (lf 5756068777307456864272) (lf 9597722763) (lf 9597722763)) (node (lf 1974447) (lf 102259413696564) (lf 1974447) (lf 1974447)) (node (lf 138003407855771) (lf 6789068428839538032652) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 1062950674377703480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570256915) (lf 10200973336) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 5637767240) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 6789140490831622602772) (lf 1892455) (lf 1892455)) (lf 3522833)) (node (node (lf 12416393353) (lf 864776894657495068) (lf 12416393353) (lf 12416393353)) (node (lf 138551351550138) (lf 107763146154020) (lf 138551351550138) (lf 138551351550138)) (node (lf 138554573168874) (lf 7305658340891777351716) (lf 138554573168874) (lf 138554573168874)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 16107044936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717255) (lf 6272631650169745866760) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 9003056036550084984874) (lf 16712130791) (lf 16712130791))) (node (node (lf 42333143932933) (lf 9297861653864642740240) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816619585683) (lf 5637767220) (lf 102816619585683) (lf 102816619585683)) (node (lf 12839492372788973043788) (lf 7305649320498383061004) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139105000063164) (lf 9003056046445689634876) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 46732801155093) (lf 864774695634239512) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719513) (lf 136347495596108) (lf 106115288719513) (lf 106115288719513)) (node (lf 1908841) (lf 6936777493816350752788) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 14698111115) (lf 1134992876326420508) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601592) (lf 1098983323579875366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8855513644349823500462) (lf 8560090981101837107236) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (node (lf 1515685) (lf 16107044948) (lf 1515685) (lf 1515685)) (node (lf 1089990970954113218) (lf 6936777487219280986120) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872496543863466164280) (lf 1098986073164251186) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5301739535) (lf 79169937899536) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 9298023804341949300790) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 8560117989505461846028) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 1062977068562481256) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 864774696171208728) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 945830694914506760) (lf 103916399648923) (lf 103916399648923)) (node (lf 16712081641) (lf 9002839851673342902292) (lf 16712081641) (lf 16712081641)) (lf 3195179)) (node (node (lf 103914386137229) (lf 11677630510) (lf 103914386137229) (lf 103914386137229)) (node (lf 125357547602052) (lf 108864805265478) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974509) (lf 891820489365307428) (lf 1974509) (lf 1974509)) (lf 3359063))) (node (node (node (lf 9740205143287027277830) (lf 1335380) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 864786791067549742) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16577650887) (lf 1044942874817134600) (lf 16577650887) (lf 16577650887)) (node (lf 8389615707) (lf 9002857885863061717048) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224988445433233416) (lf 1116971880478769168) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508531) (lf 105558754000960) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852597349) (lf 891789698207891468) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 9003056054142271029322) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301641) (lf 9298239960631389061144) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738222026781) (lf 765693306889125908) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224444023324234301610) (lf 891794096254402580) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424567)) (node (node (lf 1269911) (lf 16912449588) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 1098987168514957382) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 9002920925262728740900) (lf 16577880243) (lf 16577880243)) (lf 3195235))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 1564815) (lf 113261912113206) (lf 1564815) (lf 1564815)) (node (lf 50033081294923) (lf 1044950569250971730) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727329415221) (lf 1044925280483508260) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268778629) (lf 16644595832) (lf 10268778629) (lf 10268778629)) (node (lf 11745452199) (lf 95663149383726) (lf 11745452199) (lf 11745452199)) (node (lf 2040023) (lf 945830694713180168) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 1044942878038360120) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956877) (lf 702645108243398680) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 963875879145537600) (lf 101717107957911) (lf 101717107957911)) (node (lf 15906709733) (lf 8560199054298754662412) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 1062977062656868444) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598996) (lf 105563585773596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738221977629) (lf 891794096455729172) (lf 35738221977629) (lf 35738221977629)) (node (lf 110016824881924623630630988) (lf 8707773011286746021908) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 12885590080) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 6051198663690790535176) (lf 59929625468941) (lf 59929625468941)) (node (lf 136355885498596) (lf 9003074048749571244070) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13624270987) (lf 684626313029550096) (lf 13624270987) (lf 13624270987)) (node (lf 1974417) (lf 105558753935412) (lf 1974417) (lf 1974417)) (node (lf 137453651968154) (lf 7748299120674179547148) (lf 137453651968154) (lf 137453651968154)) (node (lf 114852675792889672658288700) (lf 891820490975920188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 10201169944) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 138546787221576) (lf 66524816023607) (lf 66524816023607)) (node (lf 6912794663) (lf 7748371182666264117268) (lf 6912794663) (lf 6912794663)) (lf 3326229)) (node (node (lf 6107144219) (lf 819740899725983772) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 1098968476817285156) (lf 1564735) (lf 1564735)) (node (lf 7584210991) (lf 7305676355290286866468) (lf 7584210991) (lf 7584210991)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 12282290311) (lf 14362001484) (lf 12282290311) (lf 12282290311)) (node (lf 1974417) (lf 7305649318299359805448) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 8560118010396182773810) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887797112474236461060) (lf 9664266256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1089973376418857106) (lf 117653516222516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778331) (lf 9002749775282748817420) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 1098987173883838534) (lf 1056863) (lf 1056863))) (node (node (lf 83418980840616371454885892) (lf 963853888912785432) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526425) (lf 1135043453861691468) (lf 12953526425) (lf 12953526425)) (node (lf 13282196226605860044900) (lf 8560090972305744085012) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173)) (node (node (lf 18143888187405) (lf 1134992876326518812) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624304824) (lf 107764085678130) (lf 106115624304824) (lf 106115624304824)) (node (lf 1657386792662171752) (lf 7305739405685070168100) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 1116982328255512604) (lf 13356032135) (lf 13356032135)) (node (lf 1908921) (lf 131956025983066) (lf 1908921) (lf 1908921)) (node (lf 64327672045651) (lf 7748461248061741924360) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 9002920932959310135346) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956871) (lf 837748701165731856) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 1116992771199696950) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925351) (lf 8707709956493916209164) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 1062958370959097926) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282175639) (lf 9298023787849274884120) (lf 12282175639) (lf 12282175639)) (node (lf 102816351084699) (lf 738667311078342668) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742763) (lf 8560136008302017871892) (lf 7315742763) (lf 7315742763)) (lf 3457327)) (node (node (lf 103364630315148) (lf 12214255668) (lf 103364630315148) (lf 103364630315148)) (node (lf 47833655336967) (lf 13154902108) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986896979) (lf 1062957275205697572) (lf 7986896979) (lf 7986896979)) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 136351656640566) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 1099005860212703327) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727329300533) (lf 9003056033251550101540) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1812045835) (lf 4832387124) (lf 1812045835) (lf 1812045835)) (node (lf 16040452263) (lf 864791188308672564) (lf 16040452263) (lf 16040452263)) (node (lf 16644751512) (lf 1098953083654471688) (lf 16644751512) (lf 16644751512)) (node (lf 16846315707) (lf 9002902921859335503928) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 702645109854011416) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 981890277923520576) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443613413) (lf 9002956940865608237068) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 84122774184073) (lf 10469670940) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658900736126696767516) (lf 1044916484390510612) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 13429788191944845590604) (lf 1044916484390486036) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277117))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069256880132) (lf 136352327729216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 6789068426640514777096) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147507) (lf 6936804527508742930474) (lf 8121147507) (lf 8121147507))) (node (node (lf 7453250302387237781643) (lf 9297843639466133225488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30240126951443) (lf 1116998268757737524) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725718605901) (lf 9002677717688710758412) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245805) (lf 1044942878306795580) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 138546787287112) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638257831) (lf 9002749779680795328532) (lf 15638257831) (lf 15638257831)) (lf 3490073)) (node (node (lf 10537361555) (lf 8855301932278463594524) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 860290894061338662) (lf 516143) (lf 516143)) (node (lf 16175194319) (lf 6789203550022498926628) (lf 16175194319) (lf 16175194319)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 1368229) (lf 16912449612) (lf 1368229) (lf 1368229)) (node (lf 63227757748243) (lf 8560027915313891016712) (lf 63227757748243) (lf 63227757748243)) (node (lf 2039929) (lf 846774592655032370) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 117657408552976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638579221) (lf 1135024762163740724) (lf 31339638579221) (lf 31339638579221)) (node (lf 876645) (lf 8560090967907697573900) (lf 876645) (lf 876645)) (node (lf 974943) (lf 1098989372907094090) (lf 974943) (lf 974943))) (node (node (lf 702645114753925252) (lf 7084369463003828371480) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120780440) (lf 105014501302310) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 13282196226605860028488) (lf 882806691966943252) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3326245)) (node (node (lf 51131384569869) (lf 11677368366) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 107764488069176) (lf 1614019) (lf 1614019)) (node (lf 132507192107241) (lf 9002839860469435924516) (lf 132507192107241) (lf 132507192107241)) (lf 3227987))) (node (node (node (lf 40133315338247) (lf 12215148598) (lf 40133315338247) (lf 40133315338247)) (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531287651155091476) (lf 882808890184925192) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 16712114409) (lf 8707908135768241799218) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222791) (lf 9298023783451228373008) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299797) (lf 864793387868880954) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925315) (lf 945863683283238924) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 945866978596896842) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 1116976278525247512) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 107761535541260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906726091) (lf 909834886801080340) (lf 15906726091) (lf 15906726091)) (lf 3277107)) (node (node (lf 221207) (lf 622644) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 129755526979692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7718199347) (lf 891802892347424804) (lf 7718199347) (lf 7718199347)) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 12482871354) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 6789032397843495747592) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434528969722038816768052) (lf 882806693174902822) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033287691) (lf 5100863555) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 1116992771199516724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 6051198665889813790732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 8560235107285029503032) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1204243) (lf 8855139800492854706200) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 9298239982621621616704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547813) (lf 9003056020057410568204) (lf 16443547813) (lf 16443547813)) (lf 3440913)) (node (node (lf 12416393367) (lf 136349911810076) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021021) (lf 860278799299035172) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135039063399416036) (lf 9003074038853966594068) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 688200) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 666607517815701512) (lf 16040714439) (lf 16040714439)) (node (lf 7986896983) (lf 891820489767960618) (lf 7986896983) (lf 7986896983))) (node (node (lf 42333143932939) (lf 7084252365015470014480) (lf 42333143932939) (lf 42333143932939)) (node (lf 32439284424723) (lf 5637734452) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995575837) (lf 6789140486433576091660) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105000128748) (lf 9002920938456868274236) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 29139004465171) (lf 783709901536215064) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308765289750364184) (lf 117653516222540) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16577781927) (lf 6789167512429386874900) (lf 16577781927) (lf 16577781927)) (lf 3490077)) (node (node (lf 12550627475) (lf 85767544700956) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 105014501277734) (lf 1564847) (lf 1564847)) (node (lf 16040911055) (lf 7453286336677250744356) (lf 16040911055) (lf 16040911055)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 1908903) (lf 136353267253326) (lf 1908903) (lf 1908903)) (node (lf 102158438002440724053245970) (lf 882798994580127752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 945863685833375794) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771571798148) (lf 819734300642934800) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325524299827) (lf 864791189650931766) (lf 64325524299827) (lf 64325524299827)) (node (lf 942187) (lf 7305739392490930634764) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 127556503011420) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 8855256894083166552088) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 860278797419986952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136905372803301) (lf 828743701471100948) (lf 136905372803301) (lf 136905372803301)) (lf 3309863)) (node (node (lf 86322065875085) (lf 11677532206) (lf 86322065875085) (lf 86322065875085)) (node (lf 15302435010) (lf 107764756766780) (lf 15302435010) (lf 15302435010)) (node (lf 1974511) (lf 8560136017098110894116) (lf 1974511) (lf 1974511)) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 12886237248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 95662612316206) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14430134471) (lf 909834885995773960) (lf 14430134471) (lf 14430134471)) (node (lf 2056315) (lf 7453331383668640809016) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1134986279256653840) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 102260219150394) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 1098986070614114316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 1044946171204436042) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 1080947480969510936) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1098955282677751820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846250187) (lf 1062957274131955732) (lf 16846250187) (lf 16846250187)) (lf 3424565)) (node (node (lf 516111) (lf 14630469684) (lf 516111) (lf 516111)) (node (lf 963883583311200390) (lf 945864779774967878) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443662547) (lf 7748542328248197529636) (lf 16443662547) (lf 16443662547)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 138550948364346) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 630578720796672008) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028069) (lf 1098986072358944806) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 83572547584016) (lf 10403029131) (lf 10403029131)) (node (lf 12953444497) (lf 102260219002932) (lf 12953444497) (lf 12953444497)) (node (lf 138003407790235) (lf 6936642381429482881036) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1098979471933538360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 100065759117336) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 117653516157000) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449944167) (lf 6936714443421567451156) (lf 7449944167) (lf 7449944167)) (lf 3178773)) (node (node (lf 828746454143238280) (lf 85766739230748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135012671898730652) (lf 909817291058266148) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138554371817700) (lf 8560036937906308562980) (lf 138554371817700) (lf 138554371817700)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 16643981384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 6567779555349635563528) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130775) (lf 9003074050948594499626) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 95667175669776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 131948912148532) (lf 133603213631667) (lf 133603213631667)) (node (lf 12839352759550854397980) (lf 7748371178268217606156) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 139104597409980) (lf 9003074060844199149628) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 46732801187861) (lf 83567715975192) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 138546787287116) (lf 136902151184567) (lf 136902151184567)) (node (lf 66528037642343) (lf 882803393432010772) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 14698373275) (lf 927827290783072284) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 107764958707754) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 8707664933691781955620) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (node (lf 1351817) (lf 16643981396) (lf 1351817) (lf 1351817)) (node (lf 981902380672499858) (lf 882803392626704392) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 7748524321546269409330) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154239499) (lf 79170474770448) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286629) (lf 100060658991158) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925349) (lf 9002839847275296391180) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 1099005865581510760) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 864774696439644184) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 74773166784520) (lf 138001394393267) (lf 138001394393267)) (node (lf 1117024664621465828) (lf 882808890990231572) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309867)) (node (node (lf 846763051944411276) (lf 117659421818926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125357547602052) (lf 111063829307466) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974505) (lf 909834887874822180) (lf 1974505) (lf 1974505)) (lf 3408215))) (node (node (node (lf 9740205143287027277828) (lf 14362632278) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433647) (lf 864786791604420654) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 1062957273326649352) (lf 14430036119) (lf 14430036119)) (node (lf 8389615675) (lf 891820490707484728) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784716) (lf 927820693713305616) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 93696104730989123407855638) (lf 1116998268757803072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1044950569250947154) (lf 3326211) (lf 3326211))) (node (node (lf 31338296188949) (lf 95667980976156) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311931) (lf 801722103908155412) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941613) (lf 8707754996888236507156) (lf 1941613) (lf 1941613)) (lf 3473719)) (node (node (lf 1269903) (lf 102266795671606) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 945866978798223434) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846315731) (lf 945846087875969060) (lf 16846315731) (lf 16846315731)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p29536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1032208c3cb0821102e1e5840a88b30f3422c4fd9844a3faa799c3cf1e653f2e1d98fd887bb0f3c1ee4fc787663f1a1eac3d51f953ede2b48fb69f2b0f4c7ca4f9787a63e5a7c0c3d31f013d762818f5c9efb0eac7be4f8d87a63e327bbc3c91eed0f6e1e783da9ff3010c7954ff7808e0f6214bc3b7052d09d6112827484f3089413c4277844a09da1ebc3cf07ad107e1e9841e88330f4c20c441787a6105a315c2270c550c561da831486330ed418c431b876a0c6a22ec3d508b90dde1d9837686e30ecc1b8436f87660dba126c223049909ee112827a8583089c16042c5844e0b12232c3d508c9117e1ea845e87f70f441fd4313876a0c4a18bc3b5062d0b2611382c88587089c16142c7844e0b1a13ec22504f90ff61e883fc87f30f441fc43f587a20fd21fbc3d107ed106e1e9841a883b0f4c20e446387aa118a78fc3d31e3d3ee61128fb89ef7089c7bd4f4f876a3d3a7fac0431e5d3fce0238f2c8e5720dc395473d8e7a07ea7f8c1d904113fbe27486228fcb1fe43f2477d906e1df27f6c1b303bd3fae14480a504f114de29b852f0ce93fa60de81589fcf089c345868505913f9607780eb004d3f8e34486ba88c30f542304fe1841e0df40d281d29fbf11ac7684fdd837a039410447398f3e1ce27edc1ad0d06113424a4fd98d160dc27ebcde11a4211a46f143dd807a0f727eac5ad0b5613da638c3b502ce0c4a41ac8371069307e6388c1f039a073c6094c1f986e072460f4c71986230640e58c709fa71b5435b44618c06118250eca1d132d11860988460943b28bc1be8a1c86e70ecc1b94fd183fa067a3b0c7910ec13f3e0cf8fcd83fa078a7e5c12708c514ce29b85330dc10ae610f82b89f930f5409384609f8f1a2c1b94fc587aa11827e1c52300a2152c40bc07b10132024383c7f70e0d1d8e40b87629f83036c1424fbf89b608fc380880286eb0ecc1ba4fbd87661a2c1ba4fbb836607927dcc57b015a09ea67ac6e30c161a9a11ac2210a2e08d2385c70b155d33b62dc85b509ed2abe10e809104e52a5e6788a9719e91bf604884250df92a5e2108cec929f10cc20f470b8eb61c2a4a5c94f12962abc5478331152d2abe1928329155d252e4a7894b12720c9c49e46fd879615a437e8fb69db3108c76c4fb7843a026c1394fb384423eca7dac11b006a0bc42358f470e460512392c7f70e4917562ea86e09f67010411a4fb18a1e1ad431147278f221c9a647cc8f08da11a46454c8f990e11ac6474faf89ce13a434b4fad89be138434b4fab827e074a1e3c3b1078d3ea62d383af01b60a0a40cc845108e20627d3c6e7077d3e96280802f1edd3e8e2818567043a02447ae82711f431d6c3a24f9f9f1e1b827cec09b04e11db641f876c9f373e6c28285031dc13e6e6f385011bd13e6627b861d0b2d0bfe1d682fe9f2f028c20c4f95836a06c420c4f9390a21d8a399c8470e653e4640b87be9f1f1a1c34284f681af15cc2de40d381a6004406b4f8d8146106a7c5c5770836105c010868d09ed3e260f880fe9f0f1a2435e4f85834e125a7c1c5a70b953e06051841c9eff141c2b7859a9efb1a0c0d6835687b7011c1ed4f7b8c0604c41624f798be613dc31e8626846313fc1184f778a4e01541f74f75845e3dce03c8f718e8e1c1642087049edf086417682329edb00dc08880ce9ed700fc0ee81569ed3044c0684f678d161b827b2c80f0e913d8e34e84270b1d3d8627184dd07f13d7e34e846d0c313d7610c803304653d6e2b2858a9eab00dc7aa4f598ace162a7abc1d70411203e417880e9eab043c0684f538d3e18627a8c74d045d3d3e3258173062d3d3608984489e97072c06247b38f6620fc3a244f3831e08221efc4f309c20f7a7a4c46b0236051a7a3c50505e208ca391c74b102a1c8a7a2c7b3107e1c2a7a1c6630dc13d060af863303163cfe32f8f3d8e5e1fe441d41598d1212920a9c1590026054a79dc0a101993cde2af85918cd21b822c6c3d31e6d133e2c884cf0b193ce62b284210b1d3cde2bd80ad08353cd6091812104111d4679a87508eb316ec22047018e021d623d4c7f70f51205e42888168f4320fc3d946f18de21e8279ac83f10091d6e41f875a9e6714441ef47d182d2082237cc6f90fa1201e29183ec8deb1bd4403476f8df21dba3d1c6f50f450f661e783d89e63146479346fd881e1bf43af480d8b1e1ecc41f880c8ea721043a94f2f8a163caa796c3cf0a2a0f7a3ddc12502ad1bf637e87ba8ebb1d4c420875c9e570f3c1ee45a18b4232ec2858cc29e5320fc3a84f27844208d238cc12702ad1686286851919e505c640f871882db05b40b880268b3b168426f859c9e4b05bc0b5802695b705940b1802692cb1a244acc1b50949210e06d810083ef07dc0f8867f06b21aa43c3885110850f061d483c08c57049416246258c561384312494f92b225941978323129d25964ac8adb064225924acc32d063e0cac4ac4f2383fa0792790ce8508463a0278fc1b1036a107278ece81084a3a2278dc1ff03c908be10c822e9e33088c27482bf04993c5678b8f151e32376c1668e529e2f3c5c17182cb05be370278cc2d105ce36c278acf151e2f3c5c16b82ed1b5d3c5e6e782d31c953c566e18e4105b639f2789c05f00c60822788c03f02ad3c3e7878f11005600bc64b4f119e1e309c0198c129e1f00b401880351829) (ReplayFast.packedGroup 6 0x43fe1d983b5058617842fc8617177943f61d983b5022e04641608baaa1f73cac87c8047033d43e628583dca1ef17dc1ea50f58b4e1722577c389105d0eae1d5867f0ffd2a765778aa306fe2a72577c38307122bba879c7790f2543c63769019842a4062829c60120a5075605d820d03a943be28a8ff8a1db18cc32b50eb8dde1c7c0a2505781c6415a874cf710465439e0df86950949021607280e7004d02060d881af010a020401350e59ff60f0a871c6490635438631c81610601437e0af863308e543763be878aa1b71d3c3a150d98b4a172286bc32902ba18d418050d582e61212869c6330cb5282e0ae815f1415434654b883f1d91433e097812b041143362c28a70a19700e40a850c984260e24373832b077d431e1d981b3041141be0d98374a0d301d48374f199e3241a2862c241052d426e0b0909aa187157c13550c1a13e3c5285fc04702a942f62b88278a0c30e5c83050bb83663f1a85cc5f90c4d42de0d384ad1f553e26106871b0e6e3e2285ac73f01fd42ce01b80cca0c7083409c807520c60632854d0a903720b02858c04f047d42be03a818aa1533dec85482c2a15b15e413d50ab8272082c0e950a98c021292853c039011542960b58312a147001c06250a1855a3df284fc125058142760d981e2a13718e417f50998036053a81dd03b0f85425e0dc8208a12b3e740805093846e20da848c19b02a5423e02785250e8142361d587870dfe0d5c0ad82ab062d422e37a87fca11309cc02781a38df61d7a09bc1370345421e36c86bc9e67010c799505587664152842c0391eea009a841c03d07b142063958797078541fe0cc8152a0fb137c2768626a0f70a9c2ce403b8076144c79350798a12189a83bc3c103aa1cdc3cd507581ba03fa839c5170c4d41c60d781b1004d41be0ae818aa0db06d40f2506b8bee3f22834c30d05891cfe0b8873ea0cf3e4421647c18fd61f02832c347078d418e81a8100a0c306cc7de505f8a2a189a82ec6d50d79416e2c787111025190e32186e0a0b3101c82bc5a908594156347837320a717f437050518b520a0a827c0451e4d41362a5904b8dea1d1a824c68b0d793d7e06d85a71ebd403e1c5900ea08f036c07f50458ae209da821c6e707821aa4820c8250f2940fe344900ca07b05340a58026a0771f8423a503980ea040280bc5a7202d40de02183d8a02f1bb480b50358e561c5a0f8c1f1203140ce7d490319f261c4a817c203033d40b63418407092d40ae7928318a053038c21750279e8e03fa0d1c1a303a5409631c816108e9408e0b383169fd716947f5502181ba10bc1ff85caa03f1384162501d81b6406280dc03f019d40661e08ffb01fd405e7ff90079f821722426c5850dca12ec0d3867d080e1aa480384968e631fa4398473d8e661cf239cc73910991cd60ea873501fd40560b383189f133e240ea50138a220f5a808c15f0315403e37383c0a01b06d4253500b8b4a10b2804c53907f5401e3c8884aa00b140c7ae90039eca163a800cf93050517360df8695094d171e2e686c50b8d3ffe1078ffd8dda0f027fdc71b0f353fae06e842c9fb720742e54fc38d12129a7e0c79d10453ed6397879a9f4f3d1c0804f9d8f7e1c4a7ccc5a905091cd60b887349f1719f424a4f858ec21d0a7bac05700b208223a0c6fb0e813d8e0fd88009ebf03fc2e48f478e3a208a403c67d100d3b6606e8100929f04c430182c690af003c00d815690ab0f4c4a748538a1e3e62428c3ff1f85213e0178f74908f14047af48458a023d8a420c4c71fb520fe2128ed8906f0ebc7e0482f87523e9a414c2191f69207e2b48f9c900f131c7c247f98792201a3fbc0351e8d08c610c82308fdb0f4c7c5422b843208aa1e1c3a907850a0e1d7828284e708741394271843a09c2209c3cb08251e7e10a884287d30f241f443ef87920fba180c3ad060108fe10d823e847b086c11e4285875e0a12140c3af0501103e1e5840e86070eb4181422d843208b2119c21904650aee10f82ba877f0ea41df43bd87520ef21ddc3a90775115e1e6845687d70f241f543ed87920fb21f8c3c907e1114e1e6845288b70f3422d4455879a115224bc4c7092d10b6265842c8f3b1e7c3ce47818f3e1e023b5c79f0ed51c763cf871c83f71fe40fd47d98ff21f6239bc7f90e6d1f1e3fc87c68f231fe43f6471b8ff21c6a397c7f90e5d00363c8800c8e9f1e443a747118f221c42384c7910e111bee3fb86fa8fe71fdc3f9470f8fee1c3a3e9c7f70fa5207640f881c8f8b207c3e24767903e1d9a3bbc8370eed1f8641b87e08f5f20dc3d74825908e21123f5c8470fd51f5e42387d68f13211c3c44775908e1dd23ffc8510ffd1bfe42886fe8fd321443f447dd90a21f723dfc8510f7d1e1e42887868ef321443bc4815902a20a23f8c8150fe11e3e40a878e8f0b20543c247b7905e1eda386c82f0e191e0e42087828ff720fc3fd46ef907e1bba3e5c83f0f951b4e42986d29007215c369480190aa1b4a3ffc84f0da517c641285f089b71ffc26d47fd8ffa136a3fdc7fb09b51d0e40184da8e83200426d41fb8e8607ea39fc74103f51cee39f81fa8dff1cec0fd400d8dfe003237dc6fb00191bde37b800c8de71bcc00646ef8dde00321abc3ab06ad0d661d58358892b131c24a4473899211ca23ac4c908e910ae265842a885f132c217440d8796)) (q (ReplayFast.packedGroup 6 0x1fec22c85670ad212445f7910517bd21162b38844a2d33d942c5516787fe44b2409c58b2252204a8b2c079101215228b1cb5900562db28b0c5230a91457e02d9142a2bb2d641ff8bdaa2b717dc7e2510b864a230a06fc0df04ae442a8accad306522bfa8abc66f0abd449e0488093177e449c5ef515585ce08ca8a9c5d90abd442e06f824f221545462b48f851f6d453e194833114014536273859ea20f09dc8838274a2471c1c896510ba246442c8a5cbeb09fe2e6a885d1232216037a39dc77d0e75452627385968f8b1f143f151398a1e44e28a3c4dd09ce166a8a2c111228700e40cc808aa283057c869913f9e7a061a89ed0f50ec620da899c4ed0b3d442e8858b9aa25b014403d51258caa27ea885d1252266442c5ed8beb225a148c1da83b1005e0ffc02882330e9a1d1c38386f500f6152c0bb864f12960d3c5e851398b2e44de2768622a26744cc5cd8bc5226e0b4c16c82cd17e62f545c18bd10a1e1ad489c513b8122443249cc177127144e61da83b70c521894274824d069a44d6007801b02a944968929135226644de5cd82db178944d6892910b17b62fac5cd852304aa2d641ff802f04661d1c37a854b0caa094c5e85125a24a44c2899c3b3076a0edc16182c109d2006c126513187660ed45f98bb1178944968928beaa25f02440605125a24a44b612a8b58a2571bd42a45125a2162f6c5cd852307fe01441e4821f0db20e9c100802f16a22fbc11791250e8a2efc378912707de2f7c23885650ff617842f78be3094e1172894c74f045d449e1d983b70af602b413e51258a46014410f8567045e1d143a687470de21fec38386f50ff20fbc2f785ed0bd201ec2a4854b0b4a437c37487e51001448e06f83d7076e0ed426e824d2243003c1ec5101a202211a845d08b0a95447e2b387faa23b25cc88cd11915cd446e273841aa2330c941948b08a22f1be43d3504d89fe41341184f719ee208ba88ac7a30de524ee08c82d91275444e21480f70b7e1122888c7450e9a1bbc39280b7028d443e3e9874ca21b1bec3a6510b876a0edc29c80670499442601a82e5030224ea883c4e700320932882c56f1f01440e0458019019d43fe3a78232a1fb024c3a6870f018943ee29183e8a1f301741fd4f2f812603125dec5db0b390e161c28a128c271d2c40a86129777142c1eb4baf87660ed45d6c1310c060b225d5c56f0b2d2e5e0238f2e8b13203c2c44b7b8e1a03025b4c3b707622d5e2ef82a894eb0ecc1db8a74954328bc1928a0e951f0ecc1db9044951b07741cd40df95422dec5468baf1756037c5cb820504be09745ab819f175a060448e4a8d95422da406f8b97076608041d88a8d151e1b645dccfb30a2e1ada5d5c3b3076a2eaa5b4cb7b01be2e5c1d983b5176e2ebc5b48bab85de0b545de8bab176317e41614b6981be2e5c5da8b6916f62edc5d781c90402077c1d88bb113392ede5da83b304020ec45474bb181be2e5c5da8201175e2ec40ef8980976b144c7d94bb187662ea61be89e895432ec41da83b3213e2eac06f8b97008a1b641db83b11e4e137c289827717762ea455086b707392a862bf8bbd0db20ecc5d786b905ae1a7c1a98aa09763037c5cb8b4f808a08d254dc09101891c36386874881bf43fc5d580df05b22dec1668bad05b62ef439fc3b50762066c338834e81bf037c133873f17612a3e0f0839a951b0ecc1d8839c94eb028413a4a738a8a27ea49dc1450e4608c249cc64f069d1cfe06f873f04ca2d5a39fc0df07620ed439f834f177213fc87f8bab005e08c43a5881507ae193c28a8511177a2eec2f286130d3a2eda39fcbb901be05dc1a6819d16ae00bc118874d0e4a1cfc5de85150c4e3cac2fb804700862ed45bd8b69023605040e58bb68e7f05dc0cd8b7b21fa05142368bb68da70ffc291805107dd037e1148bad01be2ec436989fb0e7e2ee4135865505f62ef249bc035028a222e39182328da71b4c39fc50b040a43ea369c6dd0cea0bec13543dd876e0ec4154435588ee3f220bdc52d07f5037e5d683b50762252c06f866f02f50bf6093815482f72eb406f82fd21fe2eac1148bb904d613fc11887450e9a1d1c3b687250dea1b4c0bd8b7a85f714541ee417ba1fa01ac1da83b11296193c5a783b3074e0edc08a817b127a24e449d89371142050417d80db042a04040d2873e82f70ecc1d383b5076e05ec0bf8355064a2a3453982b911ae135434085e901b604042a387130b4e1bb43ff435587660e9c1db83b114ea2a6c46c80db02021c4c7c986ff06aa0a02369c03902aa157600d83ab822a022a17ec0291e5a2ec206fc3b507622eb44a586dd0cea037c0148f2f1761037e5d68bbd076a0ec44a586dd0cea0eac2ae90ff17561794282864f04661d143a588150c26037c87c8bb081bf1a645d690ff175608645a783b3076a0ec45ab80df151a2a3c1bf839d175d037e1d983a7076e0ec417e832514ea222c54d8aa3155a0adc33f80710b4e1b9436986ef0ece037c14243ab876a0ec44a5855d21fe2eac2f285050c9e2d3c1d983a7076e24f449c893b126e252417e85a70dda09a45ab802f04661d2c40a86130cfe0dfc1d586d30f261d9c1e081eb050943fe1d983b507620b0c1608f7b213e17e408b8bb516f62ef423582f1006a1414119874d0e961c9440a814521fe05dc327834f12962eb2880c8150e95) (ReplayFast.packedGroup 6 0x1c9c006cf49028a28dc0388abd112202dc00647058bc6046c22b845908e212441fd841d091e05dc0a287210e0a31648b38df298b3211c62c83ff1bdd316658e912d084a37aa612c42517df0ffc58e47538bc6046c1f2c2f107c916862f1811b079a16843a98bef07cb08cc3a2874d0e961f2c392881507c92fbe1e685e30ea62fbc2f1811b0faa115c23883fb197a0ffc55b4bef879a178c3a9811b0e4e1c040a28181196e0b1417b8305196224ee29290b08ea70bc417782e9058a0b1c6628cb9196e0bdc182835b196232cc10d8525009e159c7df45a18b420b741788cb48b43178c08d8ab707fe168422b845908e212441fd841d19f2124c67e45a18faa1f2c3a7882704621864662869d198102d608d84e109f213740148013001e02d46638c250b4233442f782d9127608cc0bb87450e8e1f2c37a845708e20fec2478d030c9e1bf629183ff0a95168608d8cc72212337c16282f7060a332c292804f047e2fbc11740b58236138427c802900260f3405a8e11192a08648848ea50dfa39cc2d082eb058a0b1c75f82f7060a0d6c7138e3f0a4a013c048823f0de71d4c37945a19c22086464a85a104651bf608d802905b208cc3a68725028e072c78540b589c213e40148013016a314c4f982d905d6318c63a82c706a20d6c8d08c5880df024c21286ef018201bc58e40b589c2137c27c84dd0052004c00780b50dfa109c70546fd82360f3458e889b07fe37d41fc83fb086210a42388dfd0126159420787bd0f721c9c00686f9009e01c422b8da3028a17bc6e08429058a0b1c18283511b9e0b846ed835b1b5a1bf42188dfc816b046c01480130022003c1e68219045e44243a2874d0f421f2c38385a105b20bac05a8007009e01446d583f907f610a4238845708aa135c248841d1bae37c6212840e9b573a3c7318dab1c41375e7498e671c4636ae18282c4816b1f2c79486f10052004c008800f079a1bbc04880931b560b1416382f7016a0ffc6eb83fb08e2115c22a84d5092208fc20e8e23060a3a4a6ebce3b06b63ad205acb1d016a01e26d5c011001e399c20e841b092210a422a847107f6398c69cc3ff0ff116863a68725028a2adc55e80712221068e27084f90052004c1e68d390236068c7868e0f1a2e324c2d08d9f843200a400982d905d60b948ce8e711d7a3a8c18282c71c4a0d6c0278e3d227608ba2d0c11b00523d743a68725028e072c78441a389be13e426e80290026004400781a31c1a324468a82f11b56178c08d80290022003c22b845908e212441fd841d1dd63bec02880931b3d068e2f1811b09c2137c27c84dd034616846eb84590922107468384931a21375e1788daba1fe1f526cfc2f10432178c08d83cd0dde003438f88270faa0f960a2861708ae05dc8d141a382360f344148c4f07ca0b7417782e91b7a375c6e582c5058e0c141a8835b1b3e36ac10d804f0ace02440d18aae87cb20a462785e302360f9422b87cb104e211c70343e59052178c08d83cd08e20fec6f88051234a2c7444d83e5233e1164248841d1bf2024c2b28740a33f1f543e58727104e051430b8177233d46962138e069053178c08d821905e220a43fb81770e8a1d2c3e5881508ae185c8d1c471233f193c2474d399b2636546958cab233e0b6c1768d471ace0b1c1a8835b1a7246862b3822f1f422aba8cfc5e31eba1d2c40a86190d3a363a8cec2d9058a39c286ac64b21a9466e26f84dd08620fe48ccc019083520360498565084a20342075187872e3eea8a9c033005e306a5f7c7530e8d2f9e37583bf17b7461432d488b9736025c8c38bc516da2e0c01a82d90232222c5f38bf317b61d14119850322962fbc33786b50bb644e25edc0df1e521db415c84d50bc217bc11f8be3009e01545ac8bdb006e043c23b91531f892f9e28285e504660ae43b6874491172e6c8cc8097178a037c17c8bd102322e6c16c888b17e611b45f3488b806a0ecc1da83b10ce20e6c1a781c302ee099c0a0914b1115466604b8bc505b227ca8cbc5090bee19bc3135195841e41da8c9c11301a546464458146a30f461c5ea518f8a1e18a28c3cb6d1736025c5e282d3076629d48c38bbea31b0dfc4f5518b8ce2189a8c4c6710c49461e1a989e8a30b1e7441e51838dd6196c41e91818f3a0f0a8bfc6eb078502561c58a1e80a7086c04a8053001944de26f9136a2fb04445ef4097812e2e6c1d983b505820b0c8bdc01309c23c9a8bccf29047945de32a8a1c812f0aac04b85052261454e00f80d0a20700640684f418386034a5efc03722052ebe009801f019d2da600f801301a12d462839152874f0ecc1da8bb0812f45cc5ef8baf05562fac5a88be3170600d48ba8b6922f245dc11985e308d6046c1e680df04360e9c3a2874d0e961f2c392881508ae11647a481450c2e1864319815f0cfa12cc0d3820b0dc6197c7a0883b009e1e440fd86ef012e125a8bbc0f7006a2db48bb80dea2f30aac898517784661d343839177021e2d628bbc04f030201da8bac2f122613d4e23585e31ea545ce1d983b5213d45c687f882ca2671384899516f846e09aa8b6c5df0abd45ae11b806b04d51576009855c97bf0aac1d983b517be427c89882f117052f7e5d78be3079a2db406f85250556086c1d983b5076e0b0484f82c32262045c00f8b830bc213b401a846b04fa08c45df87450f96))) (q (q (ReplayFast.packedGroup 6 0x1dfe2b8827a8ef713fc89445198a32012479547718ae216623b0c033045d1d7e09282c687bf004c1ef475389ba45321edc51107b51d0e27482c48e830494393c5f9058d1c8628b8fb28e3f0d6c1ce470586b60e6a380c50b169e1ada37bc12502a91aa62fc86288d37038c82846518236178c3a046318b160f0a2d0c6ed0779162e7ed87988b0741043534541824e117a285c513209d136e2b7841683e312ec05d820d0dca0e2c0f89076892318cc0af86eb06620f0c3cb872b0fc220d40c5847507fe197a22bc695037e0dd2228c0672011112e1a08318881f433c7e2423d80aa08f2204c40905b60b746134409985a0bc461f43ed89da09ea1f3c70f1ea10f961ad8fb886b3445c2294333878a0e72182c68909410c062b8859a84fb13fc117421f8bba166a0fbc56f083507162bd841c834700341eb403da09608ba006c043007a012402380290022112c28a85110a1600240068c8f023b0044014800d023a11ac2348d12823b0044014800d08d211ac70580110052003408e846b08d23c2a08ec01100520034234846b023a13e40d18029045e1d24407874d0e1e1d143d08ef900a7159421280b500a605e20d1c02909f208bc3a286f109be004420d8429038e11ac234919b1dd1047608d84e109be13e426e83cd1e1a383c68b8c931b3e04720bcc093084a030208ec00f1eba1d143e58f290432046c0148011079a0474712804f0dde02440498e3d1dfa1074248817904fe08f426a852708b63bb423883fa82f3004413c411d801e3d743a587850e9a1c943a287cb0432046c01483cd023a093417b82531d4606041998141066e083c37581c9038a0f043cb879b106a1e4432b86c90c6618bc318845b0ff6159424b411d84fe0a1c7d18e3c801b00346ca84671b1d023e1e6811d011e1bba006c00d1876119c61b4071832e0822006c4df09f2003403881791a5e362420d822f08521d1437881c7086236020bcc4df09f205e40d184671b09068e20d822f0e8a1bc421481c708ce10c46be407180e2365c2338d9080e301c4697817988ce34a2070c28704f101c62128565012608bc3a2874d0e921e84387880f016a0304029d1130b15003665784671951002626f84f909ba00a40098011001e0f340d1800d00a600246568c97195e08642f180710e8a1bc43e580e1194a15943fd852319460fec2388453092632a20a2c3510591038620e841b092210a422981c708e20fec65140b78a4a013c11e407189f208ba004c4df09f213741e680091b2e34b42f1821900e235fc1ff8b1d016e1d1411740b78a461bc43fd81c7081210a420d8d8680e3178c1fc83fb085211c411780b70e8a361c3e58071083902de049822f0e8a1e8405b84231b2102de20684931b2101be1ad82c68013137c27c84dd001234bc2f1806f1a460fe41fd919b085211c469280b50f721be422984931a5101be1ff8b1d084e34a2004c22f0e8a1bc4004806f1b12106c2188429038e3602037c22f0e92203c3a6870f0e8a1e8410c83cd01261594212806f01c211442084009845e1d24407874504320f342f18009016e03862b284250ff6162c2a08b1c816f29142138d848013178c117874d0fe61d143e586f1083a106c248842908b2114c004847107f634e46be869d084e12f205ac0930aca37c2038c49108a5014e27c83cd1872309c61d8c130bc6014c7ae874b102a186434e8c3680a7086427084f905b60bb41738c2d186230bc16282c7060a0d441ad8c29185614942b38f850e41003627084df09f2137401480130022003c08d80b50bc600344148c51182a160c62180530faa1f2c3b0882700e20b7461f82c706a20d6c3908c3c80e331442f188471899014e1e6845708b211c424883fb083a311c6248523012615942128b1d11360f9c3a0400d8bc6046c27084df09f213742d0800d07ca178c08d84df09f213741e68053028a087c16e80e10e4a1f4c7a481cb00e20ffc0288b1d016e1bea0a2c4df09ba05143e687cf0f461edc0bc84251b6e106c21884291b6a071e29183ff00a20fb20bcc4dd163a0ffc6da83f9233610a46db80930aca103a0a2c45708b211c424883fb083a36d46128db681c320ac2f186170c9e038438f87cb0e09038641585e30c2e194432a864f00a6186434d88470b06046c1e68f49028a07140bb8179038e1be46dd8771043e0ae407082ba838f115c238848e81c30d443ab80e10a4a013c11e84db04fe159c13e8da881c31d7c180877b0efe1e243b383590ace024426d82710dee147c070828480a7178c08d83cd174a2e8c6df82dd0e020ae415d87431056186430b86e30cfe193c32887050faa1c9c7a481450392071c0e281cb02f21aa4424884b0efa07ec0fb80530caa0c023a1c7251e92072c70447018bc61dc43b687d3104e185c32787048b070bbc7a981c910561c947a4400d89ba13e43a985e30236138426f83cd001a0bbc17482c5058e1c043d587d51016115c22c847109220fec20e882d0a460ffc02883ed0a92226458e84070e86160c6fd482d86a2371c6e98df31bd60c141ad84251b3a369c44d852522a11c061a882f70ec21c0449d882d060a37346e1872106b63692416c3511b421c846cd835b1b311c862b38aae80e3115c23883fb1bdd003608d83cd00e220ac4168725001901c626e84f90ea6178c08d84df079a185c32787050faa) (ReplayFast.packedGroup 6 0xe244e551d38dbe1b5c8e351d18ae6106a8e7c09f013a08228e6c00f002203d282cc12d06ba0b0223ac63307c6416423a51cb8aea09e28e4c0a90411471e299824c81ab075c06a51c5801e006406a51c3807e212406a51c19c4619728dfc57504ed464619791909e77010479d51bd870e42da3e1c0750f8546ee1908a00a3731f1c3cd47c387c640a43e187af080146de1078387077d46d606d89da99eb13a427685bc95df084c3758aef096a0e245ed87950d92209467a51b3944a288c2038a2aa363057431a9128a35f0cac4fd4ba9a35e2ea44c051af870e0dec4c251ad8c463c52864c1bb04f12f6e19890c90c162f6a39cc4b90e7111be25b846e9f5706941c08faaa35715ac2cc51a98446089c18a51a78aea30928d2c56b0b35468e0178f731b4d32c62db8cb0a34326541c58a6ea33f1b8c304865aa33b0e344c35191827a1834894518b807e05428a7ca21064a280a550d14f1541217e42e885f09ed221e442888709ed40ee06e903a831b04f4306818c8d87348c48e892b027e2412330c5f70c4d197633086c30cb945e6007824c906706d40f047758c121a9a3b9c0f504110bce156863505e61dd43b981ef22f11dd617987730eea1e1c41983570d8219628bcc7791b1d45463648cf4a29b029413c4b2f96662cbc3068aba968f2d1c3068ac08f831f046db513f81c640ee0b0903aa27b19f40d387398d4e1ce40e9513b8c2227ea352c835104a182c352503b87c618e481d4729896a04f43088729030d1f5e3eb8331065a24723ebc923065e27aa394c46f0fae1ca2894d13f0cb5449605d8988a23f007c00d80f4a22f36dc51d4f6782e60c6a712ccf919fa0ffc2044dbd82c211ca4d1ce251b7a268a712c13902762b2a6dec13d1385348e6918e251301348e09c813b13e533e667c8d231b7a383a60ac0510da6305403c440988123d9a352c6a50d92196a6dec2dd05e236f2889c6db069219d2888c395058d44260bb8139123140ee81d842e959b057c56650ff896e33c2681c01f0362340a834c15f20d143a60ae8d8ea163129c25081b91f8941de7da89c4a0d30f8c31984749a4733e46954cfd99fa348a82cc1f3085d37761ff8ddc80ef43a403b504d8a464132828cf3502e9411e0968208a0830cac19289e6a05b3c7466a5021949e3a7e351869f1d3d407e4ea83311235407629383f0a01f06fc0db8462a01300bc6d383ff00a23dca79ec18b1e7a196a7edc17306313efe2dd84489f6345e43a24d018036022a611cd1518460ffc6804f31872e1af22c4c5890e9108f6293823c9dfb04b47984df5841e0e2c4174db580660f9c897400380660f9c00148e58ce63bf2204c229081230ec16c8c628f671ecc20841e9806a08ba0c6c66110761cbc0c4c18d03d20622451c8e51b6a228419188a29b6b0ca419788d691cb23944fd8321115925ee4bd89fb152a0ca44a4497b92f60cbc191895692f72bac190897a9a4737d469182dd1b693bee04f8efa9f4306c40dd83a29f0b06fc1bb40c38186379a79fc6351e7e37aa05bc525016e1d463a885489ecf10246294eeb8dd6084c7754f63877e461432f4f53837e06d41d14f5180ca11fc1fd4f3186ba0b1a78cc6e30c16196a784c63502ba3d8a77ec6710a353b167628a0f063e28ba77dc1db01991ea63ab87a91eed3be624483f49bf700446fd4eed947e0cc45104eeba1ae43cc1df402d805a3112774c36104f53b16191832d14013af64fe858513dd3a4e1f184749c7f3cd40a74e3d87fe3b1271dc9f314c2182c52f4e2784820c62712c13d131d031e1bd8a168187378c2108dde8007031c00180c29c4720d440d4a1f9c460e241bd8a1e9c47284c1c18a309c43377c2128cba9c0f02840684dfd949e285c1bf8a229bf700640454df98c2218345384df388663e320a3c05d07f1002e0a3800b018921562b988549be3169c89e4def80c63c626f5c21120d1375e10a901c9afb14a46be4ccb825a332a628c03518a1310e2878c429ba70ecc7b347f784321fda6dbc0e320b136ae0d6902c9b5308548234d2582de34926d3c02f04f9112e0b3844a9b43083c8074d9f873a0e940d983769b3b3cd40ab4d9b807206640aa4d998a5214ac3704d8f8c6a0bfa6c3c06507ed36160fe81e09afb15ac28384f69a7314c41fc406180c20822692c2470631340e0aa81e0992b046464a4cfd99fa0b6c16c8d8099fb35041788e6299f333e473882f11a8d33e616d82d91b29332e1008cc5a0a60b1a660c0e904112716109818687a3088c1e885391f1d26761078215042622724b0cead08423aa248cc919027a271249ec99d127a2a9c09c8960927b04fc09d893c933b242c4ce813d135932f615682f49967169406e879b0f321c6c3e3881d20420402658c5b309ed32b606e85a5085d3296050827a99471b5c35b42b98bca0ae264ac035232131d62f78ba298b3143c2b88c4298a30b941194c4d8a1e3ec435a84ed0b31207e10c87f71f42207a624c5172315311e3d4874c98871ad42cc4c3f83ba406a30bc46b0c2d30f60ee81529873006c1624587901e161a615c125185300fc0aa4c25814209e260ac7090f55304e28786269747087427d911e9137049480f904e91330cac0c38fb5077d22462ee859c9097178c30b4849803e053a416c04f109d20a63d080b4904f011479847d385c644923c4c5250a91)) (q (ReplayFast.packedGroup 6 0xe9c5e2825d17a20be41da86dd02322e0c5a78bf30cea195450743a7874e09745e843a781be0ecc1da8bad012e0e9c8b98be3224e2fcc5c183cd023611ac01882e921d6097c5ac50eb8436013c0c090eaa2d3140c8b49216a53b28145118327149944fe2d4913ea2e3159c2c7504b843a02443774fb181423d5278cc5070ae2176c2cd4cbd8a0a45c47b9482f8a0e176c2cc46a58dce0cb441787970d4a1e5222cc11b08d6178c22c4a9789fe369c82586fc90633ec4117477986460ab431a867f0ef220c478c47798ef21e1c54b478b997a1e2a85ac1b503c530ae85d81b31f7630ac0f14731895a42dc39888409f8f036c85a47eb872a3f1a3efc7eb0fbd4a6e1db85b90dc14a6629683f4837306f40dc52978a2a188294ac50f0b2d4a4e34684f7082a129a948c5151e56005427b528f8a2a0f5a2b4c3d30a1e15a20dcc1b9004d3cfe1948f3e8d1b1a3434884f69093004442445d3854e034a2b4c56f09ed104e2e986e08137132c263809b0ad2104a946c25517654a2e12f8b9ca51309945e95275881649d425e52878e9e485a942cfa517ad4a0e12f8b5aa503159c801527f814600fc068527d8146034293dc2f10461103626584c7081912f626384bc88a7131c26485e308a549e61f8852704ae2eca93bc01b1f8912f634e84bc8817132c2638565081543ee26584c921f51036049840c897f072c25f4455898e132408d8454a4eb1e843f75273824e009a0d4c05107d502663ad809904e606a437744118aca1042938c7ab24df1d3c6d3455381c6154a936c61d0c3e32c2935c3b50c821b820e2c0ad038949960339264a4d318fc33a4e39802a00840684e379e2609326d9cdb305e20b6c69f4c579c6e38e41ff8c569bbb31146ee8de4a4cf06740cd8e24a4cb14e41fc52638c1628fa856c363215936ce69082dd1b652cbe82982c2965b2cbc89d8ab70c162cb289dc609227517ee2ff85fb0dc137862338de0a4c32cfc55e860b1679497e2fa85f30dc1434e10a86eb21a60f0a92ec5170c51496e34583769f33038c7cc52598a0e157a92bc7330f2a0eea92ac63d0c7613da929c3c303e61e5c39590aea4a3085419290811bd5439610a90e4868b0d1480a4f4582f23d1405a50e5a1ca0402857c211215d3ed67da91f6a49f1b342e5524d992e0b7465a407f83c202c4445407d890601941fd400180fe000403e524b87ea4764924c5350dc1491e6cc855ea3c3137c27691e095eb2a7457a524592ca1a2483586b6a48705340a583b71fca08240d8903ca3c31a1c8f0524184460a5a91fcfb9052d48f60f081b30739155e1298556a38315148e091f8a477169c8fc523987060e245785237842a0f02711c5450b4e388c8764af596020dec57a5235842a1bb465983c08ec7169c142876323f31ba48fc45538b52415c2a9828488eb169437485450b96206c41087e108e948ce87280fea463059c0cf522f806a08cc3918140a45b3b5c2348ed2a187088c27584e50442430a915c5090abe13a483c44758f8e11d2914c4e90abd489e51389f306f6286a912c5450cbd488e4f68a2107122902910c5a5241d050e2d28142a43f0374878514989ba4522711ce230b9546364f4918d13f9401e2bb841683df1e5c3c9877d0f0e07bc17f455784aa067a2a8c5570aa23e3a2acc69b20ae154e3e387688293154c2ac8f8e82871bb480383bc800b05240028142a43b0864027910da21a08aa90dc11b0232395a90cc52922ad37be0948deea3d308448f450e9865243a2814c5a9205108c60178230a42f140c3b04fdb8c963f6a6f9c5731be542ee1cb90ba9a7310dc69c51ff944647fc4c5521583163ed41dd521388d633ba8c0c0151e55450637491409f833f048fb48238dda084c8c088228c0713fc1ff80510c05484629884370b79483e7e08ffca41b47548d24491842612427e0cfc10b91482e513898f06fa286a7f4cfe903ed34a66ff8d2908d6382a904cadb033d481e27f85031db94816745846b1d0518662f286189ee7178c30c4603805e3dcc119443d887a035a098c6030261480e01a8c32a0b7159c048905b018148069008a208b171bb42c58ffea40326241be8a14a3630ca48d851ff86fa285a8c2c6eb230a0f0a8fec6df23f7433c22f51f98a8a172a776ceed124947de37683c292a70c9c1988952a3eb084c0c251f38446088413551f19f823ff2864cfcb21923f1a2e4c6ed0b9132f63bb8cbca1a310ec07a4ecd83fa080c0578ada9b1f15cc2198416952f363c0f7c1ef06ad20fe54b90d1107e109c7665185a30a1972477c8ef071a23628f7c055047d47b603a8188969b12ec25884b7169947ae2048cf919fa389460a50d3a30a434a8a8d1511e3147a6109820b116d479e558832315b923b66a68e4105b2370a098c13108c522b68f388ad11da0cbc45248ad86560cb445651e793f6236419888a09ec718d41938f62a03b015480e51e5806e022a45ec8bd07120e2c45948bd917a0e1c4704f719ee201ea8f1c173091d05460938150a3c3189c35b51df9a5a0b746df49798bf20b1248cc9791231477616d8d489ec71bac7b140e781ce01a25edc63317b5476e1c68b18a3b314c41fa51d589ba4752884c01d0032003c1238f2500d125e6884813f12f12b860af815d15c1475e1968ae296631bac3768b30a3ab137c2de49cd870e0e244e649cb870e) (ReplayFast.packedGroup 6 0x16ec1a948418d0606b410886e91e111f7e3ef88409e573cac41f52d59d76375416d8e4e8d4f12cc35352d389ea13942468626a5a311f41fd4beb844e088469d82db1a390bfe5f582fe9ca7089c1108e531bb54aee0df92ba9d27139427a86288d8316d414b434b86961892356c6eb21c91aae35686c10d551f761f187bf0fba10bc3668e92a59f11dc22852cd86e60dbc965c57918494b260d992ab06ea180416292c786760f1a962c6650dc14b0e051901aa583174492f52bf8a4a13fc2a552bd8c7a14ea2c1c6e70b060ef295dc227044a1a541bb46318dda18c295ccc6f07fe3aba659ccb323ed4ade03a90e4a56b084c7da89c49047208c95252b38dda4942956c3ff1cfd36f631c8dbc97ab10a422445c98b4e2f542e450318f3e40c441b47838f061d1a939c6d70d75434e32083189e7f0e4c1e34ecf8c1a0cb4869487b872a0aa200bc01710f519ee33d86790ff9196e31a83270cb5258636a86ba89df3b5c67984231d95138e7708ecf084a33da1e9c37d07810f3e4b08eb080471ba42a28f3e802f49cc271802309de0f3c00b83d30b364ab2958c21323ed36f62268dbca55f3c9c13552ad9ed220fa711c6e91c454aae1c9922e9f1702240cf41ab83563e2a954c6e721c94a9e1f19028a54b1bb42e54807880e201a353c67d0dce1a9a951c641062948be0d9836ea3df046c917445b8992131c22d4813805e140c40940cd83ba0332855c52723dd1cf669e8e52875b05741d6873d21554a861cc83c68e7304fc3088738a4e7111c011801701a249ca94fc66f20f149ce1e783d310f6177441f52719dae31ec930c3ff1d851d660798758a49f1c9c4a7812d02b149062ff845c9d7f40dc7fb81e09c4338846f34dd99ad237641788ebea44b48941768e52a44b489469782d71a35489616a82ef1b81126637084991cc9452e21881f68ea71acc3a94db39b66452a8bac56b0ada1b823b9d1cf0ee525264d18917027e25228b9d17322ea0c941908aaca43b17dc2315205a40e379c27d8de4a393187430f84f6a2571d1c269912aa2eb252418f896281d70edc07580ab041145ce54a895706562b62074c0930181039607480e50835458e0d183d8903315c465247c58c66057c2d280dd085a1f1423945c5903217127b3c64b1ecd452e3ab8de8a1bb0e0c15690a121ba426a227c051079a1bc4377844f0da50d661ac86d2a26314e41298f4f0499449689288c6a23710c46c34e6b803200441d548099012152a72cc43124c9002600484271cb115ee056857b04f139962fd84629cc3029c21a84189cbf137c8b64db989d213842af4c618a1245b2004c42700123fdc6a2411da33610c4795800f0022446c1fc40098012004c1ec40099cbe31840358519026a1094213857f016204745dd8e6107ae4a3c1ec80091b723992734c5150c51047672f8c61084e39846308135084a15fc0588bbb023a0f5c6dcc4df0a32466c1ec8011001a106c73484291b71047603585191cca0f5c947811d07b1398628c8fc508ee39845dd8e6a9cc33f142388dbb1cc249c43695123a2461d3272fc4e107ad36e66dc8e5f224f49c40e3510d8de2071a875c429038d3186213908318c134f616d82ed05e234f2729d0eb05b20bac72950eb9ad60b4c6a543458c820d12874c63324491cee0ae873b21d143361928fc0a12b137c2768628a103028c7b44e41855a3902828d05305913eae25b8faa9fe313842cb4f9182e6192c120831a9edf3cd40aa81571b6f064c7f841eb8a0a3dba081c03924e503f607e81eb0205197e37487970f3220d440e924f0cbd2fce06e909519592fae364835697c7137427486288ef30e0c3bc4bd59f2236da5e8c1b5207e078c93f81e4978b09d45dfc0a523912e6e9028d4e968f498489d8b46970704c486a4b6d84aa3f6a5accf4f091d25ce5ac91af12e52d66196833112812a36109908093ff19d424749d38ade107243ac95f15aa0c8455248718aaa156c27b486da0a208223b7c4f109ca167a3abc2291b66397416c8d788e1b13fc74340bf806608cc38680be8df7433453646f389e213942cb43a789ce137c2af4353844a490217ac60b05e90ae61da816b208e0ade3208316856741c40ef42af8dce1b8c19a41198eb61d1490b409782322e6c1da82af012e449c01982b317060adc5e2913105e20ae44f342b781be0ed416c8353056e279a159c1191736025c0199127055e037c10d83b3076a427c5e28353056e21c44f382b3059a2f44133826517d62d6402786f312750ade10d82b7055a08e4436910c86a70ed41db89cf055a274204bc2af02320ecc1d88b6d012e222c53a8bc5177e0d4c5468bd485730ed41d98bad17c60f3408c8b9b01be025c0199127023648745ac821b076e0ec411587450dde08e44ea826517a20c94193891b091a278a157c119055e2e0c5cd83b313d20b648ba42af857204645cd80df04360ecc1da83b713a621d411c83a7224e00cc84f89e9178a0abc16686ef17a21d14133914b045d0e9e1d9811917362db404b8bc5074e2f5416989e8874f0ecc1d88a8c85730ecc1da89fe82331bec06f826117d614941d38bc504ba2f4417c825f16b2013c11f87550ede04643908bf305a20ae237dc0df04c22fac29283a7178a09745e882f904be2d64027823f0eae086c1da8b6d22c6449c08c88710df5046606f826117d6)))) (q (q (q (ReplayFast.packedGroup 6 0x218c444820d034e1b9439c4025804a0c74191832f044e088c4378c7110b900961a9827f01321a9c012407b9b4e00bc3a2874d0e8e3ca438386f512760bdc03d40cd82be226200ac099004200540664025804a183443e433f80124a0490b4025803a216c1a9827f044e08847258dcf05b235741548227004a088c00a833f029e31c404c8379110621bc43186e9055a08344398807110a0e54444433f8c9e026411382230732188c4448f6718e20c4c42e887f067e1b8c0ad8211225121e61138221044a38a46d282db1c691dbe79f82a88c4702641cc83930c45007627284f5003a189a353c3c50551022e06d92b6803b00741108223002a19c4246866f011609aa2a5c54b004213c420d8e3923021dba2a5c54b01321a9c1cc88628d4f0d4c79585bf0d4d152e42d887b041a0d4c06d8c5d01fe1c54399886b10f221cc7d5887c80f7152c49c807a910305740af854e90f70d4c79588810b7e026413f887b111122064358f2b0dca0d4404c837910b6083440381a70e7319f439c887c900f21cc95d8880867f13d427284f109d618cc31c8887067e21ba311c8890c4621ba3e0c7c1100d1dbe749876f10f22224926886aa30313948c04f2b89e2008420d8e3909ca005444188790bba3caa926c4e30c2221f203fc20100fd018603280609f1302ec7c45249837e1a54873846106e5421684281e0a48741c40f050a1a20a10742bb86bc8f171e2c85052259bb60b746d840f181e2009a0c5c1f30315486606480cb15b54856275852f0a5a01a401340d5813e0352855c6db0ce941de09e832b02be41dc1dd4fa7842201d43d4cfa723f1153e3d490aa8a9b153c266854ca41314c492451c984ae0a5a3efc7df1b79005e00b91c88207005c0814871802e21c28dec017252146b600b92928d1b005c34641b9802e06e2159c017056541c600b90708293005c0a44551802e15428cac01724a944f600b9242a057005c8155131802e49b2884c01724113b3600b8ecca1db005c8844cb1802e32c26bec0171af9020600b8080810b005c042503d802e40f2676c01719d9421600b90849fab005c7ea4f9f802e3e7a429c01710a53de600b8f789f1f005c7c74f25802e3c9256dc01715b505b600b816c804f005c01344f7802e13da874c54521d90bfe3cb87930efa1e1c17f50b7a49a331a7f2c2dd00113f2e012801502a93d1610992149dd708043704e53842a0f0a403c4af100d39462d392a49c830de49124e2b80ce44c270ac6e921d137ae27f91549b57142490c41eb806607aa60ac33d24612f6e27f8c50978702848564aef802e09fc1a98fe4910b12cc89e42f386460bca0c6c32f0319217e1978aee90830ffc60a478d8bee103a37fc3291bd5111e10791bc817b0c947754099813202f427886ff10f2111c2ee8e390f191bfe37f80bd01321394278859b10f2044c3c6c1e703ca3c7c41f8ff30d7d1cee27284f1043d1bfe113822501323f2c4398099017a219c9508bd106a60ebc27a84e509e213ac1a483470676216c4418881110e217c43780db0b4e131c42040bd817a218a24bc025002a055a05ec6ff10b61cec37f8227044a02647e5887725b2083c113822501323f2c43981a510f20d4c27284f1054e166c4418f870dda3ff4440879b0d0612c43c88497232a36ac05e8f45202d1cee151885b0dff0d4c1d784f5044e139427884eb01b608345ed86ff078e1e340d292c706920d1c437886b110e217c1568bc30e751e36113822501323f2c43946ff844e089404c8fcb10e6385443b8bdb034e131c1a9820d01b60ebc71586ff03f622143c987690f1a21bc91b83bb1efa1b1417c88369c57089c111815b1c5621bc189831d07761e6c39b887d237a21aa715c15d02c22174244887e9c2b385404c88810bba3e1a442c35301b60ebc11382230dfe1e4c91b83bb0dd60c7495188849c2b0d4c07b86a698bb02ec43c4bdb844e089404c8fcb25c1219e1a986a784fe0aa21c1c79b077508e61bd8e40813321ac1c188771112219c11c8863013236843ca8825044e08841118f151ca6181495186a710de220472092bb10e502666d087930f0e1e6c39b820f04ca099c435809910e64aec44090b710f908e61c1888910ce21dc37391ad10e64aac18e826504ce0ef43c9878710d6026633f86e710b2089c111809910de3d9c69e834110fe22145ed885c81330d4c1138221042e088c11282ad1c5636c470a8e5106ae317413782391b4e00bc04c8744a55746b443983831112219c43b8227044621ac7298e41254621ba720c31f1c8146b61138225245d219e43b8227044a219c1c5836f0366218a729c4f5044e088427291ac9a7b089c11183432545219e96d887690c3108463d433f844e088c19f462390ce21aa1c1c383258e21ba1c1c3c710d60d1c1a484e509ea188c11380250442089400a8861244a053c955838290c322241a3834909ca13d43118227044a21849558867910a1de44394861844e00941108015029e394c3058d3d10ce218409c8d1e867f0cfc95152e190d621cc1c08862870721ac444838310e536fe69682cf1b7d4b7e92d839aa5bb037487252db86fe21ca659c2150dda32ca96cc86306fa21ca96bc0dd0d59488610a91f690d33d9c247435390d221e414e83529e130854910435385360d4c27884e50b3638e4010841b09ca0054795435381e6) (ReplayFast.packedGroup 6 0x4d561c58980a6a71b5c35e4921926a0dfc49053518dd61b9c538531784023bac0d99316a69f0e241c38998877b1bac1de534d812221ca9a5ce131dfa31c296fd2df07494d2687384610d2914ce06f8532a68f482498853459f2a20fa9a1d1e304114d065058f44a0ef084c83b533f813207940f3803920e14cf60dc84a287cf08041f340af83fa02bc792533b876a3c940138209025a0c6a99cc1b91c514cde00f81f6a66b0b146cf5333836a3eb2936cf7524d94cc6799888a8c43497c31046478c8e14ea90dc3b30411050690d814080ef00bc03b47518a4a1d4449d516589fe45927f7c4dd1fdd4cbe7ed848ea65b15e413b52298af21b8288cd11919c145660309229041144769499269249544662128ea895c7101c2a9416982d21932295c52b0c9925be034907092bb2b8c4b78951064e2572573c63f02e92b8e8ac832506622b8a4a9d11d15ce254c4af4ae795ce4462774c0a91dd14cae0c0932988da31ea993c18119014c96324831aa6473f44918852e8afb15f427b5321840a067a98fc5070b354c7677e8208a5eb1424358924686ef0ddc34792f4a6331434827452f8a5e38da06ac03f01a91a4e347869310e14bb636a93188103041401b808101924bb298dd2251bf514de29b86750c820932977c57925dd4c662be86489f0b04a47b046958d2a3e1298bd1750d2d4c5697e926aa5cf0064973531383b6473c3b9800f01a14bbe1b1827692ef17ec7e24753a5de1d4c1fc4949934625244bb531180c20fea987c01f01e94c3692f862709ba193261cc4dd209d1d0e61c8f27001e004c3a183f8987313742708c3907f14c2e932831aa6131a24803883ea60f14cc71b5305911220fa981d0b108b94c062c985950d664bfe32486e0a5fb1b541af831685bb373c6d782dd1a394bee03083f6a5f313a47e24e499b9a39246ad4ec188e22102675c16500d123662d8827f06a60edc8ca86e091af33ac67983ff1835190e321864709ed228646c88a1064a235a703c3ff1d823b1c2338ec29207010470348e39206237c48088e30ef2239a240c48f0902082297bc01721554bd634984f6a5e7139c9744b118bf6103a573cae706522b52574cb1112ee0c9457452f19d0a11b474552efa4120fe26b6cd7518660ffc6b646498c92191427b52ed95b60822975c5770dc1392616c8e48a5d313b432646678cce1b82973c01f02e9062609e81888eff3cd40ec926c86c30d84054877ea5cb1acc37052e380e20d3c970c66d0dc1495623e86e095ff496479b856d24a92b4e569832315fd4b6e0a486bca5b3029407a4e3d9dba38f463f52bb8b3e1a1427b52b983260822753d2b91d4d4ade05092cd04e94aae3208674a4ab49542cc44939d523ab46af84931d554a960ff81e2a5271b5433a529185ca24da940c0431c0d49b60ba8208a4af39f41788d4ca4ab46547cf524da4be13da914c47f07ed33a61788ce8a2cb013c2929164a44b06541044ddb85d2376a8efd1cf01a147768388208916704940134107820e082244ed1dd1166228409f889c916704ec09e88b2a3bb22ac46f813911711c2e385912e826707fc1018132a31f3e3c35b5181923e246c4928929227e24b2762cec513ce27ac894c32713f5002e0e5800b0e99440e0b68484a1eb08040f050db8036119284cc68d0941002e01887250e1e002a1f3c6d9094d03a601983e7006603a281ec56522d11ece2b287b29f57360c1788df69ec3414c162441f893e15dc20f449d893a3baa795c6a3099d3a4e1b6827a9c7f1a342534e39812621ca71ac1bb004d0e7e37086b707660e7a6b8c1bb036e009a0c7c03f031e473c6b880cf03ae3dd2714c0ab08392b9e192833115cd384e1da816704111cf639e92251a3d36961ad894e9ae300548e7803f207a033a69ec6e100c234e269dcaef052d3336143857a98bb3f6c2304beb803e05525bdcf571b392c266b98d7108ce35e24b9c68b072a1aea49cca3d146616145204889883610642bb84a4910f08248388e3e8827143c8c790950be617d420985988bab188444285f30bea1752442d2290c41220e281822c8eeb1b8c3ba4447841e0e1c92b844690ff075c71f487b80c20fe243cc57b0b9901be2fc806e90e73d74435c03316f5149e29387fa90cf1d1c37a9160857717bc15d485b89d2189a42cc01f04f51ce600790988c4700e40ab4619865244b2307d2870f55181e28282db0c31033610980cc83df18e418f82ad03de0efa2a5c9731612257c1978aa4892f3ccc1ed81e08927124c2348b3884df13b4270859a8477003c881421787b20f5c0078f60804b477c17891dc802b21ac2a584430029007665b8cdf05b6333200ac0250e72007404c8867078a125c79f839910b61ce41138221042e00545f582dd05e236ba10bc4e509e2166400e873910f200941a982270442085c111886f10e6216444482ad04de181c3078daf199a384c724823b21b6485a24bc099078a009439c801d0c460e5424b887290b7089c725886f055a21ca311c09907460d443114497844e088443782ad092e392c6d7880785e234ea275c6e50b0a43d2012c02509ea139427884eb1a7a221a39cc02509ea089c27284f1044613ac18e87392546221a39cc739064221ba39cc0250e72123442e473989ea139427884eb110d188e1a9885b01320de413f82a9110621cc4038393072a)) (q (ReplayFast.packedGroup 6 0x408415293b1246141ce839826aa77b0a9454885d3054e14ec66a4817809e149440b53b1969e4e62810c5dd0ba6177c0459021277a122422182a5255e4efc41f9199276238f29dfc8d7233220fa9ded021235f0a948d750218ba6177c04582a7054a4e3c66a84890a76110c9cf8e8907ea3fbc1d290211ce94eee24484431b0e067a9ccd3990d7d4ee61528a90a76f08244bb80a711114e869d081e4a76b0184104887b01da009a9d5c9ef149a23245238a231d9e29129d3cafb163a23c45928b1f1d9e2aca99ac2a51d892b4e5048a5f064e289a548cad313f62a441938aa2a55f27bc526832d14453c465d78f109107133c7b288828b0f161c3a4501b83263a968e7901a95ab0494662408b8bba022a29dd1251465034675289868117034404585df054e005499a92af054a09ac14e84870886175c29d8ad5107e466471e88d71d3e460421393a68a770ed495186412502414c33a853b0a2e3e7c92e4ad5a66a022c2438443053a0a9456a8e9d9d3a249a957d33501a2022c2ef82a504d6110c2eb8487255e20fc8cc92bd229e190493586750a2e1fb299ac0d10116177c152933508864eac4a59281276738f446b93b1884e49c29d7c3b321ce4dd28ccc3f507ee139c8cc53aba65e254a99ac2a51dda022a068c5df054e0a9413580411206034c5b480d1013e4eac7d9872102aa138433a929303c619047e99334a75b121c1fb53ab854a022c9d4d32f12954e9e03a8c7aa55f25a457d832b156525762478fdb12b9022e2ee808b0bbe4e9c9cf8443090e0fdc1fa800f09ba4aba9d3ca33271e177c153826b00824e9606880a327254ab6390826a8117177c15382a504d60a749d28443255a4e3c5268a23124e276446486eb01154ab6153804101a2027c04e80971d0e31948ac92aca74b4e949c78a32a74b177c14e826b054a0a9c058804101a23fee0519393054e2bec54088f1164a1bac7fd53a3842a3d8a96dc2a7002a4b6a24cc47909314e8678d896ea5ef006c07a8128a31718f48c54b9b9f8a2e6a885c6b1258916b615380150b5616b497b4ea5920a0c944c14e9fa216227a74ec32514091a8674f8ea50d423a7234bc3690d2d46d676c91b50201442e88588c4a29f453c49253858c7a4e129b1d2bf1f014bc6218883e91df247c4998323123922f61768e8a916f22f447788b6937b26f49b15229a5e2353a53aca75245232929cfce87255a31929cec5df04d53fee7298ffb1b5102be10180aea737029c10453998d6e1a2c1cd5397930e02ec4624ce199c23ac42138eaca7274e4c744539583fe01a240bc8170a914e4e74284211d014e468e780cea71f3a24742842719a94e362fd845ca717003c1fd45898b1208ba398c8c9148e262c5248a4513de285c10687308f0739849ae8419003221b219cc3390f0608ca34bc5790d2d4a069329280a71304a416253878d624c3698686e0a433077404c9218a70b1b5431d857ca7074bbc370523f8b761d64079923ea6c34d8410453819b3213da940cfdb07ea361c29a831898bb16ec62e518b8c7e0fea62ec0f3052d2eb637092090c99192632483149093044c940461b98ba2eb230ad18b1092048c09081072035134630d84d10c294dfe287826f0c4d472e14591caa6f717e477e5257a4ae370a580c129058d10fe95f841b093610fc10449bd937a2c041c689aa937b0e241c389bc95eb4dec1fd4a9d953a2bd455d4eab88d23aaa720c1b926b90d8e1b1839c921f04fc09e890e8e7b390439e537da6fa33c40e68ca0a6fb073c0e48d72a6f73ebc904537983b60822976c6db25d9411e1638cf5198904a609490469dab1a8c7054b099e6a0552581cb03161211b476a53778dba19d2723cd591b960b6472345998a1e45d43578598a6eb4afc20b53738d6218a29b0c49d26c14dc64bc85f9243704b4094921b05854dbe95f841ca6cf4d9c6ba496b92d62adc09c89b6a5d733d492f52bf8ae64baa851c1cb2145269e8e889a68e17159c385403da57e13fc01e5295a12a4a521d6c1a707594bfe1da864122e93c867908cd4a0871b2c82150cd876a4bfa4d3c7ed0dc1266e4d389ad1222270c866899aa6db00cc01a8ca0a6d713fc0015369950e2cec5828ae5219a25c29b3cedf08da3b5a9afc50f259345d42cd51db9f5e13627f8c4ed1fe1377e6ef8de3084632ea3e1c5a90f85433610990cc856702641594f85840a3e120c4c32f031145c628191708cb71bac32d51c98b764722874c6e921d1475e300935e976f142c5db45338b2a164c153801509ed136611b8532875b082c1d6444f89b2113a866c5a721992266109889898570e5c615502b87264b22398c3810e6136ee17582ed1ab915f615380150af90b5e17682d71b753c9618b91a91e4926c68ed89b09dab11a476a4adda35240aa569cad3063e475a4b3c96715ba0c845585365a672082284cc3cf05be030a7efc099010938e62fd90988afb3f542be4b07884a38e2581cedb1fbe2c2256acad514fa2c1c57d913f16054d8e4cf8aa307162aea9b0d0cf1cc946be5108a3f065a27b23ebc7d7126646bc517535582160822321c6430dc1031e51180c713dd4d3e4fe935513d5463650f918c92432484491519da69e467451846a584260e24352535f86be0b0a9aec0ab08314c5e0da9316a6b70e94863839ca6b336cc4f95357a4be41e204ac37d0129) (ReplayFast.packedGroup 6 0x12c6c281e1272a490a98bc64d262d26764ce890aa80711a4741529b97d6106a8cac017232a4a6a96cc4d904990a4e14992d895f32be476b4e4f82a62c0a099c297026634ea6eacdd51c9e0b3473c5401a1824fdc78a83b320a501ee27f807aa7ff252c79053fd815e434a45ec2df11794fee6b5875f1e294c8e12d932290ff080443f50c1a18235aa9a2c3931f75472607991c8852b15d414a441f8156107a459c22711651cd61068734867f140c19f511da6ee4472995c1db26894c8e9909322a6131acc9845327a6564c9a5bdc03f16f5175628485d4a143028c85053f9876236720f7d1cb03dd4f269e484e11f914fde6b5862b1e294fd66a681cf039a3272235cca91a2611ac68453f3a0e207929f8c2a9048b091414b53ef84a6317415453eda3961b826a6cd4d1cf2072c6694601824a18ac30082c0a7d702ec46653e98eb20aa2864c571219241120f7c1ef0dc14f9e07982a8a5cf38a497389d29f7b15c4822914d27124322096c2c5058604b47de53e584820aa29f1cba913d54e6e1298f66852b0a548a6429185220aa2714ce292736274a0aac03f16d205529f0c34124614eee39e8d6b06820b1292bcb0313e527a63af862b02ce431a3efc9e913ea27bc4f989f70fbe279a6edd3bb23ce377a6ddc2411fb535ae6dd82e39ad60b8c6ed8d1e85c70b8c1708d2e9b77495c6dd8dcf05de34726f4c2e305be37a26b5c2e505be0b9c6b545ff8bfe31ea9efc24d04d545e68bc826a9d77095c7ed49b1808a36724bec1290581258e4d889fa922f25f448b838b12c538e66b28dd505e23aea1f3c4e907ce38e28ebd1d720b24c1a9eecefd03c12d162568b44a79315040da93c8a7b721a41a753d983b23dd29ebc46d1abd34060098d00a47348e46f484fd1bc94f56581936188f611e49b053d386120d7c37052fb9abe0bc47594f3d8c6a057479e4f7387660b0269cc05d1a71330666092fa9caf1414116874b102a3dcc3038e56a78b4f147534ef9888a3be29e7d3cf03cd491e3579246965726dc4d98b1d095a2c824dbd3d3165612c44db53d3895212dc4dd530f90ae36749878156a7a30bdc1a753cf82aa048c0f25149824e12622b4cff12292143c2b491ab08814f369758626a7972a9c578838113593b0e761900918f54f267e4854109d238fa9e3c0a703ed4ed606d8075255127361838309276a3bac10449b1939a26c29e0d3c10dc103c607680f0a0a345d490886e09fd304a48284cef99e232842348cee89b73fa426d533788ba3f1499b90b0a78b11941768ddca7870bac1768d7897d700445f55141842245029e0c4d90b79184e28286130465160e1bf8582a77f149441853bd9f1e1aea9ddcdd11c9a0b6c75946018c0241ba9dac20906d62c024e1c9c3135a22e478489bea74b0b0c39e539d93422af42588ac8a6cb1a249205335a6fa3ab296ac1c91a214ab632f92b0a473141427f8ede9bc71b9c92847df89521f7a63ccc791bc502fe46b8ddd08ca315c0488505017d486e1608b2f058604a421d8cf4a01f07340e78ca09bc317ec7e44c799bc237a257cced308ce3b7a4e4c4b5096e12a44e445ff98f2119c6404371a4722c4c1bd8af88263115c098837106de17fc8075213836a128a16bc2d725a9479e16982ed1cb93f1e1d78fc6a0c302ec07e50219a560bbc7074e6d88ba33d49c642d785ae382c1698e6c9c5315bc7144ffba4360b12763c45118b9306e2b7843526c92e6e6ea8d1f039632e250cca59144a0dfc50c4a0f8aee3e32477c8ef06420cbc5074adb98fe109c60d496f93de2934197892690b32d3c135446599023b1c1ff8ede83df15e41b4885920a1022e0f7848d011507be0f784650bbe479a232c08b20423f440f0921303df25bc04585df03de11941358b4f1fa6405499a44658116177c810896f03de119415392a1271e240e24493aa88cb077495686be83df40840458fd103c2022c810819f02c64c847e8902f0fa248c44b792a10bbe0a9c00a81ef04d601047d9872115b61384051903f08ca4eea0f7c2a7002a022c810819f02c64c847e8902f0fa248c44b792a1273a01047d9872112062b6c270906101462e6c7fd83790d6e4e4c33b8b0515ee2b9459b8b3d11f22af410a86eb03dd3fee810896f2542489c73a496f8bbe4e948f3808b20424e940a585df054a3fec4b781dd073a09ac82784e1276a3f1487393352696398441f92aea76b3fec7ed933492df022c81093a5029a177c1538015276a09ac82784dd03264ef422181e51e360fd44b753bd8912022a9dacffb2042022c9d2814d054e064c99a83b523bd3fee152808b20424e947fd85df273e064c9da81d9073a0ecc863806108724ee624483f6a76b177c7fd808b274a064c9cf82a5204205340a582a7002a09ac73a904f09ba46341d981b327694e969dc93a4a7772c0c56953b9811648c499a53a581163fec2ef819f26423f4481787d1273e110c6c34ffb8bba46bc810808b1ff6053415393b9274a4e3a9dcc625168e3a2a7fdc08b24624ee41538015011640840cf8fd103c202c42ef82a504d6010456d829d1ff5479e285826a9633479c58c52138bbe2ed41354cf79942484c67b53b195de4ae2810c5dd054a40842ef808b27764ec491853bba66a4eea9d8d3b104d54eee2ef9021054a4ef4045939f04d64ec49dd53bd8bba177c135808b277a))) (q (q (ReplayFast.packedGroup 6 0x64c0cd808523e604341518b4f25723dbc13581b520e2091c87b848d0c4a0fb461c905d090930e615383ed088a3b149c78fc6810b12244278193033600040a5814d23e6021495c8f6f036a41c42228fdf24ca3be461c826a9fbf000486391f3274243b41278defa1821f7a563c4dd1cad213e42788510001213e1a68001109e21467e881e0909f00040f393e1032e0004086825d218e08244be8ac7000206d40d783d72026458c94784dd09f2138423184891df21f7c787817701ee38942048cfd10a228dc028860d109e3812563c10d27c200040cb90c7068e4d6c104825d04a60a6c00081b5021a25f41538489088a47ec563924b0d624c246f74ac789124e549698ac696f748645bd8f6b1fbd400e2819003242d482e4c48a3d13ae405c5105107a4120fea871c4e91dfa438a449cdb3112541ee219849ea0f3110424fc0ab093e3baa05fc0bf1c7941ce0498410958f2c0c6d98ab7158e2a4c53c913f158519762a2865c800302240004b8397063d3a71acb030e7a27ca624d2eb189137e698486b6984b44ec6fc89fc8003044c0004b35984a4adc2768ffa86db3bac1b68a7480ef17fc03b8c78804b00947398e1105b2365a1d0c26b036f088c0338026800306dc153810d00020e842448445091a16341d38db91c6a2eec98f9321107e103c59a90791605416e2b8931e9c6b0a9c1d3829b04ee09e41d980a925710e86000810d036e0a9c2448445091a16341d08a8f0602404c2ce826f0a1e42c471a905b1e6a4ae4054836103820db435d505ba16211749188b03166a2b4c7904e35853e25cc82243a1800211142c6848d09120e847fb883f054e3f1a1d0c2a3074137be5818b34874306dc990848d088a000408682a705360e849759073033e059499092311cae471c883868b1fdd0e8615384451c6a163424684891bde146441f83a1166937be0cf923104d6441c6f7940c9c6b4c847e892310b1a123424492ef260e09ac28c883f166a38d41d04b35963a2cd459d8b3708ea2cf2428ccf9081233f4a0888509d9b144c1804e358a2e4f321d0c19f26422c0c0b19428837b064c1128f35257238d45e24001821a06dc153848d00020e9c5dd82a3263e12342228489054e3f1c41f938f082e106c0de8e131d890006000848d036e0a9c14d937f054e123422283a1169e145c99093cc8743123413583a10c493b0e055841a9caf08dc06f92311fa238da1d0c489046e1144947848d088a0a9c07b869907423f1c50eca3513ae20fc2028552874338f446b8ddd20b602fe761941a800312340db8489054e0a6c1d091471df23b3428582a70b3a1114137848905363b347e484db0d32451c80982a302ee03dc1359239046e037c7e38ddf1e42454c117874d0e0e000423280bf22ea4d349e08ea70d162874905865515f102fe326830f05ee02fa000ca37000217fa05fcddf22a648e4117874b0f0a3c84232941f017e395c19b84b720f54d3611b80df22ea508a766d14704de48c47e893210c9a38dc8ba826b0a26166a1d0c2a7091a06dc861829b05461114244810d0742064c7fb8ecd049e01149a680e71f8e20fc720809725714d3661c8ef89d9b0a9c07b826b08a23b349a68a3d131228844eb89bd1272405a766c2a70d6e1afc9848fc687431224918819f2642058c6c39429074214645818a3715a64e7a1d0c19f02ca058c9908fd12462430c13593df238e38dc36a84dd07ae012c7669375275e056416483a11825416e902905a893f127c20e54238d664b9414793c0a69b4d3471e88d71bba508c761c4271d8550a62078cf512ed216e26e885aa0b737748a9905aa84f44c488550b18d1242c29dec32714494eee04c93bca4b3451c92c52418a8a2be283dced70caa3b6a609c73d282d0fb6153937e86cf02a41b383ed160106de0db825d03360a6c08693bb069a0d1c1a082a70912509c83d826f1ff6304c7f186bb0e7a490492b5427888a066c15394270c4a503404b9388a84f122482e90871f0e4dd441f8fc6a81b0a9c39e940c836f0d1c1cd810d076601c40db81bb074a1a2c12e819b032e0a6c9dd804b04a61114244924b01ce009c39d92d30d6d4eee1a683470682066c153942707ae0f6494784e100264eeca06538982524e22a13c3a507361a2c94790130d6d4d2e9bc935b0db21ada2fec33d18e240542fe934b078d4d3e8ce934ea25326241c38a2095d70c7c1968aea952b44a454a5425a1921dc2a06cec52819508e46b941b26994e269c48cf51ec1129e21984a6a843377446b8db518ad4d366ee8c5711ae38f49a6941fa73e377417384649427284c1c0898689c73ac427182ed1c414466228829718ba4762758d1191d615076679941b9dba109c76b470b98ae235c3858e3ca0b738f446b905b18ad166636a8598a83344fc514541793da50564f889f513ce44fc4e753df89d213842af93dea8271144135541189fe13f427d8e108d23439c7dc827b0d22128232fc5450cbd503e2ce9147277950364fc898113da27ac4e789fb0b4e1514107863086e71cf41b993e29f8f291c5268a33149611d45214a3b946628ec2578a4098ff06c478f92f326dd31de1088fc690c331fc4308c76a74b17749bf4f73873a4e927b0cf731ec1502e01f91de91132224251540983b2053a3bcca0914be29844f987791435501e06d80e31195501604e80f4a72b) (ReplayFast.packedGroup 6 0x30e400b89991a46054c94a8c13096a262a609c5d7132a304c6c84c398db619d448285d7132a262436f83432226099415f8983130e4acc4584c138b0a262a5d4c98d0b7625fc06d89050b7625fc2d789950b461b6c2448989132247e43b1881b046e20d470a831d202a260c191898096f720dc4bf4b35a126112a583c32b13012be64bf85bb1319296e152899494ab0a644bf4a139e36054a3f6c7ed107d28462d38f8301c6419a504d0ad27d909ce2b3827293d315bc621496d86563d124a8d1f11ca1224e31f91029117289451089d528322802442c509110921e60bd94128a1b14347d941bd805e3dc2052c193029a052c11288790032029489e81bc90f309ec13c8aef218d2146127808a8bab19bc2ea406588fe0192427c5dd07b9213602b80f4904728245288a3713ba44fc52d464788ee191a404c23b0a1e11248a3935f234a4b4422047838346321a3bac02314211b2639c83f88cd717fc7038af887c301d42ff42bf84ba01e415f86c9054e19ac3ba83e1053615fc1a182a3063a167413791470c560f6c85d8fe3054e111424383f51cda1e0c9138c7923ce505a3c1c2a71d4e02fa335c55b0cd64b22364c26700f20afc151834307c2044c3ba86c90d7e121c2228001226a0fdc8368783107e3eec6fe8ea714651f4637d8b228eeb01e415f834307c200042439135021a1dfa364cff700f1033637680cc87c30f8403c42bf857e0a9c1378001088a0a6c90682a304a604341a789cd10d10f860008152857f01e40898445057e0a8c00081531fee0c7435f83e0857f1114000829b0546094c086834f057e21a2347c5a7238115e62bc8278895f29742a28a5e887b28cc5228a4d2482292a1f0c1e51f763e5441f8dfd01910e1664f8ce9197101e61338078819303245264375895e2d344e0436b92fa3fec0d9868f166a0dd21b2c54513f10d1697d8dd086131dd4364919e828714c421e406580ca05d203cc07904ba0c741538445028609bc14d920d054604341848343139a1cf41b24309854e09bc0008ffb069e1cf4184414380f20a9c222859d0d660de42bf825d063a0a6c1518253021a02fc0a1920d25c1050e18e8001069e0d9415f83451c4902fe51e8385146901e61b5829b021a0974153844500f20d0c2439389182501e61b586bf06d601e4089829b021a0a8c12e844507c20c7400082a703ce0d941a7934f0e7a050c09481bb208e115c05f46fb8dda22621b5c44500f20a6c08682530546097400082a7068a0d3c243938907ee505c00783d91b650d1615f8f6707ea361c8718cc0828728bc5268a6d14ae1bec0a140c980020a9c5118a330192249a05fc2a70fa202fc5118a330193292c109865f077502fe1a2821307761e6c3e380c9017e197c2c2920a817f27848148a5480f30a6c086825d00f202fc1a182a7088a4e2439e84450613121ca0b40bf80f2044c14d810d04a60a8c12e8001069e43b405f41bb860e0d9c10440bf80020d3c18e83650e7a0c1c184820906ca1cf4094844501320a9c823836b03763bac99d91d507ae012a03cc25d05360a8c05f83430226043418e807906c90afe15382be80f311141bc8f0f063a000415380f7057e01e467e840919f238948f59009147a28d44928a21146618cc0af90b70dd2226410981431fca460a15fc3070252411c15f931c86cb000415389fb139e27ac4f689f9123a15142d38822817f0974089829b021a0a8c000834f0c9e3c3c18e82a701ee11149c48079017e3c3c1b2407999fa102467c8e250a46014403c941110110d96000834f054e11149c4837901ee121c1eb83d92302137c27091d5001e004400992e102ea106c104935b21620d943ef8e2523d6288483b8a36817f111491c8379054e03dc05f8a33146a28f451081431bf224e205fc8d71c7a377405f8db5160e290c2ac89d88d2b21e434a47d180020a9c4938905125e24d4498884d12511a5e4ca84b714b9122e4c58a45095a29221feca45149212ac52743ed8002123a1c2c14314410d165188a2d144a261c4268a2a817b28fc5018a21017a2492102d1a1145904165d48a1327c5039623d840e8197414c34b86e08193296481489e481130e145184085a1b60ff2040cae112da05844a84077a57e0392000c1130102000403b820103c9020603b86d90102081c10283b126b61c0404480df046e0a9c0cd826b01ce01dc040819b0db2081c10283b126b61c0404480df046e09ac15386b7091a4962040c00100ee080404081df016208147c5825d206e222a040c0770002020403b90f50001020605880cb010a01dc102820707620004040934a810b08d4796888a810302c45da933080ef000403b80cb07da0d1400080770192032c042809901024422042c0770002076c042810524490216000807703b60d140428bbb0192032c153902f22121f44110822709ea430c207866f1606224a1a2c267010901de04282a700ee039e337922a80ef021403b8257068a122c428800104ce09840f28fbb036a37ba03bc851109e0214086826704c2095c0448001054e36e44f48f1501322e5c0a5814d02ee03dc9f98f23009a0064073921506aa2d447cd807713e52146000810d1b6e213e04280890002099c4284085811202121f6c14b16f50216089884f1fee0004427814d02960fb4086808503364ae40d881b710b10fb6000884f029a)) (q (ReplayFast.packedGroup 6 0x1b6406a43b7818e02049bf92a10e020de44c086bb0db21a2c56a8f17076e3fdc24780d51e9e4ffa1dbc9fb154a250455f8ab30a8a1bfa13dc0c704de461c3af808116b2461c04092a11fee40fc09a894b1e4206b2090d39f04aa04542e58448820f176492c4081818e4a847fb8135091a121c89a810706f2077404085d90a0e12a4334817b234a4bfc8ba83b7040e110406691811e4241044454081818e1c0408386b30d6a07640ee8379091a30ac89a848725423fdc81f81350cea4ddc320863d0c7621b4883853304062624040941f0fbd02068a78f210101041e2468fcb0242041c10081e50473044c0aa4107a2ea12a433a850f020d04863328960820f19d48ba935f0ba222c2063d2a11fee031c2468fcb17d630ac31686830e82199430f827b0afa421c06a883f1e460adc4f78a23142e08e450240d581aa30a40aa8121020d09ee13d827509ce15d41db8f9e8afb031c31686830d623fdc0ee883f06f2187430f848d226a121c950878b088616b42be83f709b24af23c5c13501991a0e94986b68c5b031c2468fcb0cde1adc1dfc6870d0a21c2066ca47124e27bc51180cd1495031e7fb903f018e077441f839725420efc0008902877f0de409a81ad8a96293449389ef1446292450b8a450dd6183410984c7035a1a0c3c583bf11322f9c502879303e618b484640c7a5423fdc81f86bd20ba4d4c843868b15aa26342448f4f129639d49c980c6931b3fdc24780010326408ca05883f0fbe4a745118a1706f639d24c3c83f2755260636d86df24e64d7c9a946fba5024352040cab3164602044b486fb15f51c06022898107321c0436c8f6f130e110c4c5c44527cd261e38086d9008a3dbc7fb825d1306261a4c4cd9b03324d546804987821a11224c1c25f10a126064c08b4f03ca2ed435f4981969e076428586be92ff00cc87e8760852b42b414a86e0920b0aa41a492a091631abc32192c5091d218e0088f6e90733e5c9ae81e090374fac52247dd93f624744fc89ed139e210c46047b1a1f2504a3d7d0c50c991eb608a82be8f3f1b6435d45cba47e0aa22e3c5090d5e164c2e7925f270116d67bd90e7215116ce13582bf0d4d12a62ec931e880749ac57344018b760aa214fc29f120a16cc4c689890952100c2da840088070a7c48289890b66263420185b587c6218a201c7b10e3a1eb43df829f120a000445885b3131a03742018995095240a44bf82a1130e085408045b38806110c4ca4403853e241400088b10806261c2d98997131216d44c244038fba0a7c482879f080615144c444038dd212a42e5881b0f5e100c4c444a9853e241443189cd132a263c25489890b66265c2a289990c1243a441c881d131616142e345b3853e123448244a9931e27344ca829f120a01ac2d98983076a12349f08997131212244c88de10952264c0ac830521ce07fc7dc90c512fe388c3068980895301ac4c789cd132a260c1da85b3053e24149f084891bc22644226898f13163fdc2548ed0930b197c9104983853e24144c18985069a0d1c4cb8a5b130d26164c1898f053e24142d9848913222614990819f1fa2058c2468977132e056452d8993130e11341e3898114aa18341918e98930b263c14f89050912260c2d98b07130e0ec41e38981072a261484f82ad091a265c52a860d0646392a583c29f120a260c3cf8a5b853e241400088b1064e488432f8988939b0a7c482879f131e0a7c482800111620a944c389cd13223b3c4c049cd853e1224482479f891a265a2dac32d13010a7e4e688b1054616d44bf829f1322057c4c38a5b11622c1c4c48075215e1cb40b8879e95f3084c31983312305296e1538995053e26440af89811a460cac95a4a55a70e18924e6c5b512fe0a7c4c8898900ea036c108815f02021c5c3958d230309210e06d85a71f4d16d614c8987160e0a7c4c88989053622c414c898702be42bc395879724420a744ca429f853e121c4cb429f931216d414f88b10f86261c52d87dd8b4e295214fc2a7132a15142d3897f0dfe0a7c4c346ff86624ab22dac6ff11620a9c4ca85450b691bfe03a82110f86261c3ee898300461bfc4ca872d054205c4421897e8fbb084403a85b3076a1f7411b8fdb1ece414c4c089cd01b2040438b872b0312263a3eec7c3130e1f7406d8a548fbb1f0c4c3821100ea3e9c08089950e260a847c98b7a8f87084403a86eb0662494c87245b38b4626242d989970f86265415385af0b6222c44c6897f0fba241403a82111db21c5c389872b0fc23e4c37f9069106e260c4c882371fb60c7469191ec8fbb1f0c4ca85b112fe16bc4c682a7116226242d186db09122644953903b0f92260c3b58b348f8716cc4cb89890f8622c43ee8905175211d4431c48913211f763e188b10b66265c2d1898923f2208438d807504223e9c76c80db15f11f0e2d98997131215142d18001120a16d6151898704260cc431845b3891a16d448285b30a7a175c4ca85a30546261c1098b070c6116d648284871322057c4c488b100ea08442da898d0b6f037476c87dd0e2516d648288b10422262403a85b30a7a16ec4bf80db02021c5c3d784028b6724142db85b512fe16cc4c689890dbe1b5c243899124961f0a2dbc8630b6e26342dc897f0dbe1b5c90489051312121c4c887c39a46054c3e188b1022a30e49478d6c90c724142eb8863131e) (q (ReplayFast.packedGroup 6 0xab435886e105fe01e40ed8445002a509c099808114aa4f8424742ff80f2076c15686b105fe111400a942725ea04cc3908399091211e486a8481069e042217fc47d268d0ab603c9037088a00ec35f8ca31fa61adc1cb8399018e29d4344936327d210e49bc93f11ea101e67a68079098a0e5c01d84db0d6e1a2436c8fd319460e6404081e11b0a332c23d8449022a0afc18b800103420de428689ed229e28844928a15147a280c2d082ad02ba0bfa286c449022a085c28c8bbb1c4a14342d989f713e2273c11b8ae28a1b28cc71289ee89b74a3c03c44c5807602040f390ef0d7d125e35f86bd10b6145c7c7441f8102107a242c4e709be41f48c7441f994a125a1f0cd771ae610846b743dd9192290c502892713b2132c1ee407980f211221eec15d18ed0e9e9b0848480f3020403c811303cd01e603c82530892000403c8399072e00ec04083a70ce20d3c08981e1035e4cac3938f671f8d0e9e224807900761adc36c87ac852b107c9b181e080f300ec04080791e9a07849958a3282130aa4064c28d04d501e61cb803b01021a640e180790192078406383dd021204cc9cf8e851d12143497a83a71b8a3f4c35b92291d1632943449363272613143fa87f10e9e20443fb91711a6d04ce01b81111eea47940ca91de82134994940887b22b2018426e84e90a6214d429682030212027414a83f70ee63ecc161826b08ee00dc09943dd810203240f080c7073200ec08983dc819301e401d808103fe08040da80c9090e47ec1f0929924961ac488e43e187c24e7c08a844887c319bc2ad85550cd2328c581887d1f3d032601d932b00f20e641bc80c9089101e603c844887bb00541ee83bf8d6e0efc34143dd802a442c30f861d0879031e01d80810db22ee403f407980020e641cb803b010201e406381fd036a06bc995854b090e117c58187270cca0c5c090ce9d10e9031e04080c680f3020401d8399000201e499580c78226078203cc971157a0cac582403b810215fc063903f019a0f841cb83990d6a17748098121176a00ec2898bb71e4e3614007801307ba000414d807904de1d4c8238261049e0c4c2318b0326d23c848b9914f1ada11941748aa715922b0c2e48a7887bb17741ee41218102404c03f85dd07c21acc09085071b32469479b44979dd20782090d01307c2020403f85dd0d660334090924b08fa414423dc29b0891048604090130bba0f8435a86b307320e5c06680c7207e048221ecced0551048613784490242121c99b8b03022609bc0f08efd26b10486224800107da044c0f081af08c62c0c86a8ad3069e048451b4417854e4c1c3b9819701150f862ee808103ce044c1eec449019b020406681e3035e06cc0d8820103fe079c7998fcd088a005422180c7207e1a641379147130208ec40491df1eaa1104732940f005201041fd8b030a0e121c2448b010e7a237c5658ab7128a27ec03a8545189e324c65e8c88819b111422180c701020e5c1cc86b3019a08041b083d5855207963ac8c5d0b76495422840cd888a078424b8819176a01fc15487591a7a11f476340c7810215bc78f81e1092e44147c68965088610d41378bb500fe09ea040c081018e15bc78f85dd019a49fc8c381e507321acc7dc884f055209bc1ea84350866317495c8f3504121b84789840309010f569e384db04f7039410440cd8102031c2b78001088a4a6a063c0811fee031c000844517d6106420d8689248a137c27686b7090e189a063c081018e076413d80cd0732175c21985730522105c104896508f64912066c081019a25948a4924484f71b6406f83dd0d6e08dc39f808b01ab366c0cc8d00819b076404080cd1fa6442c83e8417086a4ae424040cd8dc2401c21a886326dd031e5e890870d7a41749b186871e3e079205fd0f707aa1a1435b40818102066c06380bf019a0e640ec834f076a04349a140cd854e2604089819b230e0a8c0f2834f1996094c43440bf818e02040cd8671226a02fc35d86d901aa4cfc15f40bf818e11142438081033644d41fb8fcb0ce619c43808ff70732077413d857f06f20fdc1538135019a13bc13282a7063a0afc8ae80be84f719cc33888e51946463c12992bc818f02040cd827b018e07f410183e1090e44d41a1886c87c3031c0fe808103360f8421e827b03360e641a7830b0bba0aa47df92e487c3031c0fe8081033610f41cc83e1069d10f60aa81e487c3031c0408173087a3fdc0ee883f07c114ce4b487d115f510f606380810336478c1b2c2a5069d031e040827b06ca19c442d80c726fe4b0429940c78102066c06383650ce2216c3a0903f21ee181489a81551fee0c7409a883f091e10f41cc939b069d10f682e84851466249c4648a4d07f247b4221872f149620ec32e43e1833604d41bc839901990d96040819b226a450c0aa80c71fee1c0413d903f0aea1b5c3428ad507aa0d9441f8a33124e23241f08a4486cb1a1c36b86b309523c6c2ee9147089211041fd8487087a376c27789fb06ca27b22bac19b226a2fac13d86bb0d6e0e640ec82090aea110c9f34575802a112407a85d10b26165498088d9069d09ee36c873f109e1ada063c3b32816461a040c27b0332031c04081070e024a840c98001002a1774154913d048609aa13dc27b0bba031a1dbc9fb154a250455987c311b909ee063808126fe0edc13d81dd0d76) (ReplayFast.packedGroup 6 0x16b401f824f01160aa407783a7276103be5a78519176a4c64788825f049e022c15481dd0d7e075c2d6803f0ba2006c03080ef1a7643b4855836f1296463473a45d1807e0bf45a78519176a4c64788825f049e022c30a81dd0d7e00542d680b1004e22cc58490a5245e03648c68e75129645cc94989590c2e3a7c87885d1154e2aac2558eac8c2f259c87888a1065622ba30ac1d70b5a00fc04e92b9161107460d281d08ba339d472685c985a23aca2e3ca93154e0c944a245ad9fee025a2d0c66f110916563508e7d1cf21a7473d459393f62a641938ab08b13143c2e392468afb30ec0de8d808aeb2cfc59c8af715ca437459b436f836618041b74573850e09aa2b1c08b0a6314641354123824650220dcc1b908c514be019912e8a1b19b424744c58bc6185a23dc871252511ce1a286148897143c962856d25750f6e2849156852b011c37b422b8a0a00bc8aa41fb8dfa45840e386d30f8a44b20a4c2a9078a09aa07dce5d01f640dc66840fb81f6420c63140fb852a37040a487450f4200cc3a6870f0e92203c0fd8e730a06014c733811d01f6398a0fdd0131cb903ee14a8dc1179a2f2407d8bbb1ce103ee07d83dc8293052473882951b82112c66892171ce600cc1158e5d07b6352c17281fa889705247388ff51cb907ee1338e4a82930a546e084ff1796369c13e876103d2318c0148cd11a9604440c781490755054601c819902a103ee6d387450de200bc27f82190792148c0289009152e06f40e386d301f603e437485a50c66057c0478821100243642b180090ff619e4801408f8fca07ec047847287bb13fc6d383ff10cd06f627f83ff00a206f21dbc00101a50e9e000814b175d0e660ee9192868b000480d431b8a72019c71583fa852b146472e41b784be097442841ad84ba097c12785190115061e39180048293015c007887f1ee9031e08a9142817b02ac98d4081a4c6290203fd36f003e399203cc6e1258a41f47bc403ba7860d12006c079017a19c4006928f130600342218081017a01e424382a707aa456c4b28839036e1874156803b0cde19c42d68665251e123403f910b03ce3f340f180b1062e068414e83dd272642643ef40bd801a0a7401d800d0d6e1afc1cc8079054e00542a88683063a110c1bc8487091a0d0ca0b91811116084c50583bb0f2e1cac0c3813d104501e601d800d035a1adc35f8399017a020415381b70d0a0ab403c84430db23f4c34480150292097412980c70912065c22593130fbe4eac23d9309042e499a063c0bd007606b435b800d054e094c35f8399010206dc34282ad1fa60d3c1b2831a817b020400682a7036e00ec0d686bf0d6e1a14156807908861b647e98689052a0e641bc83b703c2361418b80bd00d6031c4a583a72106131420043a7a3024d0444540c7a106031a05ec081001a0a9c0db803b035a1afc35b8685055a3f4c1db807908861b64344829507320de465185df082e361418b819f129607840ff86d9074e143428c826b046e02f2286c83f24522c7220bc21724ca022a1d3c317273e146471283a728290ede040800d054e00ec0d686bf0d6e0f5422186d91fa61a2414a8399194601e411d81db02661dcc1019159206e022c7328b0306ca14bc1b6cad327264e7c58e436582e6059c24741ada51e02040d680c727c20d92063c00d054e00540408087010641c492180c702650d960d68489001a0a9415393ab001a110c04082a707aa12248ad896510724a3c03c803b107e08ec06383650d62076c20b4365801a4a3c01d844301020a9c1ea848922b6259441c883f018e06dc1f080150d7a4d4c1e7868706da030c17587de835b06b400682a704764794247808107aa4a3c03c8015088600ec42d848507f23e3481f921d21aa0d94126808a835b003424782a501020a9c1ea928f036e110c01d81e703c236140da932b0e4e48741db81ad069e192c98590d4835b0de44938a45027a06b226dc5030b1111ee51b8a39118e28847678a3e87ab0054009801b16d2490a156c1af16d20b1a0dbc03b0d163cc20d7d3dd03cd01e614e800d8076020403c8445055a079c0f08d85073207fc10081b1036a06bc1ea8519251e328c7e986b726de42b4220847b055209fc62e93ef036e0f449678557048200344a58e991b9238cc6aa881f1d2111ee243841f87ae0f6426e938a87ab020415681e1035e06d40d8820103ce01e4222801500760f54243942708be3f4c581936f080320fc52243d581020ab40f081b5036201e4222801500760f5441f848508390f5604082ad03c208040f38399230e01e42228015007610042448485083e3c7c23d83d5098b08040ff8ca327a911ee4b88b1d167a23e43e18b0487ab1ac41ea440181020ab40f081ff03ce0e648c38079088a005401d8485083e3c7c17f82a886db216c28b924c85ff44643ac42ada06e031c01d82ff26a601e404090b52142078c0ff84410d7a41741b681b3055a40dc2008c5d22320f4424384890a12332c14c82531f22252c9c98a33149629342a28e86880301e42228b6901020bfc85a803b0d7a1a1423190a11f9a477c02090370102078c0d9803b26a642d403c844519960aa49508905068e11ec49584c507c20f3c20080c2898b2cec58e8a87167a210c47c447b88f60f3c249447b9fae10043ee82d31a7d100617587dc85ff01e422283990802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267604b92089333025c8424997812e4b124cac097165d1dce04b87729327025c8ba4991812e3992436c09710d9164604b859080e3025c038498f812e2f124c6c09723f5262604b8cc49307025c8e745fb812e17ea4c0c09724bd25c604b924a92cf025c71b4965812e425a4afc0971b3913ce04b84f2921f025c6cc478d812e1e32483c09720a5241604b90ce9207025c7ee48fd812e3dd247dc0971f3d23a604b8f4291b3025c79b48b1812e3cd2370c0970dc1082604b8208915f025c588427b812e09ea454c8a91b561d4a454c0970d121d4c6cc85091e6d229651a855313ad22867e2809719ea17ea44cc9330a8a24c2445c2cd05ca34fa442cd6d05ca4e7a43fc2cd05ca351a43ec9fb13da27e44f8847513e921ee51f832f124921d6173805290e312bc51b4457812e411c00f92f6812b084481c408988ae3e1c836829f012a0222434c097226a03d4584486785460d241a3833b149628144938a4d13de23240ae86350dd208448c88a4490c713fc9df43ad898e0eb2428c20d041e257c00088e8909f025c8ee48238386208c4b8890f1281208e09c813b157920868538c6c903f004c15e8f24817f1adc34480be901310c48cc40c19abe03045dd8d668183207c68f8d5f018220246b48821186235944278c9f242e03e43a28d630de204744118d610b7e2f540e3484f9aca207c68f8821186200bc4048d690a06357c13e87450e921bc44078ff921de137c029869d1e72358c08e8f8d21d63582411c8211862207c68f8d5f023a0f746b04821a106357a40fc5191abd206604b93568183030407b88091ad204540898c31193e10946af8d63023a358440f8d6707fe01448d18818903f2eec6af40c19abe044c64f8115186200ac151800101ee20246b4881f124e14645118d1f04263ff490b879305361d347c989d90e1e169c060481f854e292a40dc0970bb22bfa40cc5191a3d20268098d5e8dbf003406942bf812e0afa36ec53b0db3000449242e1a25227b2165c2df05960b8468d44c58106067a1c5c94d0716241a1d7c3a9075e29fa1dac2111f6a42ba1d8cd7d2155080640d829e8253025c09440df8106021c6b8409781be08dc4048201076209ac841809687671d2c40a84c48763146404b420184ba08021cfc0930aca423a100c81904010dce54689c4840308041ec80968403025c80983b50dbe004c7b08097008e010c36c82010dba0ec40f0839f06e60ecc14f8b6b03962e0240cd28f012d20265dd8096900306040e580048ff313fc3b045b38b6647a44ce47e58106021c013479fa26a450a1d9c3b307621e7c8c68bd88fbf11dc8ad40c1a25e030404682828fa3195437e45338a6604e44d947c58f8a07340e58ce48f8b4b5475c47b3841e45fa3d6c56f043d149e1e485268ef746fc3bd45db89ee3e3c8ba86bc8b5b176c2d6478b814e03c420d45db8bb60d1408e8cff21063084028928f22c60f641eb8d171a16004400984df09c20bc420d8fc51a2210a423887f70e8a1d2c378881507e2135442345db9fee32aa1a2c345084a108476b90371a2116b628c8cc2868b0d1468384271ded0d1681b8eca81f3140c07c42ff8b5a0d12103c0f305fd01de10380768527176c96d418f8b5a063a02fc05f05251e0e2b88fd8802f0a9c00b46f38b5a3d5a21fc6db087d120636e8480893312644bb45698de615a23bdc3b127051dc62d68ea48ea71a2435b473f9c7a35b462b8ddd1eb23d940f4473b807e07749c84723808e1c62380c6e90dca2cca2d9c20b041a083c452446b88d616cc02984691a1d16ce233846d194d0fbe2338c3486cb34a41b28d2f08d238121b2c46708da349a00bc29b002d021623b8084802f167408a801683934fd46a68cdb0392355a00bc365002e4114345857104f2006454786bb238e0fbc76685b286cb15c413c80a9229a2a3c00b905b0e024aac1b282088e03005c54782be802f31642878571044a005c4178a8f0d5e366427b85f90536432200bc29b18b2143c3b880172172509200bc2250a1e15c43579195002e136408a942504f2004400f8f2712f20d0c13546ff8ad616f2350c2f11dbd194e01b810f24f9014e0298d788c330104840457d9f1e3cda0a3c431028d0fbe283873b228e469457f40cd8b3a1124066853a82fb00342ce40539776014c8418c3a81f3109404992170f661594212897f0966400a047c77b0f79014e02990131b2d014e6ca80530d423572029cd95206e32bc30c84fb005601ac5ca8b9304320fbc6d382370e8a1d343a486f10f421c3c40780531b0215f402883ff20122a5c3fc86d302ee060c0be80f90c9e194c04787691dda3e6414c89d68d43097412983ef1a5d1a0e153823a8cf300dc93e46198a3234ba1f7c3ef195e40dc6bc43ef9a6a0fbc017827d0e92203c3a6870f0e8a1e8427f86791b2e35e4029c11d00a636221f7c525009e00bc13e87451e5208fc3a687070de201ac6c0857d07fe2a5c1ee83ef201218648a04679a02635e2339c5dd0b3a18ce00691928c5b014488a86d28c4f1e0c77f83ff1dc5185e23b8d088c2b23f445488e9092223ea2e8c1e7053d0e9e0cd8153001a4622072c5f701c905be0b7831281df3a2c74284671d05029682784df01de16b40528fd91e6902960778f3b209e137c61485ad014903be78881dd01de09741e340ef84ba097c78881d70a32) (ReplayFast.packedGroup 6 0x9145dd8c0e848b09142658da70e8a1bc43d081c7016a2ff408e8c02848b09145b140bd814e02f2199c5230996132402a822f188e0fc2150c4cb016a4a1c3de4245a1062fd20f1c7bf0fd210bc3658494832f01d404a9035030905a613b877b131e139c276816702d1053675e89f88267431c57f40f185820f7c1614069800201a407881970266110c0a6903721060f641eb8d8503ce067c00884df083a1d64353414d800212240cb816f00d21234006814d0c4a2c0c12282a103c61de20d8cf8109ce06c20f1c1b30726078a150c167182a260c7aa424580d20004244819702de0034246814d0c4a2c0c099844303c236140ff8245176e213c60a42458b3a10020a6c00d00d2053491e81e6829b01a40a6816713063d549f0414d8266110c000848d091203c40cb814d055106c67c092e9165d05360798759038a3e04597824525d104ce0008449053a01a4006814d03c2079c0d9833300d205346c281e10266213c7e8414da06e05340ed81b1036607f4099819700d220e4000848902de12340068b071eaa01047e782a1182a0d2c1b58b0326b10a8600084490bba16ac8c683ce829b04cc0cb806910720004224848902de03c4246800d14b601c4709808b029a4c8c26e84e71fde0a942cf8b0306d904ce034800103fe080c95281e117b201a495281ff03c2080c75f8001089212240cb816f091a003415085b102662da4583819f008218941ce8b0313e636cc103cbb91ec105be4c68b33087611242d8816e832f01a42448001036a20cc1b88207032e01c44c183f307aa25da1f9c4a3086a2222103c06910660dc40da8ebf09120034000813316d225dc8739231040d0dc636b8df32019081e246862516061de20b7d1fd223e117a0a6ce570115052e61c83f512e206cc7d740f1891203c40ff8439187103c6244880900d2003400080f104120784543806103c601c45468163088610dc5e18977040e128c3b78af481e3122400681b3036a03c41fa8faf12e103c603481fd091200340d981b515ea01740cf831d001e0f644c68809091a110c0a59137160605340788c150ae90536006800f07b2167441f83410299052e244800d036606d457a83f3086e110c03481fd00ba067c18e800f07b226344048451091a000400a814b09ee165c310890716064c940a6883f0ae90536244898d001e0f640348b03063a1234006800115ce238c2ba83cf068e2c4c54e837113f62614565414b886e01a40fe8489001a06cc0da8af500ba067c24684e11f5a0d0458040f1891a000447c40698912123400080150332066c0a68ff701e241c40348451011611440ec83c70366075c00686251012112421b83f315aa05bc3c5883f02951e2e7f8931680d3066c07881d9078e0534000801520e206d40d981d703fe3fdc0cc8193091a003403485ab0fa6476c3c547d381e206d4000848d091206640a6801520e207fc8768bb68f17189441f8f210f162d4423284ef0fa63a9a3c5c625165a2a7475945ab8c4a052e5a38dfd1d6503c661a84890f16139c53c814d029629d45778001002a03c47fb819b0332064c246800d0892022c2d589cd162230ea3c5c001002a12240a5814d14ea1e2c61a8aef01e23fdc0cd81990326123400684490116105c4e68c3b8ee618942ee85df107e2d1c23293a6986b052c0a68001002a29d40788c34967748848dc8cac960b0854919484f800200540438083109d23e658e8b05167a2cec4c288f896272c4c5534c3980c20fda589cb13161a2c3c57890dd15ad30de0068624986b0a9422445cd880a1732549c29b13b925565498955063e2512549c32b064a2a4a2bac575157930c637086891591162635a80990b112ae614782a88393072414f4aa3859a0b9c07d4807998e072c70542dd85ba201c0298a0185b203ea403c2db100d270600681528b73236c5518ab9243e2ad2122c5b904890d5e7be8357034a27021f7cc8f00a60fbc61b4023945e248c5168023140130ae14f820f041a231260dc231005e448a2edc1390181025e04b85da8e77025c39d40e5812e0392584c0971611304e04b931a8afb025c2be4589812e16225f3c09727b111ce04b8472817b025c05e4bbf812e2efa5ecc0972625295604b8a5480f3025c03c444b812e112a099c097026501fe04b807e83cb025c0f24a09812e28222eac0970ba92f4604b91d6979b025c88341bb812e06ea1b5c09706d52f2e04b93cc9793025c6244bc5812e4c321b3c09706cd26c604b89b08197025c065497d812e25f25dcc09727a52ede04b8c7e83df025c0f74bb5812e38a25d6c09725cd2ea604b8fbc972b025c9b04b93812e4e425c0c0971bc12dee04b930e96d7025c60d4b59812e3fa259bc0972435126604b849895ab025c56a4b35812e442a599c09727192cbe04b93629623025c9db4b07812e477a21fc097087d2bd604b8af49603025c5d64977812e25da57fc09716012bde04b936e8b33025c2cc440f812e103a573c09726f1269e04b89a695c7025c95f4ac9812e4dd2561c09725d52aae04b935e954b025c9724643812e190a310c0970c412a3e04b926c951b025c9a34a87812e456253fc09725e929e604b93108eff025c3bf4a75812e4ae252dc0972449285604b92e28ccf025c33349f7812e4b824e6c0971e25271604b8d3c910f025c4434413812e104a030c09700c1)) (q (ReplayFast.packedGroup 6 0x2fc413180590996101405a82a10f722e7437c83e9046a2d3c5ad8013170a0ffc1f98bdd0fbe2f92206cbe904c607ac02c850f08262d6c1ff8bdd06d62f84211840d0f7217743f884150b3246ac4cb9138882b016426386990d6a130c0e78bd6882707ac2098bdd04be2e7401984ff06664a32209c05900ba34e420986af179a11f437043f388d211521f5d2172515051e5f481eb00b22fc4213835917ae0fa40a383eb0d6226721f4c1eb07d22fc21f5c05917c6051a17cc2f9178d0fa694583d585422f82131c3d503522e140f580590996131c26483e917d2072c4da89bb10ca26cc22284430846109c5f08bf1082a143c5d5868904c50fa61f481a917d20f540f584cb098e07840da8b2908622c842118be087d306a45f483d503d6016426584c7001a07840ff81b51652110c5908569084e2fc21f3c42308190f5602c81eb1fe62fa41ea8bf1084e28ca1eac4cb146a111422180cc86b3131c0e786a309850d5613084d684c7112400684330c8626e2122c5ef023e116a06ac11501a907e62b78589105d07ae02c928f16dd06a694780598996131c12281eb00b206a40fc8b650a322eec8418b6716ea2d4c93d87450de21f2c0e38b7107b20f5c00784dd07f6116423b8b7283f33fdc02c41a9a06e01620a8c4cb099206a202cc1eb06aa09140fc805902a22dbc5f88be908da2e140528b9d06b21d141158fa517a6098c5eb43598f4249fc5f084210815098e0cd8c3c82a307e40f58355048a131c5b78bf117d21a740a887ef04c505460f58b6f048a0d545f88be90d3a07e4263815104c73d042604151848a0d545f88be902a22f840f58b6f00b207e43fa87f30e9e20ac13180a5258607741ac4263848a1bc41aa8bf117d205445f0869d00b2132c2638b8504c62f742188b490ea62d2a131c4cb099201440e383f117da135442382f105d22e741318bd280b307e40f58355048a2dbc5f88be916b601640a8867917c10546210927480b32d6c5f481eb16de07e4122846d08ce2e145f2914302a2015e02c80570de507e60f581f886b34a145ce41f982262dba04dc0a30142026a0f5c3e7097a07e41f582450a323fdc1ea8b79171a1a741ac87f50fe21fcc3a78811105607ac422860701822df46d28b7e87ab09141f581f909a612f428c8ff707aa0fa45d082f107e50fa60fc83eb06aa091434e842706b21fd43f8874f10221fdc42284ed17310f565cf8c0117120d641ea87f687cf12f426981f9048a0f9c5ff84530faa1d3c7fb851917121fdc5cf43e7897a07e41f58245023a0f9c2648bbb2106458c60383e916b90f9e28c87ab0f4e1d3c37c87f108a60d645d087f707cd12f62698be103f20fac1aa824517d21a7421384bd0fe220444228bc109db07143a98b3e89af485c5ce44d383f209141f58425099602d43dc87f1097a2fa421284cb016a1ee43f884bd0df2114c60284d30a322e82269c4cb016a1ef43a78711084a00cc3fb8f2f171a070c39144cf8996132480e41f9899e07e45f444cf83f20fac1228519099e18441f9c4cb17423d743a286f10f4202d41f98c00899f14640fc824507d614042658ff717422e343fb880d0e8a300437883f3823a2eec8418bf91816071c5af43e98da62fda0fcc24508ce11b40fc8be507cf3fdc5c541f987d6109c122869d0a02132c0fc83e71fee2e1c08e84ec87cf0d542648bdd170a11dc2a08753168107e6213869d098e13d45c2812703f22e741f484c30fde1bc41f3928287d301140e1815687cf014426584c9038e0f9a0fcc4270d3a00cc36884cb03da07e426483f317da099c5e982e71eba40143a2874909a6135c378880f0c260fa41f884cf000e01443d4887287e700cc28084c906662ecc30786d307e62d6a27ac4cb0a323fdc5dd908316f22e3c8938b5489db20345c443f3822a457a1f5c35517e20d5428c8ba5048a132c1eb8ff717760f64841916309c22e44606801316c230247e2927b08ee1d148868bfa86b3109c25e409b9782026c5f04355a02609141ac84ed0ce62dbc1f98b8517d2108c20687bd0f721ed438886f90fe21e8c27b835517ca119c2294355824e0d545ee83eb0a0e15ac87d8bec87d70d545ee84cb099213d487d83eb1eee2fb40288bb304b62d6a27bc225044200545e08b9d01ee14ba27ac35517ba2fa427a856d09ed15ae2838bed07fe366c5ad44f7824e118c1aa8bdd09ee1a342b5900d103605442bacbed07fe2d6a2b6c4cb099214741f8804d00a2031c5ad44f5898e13d45ad81510386130c34c913289eb132c26483ff00a20f9e93c8bec86ab049c1aa847709d2138427a83f508be10dc1f344ed86b2404c5f044958a0e17645de9147234a15f21f9d01306b22f84122867320260fcc5b784950f7210342118be8892b2dbc3f8849517d112fe289849b8bba0c0224ac4c7084612fa200c5d90a0e12a48a391a50ada23621f9c46d17d10d662b784a90f5a14445f682450ce61eb428985112336177427084c916de2e745ee835917ca0fcc5ad8115017a11244e98435093609ea1f9c03307fe210407b80cc86b300cc26384c90bc60fcc22983590faa2d6c3a78deb25110fce2338be887bf11dc40443d58e9e1fd21b6c5130f5909165fa8245202630421b5d14b0862029c0558a86848b09145d3851917e909161228bf4869700bc281822e848b091481b8b76848b) (ReplayFast.packedGroup 6 0x1e1437a83370a9a06041a28c90813f49ac4fb92d904d501963758b0480af0a9c0328ff700ae027c0eb814b011604be228926508fe04ba0a5c2a70336055204fc47300cb01941538b6880cb1a0c04f814b054e034c14e8343069a076c032812f0ee5052e153809f0ce2177435f80d3090e052a04fc2a7013e40dc045848708a1052e22190b502950c1e6b589ee85f3140c3fb869d0b0d063e370868d15ed015e0c7805717bd0b1e0179202852700d414942bd893225dc4c88e3f08f21272150c46708d2014a149c7f70e9a1c943a287cb05e232f422c84b31e9109d601b91e51df623f2131c435109908c61728874844f44948b441a990f627b2057c2311312007c131812880f304e41c380c080df10dc8ec402984ea01e42fc8efd0d6a1ac41bc8227054604540d48113021a1c9c0378209072e05cc188915b03f20a9c6d589c502b60d4400082a701ee11149d7928f107e02bc014870b13da14cc4b441e583ca112213ac2bd0d6a00341508705052609d403c85f91dfa0b1c0fc8311061e0be462e844305510be6224808b1bf6082447e829d01e90b1e2eb8fbf05510af600682a1073601e42fc8efd060e2ee42eb829104110a861e285f92222006c00f8013072a493c14986df00f2089c0948e6104c60a84187828d21a207e2150d3fd265d0a4e35a82750dbe003403c85f905260e54888833d0e82493c09492311cc2095441f8fdb0e610a4e03c848d0d6a09d436f800d0bf23bf4382839b057a42e4284851705260a840fc864b061e4d24163808b14b639844c342c7855234ec043826a85431b6c2eb8ab920290a4e5dc80710bae0a4203cc5f9058a01e40d4c10d025101e62fc82c51762007c1ca83970b6a3dec77e86b50dbe09d403c9305053e288c52489ef148a06a4223427d88fa2c0203cc5f9058a007c5d8839506b616d4358822700f2110c0f282a880f310746c784df00f109d62fc827504fa0b1a13ac27504fb004c7964275872a14542fc822704ea10f413a85f9058a0e541ad85151dfa1ac4113926b03f24334330830f25da056473086c1055109d62fc82c50a2a1ac41138fd524d612148664263851209d212dceab0181096615380151fa9094613f835319d909160088d0284630a2c8df405980b2200a111c0590ffd07e635886e083eb117c8bd845c8353288c18f8a0482a33d44097c439041102969eb8eb2813700342e940999482235403a893480b3016404d8509013214b4337916c8133029404d80991fea2f7204dc0a50132016404d90ef17b9044672c826a813704bc088806b03ea06a45f4809b17ca4b3c135409b83522fb408881f5173a13fc0978bd302362e1404d8125178e0b34122910f0461026e0d48b85025e2f4c0fa8b9d0132026c16f8f6b17ad026e0d48b85013200fc5f6811103ea2e74097806b04621d143d0809b0741046e1728181023611a449b412f822207d402c867103522fb45ce83a717d22e140978be507e649bc3ea412f80b217dc23b87df07be117400d812f1f863fbc1fd411183ea029404c805904460bec5ee8b9d022201740a881f9228a06743de8b8517a61d3c5ed8bec8447026402c90ef16b507d602c87210131027e04f811103ea05420fcc0990222054404d81f580d242ca0a8c05d23c9015e02b90a6814b016405285f7253e02640a8867303522fc20a8c15103522f8411187a50f6e09642054151814a05440fa81f9035215d20fac653013102960d480a517c907b62ee817c82a306a404c825116b605443d5874f03da07d45f8825917c218641a58b9c84b310845f441f58ce602620f6c0990ce606a41288b5b02a21e943db8b1d0de220143d5874f0e12026436781ed03ea1b1c5f8840b17c218645ce802f0a0609645f6823122ce464437e425980b2131c2ea85df11522c82128c09903d704440b6cf55013f027404f8c12814b026402c90ef02da02945c2416d82da046c22a87cd0f46133c5d9822304b607ac12c8b5b17e22f4c1288181173a140c9484223899e2ecc2658bed038e09545ad416d814a09f42348be8814b026415082450faa1f343e7874f0f461edc267809b176602940b6826316b505b62678bb30446026401f80590996132402886d307e22fb428e85090cde17542af848f05260a9c0b6873a814b026426584c9000206640cd80a516b62f4c5ce8051059a00bc1f884cd04650a8604c803f026a2f1c09287bb00d20264614827d813201648778b8484c704448af41eb83d601620fcd19700b107ae33785d90b1216820a3c85700d244d204cc1a903d601645f4814717da14242ef8257176602645f0842307ce1ee43da87f10f46133c5ee852d04c2157c5ce866307aa2fc420a8993105d02662ef8be900b202640fc89e917e107e60fc8257176614b45ee84cf04c61eaa0fcc5df07b6016204cc5df00b202645eb81f917e2109c1ac87f504c71d3c1aa41f98a1215bc0fc8bab10a61abc487414785422f842068bf104c607ac0a3874b04fa0fac5ad427d8eaa1d2c1ff8da717ba2e742188e59176624ec17b825d0e860be45e941478fe21be41508be1081a2fc45f4826303d60fa45ad8115028e2f7412f8b9d0a4613ec21384cb099200cc13e83330e8a1d345d986f10e1e457c1f890a31709051e206814687d314f402c806b07fe2f7472c83df17ca0fcc5c283a710b10a860f58be9081a))) (q (q (ReplayFast.packedGroup 6 0x38b419f8a05142e0bcc52643b781f6427c02940f189e241941db8cdd09ee140c1ca89ef0a02333c0788cf28a0712345a386251a2d140616682cf05a2330c6558b4f1a2d13de1db9065054a13dc1ca859d09e913de1db9065054a0e8c246800109ea1124244826f228e404c32684ef08662a9227acd150b5a5072278c3c520c913b606d873489cb161425a9043241d0ed603a92a903e60ed21bac9c906ea271a267c29f099e2d1459f449b89360a7a26bc62f04450d9614f815306c9126e0a9849a855b1d7c15643ef870e0a7a183c29d210607741f790370a320a9400582a120260f647fb83d7251e123c007830709ba09345c1875310660e921f7cff7158e0f5a1b2c82301450a8624383d900260f5c2708fc517764a3c33a8641252642ac8b19083091a40dc28c8ff70016404c35b83651466189c26b8941157a2b0423583ef09720a8403a936a89af3d8471243659bda3804625836517dd135606d8da920321c4c362900089a731c4322875e89a3134456c8aad06462c52268caeb1529133e25c84b316711336246815289970b4465a44c98daa4bf456a8316898f235449a8a4114de1dd453844c3a39a2dea0c7c433031d00ae8a98c45005632ea24ecf0f21061272260c5f7260512f69cc83a4893b4db465d80311a41126e41180c08567004400c8beb0565121624c895888f3190456e447382be4ad2234c5b10b5e447a22fcab312d20c8456f445d94960a9c46441d78d86075a22dc6eb0dd228b222ccc251c75115609a81cb0ba1114e0608b9b05ca35321d9c3b30fed10f606088ed05ca0b3c6d844218bf200a4314439f805613ec1cf441f89e213942cd44158d5e1b82209c1e7183e0a7a14ac19b0529103605d829e8817054c05181b7836e25aa1f9c153127a028a1f8c6c302a6028a1f5c64115564aaa1f4c6252276014a1f3d4031d090f7e0778aa318f10f760ec820883bf3e5485a8f9703bd00b601a802c87b74e3c7cb939287ab139c72f43a19346054c06043979e8e02521bfc90f22d90d7e05d90f086b7407c4f1435985e208c40e34355a2021fda1a9c86b242d0d2e66d8cd919be0a4c65b433d8dc20d7c4c442a185423c0c2368d8a866f0a84782846d1b190cd64b3826a85f30bbc696400ba06e002a10bc11d1d6d023e17582ed00a5002e8098ff7011e002c947821722c63c1428c8e030a0a34346c681cb023a3bcc211897e842f023c00591631e01023e23b841e8017420c9478519206e458c5dd821708520f5c26e83d9001e0fec23b833709f2002c65f811d1bee37fc34e880c80174a3c28c903722c62eec10b842907ae13741ec800f07f611dc19b8ff71e1e047419a82f9011e3bc46428d831f563bbc6d3846d00150be619a8d0b0c2e11ac17c408f816a1ef43a7808f0fee362a19bce051e06343c6458da7023a1d144148ef485f3146465f8d0f194e307408e869d05e249ec682874b0aca205417c84d10a8a2aca19ac3350842109c08e8d04866b3424212811d1ddd0cce3498590855f036c0808f9d20ad0a2e281897e838f071c8418c6c838f2eec75185191b9e0f641eb9163002613846d38e991f8a1d1423884770de21b4c74740a39a9e14646a780a3193a34746ab90131ab603e46a9811d1aa2071c2df85df1ab2420c1ee8c2e838f404c6ad8d1d014632746ab80f91aa604746a892170e8a1bc45dd8d59210630bc80481c701ee2f52073c5df01cd028e81b8d4e8087028c0218f6883af054c02941b7836e075c486428794ae24a41988a2484f708541088922844b0c7c48f41e984ca0afa0eec5df0ac507160af821100ea16da087c115273d027601c8c3d021e30fc77d809d09e502a62308fdb1ef5005e0e285dd0b3a42f405480170bba0aa42b8827703ba1faa0e2cf190ae60a2c3c18571093613740e290f91ea211f45df82091d261b820e2c2870bba005c24d8299089213843c187590b96071487381bf04f5077634585dd002e15c4112835b03ba0aa414586e10d76143c7bc41dd86b60f1a0ebc13b027e24fa0dbc13b027a267a0bfc46710950556022925d001a055a0a5c4a502b22f8c34641418db6264c98f40c3888a0a6c06140d7865627e2061c2a723aa0f5c08980c30a520a9c37f80d7107d030e15382a30b4614f400089271496288c109863100b30cac4f74057891a0a9c81b816d01a61a0c14e85df0bae0a940db809f00b2003402b9223054e40dc2ee80d3053a02c40a58443141e0f3a02bc057054e40dc2ef816d018605546b640c3854e015c81b816d0bbe177471e829d0d06175c0db809f2596315c2b38ddd00b23a9c90282a501a616fc09a81e9006a1d1426d875b0d46110c85a8a0f1d9246cc1bf8fb680b30a9c02b903702da034c2ef81dd018601646b640c38162177402b85df053a0a9c069816d206e0a940db86830bae027c965837903ba075c5b4864f0b7e110c2438a0f17b205d417b8343018501662ee82a700ae40dc2ef81b7240a05b46ee829d0d06175c04f92cb03d21d1c37a874b0f0a1d3439285bf006a38f462b856709b602c406982a506f207740eb867703862da43278443090e283c5ec8977068a05d42a382f70686148428f826b273e0c341728141066a0abc0bf83a907821e7402c41d7a40a0a9c2df873f02972bec4788a811bae1b9c0068b26818748141f080c327260b94628874b0e8e) (ReplayFast.packedGroup 6 0x23245198a231966290a1b0d36708ca35b4236926108ca4ca46b64301801a42420f4c379020a1aea096c3010a1e16741b08fe30a22144c27086bb24e61a2c09683410912066c1618b331c6904b6180859d001a07a42878511025a0d8435d81050d1649cc7f180d30a26138427c84810c9e121c1a184cd0936119c5998bad058603042068ce31bbe3acc6ed83b289030c042ce800d03d2143c288812d06c21aec08280d30a260c7424d815308ce0304206893d12920e14248898513f50d861b081e91f7e1a9a1b0c3010a1e167409681e9154a1a9c336844927de03cc1b08071090107a6180850f03d10c0618084af234a129c222829b179512be0f483018b3a0c0422493ef06924dfc096c2a306920cec1a3825d054a0f1414c826f175204b400681530e7a1f72065c0cb18b9129e2cc8666820b0414345934e8923267c55990ff156d0fa634c83e888f70e342ed446b8d0e1a1423d446982a62274051445588b2075a21fc5170d510fde034862285830b044ca43a1940e4ef452b4377a286066439c437590ee21bc192885c86bb2db44a942c1858211a44be432985ca0532191c455124d0c2668090a717ce432a0dcc209120a06e217ad0831dc10ba65a6837484430fd41fb84e924ed0816544892714fa124454541bf8b5a34520b7c125217e01a40ab40d7837e298c0b7893101ae070c52e8205145a27e41f7907681af035c516820593f206fc531816f1262057c52e813d05320a8c4f088d101b608440cb8a3c81af05bc10280d7126108160b78931037e298c0af822114de1b9c52e820506e50b7633f85828443003414f416f82de01a414f416f82de29bc0e18a4b0d2e000406988d1044229742468a6d0c1243fc9478d1282df06fc0e1800111a208840698a4b0d2e0b7452e8a6314ce1134000816f1a110b760e1800101a623441108a4b14ba149c87f41bf837e1224498427984ce3aea102c13d13f106fe0df8205001a121c13c8a5d14de29b430486e3147a05dc07b821100ea0b7450689f90c4a04f41978053067644d441042dd86523cf2102ca2d037e00345378a5d040a0e244fc4205840a06fc0068a6f0dce084c1e08795104a1e5c41a848714da0cc41844205837e003453784b5149506fe0df82dd040a05dc1d283a085bb0b7414f81bf14de27e41c68177078a0e8216ec29f13f204e40df8a6f071a05dc1e383a305ba283419083f085bb27e432581731fb63d3c260823705560cf41ae85a3051e08244f080d9050a121c3b28a6d0eee0cbc17a4279854623420dfc9f9053e04e40bb8153037e283419083f104f2121c1a741bf837e0de41f792c7145906fe0bb8153053e04e40df827985460b720dfc177074205cc325815314ba0a7c09c8a2d07360cac34584470dc2299c0df8fc321ce09e416ec8d11496034c1108697195109e6481843e8443103452540fb85ba03ec17382e8829729745308585148900260048519091a1224034800102ee0f1c152844904be3f4460a819f205e058c14c8261044209e45818a5520fa4844235814b0db909e600482a50002112412f8c151fa201a40698519091a1224100846b19aa10c453c9147107e2b9459e832315790886253830e8297034c1108c4d046a145c83e885b12f203940a593b3002209e41bb873088d7098400482a50002112412f819f02c63f4403480d30a32122446b8a3708d60394677446b88d613f4253c16f0dae129a004c519091201a40008221054a2d3c82780452632066417f81930f764fe438c81470532093c26e831303fe130c53c848d00d2000421a933d001214a433584ae8a5314ec5958cf08a4f4a3c8098752850720dc8448282814302845044191800206443b84501873614041d2452195b631ea28ec439089114267c8834e8a0b01a411c407b8a4a01ea269c4d306310c7e2c98b19063e0cb457645019fa6374a27ec97719ed13161bc906f143d119e0a9889d018223141f788c088ab292c4648a3313b2210c526429381621152145c4250515098e23382928217042c131416582ca1312278c4fd0fa1127e10d852682572b8c24f407d825601f20a0c5cf0281132e10588508983007c40f436783fe0d9a234c2a708d101ee027807a892f088424b44bb879218b2201c4030dc1120e0ff907886232b8c83d430f972a22ba072c20301c90bce7b0830f06790ba616882e91a3505a6188820881f7014c07d82cf05b903c69168d7480fb120c97c807c803b007455184cb198d002607884f105320a948328379000205a42ce84c1081a14041798009097622d4191848d117512ee46a88d1117e12ec2c286e50b4e171435545019d4223542c288d080130a940b4859d05a20ba417380091c1a364c44d8e6e8013130407880090a02146444d8d748a0337947fb8d2a898313c40b489ef098212342808ea30a0728141918a4c8a0312340b4862489831234527860b149905a60788001091a08040b484c113de183452644c1867e1834179433f881a234a0b4c0f109e2419426081691d461ad419f84f79d42109c74d44c181e200041dbc9ef05e710344604169891a03c40008169081a234c19188c282d341941ca8299091a05a4078800104020a7c09f82f3059a0cfc0298e0f0a1612243a98730867f41941ca848d054a0004358844909122f1421984c109421cc2179c69906f20edc35a80291cde)) (q (ReplayFast.packedGroup 6 0x117496b8a4c85370abc8b5855282df011c0b74279817641d2110c20f07a5060e1108183053a275a110c2a7118d060e2ee84431dda0a9c5108a35147e1bac5108069030628cc29d90751bae1c4c1bc89bd0f7e3e1c88b418788a20fec29a90148307083410a89aa8287060417281cb08da061c3fb412b81b60374541411b853a447a08ac32521c1044e21e82cb01460bac16a8dae821b01a42484017825a005a071c3590145030e949930281533f6c23092a280ef3f6c23090a51f8901660db80c080570c44761402194f238f2000c115088a0a6c01580c301c6121c000851907b20f5c00784dd04d60ae412640018056030c071848700b202a414d81130546111408a8001054e01dc2ce920d001a0084086811b0c96252a08dc11b0b390436153859d001a451c000928108fa11dc3648ad315562c0a03bc0e300b2030c054829b0226045415393b3107e11fc23e814300ee04ac10440e380b2030c0548113022a038c0868155a766202441f410d80020434247411b955630c43708aa508ca13bc34591771d4d043608a80a90186038c22282a7228e0fd4015859d001a0a6c906826f083e15fc08682a300020fac22586752526258499b83790cd62ba4549899b202e289a071c519018600ac14d8115251e0ac428c810d018602a4015829b0546111408a826b046e000415380d706b60a1c0718f990ec61da453287c7254d04361f68059018602a4015811502aa4e7c28c810d0235055602c80c30056044c22282a7223a25c4404928f0b3220fa02cc0c3015200ac14d8445022a0a9c0c182a1090e291413c8059273e49949d6911d044209ac00d8ac302aa0f9a13cc2a3144501660008059124d060e0c180a90546000449382a7149a035c51180f78cbe4ac2061c2a701860f542548bbb0a7a00ac14d81130546111400080f704f220fc20280d706b60a1c50882bb8dda116c51740f781860f542548bbb04c20ba4015829b0226111407b82bb1b8a335474483531b6a276452180930ab10aee0618183854600042a540c385762914061866901ce100400089270aaa156c5dd853d00560a6c1518115054e043418780ef0bfe060c15f833301ae288c4ec8951231e37f215fd1a906e90aee2aa855b1776030c089844508021fb42c8427997760332054ca33054600ac00082a7015209e420f84951dda0a9c00083eb229d09e605490130056044c066415984f2123a054c0a902260564151802b00023bb401040a981520564015829b088a0ae60868001054e123c1eb86fb23aa0c3a054cbbb015200ac14d811507ae0f6426e917882b302a4015829b022a05645dd928f056342ac94983d9001e027a0acc113022a148415882a305760afc222811301523884086802b05360a9c32082b9090e2b245718ec3114205646f382a712710ba67cd80e724090aee054829b0226111441f840505763e6c0739206857703dc41688a485630434054802b02264e3c08dc02b0226111408a8bbb251e42ac88e830f1fee458c6e48e971d2a046c63340a98546044c222802b0562146441f8021049e098415f86412546434c15d8ac9015207f40088888857f00048a742bb8c8208d433a42b1849e000428c895d004100ae12e812d05460a6c15d8113022a0afc94784450c0a19c4158883f080a1484133941d063a00ac36c8001054e03dc2478ec11442084c5988a3507861e6c3e3842b20ae169454242b1863a0004153892715022c6c57d8b2305622c9410992b108e2460c3cd87930c6a1f1c7c990290a9e3e6215dc113022a0afc947812d057620fc14d86710c0a0c7415380d7149a1a3c4ec42bb888a0a6c1538115057e2f24947867104ce04b4089800101ee163415d84c12336050c6188620857748149d9942085630c7400082a7124e2c7c44a889715022c6c57d8b2304264ac457c85a701c63f043cb879b164a18c427d877d0f8e0d0c216902915be2acc2b2852321360ac484541d197c619d20d5c2a303a1047e08f82ba80a3159429183c909f61fec02883c90f421bbc22781ab0821098e17484ce8457120437b41fb877a1e5c41a865a83ef48bc14f417d868621b2087c98124b90336790938f0bba3dfc08880cc80430a6c222938f1e420dac087836d022210140fb8021092a45bc452410f854e3c849c78f7f021d044608a938f022217749c741119d0a33540be829f03960ddc05140cd9e424e3c66a81110bba0332088cc65271e3c8474380f706da371480481111cfd03362248431273e03320e3cdbf1b9905fe17282cd1a91046e27f811b038e08c411586550e9a1d2c3a38725102a1bd40bf84f11af633ec2368800838f13fc0178229014611b43fb82f104c60bbc3a2874d0e8e3a3420286f10e0e1bd41ff81fb0c05046e0e3805309fe08c408d81811dca0ffc60d42ef81460d2c13184231d210bb6177805305da309a177c2eb05de314a27cc1e703910bfe03482fe89d7083481343839f120e0a1f3c3e7014500b60168d2089d30a9c00a855111d10e5e89881f883a3074453088cd01ae1234522892b146e0a644ee80db072e13aa0e8c349091a2334495800d078e0de41ca8201053e082c14c89dd01b603fc38a87330416348c0e88a1a89870d1c3f2819e898311f428644af82a6252405144a78c362c0a096c5dd025912461228868890301a43dd44678a0a06460c891c28767) (q (ReplayFast.packedGroup 6 0xfb600a888687d700544cc4103802a040a1f1c01523590f6e0008b6887a700048f443bd802a32c21bbc00111450dd600a88fa86db00547c740f5800203d2154c00105510d7600088aa86b3000446f435380022382013c015004d0d2e00088cc8643000446a431380022302177c001113d0ba600088c485bb000446942d58002230a165c001117d0afe00088ca8573000446342b3800223fa158c00111710a9e00089008547000447542858002239a13bc001119d09ce00088dc848b0004464401580020052082d34f020a1af20e3cdc505e23a2a0bfce4902fe071a119c12700720fdc17e4183830631bc7fb8412845701141154227800211220c1d03718dd04ae01e80d6822330c441f40d38bbe17742df8ddd1c7a02dc6b682d9110502de72d8e5507fe317a04fc0d30a4100f60d6802f853a00f451f822700d2249408882a7007a027c1dc8183005e0de405b879b0e361e5c41a822700d200341198215088604ac3ca882513da091451941118222089a122d151084e1a92119c03d013e0a9c47a88db11e2229c47b885f0545089e04f83b9054e14ec01e818308860912095c12b01fd00be04f8227005d02de1de83bb042a23d2017c02f016200f404f82a7118e28fc11989d6805f00f404f83b90306177c2ee85bf016e27b451f802f044e046c6698dc31cf638bc01987f90122159c3a2916909b61d6c213860b05ba09ca113c3b924460034170402f813e0ee4113802f001a488a017c09f054e231c10a803d0772060c51f917f0f263e4c4eb80db0bbe16fc08d81e309fe00bc3b087470dea15243c4851f0509089e04f83b905c2078c2ef809f07720b8408d85bf044d02de04f83b90bbe16fc2bd80b705c2046c13b81e3044f13fc01780330572485c8958226805f177c08d84ff013e0ee401e85bf04ca094c60c8cc9005e0aca113c2a70b7e089a13bc09f07720b8401e81830bba0a9c2df8cd31b8639ec73b9125207902de2bd803d013e0ee40c185dd03860afc13b932d0596488c05b82b08597177483e86b8816f0afc13b85df038615ec136809f077200f42ee9223226e046ca0881e3016e00cc15c828b165a3ada15fc1c30af600f404f83b90306177400681b324460ac415f81e383c6374215fc5df013e0ee4911811b0af609b401e84ff016e00cc15c828b1d522cb42eb8eb720aa4a5a15cc5df0bba046c04f83b9007a16fc132825318e6386c159c8170ea205dc9e840b78bbe046c27f809f0b7e09941298c19199200bc8b284d5016d0ac66698dc31cf60a2c73b4245918e28fc095806484671bac6eb4111801a290204fc2a5144101660a98058807b0a9c088800d0a76034c01e928f091a00340a981b7194100f608882a7001a034c29d864f0bbe027c0d68253069a054c0db849d192e32ac01e8c988223123415281110bbe16fc1528057244617742218a330c9e0914836811b056610642a68eb11016146494783d71fee078c3a7849d013e50442708fed04660d0c7b94245854a0e740d9805708860a74153848705620784122809f028e0d0c07a886c85634a3c33880570106077411b85dd08860a7450e8a32813f0a9414e85df24d219d494990ab0c8206b4041848d013e003c00d8a3707b225dc8a780ee85470a9c47942a181ce09aa14dc95512562b5c1908aa6840b179c2f5822283cf093c99741e383c640dc65c41e39fee02c40f38b9b053d046e7579037023603043e285d08253030409f8a4482373fdc757411182a6488c0db83a50181033e914915b07cd020e0678087019e110c84180830222065403482a7002a17745c9883f017a1f92088c069054e00542ee801300362ebc14e883f223e390452d4083819e12240cc908308860a9c52280831606175c4bb811b115d020e2219083019e06642448a450222123403482a502520a748ad8183053e132c522829f054e00542df806b010e020c3f280bd267a290c22e8a47236a292424580dd07c61c4c22681a703c504a62219083019e06642448a450222123415282a7053a447c0948255214a4a72088c2a724520f9c8ad811b0f19033e8418443054e34046fd829d109a044406785d705620c3c0b6c3e71489033e2ee82a7019a4e4c1ed8037019e37cc5078484822304441538dfb1a02420c22182a50bba175c12a816d040a20fc20d84190932137c5718577094a19940fe894b21720c4a102c443054a16fc4938205090e28cc521845d038a291a102c35d091d044612f844305720a8c153829d0bbe37ec84182a500d605b414d81110542249c2eb825524d63f6c102861501b6084404a87170e56404452342b98546110c15385dd053a37ec2ef9083054a16fc035816d0536044449382a10d6e28145118a4f1bc61172150d293054215dc20d42a38bbe0a9415182b92526252a15cc2a705460ae42eb82b10bbe420c2ee851b08860a746fd884d1a020a94370894b0c7e4e1454789771f2a2c0c28094010b8d0ae6221858d054617741539083054a05b4090c83f02410ac6153879e85471774153829d1bf6420c22182a505464794158858d107e175c2bc926b0a950ac615390831bf6095422185df054a0ac420d8ae30c821f5a158cfdb0bba0a9c00a851b25da27fa151c2a71bf6003c1238479265d0a6e2ee829b205a28ca14dc2a7080a28844638a3513ae085414d42a18bba16fc8168a431446) (ReplayFast.packedGroup 6 0x3414f80ff00920de400683d3090e0444090812702760752093c075024e1c5c0b8872b0f3247d47fe8acc824f01d404a906103e647d439587971ffa2afa090c12703e603fc03a800d07a6048409d8396824f0444243800d02ee2aa449e815f032d0446243807500920de409c8111024e065c0af8a28824f00341e981f302430614396817120c2288a088c07512da0cac0f9906281ff00342ee809f802a12f4024c015009204b435f4049802a11ac35d401581ce005433880ff166a0f1a00ac61f02220db4358848d00920054090809f001a19c424383d726ca0f9c150824b049221e409b914e8223044430e861f024e265a09bcea71ada49c40e680d08093003426640158c3e00547934041a66a403c12d40158cca010400a81f90d62004430e91d10092121c9814049801a010400a801103f24744338800f0c3a187c12880f50052004c0888305049e12341548315072a0704104848702e9010630e861f0cca010420a83bd058d010630e80110026012402280410cca003435e868908c62bdc41f829f26fa124a088c61d0c3e0964274809b054a1774090800d0cca19c44cb8b351ba60f5c04583d10886007c08891ff1d4d048607f8b350ce20f1c006907f01fe265c34386890d16199420a82fb0ce2027c30f848d090e1574735825522fa2bdc4c480cf08ba048207fc61d0c3e0ef412c8226813f027c4cb81ab0c3a187c1de848d01fe0a8c585892b15fa07142438b0c81ff003424689f301fe0d74195867108d103fe30f861d077a0b1c04f86bd06f2096406b825113ba036c07f835f148903fe30f861d077a0b1c04f80ff0d7a0de412c80d7035600344df844d243e109c52240ff856208840d5861d0c3e094412c80d713ba0ef409b82a31616083406d81d301fe1cd438981a5034e1efc5788b0f0b9a3faa0e9c1ab026e0a8c15880bb148904de15882210c3a187c128825901ae27741de800d041e3ffc3cd87930e6e3e4c09b82b30d3609b4246815307ea03040e98fe10052068492d8284826f0ac4110861d0c3e096406b81ab04a227741d783bd0b4627cc3028a511ffe1e4c7c98fa9043a20dc06d820f0f361cdc09b87c70e361e743768f09243e3b647f58cad0b16159c05c80b30796086c25d82830c6e1a0415a82050be10ac611081ab0c3a187c12c80d7077a003415889ad137e113410a86ed0782487c3cd87c71fd61094522422193e606ac006822107de26b2110c61d0c3e09644f98387072d07565228aa701ae3ffc3cd871b091a25141ac906100ea2ada04fc1ab001a1a2c344809f13420d6454f8aa70992035c37682210f361cdc9ce837d034a0754522409f859e1e1c3c9868b0d6206ac006848d0992125404f80d706f63ff2167c6890d161ac433b81ab001a12340a9809f06f60304265835705560b3c338848d02a6044c28c8e748993187c26441ab854a06aa04fc153013d132e4ad81391351132604d86af0dae1b542218a4507ae04421bdc37b070e26a2110c9a104422a7a1d8c0690efd09e6106827880572b8c01542bb8b7e0aea085c12d11c9029e053810a818f04b41d8405d80ba031a1cfc5dd228d086e10d839e8047008c17441978422065a044c3790111063e0c789a684fb09f437044178106105a160c2c1166d130636b84c886ab0bc41aa4497854a219a1e7c8af099e25da1cbc1ab144d05a6458862b067a3bf40b4435395762b441a989851561018603083f887032a4456984d11ada02dc07882cf14e5035606a939e814b0294756426f8bba09ba185d1c909950b1e2ee8226857b0c3c72742ad819a03bc522423b867e29320c8c5bb23a5055e11482a0825317d49b9412784a20aa2050c1270579007e0068f870d7a1a1c0508f81083a004400f8b2b02ae111414f89ed146e04fc65440a18d7e4a3c824800d025202841e7883f240206441e340a1a09200340508059001a41240508ab30d7e1d047c3848d0602125c5958dd482534124006823b053e2acc050812884770034103d193107d028614f8ab307022bca016c2c70059027e49e93cb018100be8c9802f09aa089c0798ae7078a11f42dd81db17860f1450a830b014100be13383db0476099412e919303b61414096809b053a015c2eb9037240a110c260802f150e37743128d6d24e204b471e81c308ca0d841788c9506aa02dc2f0820705590006000809e802b00541cb410d80020432261c015098513be00a87e4876700041d94469800211a2235c01508d50c260008308837300540dc44db8002147226ac0010d4d0c8e0008322867f000419f418f802a063a263c001098d133e000911e876f00041db4333802a0cca265c00116ad09d60008274857b005415e44c1800250120f2c00103c902660008098895300042dc44a5800230aa24ec00115710efe00a83be8403000410044578002115a24ac0010b650ec600a83b081bf005406f4097802a025a248c00127c9122e0008c12890b000485341498002052205ec001017904260008108890300043ee42ad80020ab223fc015112511f600093ee88f300548c744718002501a148c0010521117600a864880bf000402f444f80022e4a226c0011385112e00a93c8889300545b54445800214ea21ec001272d10b600088ac885700049d3423b800208ea20fc001116d106600093aa8823000439843f7802a4ce21fac0011139))))) (q (q (q (ReplayFast.packedGroup 6 0x335407e827f0af638c408083cd18e904061198e8281fb00cc7d18e31199a3ee40568e1706a220c408f804d02063a0a062c65319aa02743a28e87011a390c0a08e891b8a1c3410c82d305b239d405182331d060f342f787fb174615847188fd91dd213cc184409d828205b47444035820e390c05f813b1b8a1c3474080c519aa3ec471880fd045e00d4051822d05a6027473a40fd8e8a041c74380bf02760504744808301ae17042e1808d0aca0f2c6e2870d04322f3c3ad87fb1f6e17b42f482b504461c4c07e8312818b041c05f813b02823a2474085650796390c6e2870d1d0e08645e780331e3a024c0b687450e9a1d243d0870f101e02d407580c502f23d6c2c780dd0cfa083408085c30b822fcc38982230a4617a43fd416da42e3712046c52502d9000e08380bf0276050474486a31b8a00cc3868e870ec2000c3a6874b0e921c3c3c7880f018a3cac04685c321ca0e441c782eb117a0b4c1a880a30e82390a0bac083044d05b612a8e16828319cc66a81ed053e41fc05181cb1d0904ee12f80be820f420c05fcc65017e404c63540bf98ca02fc28c8c40817f319405f9037182d02fe63283d9242e1d3438780bf18aa319402380a318d200c62138030817f319405f813b020e011c209413b9092319205fc0bf020f0f6463240bf98ca011c05180bf18da068c6338da518b617941aa8c6881d7109483940bfa51e3192018c1cb00622a6a055c01d02a5027e0b3801d033d00869cf8399232619cc0ed8d6d25420ca4010408b864606a4066402b91ae335412f888b197500760cd819900d2122400e85dd054a123401583070136114404f8a450856177c2328b47017e19aa015c01d00d2174c00e8ff7005646bc066402b8332122400e8ff7011611442ee85df276500762448069091a064c17f813b005602ac00e8891165a111449c8d18803b089c7fb80eb088a09bc2858fc9003a0c144db8cf0803b09bc2228227086a2ed41048fe31dfa00744f640eba3c220fc7e98ca3101210d40a040ab80563fdc17f813b03261234113848900d241ac312907d274a20fc00f843506f208240d080ab083a439c222839b053228dc14f82b913ae12dc276402b9fee0bfc09d848d033203ac0c2802a81d703ac09d814705fe3fdc2468199091201a40bd8187179a05b40aa86b3112100ae075813b05fe3fdc0c9848d044e0664244806902ea0024a0f82571b72041c41f8435041217f4295802a82eb3fdc066822702ea01146f4941f020e12f467041759316257a075c2ff0276051c0cc848902ea03aa0c2d22b274a4eca0bacff707f605ec26e84e7043e0552075c48d13f604ec17f8ff70326089c0cc848900d206144d0835902ea02ec2dd875911ae2e0407583d5083a1a448e4418582760bfc7fb8069076e43fc14f417581ae26844ee835901b648ec05d84ea827704ec4f741418906082209dca45028e3fdc246848900d204ec0a0909f02ea0fec03784db10b62e044d883de82eb01a40cc8489091a051c519813b028205d41138185245629540c88858830b01a40cc8489091a051c519813b028205d484f8a451fee0e6c004941f07be36e47e44175a13e3fdc1e391ff02da3a9c73a8e4d01ce17220b6c3fb00de136c42d817482830a7c7fb816d028105d64d8940082db10647fb83950c4a2d1c2818e8a827728cc5228069053e051c7fb848d033212240c3813b028205b41ca8625168e3b6c25c8a4e82db0bfc7fb8a2302da235c9cf832d047505b60c984c101ce0dfc28384bc828329141e3924914460e1c73a832d168612b4756413b833212240a3818714663fdc0c9806909a604ec1e391ff04ae3a9a09dc19309a606642448147030e28cc7fb8069074601a41cd800904ae507c6ee939f005204e616680b681a72bdc979841c81370c1c0454085a312003414f8265002a216c83e85bf0256177c1d380d30bae26048de82a5013617742218f87026e02140828ce100822912069c5d7002a216c83e8981237a1ac401482a5035a094c132809b0d3216fc09585df0bba0e9c9ed834104fa4ecc06941379ada235c14f81cb24e1049e066816c813f41fc42b81530c4a0a9404d885b0bba12246308ff307f600f49d992af273d01e619581770772070c1f881c3025a054c03c809f07490486306831d0386049c0eb8137024204e4122864f038618340eb8625053a12940a9813f144645fc1f784470f2e0304395839b005247b434a892e824304fc09381c30c1a075c09b831d01ae116c32e883b107a1cbc3ce91b7024247b4491413784ce04b40e182a501ae15149479193283a125a093c60d063a070c1a08347024e04dc09cc1c3094a183409f831d08de1f6c3ce871d22fe048413c8443144904de5118a0507de07ea093c1c3094a183409f831d01ae151432e918510761f642378a2282430ba41a382ef0416048416e833b05aa0c4c152815d0c6a035c374919082430bbc0e1815306260f1423d80ff80920c82068c0d1069a034409680ff001a012400a875302a6121c1bc8927005e048449e890b125602ec25b8ca88243249c24a831d07761e5c3f081211226244448a8dbd06862422090c383096e12c44ba40d1891a03fc006801502a6121c0688bbb12562c0c9b2859102821ada068c0150cea4aac07f8927001a3f4c8c99013019a103414d90ff01a1044600a83be81ff) (ReplayFast.packedGroup 6 0xc8a06bc00501ad042600284c6820f00140f24023800a008a081c00509510406002849c81ff00140a640fd800a2262074c00510e103460028456818b001443e40bb800a124205ac005029102c60028108815b001424040a7800a11f204ec0051b71026e00282908123001448b408d800a2b0a044c005139502160028a7e8107001449c4079800a25ea02bc0050b79015600282a8809b00144d74043800a255a01fc005044d00f60028abe8073001458b4035800a10dc1134033886a133a018c3790065009e00d8976802f2b9c8e240058b7e04ac221800504ca05d2002c443053a0a94002802705960afc00b81dd046e3e643b487c720524a9c1ff8277017e1224243842c802f009c00b8069069a0a7c18982dd02420d2a00bc31d0886009c15f829d0596005c00282ef0426091401882dd22fe1e5c3cd872b0f8e40a41ff834b03120c4a018c213063a0d0c16a831302ba01e414f800d06421ca41a54027802e110c14e82a5004e276c06e8031063a276401a891b0f8601d44f192a901a2279201ac31d08860a744ed80dd00d20d34206806513c500c6221829d004e00142ef81dd24ca00c405f939f07fe01d448d89d9206e01a42068cd68063110c14e802713b600c401a891b038a121c4ef4035891a00c614e8027002e0a944f1835b064e027c4e84027802e0854221829d054a11c40138031236a05c43cc8035063a077411b90310d8a0f0401c83a1013e0a1a01cc443054a034452c838913e100d695486ad14b2034452b4031804e110c238801700ea24a401a831d00d20d340188a56806b110c013803500ea24a400283ff002e085415281dd046e027c50380390912294a01cca590dce11c4812863902c21f8c3f387670f021e7414083030782368413682ab06f207dc50c4035804e110c03a892908e2005c15280d100d2295c018832d13e100c62218065081a290a013c017042a0a94002802707fe01d481487c90ed61e7438e8f991b5208dc0ee831d1ca645fc018800d01a208ea018c6e726a20d3449a40278b52110c2388017042a0a7415285dd236a0abc818871302e208dc7c9879903ba1a6c18e826d2552394c35683bb06f2009c5279351080e015c0448a6a804f03447c38a4d080e29a200bc2a514460a94174829d13aa110c51285dd002e10f4034827b124601d415784250846323200bc443054a0ba414e89d5144a177400b806904f6248c03a82af080a46cc0da8ebf10c1005e15280171462110c174829d13aa289400285dd2326129414f90750f821c4c5158f930f7e1a6c814826d07fe02241d28182802f110c15282e9053a275451285dd001a129420690750e263e4c3df8f9920ae08dc8d981dd010a1d4a002c5df0bba0a940189193004e001421e84f4800b17742ef80050062464c01382a5053a0d14252829f002e0c7401a84f50f9202ec3ce87b3077637d419f837901fd00d622184050bba13d405d82cb20ae0afa019c049269d009e2ef844300620a7c1528a23041e464c14e801704ba009c00285bf025609144ec8a43006601d4493834d068227bc5268a05070e3d8a019cc4f055e40f46104031853a0a9400b85bf02560c7403480311446249c0068245149e4ed44ec4031802e00142ef8345006200bc282844303bd00c62ef8005068a1774a0e8ff7088620cc41c402784ca005a002c01704ca16fc09580170bbe1774013825d1c1a324481b800b251e3fdc6118f0d000a364a013c5df0bba3b72002cf070fee1d3439282f1039611b4002807506b1005e2ef85dd0b7e020c0958031002e345481b8e3d0886105a00bc0310b7e04ac04181dd004e177c1a280331cb2005c46b40338062009c2ef85dd008606fa018c5df010617740198c91004e00c4058941d1e0e14649478ff71c1a3c340a18d928067020c0ee85df004e0d1472c80b10b7e04ac2ee93b307ae009c2ef834500660f6405885df004e0d1404181dd1cb216fc09585dd276500ce26f80110886106a018c5dd09ed009e0418307013600f40d682a5053a288c4ec8443048a08dc2ef85dd0b7e49945218e3d1bba154c2d48565102640c200bc5bf025606b48c9808303860f6c2ef85dd206e48146ee8e3d273e0d142eb9081007e35b41728c7d030247bc24c8ed2800f12fc00b4003800609a405f4003820e02fc00181eb19a9000e00180bf020e04ec0a08f1d1d123a042b280071b8a1c3474382550ec20a2c8b480e91c2e1d1410685251e521e8405a8bf31db200c4819823c8007001c08380bf027605047448dc50e1a3a1c3298cd5000638c42b38027014e09543b08e170e8a14943ad8031155e39fc1a88d3908624a045ac4031879200cc12a87611c2e1d1402a849f0eb63ca4825823f0bc22abc08b82f70289009e0a08e890ace194c66a80911b8a09fc08c82708007041c05f865319aa001c1f28e751d0a03340e78002800f041c05f813b02823a246e2870d1d0e390c01a865319aa00cc013803901460b647ae874d0e1e00c47188ccd0af6385c13f85251062001c74280cd1e9500c66e2865319aa05047448e43004e00e405182d91eba1d343878030804f194c66a8e4302823a246e2870d1d0e02743a2874d018a02343878f290ca6335407e80a3004e38c4018c0311d09009e3298cd5006633342bd80ad1c2e09fc418823d009a39fc01384312772157207ec76d0ca6)) (q (ReplayFast.packedGroup 6 0x481432783b900420064016826b00560adc01980050002464c09b8263036e11146544033805a48141dc8695074600166c28005010605fc8268339190606046bf402b97c64254210830d041200ac4cb82f3262a3eb40199213074500ae21d8056803300841a48487091a0a6400083c70356003c008801b17c6007c332855d04aa39ac13a83eb25460c641d186c3067a056c8738855107e249c51989d900320912010c00106920f1c24381ab0532003c246801100362f8c1bc8967054205c42ae827511fa25e41f58a8f01ea0e8c361829f01b210d434a83e107fa292449389ef075a281200fc78d08c2456c07281ff0aba0adc19a401b8cea42ac581851b0c7618f41e78b331ea60f8a008c0e704d2095c1308bbb24522c0c23080a901f6279c48e831313da273c0ae93270031003e1a481ab078e0044007401981b6065a008c55b0aaa19a41308b9701ce00045de848d187a121c5f581530002063c2259213107e03bc63c83fd13de0b9c76d400f891a0d241e38309187a0a640d58001001e142c28c8045169e054c0868b0905fa4a4c21a84390cd6256441f8a4101062c84559861109563c2a007c48d06920f1c1848c3d053206ac243800104d61144448814702a614dc79f8ff30e8200fc21480071482020c519941d0a4212d470491271dcd001e0aa939f027227ba000c00100920034003812d23260f1c809839f274a00649dd81e90392144c05282e313e5001e00380010d7e1af4342905d0092216c04b8515001a0a64082800f0c660a7c24d8a45091200749b28040801f464c670400780021afc35e868520ba012442d80970a2a4d4c40c800d00aa0f1c8c9849704ca00fc00f883f08624eca000c007000200348c99013025a15fc14c800f0022121c00d892b148a08044ee80cd00420d6419782a68043035c1088f5f0dd2297a00dc011090e003c000812d000e100400c86b512e60034809922916064d9c4a78477005619540eb4011801e0004003826f058e006480986b30d6a003424780c703560af458184352605003e000812d000e0a64200839f04de0b1c00c86b512e6404c246848900120594007824d0582193413580fb154a0654043843b0372495a007c007003200040968165001209bc16386b512e600348c9901302ce027c2ab808718e201dc22484a7055a29144f982311bbd001e0008055001e1234244803f04de0e7c2dd80f3000e1ebc552400f80020154006919320261acc35a812d007e10042dd80f3000e0c3c14b90c5020e0ab412a836b001e121c5d693490735003e569866b152100060008253001e00540068001078a12f2007c001001e0044006939900524f6a008c3c50001003e00083c5001a12f4000819d09120c04073803f005e4a3c008800f04ba012a008c43727c22952007c19d09124784180800d026e10ac41f843500e233ac1fb4001801e00040088c71202a00a47e94011801a006c0008195029a00fc00e801109121234010803d086a02f4069896509dd00f641f8a4514aa057a010c195029a00fc651843b08661e3452d8305107e037c208401b800200fc00e801109121234007809f1fa240bc0cf816300361ac401480e70f1a2a3401085bb086600f409d8009016900f6067939314890086244809f091a295200dc001003a067c0b1809f0022122400686b70ea6057c9b28fe7148a081c00e809f091212340d8812715a6002407d89f28023122424690831fee4a3c00583d90a4e00fc04f902f1946004406984408003003c00d8111091e00844e0805b001e3f6c1bb896f007e00348c9875319463f4c41f843500fe2bdc1888b03091624ac51b8075000100864e0805b001e003435880292752039c8c9848f1fb6008414c8063130209f4015803d283a15140d44063807e464c21b8433005620fc01ec03d124d016e007800d06ca464c066801b9776420c298400f8032095c0074019801a02aa007c17500321d4c35b86870d161a1400781790a720b0c127800d01f609540b0400f801a0f5c1ec84dd001e004400980e1049a0b240e0829925bd00669478175002a021403186b109b2003400c801b00b6090c033939f1cae102a00dc175002a018c00c80a30d6213643028379001a093414c801b092a102c1f9812107761bb43cb8799106a20740c291f90a8a1b3432c4185923227ea00dc1750d62136412680150035018e35884d9002a003442b8153049a006e244828f14a9006635884d9002a05d400c801b049a0a644a581630aad006635884d902ea00641268299002a1ac401f85bb13021b8432684891295006600a8085001a003c00c806300b6090c03380550986113c09b81a882eb05d40b981670222123a0bcc18508f105d60ba8317005209040bc824908f2095c0c2c24f0a3505e601486b70d0a0f64009911100a905d6320864b02e904e609c8ddc82eb00340558557091d00f619789ed007a29dc42182728057464c4fd823b005628fa0b8c0111cd608d4150416d924e091408b8a33149a0a643e18a2282c3464c1db88d713d9057e35b9365160505364c18f6c82971a846ba4141828227ea0a4c27f00a9051610983c30f2e1cac0c590e482870cc40af8af921be194495a4079827a0cac239402180f20482002c0050041022e002808a828300141a9413b800a0e02090c005095d047e002814a8233001426a4117800a) (ReplayFast.packedGroup 6 0x2d3c15086650ae602c412081010dc226043148487076221b41b79332808b006c01c804b2526012424390ab02a644d400392ab07622c2402294008093015400d8153001a44d42428beb00723fdc0258007026a080c14680f30512032486984c5008a413c11582fd09ba367c1fc81831d4e11fc8a780488073006c12e8ff70216119c096831d01ae012c5f5834904a600e402a81ff013603cc0309305076500e60a9913517d6006c12e8ff70cda119c1d382650096001c1a1804d07ba017401c40618142191c5c0405d83de1802026c1fd090e21b201cc00d07ba0b5c01c906d278a28ea024c0d701321b94024804d05de248c6598928809b035c5058075256a0ba2024ca21124a2b841b9401b8096006c02a8049104e05bc85f848f0aba22c428480b080930004448862500960124233826500c200fc978816c8093006c000862511221f5c024805d017e026403285948093006c00086250fae012c09a80d50002035c15d87d72446288451f8925165a0dcc0fd8e8f1102280c05d8e188037006c02581350002189402483c504ba01340338047279e4242033c3c504ca001c9e2826500022cb406b8465147e0ae44928701042246c419d8a0280c322440b693b3165a020c770404d809209741e280010c4a224400d8007142622c485f803f0862138c0b64049878e0134022904f02461374024815100c1012602683c705320c2400d80010c4a012c28c800704560124045404d878e0c24000862500960a64135804d1fee019a026d265087210dc026831a80cf001ca0f81a9165a3a2a025cb970096015400d826700aa0014003806702b223ba033c0cd022d018e000845880974c645cb8267000e0a6402587d700c601961cc80cd02d9018e04e826701ce05649fb404b8532099c98c80e7000e01440258f15120e16ec01f404b97d619a4504804a80a3156c2aa8669000e09441ba8333073a4fea026c90702d100e62468487007200040a3817b07f6462c0e84039807208e403789f70002054c0a38fbb20da3ebc1fd403982a6051c0ec93ad087205f2009c01d04ba122413080690002004c8328fd1033e4d3c753807d2236128c1318eac803301a4000801320ca006400780391d6603040f182f1000d00e6003896300be1514044804d071a00e200cc26704c20142009cff70a324a3c1eb83d9002213840098341058a006202fc08f2041016e11880e280af46ec491405181ce0042025c30b007d01269cf846505a202da020c2e5018100f662e803e806b000424686248067044c003402b80020e92010c0fb000d007e00088908037119c17f8c3d078d006639e8006802f005c1c99192802f464c0d9801706760a6496683db1ec2469c81540179e7e464a008cd6b000d003e0008624800f27cc4f6800f13d600140088017000218944fd8007001e27ac1a3801d001e27ac00289fb01ae151489d80011122189424480191e1a0bd4785809d205e103c19b4019800203fa00bc069001e27ac00282990159004600089fc801f005c00889fb01ae1bb418983b900020064246894d001e01d453d814524a20c7454c86410176349401f8e27254631742dd816b08060da40574019800222441dc801900024d3c1d280ff076e464c673401993e6006400889fb00d2005c18980d7000208541dc89ef09ca0de48c6891d076a0c748208dbb0c8202ec4fa9249254607144f885bb019500661dc8054802f0c4c06b8001042a0ee455d8ab3156e488c27240118626035c10a83b90002004400b8019111a2ad42d280dd003605dc034899f137a36840f8858b1e12040c3cd80b901661c6c3c887c71db2402c217912d0e061e8402884b301d5006e189801100322ad406e80d70b4a223444780170c9e1bb410a83a907723bb449f922125ba18c459d8fc100ca1e5c3cd879300e601b42a1853f0b021f843e3900b0126050c36987a30cf6135c3fe40198022193c18980d7077200043e18019128632cc91a8475063a252c1bc838b1242251c37d81731fb604c402f90c68033004432784890189005e008831301ae00045208ac50f8611d44a68489159d004618983b90002004452087c3129a01a49a780010022035c1898a410f86253403489a50a8a193c10a83b912a2162c53d85a301e6050418e831f1c260904862836718e1004606b86ed0626004491b87970f3220d440e89ed0a8a47e436689f30c9e44ec32b401193da0c4c1dc80010f862474034934e801f09fc02a80050159001e327869908a900161a48487091a06ac14c800f0022001428c8007210609aa003c005251e0d240028487091a06ac14c800f0022448429b4005800222440008349078e121c24681ab0532003c008800504be093c0038b0307ce199484a8be30a2e1aa431481290e4205c422e8981006a063c41f84a108be0ff4938400780020d241e38487091a06ac14c800f002211840fa8f530d2a0e8c0f083710e4218642fd80c2800b00041a483c7090e12340d58299001e004400d800526f600041a483c7090e06ac14c800f091a004400d8665000a3d4c7d08af717c6007c1f38fd7000e09d441f888b13dd001e00281fd06920adc00083c7090e06ac14c800f091a004400d86651ea63e8457b81ff17c61ec4135824d002e20fc0038a32800b0d240d5800f090e123414c8001078e004400d8be3003e0f9c7eb80f10f62))) (q (q (ReplayFast.packedGroup 5 0x44de81e28053003c17c8e10804b003c34f8ed4802b035c0bb80751542008c07b82dc801f001c00780250452003c01e853d04d6005414c8033000e00a400d803b00b600e4023832f0099011e01d80291c8500e602d803b005206f40234033800e08a4014801b01f600ec02d804f130202342148437224e00e200ac007001e0054012c01b005208a407d80e700b900560078029045200cc00d8229001e00f429e826b004a001c014822901f602ec02d803b00c2193c00a8a97073a0e9401c81b3025d01867628e4280b700ec014803d017e0b94616404d952e011e18d8038804b003c0128029045200ce00d8032804b006c012403b859a0b640514039805235041728e44804b08a4014800f000e03ec01e8bbb04d601540808573009e17cc2fa81f91b3d003e0078007005208a401283c500361cf2012c007004a006c0148756804b40dc13382530036001c014804d025a00f41148409004a33e402982db1a62326c03d8e25023a350c07c8d44805300a481b80610072001c014816f0452023c0608385052638e201cc03b0532001c0148bbb007a08a41e280b517a2016c01c8247061a011c092814f11660fb49a280ed01a100ee01d80618bf200a4027ce69002a417a01dc04f0076094c096800700522eec01e8229052a023c06083850306046c6ec82f11c3a01ec1ff8e391d6a03e410b404f8076000438f80a7007d00ee003802902de016a016c289037500a60168029000e006c01d800f8ce2003a020c0e7002100b600d8029000e010405182eb1ce900a600d802d00524624027802d01ce018400b83db0e4d0186114803d054202c405d9370809f00b4027812b00522904372803d04520a8411b806105320ae402280831be1018601685f91dfa00a40f083a4809f00b407385f91dfa001c027812f007a055a027c03d110900b6030826700c2001c0a58229007a00b4032825300ce0bc40278e1e80cf001c129814b00ca34cc114803d005a013e027886304fe0462032c03d18660bc464040618452001c11881c7014501361788a00807b07ac00d8265007a00d4026403d807a09540038003265e23ba001c06b000500f6003803d008213e201ec48d000a095402680151cd6015401e83632396265a01dc2290075010616f804080bb08a443f8e46809b001c03582310005012e14c804580aa001c0028001008a279448d8069053e277409f801b07d101164ee8055000a035c4eb89e30dd20112024c325022a43cc91040458596151403a818d000d010e00d80a28073006c60a40118036004200ec2ef27462614021401b803a003600d80050036054c0069135090a00e40258055008a) (ReplayFast.packedGroup 4 0xa8201bc05720820892014c001000e003405d8d25062a0a842fc83ab006e06bc1d2829f020a114a008c001001a004401090ab25560e947b089071f0a15740588132804b009406b826b005208dc05d8039144224945018a3f042647dc87990d68073005407e402786c22c0c0138bcc805708dc0158a21057224945018049147100ce016825f273d00c6130824f255610fc951402b805202fc1ff802a801704b4133800a805f0144022400f801e201a016c00f1b8900ae0078dc68053003c6e54025801e310200cc00f1b9d004e2dd804480170994000800b06921894007800700160d1c1e2825d0036078c19d834900520094084400b800e004c005825d001e00040f1801b213a287a005c00f0026001c12e80190056006c338800b1bba36cc00d848700de00bc48381ae80170064003802b002640dc338801b04ba002c0f0834320b100ae09580190056001c2438925144228dc03c8a38803300ac1a782f704a60974009800100aa0e741a88c3727b61164016802f003100ae034801384ba003c01580130062078a009c001000e004c015825d0036003c01981e312c6462420f82ed00be01d42a2809080670b8402c400b8016389200cc00f1c1e314c7088da3198e36b449d85670eba2aba009c01b005600cc1a68013003100ce12e800f0056)) (q (ReplayFast.packedGroup 3 0x14000832114e224d44218a408007000c0348001074a0034133826100810036003800300d200048ce83a50236001c0018069000246741d2801b091a030414f813f01d1000e005800301ce09840a4800d00221f5c0318018802300840178907002600fa001c011000e000c12f81e70fae02fc0008099002a28fc5108a03244602040fd40158fae02fc0118039002a0e2400e89328023001c00f80030a32097c0068001090e00c401b8043004a00cc008806f021d0096492813d146d004694990ab090e00047448027023d000e00187d7004a420c0164003800e007c06b8001090e00443328be30f6200a401b80030056) (q (ReplayFast.packedGroup 2 0xf1c002800100d200d4004829f0746116400b800f00a5004600180db000a035c00380111266249430587630d1e388c11b88ef1fb624b2008c0db01ae169c00380110086004c7d380248027000c0038043027a001452f40118006036c06b85a7000a001c43d88ef012a1c4c7c98837046e4cba006c00301ae) (ReplayFast.packedGroup 1 0x16000c0038001001a0c8400282dd0c16035c15c800905de012c197868e801b000c025800900220032004c0030036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29536 : (runProg 6 (evenMask 217) (s29536,get4 s29536 0) p29536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R (R Z5341 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R Z6615 u110 110),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R u113 Z2956 113),Z7280,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z172,(R (R Z4294 u22 22) u86 86),Z172,Z172⟩,⟨(R Z1150 u24 24),(R (R Z5464 u100 100) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2225 108),(R Z6847 u34 34),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3137 63),(R Z7644 u34 34),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4887 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R Z5716 u100 100),Z1366,Z1366⟩,⟨(R u49 Z2546 49),Z7007,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z7838 u110 110),Z3328,Z3328⟩⟩,⟨⟨Z579,(R (R (R Z5074 u22 22) u86 86) u90 90),Z579,Z579⟩,⟨Z1506,Z6126,Z1506,Z1506⟩,⟨Z2755,Z7144,Z2755,Z2755⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5363 u22 22) u86 86) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1932,Z6728,Z1932,Z1932⟩,⟨(R Z3012 u106 106),Z7369,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4737 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),(R Z5531 u90 90),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6891 u34 34),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3196,Z7685,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4940 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R (R Z5756 u100 100) u102 102),Z1397,Z1397⟩,⟨(R u49 Z2596 49),(R Z7043 u34 34),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3413⟩,⟨⟨Z618,(R (R Z5108 u90 90) u106 106),Z618,Z618⟩,⟨(R Z1550 u86 86),(R Z6219 u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7186,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2029 u111 111),Z6752,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3051 127),Z7567,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4785 u22 22) u86 86) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1282 u90 90),(R (R Z5558 u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2371 u48 48),(R Z6913 u110 110),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3232 63),(R Z7735 u34 34),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z480,(R (R Z4970 u90 90) u102 102),Z480,Z480⟩,⟨(R u84 Z1428 84),(R Z5806 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2653,Z7098,Z2653,Z2653⟩,Z3464⟩,⟨⟨Z669,(R Z5173 u106 106),Z669,Z669⟩,⟨(R Z1630 u24 24),(R Z6311 u34 34),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2860,Z7226,Z2860,Z2860⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6814 u110 110),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3097 u44 44),(R Z7601 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4825 u90 90),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1300,(R Z5611 u100 100),Z1300,Z1300⟩,⟨(R u113 Z2527 113),(R Z6982 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7768 u34 34),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5005 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z6023,Z1481,Z1481⟩,⟨Z2700,Z7119,Z2700,Z2700⟩,Z3525⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z5324 u22 22) u86 86),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1765,(R Z6539 u34 34),Z1765,Z1765⟩,⟨Z2912,(R Z7251 u34 34),Z2912,Z2912⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R Z5345 u22 22) u86 86) u106 106),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1874,Z6667,Z1874,Z1874⟩,⟨Z2977,(R Z7288 u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4310 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1158 88),(R Z5475 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6871,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3153 127),(R Z7650 u34 34),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4908,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1371,(R Z5723 u102 102),Z1371,Z1371⟩,⟨(R u113 Z2569 113),(R Z7023 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3359,(R Z7850 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5078 u22 22) u86 86) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1513,Z6139,Z1513,Z1513⟩,⟨(R Z2775 u22 22),Z7151,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨Z864,(R (R Z5367 u22 22) u86 86),Z864,Z864⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R (R Z3016 u90 90) u106 106),Z7411,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4742 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5536 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2353,(R Z6897 u110 110),Z2353,Z2353⟩,⟨Z3201,(R Z7689 u34 34),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4944 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R Z5763 u100 100),Z1404,Z1404⟩,⟨(R u113 Z2621 113),(R Z7049 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3433⟩,⟨⟨(R u15 Z630 15),(R Z5131 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6234,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7198 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6756,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u127 Z3062 127),Z7576,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z275,(R (R (R Z4790 u22 22) u86 86) u102 102),Z275,Z275⟩,⟨Z1287,(R (R Z5567 u90 90) u106 106),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6921,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7744 u34 34) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z485,(R Z4976 u90 90),Z485,Z485⟩,⟨(R u84 Z1438 84),(R Z5818 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2670 u20 20),Z7105,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3491⟩,⟨⟨Z688,Z5186,Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6445,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7232,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3688⟩⟩,⟨⟨⟨Z139,(R (R Z4254 u22 22) u86 86),Z139,Z139⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5410 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2143,(R Z6825 u110 110),Z2143,Z2143⟩,⟨(R u108 Z3105 108),Z7620,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4850 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,(R Z5635 u106 106),Z1304,Z1304⟩,⟨(R u113 Z2531 113),Z6991,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z7793 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5012 u100 100) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1491,Z6038,Z1491,Z1491⟩,⟨(R u49 Z2719 49),Z7126,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,(R (R Z6555 u34 34) u110 110),Z1786,Z1786⟩,⟨(R u49 Z2927 49),(R Z7256 u34 34),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3814,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z5351 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1896,Z6711,Z1896,Z1896⟩,⟨Z2984,Z7292,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4393 u90 90) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),(R (R Z5511 u90 90) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2295,Z6881,Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z7661,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4914 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1383,(R Z5735 u106 106),Z1383,Z1383⟩,⟨(R u113 Z2573 113),(R Z7031 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3380⟩,⟨⟨Z594,(R (R Z5082 u22 22) u86 86),Z594,Z594⟩,⟨(R Z1526 u22 22),Z6163,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2779 u22 22),(R Z7168 u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R (R Z5372 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2004 104),Z6737,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3023 63),(R Z7424 u34 34),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z247,(R (R Z4752 u22 22) u86 86),Z247,Z247⟩,⟨Z1239,(R Z5541 u90 90),Z1239,Z1239⟩,⟨Z2357,Z6901,Z2357,Z2357⟩,⟨Z3210,(R Z7695 u34 34),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4949 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z5786 u100 100),Z1413,Z1413⟩,⟨(R u113 Z2632 113),Z7055,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3451⟩,⟨⟨(R u79 Z646 79),Z5146,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6254 u34 34),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2841 127),Z7216,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1000 84),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2102,Z6762,Z2102,Z2102⟩,⟨Z3073,Z7585,Z3073,Z3073⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4796 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1292,(R Z5585 u90 90),Z1292,Z1292⟩,⟨(R u49 Z2511 49),Z6970,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R (R Z7755 u34 34) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4981 u100 100),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1447,(R Z5915 u34 34),Z1447,Z1447⟩,⟨Z2678,Z7109,Z2678,Z2678⟩,Z3498⟩,⟨⟨Z692,(R (R Z5314 u22 22) u86 86),Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6454 u34 34),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u104 Z2888 104),(R Z7238 u34 34),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3703⟩⟩,⟨⟨⟨Z150,(R (R Z4263 u22 22) u86 86),Z150,Z150⟩,⟨(R Z1046 u22 22),(R (R Z5417 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,(R Z6835 u110 110),Z2189,Z2189⟩,⟨(R u108 Z3113 108),Z7631,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4859 u100 100) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1308,(R Z5656 u106 106),Z1308,Z1308⟩,⟨(R u113 Z2536 113),(R (R Z6997 u34 34) u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7805,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5022 u102 102) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,Z6067,Z1495,Z1495⟩,⟨(R u113 Z2733 113),(R Z7131 u34 34),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3560⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R Z6563 u34 34),Z1791,Z1791⟩,⟨Z2935,Z7262,Z2935,Z2935⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5355 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z6720,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2990,Z7342,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4561 u100 100) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5520 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2338,Z6885,Z2338,Z2338⟩,⟨Z3177,Z7677,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),Z4919,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z5752,Z1392,Z1392⟩,⟨(R u113 Z2577 113),Z7036,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3395⟩,⟨⟨(R u108 Z606 108),(R (R Z5087 u22 22) u86 86),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1542,Z6175,Z1542,Z1542⟩,⟨(R Z2801 u86 86),Z7173,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R (R (R Z5376 u22 22) u86 86) u100 100),Z934,Z934⟩,⟨(R u104 Z2010 104),Z6746,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3037 63),(R Z7450 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z258,(R Z4761 u106 106),Z258,Z258⟩,⟨Z1259,(R (R Z5548 u90 90) u100 100),Z1259,Z1259⟩,⟨Z2367,Z6906,Z2367,Z2367⟩,⟨(R Z3225 u128 128),(R Z7727 u110 110),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z471,(R Z4966 u90 90),Z471,Z471⟩,⟨(R Z1420 u20 20),(R (R Z5797 u102 102) u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2636 113),Z7079,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),(R Z5151 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6282,Z1606,Z1606⟩,⟨(R u127 Z2850 127),Z7221,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3911 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1005 84),(R (R Z5396 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2108,Z6792,Z2108,Z2108⟩,⟨Z3093,(R (R Z7593 u34 34) u110 110),Z3093,Z3093⟩⟩,⟨⟨Z300,(R Z4815 u90 90),Z300,Z300⟩,⟨Z1296,Z5605,Z1296,Z1296⟩,⟨(R u49 Z2522 49),Z6976,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3256 127),(R (R Z7764 u34 34) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4989,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1471,(R Z5990 u34 34),Z1471,Z1471⟩,⟨(R u84 Z2686 84),Z7115,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3506⟩,⟨⟨Z703,(R (R (R Z5318 u22 22) u86 86) u102 102),Z703,Z703⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6518 u110 110),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u104 Z2897 104),Z7246,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3713⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z5424 u90 90) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2218 108),(R Z6842 u34 34),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3125 63),(R Z7639 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z354,(R (R Z4869 u102 102) u106 106),Z354,Z354⟩,⟨Z1343,(R Z5692 u106 106),Z1343,Z1343⟩,⟨Z2541,Z7001,Z2541,Z2541⟩,⟨Z3324,(R Z7814 u110 110),Z3324,Z3324⟩⟩,⟨⟨Z567,(R Z5040 u106 106),Z567,Z567⟩,⟨Z1500,Z6103,Z1500,Z1500⟩,⟨(R u113 Z2744 113),(R Z7136 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3572⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1814 u100 100),(R Z6587 u110 110),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2947 113),Z7269,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),Z6627,(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u113 Z2958 113),Z7281,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4302 u22 22) u86 86),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1153 u24 24),(R Z5465 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,Z6854,Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z7646 u34 34),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4888 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1367,(R Z5717 u102 102),Z1367,Z1367⟩,⟨(R u49 Z2548 49),Z7008,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,Z7841,Z3351,Z3351⟩⟩,⟨⟨Z582,(R (R Z5075 u22 22) u86 86),Z582,Z582⟩,⟨Z1507,(R Z6130 u34 34),Z1507,Z1507⟩,⟨Z2756,Z7146,Z2756,Z2756⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,Z6729,Z1933,Z1933⟩,⟨(R Z3013 u90 90),Z7376,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z227 65),Z4738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5532 u90 90) u100 100),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6892,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3197,Z7686,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4941 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R (R Z5758 u100 100) u102 102),Z1398,Z1398⟩,⟨(R u49 Z2597 49),Z7044,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3417⟩,⟨⟨(R u15 Z619 15),(R Z5112 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6225,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2806,Z7187,Z2806,Z2806⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z949 84),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6753,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3056 127),(R Z7568 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4786 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1283 u90 90),(R (R Z5559 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2372 u48 48),Z6914,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3233 63),(R (R Z7737 u34 34) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z482,(R Z4971 u90 90),Z482,Z482⟩,⟨(R u84 Z1429 84),(R Z5809 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2658,Z7099,Z2658,Z2658⟩,Z3465⟩,⟨⟨Z671,(R Z5175 u106 106),Z671,Z671⟩,⟨(R Z1631 u24 24),Z6407,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2870,Z7227,Z2870,Z2870⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4126 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1011 84),(R (R Z5405 u22 22) u86 86),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2134 u106 106),Z6817,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,Z7604,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R Z4831 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R Z5615 u100 100),Z1301,Z1301⟩,⟨(R u113 Z2528 113),Z6986,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R Z7783 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z539 79),Z5009,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,Z6027,Z1482,Z1482⟩,⟨(R u49 Z2705 49),Z7120,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3536⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z5325 u22 22) u86 86),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1770,(R Z6546 u34 34),Z1770,Z1770⟩,⟨(R u49 Z2920 49),(R (R Z7253 u34 34) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R Z5346 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1892,(R Z6691 u110 110),Z1892,Z1892⟩,⟨Z2978,(R Z7289 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R Z189 u100 100),(R Z4379 u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1159 88),(R Z5479 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 Z2278 108),Z6873,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3154 127),(R Z7651 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4910,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1377,(R Z5725 u106 106),Z1377,Z1377⟩,⟨(R u113 Z2570 113),Z7024,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7851 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1516,Z6147,Z1516,Z1516⟩,⟨(R Z2776 u22 22),Z7160,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5368 u22 22) u86 86),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1998 u40 40),Z6733,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7412,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4744 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5537 u90 90),Z1235,Z1235⟩,⟨Z2354,Z6898,Z2354,Z2354⟩,⟨Z3202,(R Z7691 u34 34),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5769 u100 100) u106 106),Z1406,Z1406⟩,⟨(R u113 Z2622 113),Z7050,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3434⟩,⟨⟨(R u15 Z631 15),(R Z5138 u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6242,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2834 127),Z7199,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3651⟩⟩,⟨⟨⟨Z87,Z3878,Z87,Z87⟩,⟨(R u84 Z953 84),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2083,Z6758,Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z7577,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z284,(R (R Z4791 u22 22) u86 86),Z284,Z284⟩,⟨Z1289,(R (R Z5569 u90 90) u106 106),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6931,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7745 u34 34),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z486,(R Z4977 u90 90),Z486,Z486⟩,⟨Z1439,(R Z5822 u106 106),Z1439,Z1439⟩,⟨(R Z2671 u20 20),Z7106,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3493⟩,⟨⟨Z689,Z5191,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6446,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7235,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3697⟩⟩,⟨⟨⟨Z141,(R (R (R Z4258 u22 22) u86 86) u90 90),Z141,Z141⟩,⟨(R u84 Z1020 84),(R (R Z5411 u22 22) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2146,Z6827,Z2146,Z2146⟩,⟨Z3106,(R Z7627 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z340 79),(R Z4852 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1305,Z5650,Z1305,Z1305⟩,⟨(R u113 Z2533 113),(R Z6992 u34 34),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7794,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5014 u100 100) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,Z6058,Z1492,Z1492⟩,⟨(R u113 Z2727 113),Z7127,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3543⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R Z6558 u34 34),Z1787,Z1787⟩,⟨(R u49 Z2929 49),Z7257,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R (R Z5352 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,Z6713,Z1897,Z1897⟩,⟨Z2987,Z7320,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4394 u90 90) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R (R Z5514 u90 90) u106 106),Z1167,Z1167⟩,⟨Z2300,Z6882,Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z7666,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4915,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1388,(R Z5737 u106 106),Z1388,Z1388⟩,⟨(R u113 Z2574 113),(R Z7033 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3392⟩,⟨⟨(R u108 Z595 108),(R (R Z5083 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1529,Z6165,Z1529,Z1529⟩,⟨Z2781,Z7170,Z2781,Z2781⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z889 u22 22),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2006 104),(R Z6738 u34 34),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3024 63),Z7428,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z249,(R Z4754 u90 90),Z249,Z249⟩,⟨Z1241,(R (R (R Z5542 u90 90) u100 100) u102 102),Z1241,Z1241⟩,⟨Z2358,Z6902,Z2358,Z2358⟩,⟨Z3212,(R Z7696 u34 34),Z3212,Z3212⟩⟩,⟨⟨Z455,(R (R Z4950 u22 22) u86 86),Z455,Z455⟩,⟨(R Z1415 u20 20),(R Z5788 u100 100),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2633 113),(R Z7058 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩,⟨⟨(R u79 Z647 79),(R (R Z5148 u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6255 u34 34),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),(R Z7217 u34 34),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5391 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2104,Z6763,Z2104,Z2104⟩,⟨Z3080,Z7587,Z3080,Z3080⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4797 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1293,(R Z5598 u100 100),Z1293,Z1293⟩,⟨(R u49 Z2514 49),Z6971,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z7756 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4982 u102 102),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1452,Z5955,Z1452,Z1452⟩,⟨(R u84 Z2680 84),Z7110,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3500⟩,⟨⟨Z694,(R (R Z5315 u22 22) u86 86),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6455 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u88 Z2889 88),Z7239,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3704⟩⟩,⟨⟨⟨Z152,(R (R Z4266 u22 22) u86 86),Z152,Z152⟩,⟨(R Z1048 u22 22),(R Z5418 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2212 u44 44),Z6837,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3117 108),Z7632,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4861 u100 100) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1310,(R (R Z5663 u100 100) u102 102),Z1310,Z1310⟩,⟨(R u113 Z2537 113),(R Z6998 u34 34),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7806,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z557 79),(R Z5027 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,Z6079,Z1496,Z1496⟩,⟨(R u113 Z2738 113),(R (R Z7133 u34 34) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3563⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,(R Z6566 u34 34),Z1810,Z1810⟩,⟨(R u113 Z2940 113),Z7263,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1920 u102 102),(R Z6721 u34 34),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2991,Z7351,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4593 u102 102) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5521 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2339,Z6888,Z2339,Z2339⟩,⟨Z3182,(R Z7682 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4937 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z5753 u100 100) u102 102),Z1393,Z1393⟩,⟨Z2593,Z7040,Z2593,Z2593⟩,Z3397⟩,⟨⟨(R u108 Z607 108),(R Z5095 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6194 u34 34),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7177,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R (R (R Z5377 u22 22) u86 86) u100 100),Z935,Z935⟩,⟨(R u104 Z2013 104),Z6747,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3045 127),Z7460,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z262,Z4766,Z262,Z262⟩,⟨Z1260,(R (R Z5550 u90 90) u100 100),Z1260,Z1260⟩,⟨Z2368,(R Z6907 u34 34),Z2368,Z2368⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z7729 u110 110),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z472,(R Z4967 u90 90),Z472,Z472⟩,⟨(R u84 Z1425 84),(R (R Z5799 u102 102) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2645,Z7095,Z2645,Z2645⟩,Z3460⟩,⟨⟨(R u79 Z658 79),(R Z5152 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1627 u24 24),Z6286,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2852 127),(R Z7223 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2109,Z6806,Z2109,Z2109⟩,⟨(R Z3094 u44 44),(R Z7594 u34 34),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4816 u90 90) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1297,Z5606,Z1297,Z1297⟩,⟨(R u49 Z2524 49),(R Z6978 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R Z7765 u34 34) u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4995 u106 106),Z512,Z512⟩,⟨Z1478,(R Z5991 u34 34),Z1478,Z1478⟩,⟨(R u84 Z2688 84),Z7116,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3517⟩,⟨⟨Z705,(R (R Z5319 u22 22) u86 86),Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6534 u34 34),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u88 Z2898 88),Z7247,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3715⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1074 u86 86),(R Z5430 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2219 108),(R (R Z6844 u34 34) u110 110),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3126 63),Z7641,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z364,(R Z4870 u102 102),Z364,Z364⟩,⟨Z1344,(R (R Z5708 u100 100) u102 102),Z1344,Z1344⟩,⟨(R u49 Z2542 49),Z7003,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7815,Z3325,Z3325⟩⟩,⟨⟨Z568,Z5054,Z568,Z568⟩,⟨Z1501,Z6106,Z1501,Z1501⟩,⟨(R u113 Z2745 113),Z7139,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3574⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),Z6595,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2952 113),Z7270,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,(R Z6659 u110 110),Z1871,Z1871⟩,⟨Z2965,Z7282,Z2965,Z2965⟩⟩,⟨⟨Z178,(R (R Z4306 u22 22) u86 86),Z178,Z178⟩,⟨(R Z1154 u24 24),(R Z5470 u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2241 u111 111),Z6857,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7648 u34 34) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z380,(R (R Z4905 u22 22) u86 86),Z380,Z380⟩,⟨Z1369,(R (R Z5718 u102 102) u106 106),Z1369,Z1369⟩,⟨(R u49 Z2550 49),Z7010,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z7842,Z3352,Z3352⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5076 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1510,(R Z6131 u34 34),Z1510,Z1510⟩,⟨Z2767,(R Z7148 u110 110),Z2767,Z2767⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5365 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,Z6730,Z1934,Z1934⟩,⟨(R (R Z3014 u90 90) u106 106),Z7396,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4740,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5533 u90 90) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6893,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3199,Z7687,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R Z5759 u100 100) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2598 49),Z7045,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3418⟩,⟨⟨(R u15 Z621 15),(R Z5114 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6227,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u63 Z2814 63),Z7190,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6754 u34 34),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3057 127),Z7569,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4788 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5565 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2374 u48 48),Z6915,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3234 63),(R Z7739 u34 34),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z483,(R (R Z4972 u90 90) u106 106),Z483,Z483⟩,⟨Z1430,(R Z5810 u102 102),Z1430,Z1430⟩,⟨Z2664,(R Z7103 u110 110),Z2664,Z2664⟩,Z3488⟩,⟨⟨Z676,(R Z5176 u106 106),Z676,Z676⟩,⟨(R u88 Z1643 88),(R Z6410 u34 34),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2881 u24 24),(R Z7228 u34 34),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4150 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5406 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2135,(R Z6819 u34 34),Z2135,Z2135⟩,⟨(R u108 Z3100 108),Z7606,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z328 79),Z4836,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1302,(R (R Z5618 u102 102) u106 106),Z1302,Z1302⟩,⟨(R u113 Z2529 113),Z6989,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7786,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z543 79),Z5010,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1483,Z6031,Z1483,Z1483⟩,⟨(R u49 Z2706 49),(R Z7124 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3539⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z5326 u22 22) u86 86),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1773,(R Z6547 u34 34),Z1773,Z1773⟩,⟨(R u49 Z2921 49),(R Z7254 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z5349 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,Z6703,Z1893,Z1893⟩,⟨Z2981,Z7290,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4381 u90 90) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1161 88),(R Z5509 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6879 u110 110),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3162 127),Z7654,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4911 u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1381,(R Z5732 u106 106),Z1381,Z1381⟩,⟨(R u113 Z2571 113),Z7025,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3375,Z7852,Z3375,Z3375⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5080 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1519,(R Z6155 u110 110),Z1519,Z1519⟩,⟨(R Z2777 u22 22),Z7161,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5370 u22 22) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),Z6735,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,Z7420,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),Z4749,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z5539 u90 90),Z1236,Z1236⟩,⟨Z2355,Z6899,Z2355,Z2355⟩,⟨Z3203,(R (R Z7693 u34 34) u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4946 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R (R Z5772 u100 100) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2623 113),Z7051,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3436⟩,⟨⟨(R u15 Z634 15),(R Z5141 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6246,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2837 127),Z7201,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3652⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z969,(R (R (R Z5388 u22 22) u86 86) u102 102),Z969,Z969⟩,⟨Z2084,(R Z6760 u110 110),Z2084,Z2084⟩,⟨Z3068,(R Z7578 u34 34),Z3068,Z3068⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1290,(R Z5574 u90 90),Z1290,Z1290⟩,⟨(R u49 Z2509 49),Z6959,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z7746 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z496,(R Z4978 u90 90),Z496,Z496⟩,⟨(R u84 Z1440 84),(R Z5846 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2672 u20 20),Z7107,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3495⟩,⟨⟨Z690,Z5192,Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6447,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7236,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3699⟩⟩,⟨⟨⟨Z146,(R (R (R Z4259 u22 22) u86 86) u90 90),Z146,Z146⟩,⟨Z1023,(R (R Z5415 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2155,Z6828,Z2155,Z2155⟩,⟨(R u108 Z3107 108),(R Z7629 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4857,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1306,Z5652,Z1306,Z1306⟩,⟨(R u113 Z2534 113),(R Z6993 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z7795,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5015 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z6062 u34 34),Z1493,Z1493⟩,⟨(R u113 Z2731 113),(R Z7128 u34 34),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3553⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5330 u22 22) u86 86) u90 90) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1788,(R Z6559 u34 34),Z1788,Z1788⟩,⟨(R u49 Z2930 49),Z7259,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z6714,Z1911,Z1911⟩,⟨Z2988,Z7321,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4553 u100 100) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1171,(R Z5518 u90 90),Z1171,Z1171⟩,⟨Z2318,Z6883,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z7674 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4916,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1389,Z5750,Z1389,Z1389⟩,⟨(R u113 Z2575 113),Z7034,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3393⟩,⟨⟨(R u108 Z600 108),(R (R Z5085 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1530,Z6167,Z1530,Z1530⟩,⟨Z2790,Z7171,Z2790,Z2790⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z5374 u22 22) u86 86) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2007 104),Z6742,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3025 63),Z7433,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z251,Z4755,Z251,Z251⟩,⟨Z1242,(R (R Z5543 u90 90) u100 100),Z1242,Z1242⟩,⟨Z2365,Z6904,Z2365,Z2365⟩,⟨Z3221,Z7704,Z3221,Z3221⟩⟩,⟨⟨Z459,(R (R Z4951 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1416 u20 20),(R (R Z5789 u102 102) u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2634 113),Z7067,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3455⟩,⟨⟨(R u79 Z648 79),(R Z5149 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6270,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),Z7218,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5394 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2105,Z6781,Z2105,Z2105⟩,⟨Z3086,(R Z7588 u34 34),Z3086,Z3086⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4798 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1294,(R Z5599 u102 102),Z1294,Z1294⟩,⟨(R u49 Z2515 49),(R Z6972 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z7758 u34 34),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4984 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1464,Z5959,Z1464,Z1464⟩,⟨(R u84 Z2682 84),Z7112,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3503⟩,⟨⟨Z695,(R (R Z5316 u22 22) u86 86),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6494 u34 34),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u88 Z2892 88),(R Z7244 u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3706⟩⟩,⟨⟨⟨Z159,(R (R Z4267 u22 22) u86 86),Z159,Z159⟩,⟨(R Z1070 u86 86),(R Z5420 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2214 u44 44),Z6838,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3119 u128 128),(R Z7633 u34 34),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z349,(R Z4866 u100 100),Z349,Z349⟩,⟨Z1311,(R Z5671 u100 100),Z1311,Z1311⟩,⟨(R u113 Z2538 113),(R Z6999 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7807,Z3320,Z3320⟩⟩,⟨⟨Z562,(R Z5037 u106 106),Z562,Z562⟩,⟨Z1497,Z6091,Z1497,Z1497⟩,⟨(R u113 Z2739 113),(R Z7134 u34 34),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3564⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z6567 u34 34),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2943 113),Z7264,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5361 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1922 u102 102),Z6725,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2992,Z7352,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z221 65),Z4733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5522 u90 90) u100 100),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2340,Z6889,Z2340,Z2340⟩,⟨Z3194,(R Z7683 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1394,Z1394⟩,⟨Z2594,Z7041,Z2594,Z2594⟩,Z3399⟩,⟨⟨(R u108 Z611 108),(R Z5104 u90 90),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6195 u34 34),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7179,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5379 u22 22) u86 86) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2015,Z6749,Z2015,Z2015⟩,⟨(R u127 Z3049 127),Z7487,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z265,Z4767,Z265,Z265⟩,⟨Z1273,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1273,Z1273⟩,⟨(R Z2369 u48 48),Z6908,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R (R Z3227 u110 110) u128 128),Z7731,(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨Z475,(R Z4968 u90 90),Z475,Z475⟩,⟨Z1426,(R (R Z5800 u102 102) u106 106),Z1426,Z1426⟩,⟨Z2647,Z7096,Z2647,Z2647⟩,Z3462⟩,⟨⟨(R u79 Z659 79),(R Z5156 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1628 u24 24),Z6290,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2855,Z7224,Z2855,Z2855⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4058 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2130 u106 106),Z6807,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3095 u44 44),(R Z7596 u34 34),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4817 u90 90) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,Z5607,Z1298,Z1298⟩,⟨(R u113 Z2525 113),Z6979,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z7766 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5002 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,Z6007,Z1479,Z1479⟩,⟨(R u84 Z2691 84),Z7117,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3519⟩,⟨⟨Z714,(R (R (R Z5320 u22 22) u86 86) u106 106),Z714,Z714⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6535 u34 34),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7248 u34 34),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3716⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1075,(R Z5455 u102 102),Z1075,Z1075⟩,⟨(R u108 Z2223 108),(R Z6845 u34 34),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3127 63),Z7642,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4874 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1345,(R (R Z5710 u100 100) u106 106),Z1345,Z1345⟩,⟨(R u49 Z2543 49),(R Z7005 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7816,Z3326,Z3326⟩⟩,⟨⟨Z573,Z5055,Z573,Z573⟩,⟨Z1503,Z6111,Z1503,Z1503⟩,⟨Z2750,(R Z7141 u110 110),Z2750,Z2750⟩,Z3575⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z6599,Z1817,Z1817⟩,⟨(R u113 Z2953 113),Z7271,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R Z5344 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1873,Z6663,Z1873,Z1873⟩,⟨Z2972,(R Z7287 u110 110),Z2972,Z2972⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4308 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 Z1156 88),(R (R Z5474 u102 102) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6870 u110 110),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3152 127),(R Z7649 u34 34),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4907 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R Z5719 u102 102),Z1370,Z1370⟩,⟨(R u113 Z2568 113),Z7013,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3357,(R Z7849 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5077 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1512,Z6135,Z1512,Z1512⟩,⟨Z2774,Z7150,Z2774,Z2774⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z6731,Z1944,Z1944⟩,⟨(R (R Z3015 u90 90) u106 106),Z7397,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4741 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5535 u90 90) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6895,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3200,(R Z7688 u34 34),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R Z5760 u100 100) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2610 49),Z7047,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3420⟩,⟨⟨(R u15 Z622 15),(R Z5120 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,Z6231,Z1553,Z1553⟩,⟨(R u63 Z2815 63),Z7193,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6755,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3061 127),Z7575,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R (R Z4789 u22 22) u86 86) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1286 u90 90),(R (R Z5566 u90 90) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6916,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7740 u34 34),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z484,(R Z4973 u90 90),Z484,Z484⟩,⟨(R u84 Z1437 84),(R Z5816 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2669 u20 20),Z7104,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3489⟩,⟨⟨Z682,(R Z5177 u106 106),Z682,Z682⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6411 u34 34),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7229,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4182,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5409 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2142,Z6823,Z2142,Z2142⟩,⟨Z3101,Z7611,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z331 79),(R Z4842 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,(R Z5623 u102 102),Z1303,Z1303⟩,⟨(R u113 Z2530 113),Z6990,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),(R Z7792 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z544 79),Z5011,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1490,Z6035,Z1490,Z1490⟩,⟨(R u49 Z2707 49),Z7125,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3540⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R (R (R Z5327 u22 22) u86 86) u90 90),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1774,(R (R Z6554 u34 34) u110 110),Z1774,Z1774⟩,⟨(R u49 Z2926 49),(R Z7255 u34 34),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z5350 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,Z6707,Z1894,Z1894⟩,⟨Z2983,Z7291,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4383 u90 90) u100 100),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1162 88),(R Z5510 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R Z6880 u110 110),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u127 Z3163 127),Z7659,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4912 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1382,(R Z5733 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2572 113),Z7026,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3378⟩,⟨⟨Z593,(R (R (R Z5081 u22 22) u86 86) u106 106),Z593,Z593⟩,⟨(R Z1524 u22 22),Z6159,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2778 u22 22),(R Z7167 u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5371 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),Z6736,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3019 63),Z7423,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z244,Z4750,Z244,Z244⟩,⟨Z1238,(R Z5540 u90 90),Z1238,Z1238⟩,⟨Z2356,Z6900,Z2356,Z2356⟩,⟨Z3208,(R Z7694 u34 34),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4947 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R (R Z5773 u100 100) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2624 113),Z7052,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3437⟩,⟨⟨(R u79 Z645 79),Z5145,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6250,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2840 127),Z7215,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2099,Z6761,Z2099,Z2099⟩,⟨Z3071,(R Z7584 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4793 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1291,(R Z5576 u90 90),Z1291,Z1291⟩,⟨(R u49 Z2510 49),Z6968,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R Z7747 u34 34),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4980,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1443 u90 90),Z5891,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2673 u20 20),(R Z7108 u34 34),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3496⟩,⟨⟨Z691,(R (R (R Z5313 u22 22) u86 86) u90 90),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6453 u34 34),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2886,Z7237,Z2886,Z2886⟩,Z3701⟩⟩,⟨⟨⟨Z148,(R (R Z4262 u22 22) u86 86),Z148,Z148⟩,⟨Z1038,(R (R Z5416 u22 22) u86 86),Z1038,Z1038⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6829 u34 34),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R u108 Z3111 108),Z7630,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1307,(R Z5653 u100 100),Z1307,Z1307⟩,⟨(R u113 Z2535 113),(R Z6995 u34 34),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7804 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z555 79),(R Z5019 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z6063 u34 34),Z1494,Z1494⟩,⟨(R u113 Z2732 113),(R Z7129 u34 34),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3559⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,(R Z6562 u34 34),Z1789,Z1789⟩,⟨(R u49 Z2932 49),(R Z7261 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R (R Z5354 u22 22) u86 86) u102 102),Z811,Z811⟩,⟨(R Z1918 u102 102),Z6719,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2989,(R Z7333 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4555 u100 100) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1181,(R Z5519 u90 90),Z1181,Z1181⟩,⟨Z2319,Z6884,Z2319,Z2319⟩,⟨Z3175,Z7675,Z3175,Z3175⟩⟩,⟨⟨Z406,Z4918,Z406,Z406⟩,⟨Z1390,Z5751,Z1390,Z1390⟩,⟨(R u113 Z2576 113),Z7035,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3394⟩,⟨⟨(R u108 Z601 108),(R (R Z5086 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1536,Z6170,Z1536,Z1536⟩,⟨(R Z2800 u102 102),Z7172,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z917,Z917⟩,⟨(R u104 Z2009 104),(R Z6744 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3030 63),(R Z7444 u34 34),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z256,Z4757,Z256,Z256⟩,⟨Z1247,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1247,Z1247⟩,⟨Z2366,Z6905,Z2366,Z2366⟩,⟨(R (R Z3224 u110 110) u128 128),Z7711,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z465,(R Z4952 u90 90),Z465,Z465⟩,⟨(R Z1418 u20 20),(R (R Z5796 u102 102) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2635 113),Z7070,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩,⟨⟨(R u79 Z656 79),(R (R Z5150 u100 100) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6278 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2849 127),Z7219,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2107,(R Z6783 u34 34),Z2107,Z2107⟩,⟨(R Z3092 u44 44),(R Z7591 u34 34),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4813 u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1295,(R Z5601 u106 106),Z1295,Z1295⟩,⟨(R u49 Z2518 49),Z6973,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R Z7763 u34 34) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4988,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1470,Z5966,Z1470,Z1470⟩,⟨Z2684,(R Z7114 u110 110),Z2684,Z2684⟩,Z3505⟩,⟨⟨Z702,(R (R (R Z5317 u22 22) u86 86) u100 100),Z702,Z702⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6495 u34 34),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7245,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4270 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z5422 u90 90) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2217 108),(R Z6840 u34 34),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3124,Z7635,Z3124,Z3124⟩⟩,⟨⟨Z353,(R Z4867 u100 100),Z353,Z353⟩,⟨Z1341,(R (R Z5673 u102 102) u106 106),Z1341,Z1341⟩,⟨(R u113 Z2540 113),(R Z7000 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,(R Z7812 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z565,(R Z5039 u106 106),Z565,Z565⟩,⟨Z1499,Z6099,Z1499,Z1499⟩,⟨(R u113 Z2743 113),(R Z7135 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3566⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1813 u100 100),Z6579,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2946 113),Z7266,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5362 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z6727 u110 110),Z1923,Z1923⟩,⟨Z3002,(R Z7361 u34 34),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4735 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),(R (R Z5525 u90 90) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2341,Z6890,Z2341,Z2341⟩,⟨Z3195,(R Z7684 u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4939 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R (R Z5755 u100 100) u102 102),Z1395,Z1395⟩,⟨(R u49 Z2595 49),Z7042,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3412⟩,⟨⟨(R Z612 u80 80),(R (R Z5105 u90 90) u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1549 u90 90),Z6203,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7185,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5380 u22 22) u86 86) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2019,Z6751,Z2019,Z2019⟩,⟨(R u127 Z3050 127),Z7488,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4784 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,(R (R Z5556 u90 90) u102 102),Z1274,Z1274⟩,⟨(R Z2370 u48 48),Z6911,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R (R Z3229 u110 110) u128 128),Z7732,(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨Z478,(R (R Z4969 u90 90) u100 100),Z478,Z478⟩,⟨Z1427,(R (R Z5801 u102 102) u106 106),Z1427,Z1427⟩,⟨Z2652,(R Z7097 u34 34),Z2652,Z2652⟩,Z3463⟩,⟨⟨(R u79 Z660 79),(R Z5165 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z6310 u34 34),Z1629,Z1629⟩,⟨Z2859,Z7225,Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4060 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2131 u106 106),(R Z6808 u34 34),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),Z7599,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4819 u90 90) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1299,(R (R Z5608 u100 100) u102 102),Z1299,Z1299⟩,⟨(R u113 Z2526 113),Z6981,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z7767 u34 34),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5003 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,(R Z6015 u110 110),Z1480,Z1480⟩,⟨(R Z2694 u100 100),(R Z7118 u34 34),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3524⟩,⟨⟨(R Z718 u80 80),(R (R Z5321 u22 22) u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6538 u34 34),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7249 u34 34),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3718⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4290 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R Z5457 u106 106),Z1129,Z1129⟩,⟨(R u108 Z2224 108),(R Z6846 u34 34),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3128 63),(R Z7643 u34 34),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4876 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1364,(R Z5715 u100 100),Z1364,Z1364⟩,⟨(R u49 Z2545 49),Z7006,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z7837 u110 110),Z3327,Z3327⟩⟩,⟨⟨Z577,(R (R Z5073 u22 22) u86 86),Z577,Z577⟩,⟨Z1504,Z6119,Z1504,Z1504⟩,⟨Z2753,Z7143,Z2753,Z2753⟩,Z3577⟩,⟨⟨(R u79 Z748 79),(R (R Z5340 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,Z6607,Z1828,Z1828⟩,⟨(R u113 Z2955 113),(R Z7279 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29536 ok29536)
