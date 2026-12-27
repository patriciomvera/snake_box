import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 12348751928) (lf 57349)) (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 50033081294923) (lf 119852807847976) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788193594314408012) (lf 13288333382) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10268778629) (lf 3162443) (lf 1062950674377441336) (lf 10268778629)) (node (lf 11745419407) (lf 105562780467216) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 14630469708) (lf 14698602707) (lf 14698602707)) (node (lf 66528306159669) (lf 630578715964833800) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187983) (lf 3408249) (lf 1187983) (lf 1187983)) (node (lf 7010591510958326464662) (lf 7084369463003828371480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1008911876090331200) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 882782497342128140) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 8855301932278463594524) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 1004379691844468744) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 11140382740) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204359) (lf 3326247) (lf 115461874925636) (lf 1204359)) (node (lf 352291) (lf 136352529055820) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 1117024657037197352) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449927727) (lf 1044926379995160614) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 3359063) (lf 1098986069003108412) (lf 13624270987)) (node (lf 30240126951443) (lf 981863889644388368) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 123159932829786) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 101164197019656) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 1080947480969445400) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853149) (lf 963883575726948428) (lf 14832853149) (lf 14832853149)) (node (lf 16980598971) (lf 134149814779916) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 12080930868) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 9298122869240100470812) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 1044909887320743944) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 945853783786012692) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 14764703832) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601103884) (lf 113261777895476) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723052) (lf 1062972120760156228) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 3440993) (lf 7453376426261984362564) (lf 86321394720901)) (node (lf 31339638579221) (lf 7895909108658213191704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 864790089602433076) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 6789167505832317108232) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 3691175955) (lf 3691175955)) (node (lf 106115288703129) (lf 963856087935942684) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 1117024657037197388) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 891789696731414540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120957017759884) (lf 15033983072) (lf 120957017759884) (lf 120957017759884)) (node (lf 1459208065340948484) (lf 14362001448) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13282196226605860044900) (lf 1004418175020449804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3187075) (lf 1062960569982205972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 1062947375842558002) (lf 11208417415)) (node (lf 129205167022219) (lf 7084252365015470014480) (lf 129205167022219) (lf 129205167022219)) (node (lf 16175079631) (lf 12482871354) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 1062972121162809418) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3244397) (lf 990902974870650954) (lf 9731956871)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 8265006136212335362102) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 8560117987306438590472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945329673) (lf 963877532842246168) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 131951865233436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 9150566962934502342742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 8707754992490189996044) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 1008913530592428078) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 100060658843688) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 108858027065364) (lf 16040960235) (lf 16040960235)) (node (lf 3326217) (lf 11408998442) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 134152767569976) (lf 548869)) (node (lf 10805813401) (lf 963877535123947578) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 963883575726948392) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091621) (lf 14093639762) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3293515) (lf 8117477220718175928376) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 119856431841296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 16912449612) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 630578718649188360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187977) (lf 3539321) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 7896134310629814681664) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 91268860657676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361555) (lf 1116999920441557020) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 963856087936237596) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 747672311309844488) (lf 7852630117) (lf 7852630117)) (node (lf 2023663) (lf 491540) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3162411) (lf 129755526299716) (lf 1335435)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 100067235512366) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 122606955724842) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 111056580591676) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 7896134284241535614992) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254295) (lf 131956428636256) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114357) (lf 111059801817096) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139004497941) (lf 878285499884830736) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279119913) (lf 8265069170114444247064) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 1135020364117164108) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 7453232280287582666764) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 12886237248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 9150593952646429409308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 9396019212) (lf 15638257863) (lf 15638257863)) (node (lf 17249050873) (lf 1098976173398310932) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1543577607) (lf 3473719) (lf 127558113624156) (lf 1543577607)) (node (lf 57728185999369) (lf 1117015863829921888) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322848423038629232654) (lf 131953475846196) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194349) (lf 990900776048754758) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771571798154) (lf 3539297) (lf 8117477227315245695044) (lf 85771571798154)) (node (lf 64324987412501) (lf 9150287705672744402968) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882073) (lf 963869282075770932) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130743) (lf 7231925392399170682888) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 10201096216) (lf 12282175639) (lf 12282175639)) (node (lf 864792845495992472) (lf 1116978477548240924) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12987084341976450695200) (lf 8265105228598277226574) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 990868890009960460) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 516129) (lf 16107724912) (lf 516129) (lf 516129)) (node (lf 1876165) (lf 16643981352) (lf 1876165) (lf 1876165)) (node (lf 16175145191) (lf 990868890211549196) (lf 16175145191) (lf 16175145191)) (node (lf 3285391) (lf 97867675353126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3178821) (lf 8117459203021131530290) (lf 1122313)) (node (lf 1053944578863022218) (lf 9664004112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843345) (lf 136351925076026) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 1004423677276291154) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3408241) (lf 9003074068540780544074) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 117657945423896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 8265069186607118663734) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943320) (lf 990866690986704904) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252200188107210772) (lf 1080971123154092056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 7084360458003596869660) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 9298167937122211463254) (lf 1876163) (lf 1876163)) (node (lf 1056831) (lf 8707773006888699510796) (lf 1056831) (lf 1056831))) (node (node (lf 1826971) (lf 107214463926324) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 864793387331960872) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 6376062996) (lf 16040943819) (lf 16040943819)) (node (lf 3326221) (lf 107764085456946) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3440927) (lf 14093533244) (lf 286739)) (node (lf 10805780625) (lf 1116999922454822970) (lf 10805780625) (lf 10805780625)) (node (lf 99739700883462732043010058) (lf 1008923970718318632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554573168874) (lf 14764728412) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 2885804043) (lf 3457359) (lf 9003074058645175894072) (lf 2885804043)) (node (lf 16174817425) (lf 138548129792016) (lf 16174817425) (lf 16174817425)) (node (lf 16443400389) (lf 131955220676686) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250566708) (lf 8559919828922833928200) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 8265006119719660945432) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718491165) (lf 9298122889031309770816) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615707) (lf 107761535320076) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 548904) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 1116978477548535836) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 891787499385962504) (lf 16443580645) (lf 16443580645)) (node (lf 1958079) (lf 14093533204) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 13556711498) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 981902379597906006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 123156980039726) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 891820484734795844) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932939) (lf 3473755) (lf 1098989367538040892) (lf 42333143932939)) (node (lf 133603213631667) (lf 8265123208911926280208) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 138554572243056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 127552476479496) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 878297594512916496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 9150593950447406153752) (lf 66524816023577) (lf 66524816023577)) (node (lf 794719) (lf 1117010363385823308) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 7231952416195958210572) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736230924) (lf 622659) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 9298275991627431346204) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 122604942229516) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 115454224334868) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 134156257230956) (lf 4764917767)) (node (lf 1400875) (lf 1135043458626453624) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 12214435894) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 945866978798223434) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973579) (lf 3260771) (lf 990899676335767620) (lf 1140973579)) (node (lf 64325524299797) (lf 864774695634141208) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248486510616) (lf 1135006070465986612) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16577781943) (lf 801715506368626696) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 878301993096364056) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780440) (lf 100066027552796) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1153045214564941984) (lf 9150566958536455831630) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653533) (lf 7305793435686459179020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 16644595832) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 837768490630152232) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016101) (lf 1062972117002059788) (lf 16712016101) (lf 16712016101)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293829) (lf 3293509) (lf 8117477217419641045042) (lf 22541129293829)) (node (lf 61026049810471) (lf 963849490866176016) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 120952655151192) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 136349643374616) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 8265006138411358617658) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445145505848) (lf 8707745983091911983112) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101715631349897) (lf 10469269532) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998013082) (lf 7084369465202851627036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 9298167939321234718810) (lf 1892547) (lf 1892547)) (node (lf 909407) (lf 1044912086343942156) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 878307492667850806) (lf 1564815) (lf 1564815)) (node (lf 1908935) (lf 105558217064488) (lf 1908935) (lf 1908935)) (node (lf 15772246187) (lf 129757338238996) (lf 15772246187) (lf 15772246187)) (node (lf 3490065) (lf 11946098738) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 15838576700) (lf 1204357)) (node (lf 15100813457) (lf 119859854393420) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 1135026961187029032) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 15838576735) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403029131) (lf 3195219) (lf 107758045659196) (lf 10403029131)) (node (lf 131954281660560) (lf 7896071233846752313360) (lf 131954281660560) (lf 131954281660560)) (node (lf 16376365266) (lf 123159664394326) (lf 16376365266) (lf 16376365266)) (node (lf 16980549875) (lf 990866690986377224) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 927825091357147160) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305051) (lf 9150593972437638709312) (lf 15101305051) (lf 15101305051)) (node (lf 8255135803) (lf 9395961868) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 136350381572136) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 8855364982673246896156) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1004418174752014344) (lf 16443547845) (lf 16443547845)) (node (lf 8658067553) (lf 16375513108) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 134153975529546) (lf 4630585349)) (node (lf 819750800901554310) (lf 1117010366271782998) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 107758515585092) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461066) (lf 3277149) (lf 129749620555836) (lf 9887797112474236461066)) (node (lf 8929061900174174208146) (lf 85772107743256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 9150512897748741242926) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 6567788562548890320904) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 963877532305375248) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297269) (lf 837755296490520604) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843423) (lf 1135026961187029068) (lf 1843423) (lf 1843423)) (node (lf 68727329235005) (lf 8560117989505461846028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990879889489084556) (lf 14362632278) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 12482723880) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1004411577950584844) (lf 1908841) (lf 1908841)) (node (lf 17248952513) (lf 909834881834975252) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 9002839861568947552294) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 7895891089861657165840) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 131953610063926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 990902975072010314) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723147) (lf 3211625) (lf 9003056050843736145988) (lf 5301723147)) (node (lf 134152768102578) (lf 1134990677302902808) (lf 134152768102578) (lf 134152768102578)) (node (lf 104576584825608357357961290) (lf 8265123228703135580212) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440393833) (lf 9002812823478508863496) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 89620398833688) (lf 1253401) (lf 1253401)) (node (lf 67624059232299) (lf 113260167282716) (lf 67624059232299) (lf 67624059232299)) (node (lf 876647) (lf 9150666037728258162766) (lf 876647) (lf 876647)) (node (lf 1153060609606975708) (lf 8117450174931155845132) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319067) (lf 107214061273134) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 1008905279020367912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 97862910623764) (lf 7315742795) (lf 7315742795)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3227975) (lf 990889780731117618) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 95667175669776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 136352327729216) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 129757338239064) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224988445433233416) (lf 3277173) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669463) (lf 810731500911099928) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 9298276008120105762874) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 8117513223126915891208) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302635278472) (lf 878300893853155356) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311931) (lf 9150422815860589019164) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 9298276029010826690656) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 8707854071681992327180) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 1008913531129298998) (lf 4362346525) (lf 4362346525)) (node (lf 1613961) (lf 1116998268757737512) (lf 1613961) (lf 1613961)) (node (lf 62129722712141) (lf 14966784056) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277077) (lf 134152364916786) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 120958627840056) (lf 90117)) (node (lf 4362346513) (lf 864793393975787578) (lf 4362346513) (lf 4362346513)) (node (lf 43435877294091) (lf 123151745384488) (lf 43435877294091) (lf 43435877294091)) (node (lf 13429788191944845590604) (lf 14966898758) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268844169) (lf 3195211) (lf 7453367412465659838520) (lf 10268844169)) (node (lf 16040452263) (lf 9664299024) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 15033172044) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 76974940848136) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731940489) (lf 3424633) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 819738700165857304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 1080969471202000960) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284712) (lf 909804095509004300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 9150449837458353291292) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 74773166194696) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 11408850964) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335431) (lf 3424553) (lf 13154058308) (lf 1335431)) (node (lf 417827) (lf 138551552344140) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 1135039055815114792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3424599) (lf 909835981346619452) (lf 11476885643)) (node (lf 63225878437907) (lf 1008885487811264528) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106587207) (lf 131956025983066) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028021) (lf 9127297032) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 945853788618670227) (lf 3473791) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953542169) (lf 1116976278525280280) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 981897974504865868) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 6567788564747913576460) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 12080144436) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 8265123215508996046876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 1062924286098661384) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 97862440861716) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 15570108504) (lf 13221601413)) (node (lf 31338833174537) (lf 1117012567442522202) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 117659824472116) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 909835982755938374) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 702640716170477700) (lf 3473761) (lf 8707755023276515573828) (lf 702640716170477700)) (node (lf 64325255864371) (lf 8043483061248158040088) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 8265006135112823734324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 765686709349597192) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184565) (lf 981870486713860124) (lf 136902151184565) (lf 136902151184565)) (node (lf 12987084341976450695256) (lf 1135039055815114828) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672121417788) (lf 909804095509331980) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 16107044899) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 14630469672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282160193960349040680) (lf 76971720040460) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195139) (lf 120952453791764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 8560172053591711318066) (lf 13355901063)) (node (lf 837765199679471754) (lf 702640711807500304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101190289) (lf 113262180548666) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 115455096979538) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3309933) (lf 1062960569982320714) (lf 11745239183)) (node (lf 31339772796967) (lf 105563317338136) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 9150449851752004452406) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528305946681) (lf 8707691939896383438856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 981891931351760920) (lf 48932092846101) (lf 48932092846101)) (node (lf 102816351084699) (lf 136349911810076) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 9298140915524447191126) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 7748542315054057996300) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 1116999921649516590) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 1008906378532012072) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 122608834625556) (lf 16846266603) (lf 16846266603)) (node (lf 3178765) (lf 127554758180906) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 13153894460) (lf 90119)) (node (lf 10805813393) (lf 981891933633462330) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 1008919572671741992) (lf 50033081278475) (lf 50033081278475)) (node (lf 1135039063399416036) (lf 14966997074) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812045835) (lf 3391821) (lf 8707773031077955321912) (lf 1812045835)) (node (lf 12953444497) (lf 123154966773776) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 117661569302606) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681396) (lf 7231754255613330292744) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 864774696439644184) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 8265105220901695832128) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315186360) (lf 97865930522636) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537361547) (lf 1135014318951071772) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 981870486714155036) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 801715506838388744) (lf 7315693637) (lf 7315693637)) (node (lf 2023647) (lf 13153894420) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3195179) (lf 134153572876356) (lf 1597579)) (node (lf 1368103) (lf 1080977173353726030) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 11677564974) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 1044928579018416170) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 3277145) (lf 990902974870536252) (lf 1155085)) (node (lf 133602945179827) (lf 8265069165716397735952) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426780905495) (lf 136354475212896) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 115457848393736) (lf 16980549861) (lf 16980549861))) (node (node (lf 29138736029701) (lf 878287698908119056) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524279119897) (lf 9150512885654113337368) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353181) (lf 981902372551442508) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 8560036924712169029644) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 13087801408) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 9298167905236374257692) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 14966423564) (lf 15638257831) (lf 15638257831)) (node (lf 17249050865) (lf 101159096746004) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 129757136912476) (lf 2617319431)) (node (lf 1333096278779019272) (lf 1117015865977405536) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12322920488879339945998) (lf 136351522422836) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 1044943972181205062) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771370446980) (lf 3162467) (lf 8707773037675025088580) (lf 85771370446980)) (node (lf 33538930286613) (lf 10200875032) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769369) (lf 981883680853688372) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880279) (lf 7305712368694143107080) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 13087473688) (lf 14429659287) (lf 14429659287)) (node (lf 1116998273120780468) (lf 1134992876326158364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450662432) (lf 9150548944137946316878) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067180253) (lf 1044912086343712780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778273) (lf 16643981347) (lf 778273) (lf 778273)) (node (lf 1613957) (lf 16912449576) (lf 1613957) (lf 1613957)) (node (lf 16712016103) (lf 1004423672578670604) (lf 16712016103) (lf 16712016103)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 8560181060790966075442) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 810727101253877776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1974417) (lf 138550948364346) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 1044950569250971730) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3441009) (lf 1062970465587003480) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 119856968712216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 8855401025763917086774) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943288) (lf 1062924286098374664) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 1116982327987077144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 855786745484361882) (lf 810733699934355484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 9150666042126304673878) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 9002920912068589207564) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 963877534721294388) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 102259682132008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 120952655151124) (lf 16040943787) (lf 16040943787)) (node (lf 3375377) (lf 108863597101106) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 720956) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 1116999922857476160) (lf 12953329817) (lf 12953329817)) (node (lf 99740291179273090748661770) (lf 1080981565829988392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817700) (lf 14967079004) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885902347) (lf 3490127) (lf 891820483057057852) (lf 2885902347)) (node (lf 12886327440) (lf 810727102864588816) (lf 12886327440) (lf 12886327440)) (node (lf 16443482309) (lf 136353267253326) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028083) (lf 8707493781512778776584) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 8855301930079440338968) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861196) (lf 8265123235300205346880) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8389615675) (lf 108861046964236) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 102265520603176) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 1134992876326453276) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 909801897895477256) (lf 15638241477) (lf 15638241477)) (node (lf 9445859000902036996286) (lf 720916) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3440943) (lf 120959835799626) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1008923975214694486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 131953073193006) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559941) (lf 3490139) (lf 1062964968028782652) (lf 15944059559941)) (node (lf 6863008549520194945170) (lf 9298140877041540218896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164807) (lf 138555109113976) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 129751499767816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836931262867980292) (lf 878301992559493136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279021593) (lf 10469310492) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 1008926169741606988) (lf 778331) (lf 778331)) (node (lf 68727732084797) (lf 7453313345080875483148) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230797) (lf 1597516) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 11677319208) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 882782499154460684) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 5906071572) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 765703200144965670) (lf 4765048839)) (node (lf 10994520702000933650442) (lf 83572547584016) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893197967) (lf 113261912113206) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 1004418179181199434) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973575) (lf 3309923) (lf 1062957271447437380) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 83567984312344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 7896134304032744914996) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 8117369107938839773192) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 837759151089598488) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120764056) (lf 102265050841116) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 843877) (lf 9298140911126400680014) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 7453367388276404027404) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 516111) (lf 16912769148) (lf 516111) (lf 516111)) (node (lf 12027736550504854511682) (lf 864790088797028392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 778260) (lf 16712081641) (lf 16712081641)) (node (lf 3482023) (lf 111061815083046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 945853784188928050) (lf 22541666230281)) (node (lf 61026049810447) (lf 1008885487810969616) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026216531) (lf 119859653066816) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880243) (lf 122610311200856) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 138548666662936) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 9150449853951027707962) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955257345633878072) (lf 8117477194329896861704) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87971199107208) (lf 10940022812) (lf 87971199107208) (lf 87971199107208)) (node (lf 9224227823600260169882) (lf 8855256896282189807644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 9150666044325327929434) (lf 1892515) (lf 1892515)) (node (lf 909375) (lf 1062926485121859596) (lf 909375) (lf 909375))) (node (node (lf 8191210140627507527822) (lf 107214598144054) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 963875879145439272) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 14966636582) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522833) (lf 120958225186866) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 16375513148) (lf 1335429)) (node (lf 15101075617) (lf 123156241842252) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439435) (lf 1080987063388209192) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 15839518828) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 3227987) (lf 990899676335603772) (lf 11476770955)) (node (lf 16107700368) (lf 8265006115321614434320) (lf 16107700368) (lf 16107700368)) (node (lf 16376283332) (lf 131955757547606) (lf 16376283332) (lf 16376283332)) (node (lf 139104664576181) (lf 91268592222216) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 963853888912982040) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 9298167925027583557696) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 120955675049996) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 8043744272225569259548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1099008067021611204) (lf 74773166751752) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067521) (lf 828753594659684372) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 14093582418) (lf 1409392645)) (node (lf 1035927981531652258) (lf 1117010368419266646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468941) (lf 102266661453876) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 990899676537126980) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 1062970465587003452) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 6641530511643681980440) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 7084369478396991160372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896983) (lf 6789149491433807593480) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 981891930814890000) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719513) (lf 864776894657396764) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827035) (lf 1080987063388209228) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 8707691942095406694412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120957017759898) (lf 14362894422) (lf 120957017759898) (lf 120957017759898)) (node (lf 1728707) (lf 12885426216) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 909804096918732812) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248821441) (lf 990899676335603732) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 91265371176998) (lf 13355786375)) (node (lf 102816082649227) (lf 8264825971336519286800) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843407) (lf 136351656640566) (lf 1843407) (lf 1843407)) (node (lf 1974505) (lf 1004423676739420234) (lf 1974505) (lf 1974505))) (node (node (lf 5301723143) (lf 3309929) (lf 9003074065242245660740) (lf 5301723143)) (node (lf 134152768102578) (lf 95667712540696) (lf 134152768102578) (lf 134152768102578)) (node (lf 104575551798932480008470554) (lf 9298167918430513791028) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528440295513) (lf 828737102253850632) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48929945346069) (lf 107212584878104) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 117658213859356) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 9298276019115222040654) (lf 942183) (lf 942183)) (node (lf 1153060609606910172) (lf 8707745985290935238668) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319063) (lf 927848737299611694) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 1080962874132037672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 101161445556244) (lf 7315742763) (lf 7315742763)) (node (lf 3227913) (lf 129753513033766) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432583) (lf 3260743) (lf 1098976173398622258) (lf 84122371432583)) (node (lf 11745452199) (lf 98965710602256) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 138551351017536) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 1044956066809110620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784716) (lf 3309941) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 7896017195049270280216) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 927847081589702720) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 8707908112678497615880) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101165808427144) (lf 878301993364799516) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064504349) (lf 864776895462899740) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 9298276037806919712880) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 8707908114877520871436) (lf 2105583) (lf 2105583))) (node (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 1908873) (lf 1135012667535654952) (lf 1908873) (lf 1908873)) (node (lf 62129722662989) (lf 1826876) (lf 62129722662989) (lf 62129722662989)) (node (lf 3293461) (lf 12348522552) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 127555697705016) (lf 155653)) (node (lf 6509830161) (lf 102265520750650) (lf 6509830161) (lf 6509830161)) (node (lf 58829979623499) (lf 136347495530536) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314358860) (lf 13556768842) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 684626317392527492) (lf 3244363) (lf 8117450199120411656248) (lf 684626317392527492)) (node (lf 16040452239) (lf 113259361976336) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 16107044940) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867109) (lf 6124949611188743929864) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731940489) (lf 3449251) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 9150404799263056248856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 1116998268757835840) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360888) (lf 76971719688204) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959644179) (lf 1008913529384468508) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311901) (lf 9298023790048298139676) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 9127583752) (lf 7852597349) (lf 7852597349)) (node (lf 2056415) (lf 11945787412) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3457321) (lf 120959433146436) (lf 1597575)) (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1135043453861691432) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 891806191083634730) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 3490135) (lf 1062958370958917692) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 1116971880478769168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254355) (lf 136354072559706) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712114405) (lf 107761266884616) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023605) (lf 1134990677303197720) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 1008919572671742028) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 6789149493632830849036) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 12215148598) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526433) (lf 8855419025868775440412) (lf 12953526433) (lf 12953526433)) (node (lf 16040927463) (lf 76972189450252) (lf 16040927463) (lf 16040927463)) (node (lf 8657969217) (lf 990889780730806292) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 107761535877253) (lf 3408183) (lf 15838576728) (lf 107761535877253)) (node (lf 57728185999399) (lf 1135026965952036954) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435743043599) (lf 119858847760436) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 945864779774967878) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 702640716170477700) (lf 3490145) (lf 7748542345840383574084) (lf 702640716170477700)) (node (lf 33538661834773) (lf 8264843990133075312664) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769431) (lf 9150449850652492824628) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8117333079141820743688) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 10200834072) (lf 10268893331) (lf 10268893331)) (node (lf 136901614280857) (lf 1008892084880736284) (lf 136901614280857) (lf 136901614280857)) (node (lf 12986944728738600517664) (lf 1135043453861691468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792886373586534460) (lf 945832893065166860) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 16107462768) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 15033172008) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004648) (lf 76972190007308) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3219847) (lf 1062970465587003412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 7748524321546269409330) (lf 13356032135)) (node (lf 1053944579064422562) (lf 8264843985735028801552) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16174932113) (lf 123157785346106) (lf 16174932113) (lf 16174932113)) (node (lf 7986896947) (lf 122609640079442) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 3285391) (lf 8707854105766852788298) (lf 13892722831)) (node (lf 30239992635415) (lf 10201169944) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 9298023804341949300790) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621024345) (lf 882780298319200264) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 48932092846089) (lf 1008895936929988632) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109995) (lf 138548935098396) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 8855446079352376918102) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 909804096448970764) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 1135014320159031342) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 1116992771199516712) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 111057050353684) (lf 15906726091) (lf 15906726091)) (node (lf 3195149) (lf 101167015591986) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 13288128572) (lf 155655)) (node (lf 12953329821) (lf 1008913531397734458) (lf 12953329821) (lf 12953329821)) (node (lf 58829979607051) (lf 1135020364117164072) (lf 58829979607051) (lf 58829979607051)) (node (lf 1135039063399416036) (lf 778328) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 3359055) (lf 8707854095871248138296) (lf 2885787659)) (node (lf 16174817455) (lf 131951059927056) (lf 16174817455) (lf 16174817455)) (node (lf 14832787653) (lf 119860592590926) (lf 14832787653) (lf 14832787653)) (node (lf 13724918087124272316468) (lf 7453115184498247565320) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 7600923333064909127704) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555702301) (lf 8855401031261475225664) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058410180968632) (lf 101164465455116) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550643867) (lf 327715) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 1008892084881031196) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 828737104602660872) (lf 7852564549) (lf 7852564549)) (node (lf 2023615) (lf 13288128532) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3244331) (lf 127556637229126) (lf 1335443)) (node (lf 30239724216359) (lf 1117005970372755534) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 113261375242286) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 105015306321970) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944059559947) (lf 3359067) (lf 1044946171204288572) (lf 15944059559947)) (node (lf 102816485367955) (lf 8043744265628499492880) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 138553498501216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9127526408) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182728842672787832836) (lf 10939924496) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 8043744270026546003992) (lf 35737953443865) (lf 35737953443865)) (node (lf 1135030266232520860) (lf 1008923970718318668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9298289549712696230074) (lf 8707610877302113878028) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 622627) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 9150666010240467468316) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 765688908842614796) (lf 16040911047) (lf 16040911047)) (node (lf 17249050849) (lf 107756703416340) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 129757942218856) (lf 4764803079)) (node (lf 1333122668064743462) (lf 1135030264486920288) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12322920488879339913230) (lf 138550545711156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 1062958370959122502) (lf 16175194345) (lf 16175194345))) (node (node (lf 85771571798148) (lf 3195235) (lf 9002920942854914785348) (lf 85771571798148)) (node (lf 64325524332597) (lf 810731499300388888) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248956297302) (lf 1008905279020564532) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577880247) (lf 7453286321284087955464) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 878297595049787416) (lf 12282159251) (lf 12282159251)) (node (lf 9150449853405433594008) (lf 95667980976156) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248821469) (lf 8265123242996786741326) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719085) (lf 1062926485121630220) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 16644333688) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 810743593928343592) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1044912086343999500) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 11140562982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541129293831) (lf 3227973) (lf 9002902918560800620594) (lf 22541129293831)) (node (lf 1433647) (lf 864770297587630096) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 12885524544) (lf 16175079569) (lf 16175079569)) (node (lf 16443662547) (lf 1062964968028889170) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3457393) (lf 9003074085033454960744) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 123155503644696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 9150593966940080570422) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950812216) (lf 7453367386077380771848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 1116999920173121560) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004372998078634) (lf 8043591149838238384156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 9298239994716249522262) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 8707809035685718540300) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 1135014320561684532) (lf 1564823) (lf 1564823)) (node (lf 1630405) (lf 1008908577555300392) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 127550328922132) (lf 16846250187) (lf 16846250187)) (node (lf 3440913) (lf 111062620389426) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 14764703804) (lf 1106053)) (node (lf 15100813465) (lf 113262784528460) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233316286277107722) (lf 1135024762163740712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554573168868) (lf 15570108511) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033517067) (lf 3539279) (lf 909834881834975292) (lf 5033517067)) (node (lf 16107700398) (lf 7084369458605781860368) (lf 16107700398) (lf 16107700398)) (node (lf 134155184259268) (lf 138552290541646) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114419) (lf 9126969352) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570256915) (lf 3441021) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558569) (lf 9150449835259330035736) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839366271999406604316) (lf 9298140903429819285568) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8255332443) (lf 111060070252556) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627467) (lf 113260637044776) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1004413776705437704) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 15570108436) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3457327) (lf 127556905664586) (lf 872488965)) (node (lf 100617059360903) (lf 1008923977362178134) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468997) (lf 136351119769646) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 42332338626565) (lf 3539291) (lf 1098993765584617532) (lf 42332338626565)) (node (lf 8929061901273753084066) (lf 9298167898639304491024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 118211661586583) (lf 810743595539005486) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 134149546344456) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331460) (lf 107212048007184) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106115288719541) (lf 810733698323644444) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 1080983764853276748) (lf 778327) (lf 778327)) (node (lf 68727329366109) (lf 828739303156154380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 13825761358) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 12080021544) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1004410478438940684) (lf 15503777959) (lf 15503777959)) (node (lf 17249018049) (lf 120952453562388) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 801731997163995174) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 7084234350616960499728) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16040714439) (lf 117659958689846) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 111057050468426) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154255887) (lf 3342691) (lf 8707854102468317904964) (lf 3154255887)) (node (lf 134702591025331) (lf 1008889885857480728) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 8043744285419708792884) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 8560090965708674318344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 878304192119652376) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 105563585773596) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 7748515293456293724172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778255) (lf 16913031292) (lf 778255) (lf 778255)) (node (lf 12027664488512300269574) (lf 98961147199528) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 1826836) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3383707) (lf 11140792358) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9739988966106397196292) (lf 3162439) (lf 8560235103986494619698) (lf 9739988966106397196292)) (node (lf 11142328850567594852390) (lf 1116971880478474256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 123158187999296) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 127550328922200) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035172900632860393480) (lf 3178869) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 6715425574329711493144) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 9298122885732774887482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 8560199052099731406856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101165808427158) (lf 10469531676) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026805) (lf 9150404801462079504412) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 9298276025712291807322) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 1098955282677694476) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214830105) (lf 963877534855512118) (lf 2214830105) (lf 2214830105)) (node (lf 15637995657) (lf 1008911876090232872) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 14966734898) (lf 1941613) (lf 1941613)) (node (lf 3178773) (lf 127555295051826) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 108864805060676) (lf 1597573)) (node (lf 8265006124671490523280) (lf 123158389325900) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314768011) (lf 1117015860944044072) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211023) (lf 16375513183) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3277139) (lf 1044942872669356092) (lf 13624254603)) (node (lf 1466419) (lf 9150449830861283524624) (lf 1466419) (lf 1466419)) (node (lf 134155184259268) (lf 136353804124246) (lf 134155184259268) (lf 134155184259268)) (node (lf 16443662517) (lf 93467615510536) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 981868287690899480) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 9150666030031676768320) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 127552744914956) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 8265105201110486532124) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 990866691188293640) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 91263491948564) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 127557442535506) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1135024766928781398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052438445024641036) (lf 105565196386356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577380161132323242088) (lf 1044942872669577284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474236461060) (lf 3375457) (lf 1062977062656868412) (lf 9887797112474236461060)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 819754093328646196) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896951) (lf 747672308961034248) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 85767007567900) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1117015860944044108) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 9002839847275296391180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084556) (lf 14631067738) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 622632) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 1004413776973873164) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482761497348356702400) (lf 1062957271447273492) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 7231952432688632627242) (lf 11208351879)) (node (lf 129205167055019) (lf 702640709391581200) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974479) (lf 138550679928886) (lf 1974479) (lf 1974479)) (node (lf 2105585) (lf 1044946171204460618) (lf 2105585) (lf 2105585))) (node (node (lf 5301985295) (lf 3342697) (lf 8707773038774536716358) (lf 5301985295)) (node (lf 16376045746) (lf 98966247473176) (lf 16376045746) (lf 16376045746)) (node (lf 104576584825608357357961242) (lf 864791189114060854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122649) (lf 7231952413996934955016) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48930482233365) (lf 927848735823216664) (lf 48930482233365) (lf 48930482233365)) (node (lf 67623924949035) (lf 119857237147676) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 8265123247394833252438) (lf 942187) (lf 942187)) (node (lf 1139548161054703836) (lf 9002893890470824935436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1319055) (lf 963877534318641198) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 1135006070465789992) (lf 14430101703) (lf 14430101703)) (node (lf 8255266891) (lf 14965768212) (lf 8255266891) (lf 8255266891)) (node (lf 3260681) (lf 134151559610406) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268778631) (lf 3293511) (lf 8707908135768241799218) (lf 10268778631)) (node (lf 11745452175) (lf 100065222246416) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 13825065036) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 1062970465587028060) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 3252619) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 8264952076524132401176) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 963875879145537600) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 9395404812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 107212853313564) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 7896071240443822080028) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1826879) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 9003056020057410568204) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 1116992774085738550) (lf 2214797329) (lf 2214797329)) (node (lf 127556637982856) (lf 113254932774952) (lf 127556637982856) (lf 127556637982856)) (node (lf 68727060930637) (lf 13154115652) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326229) (lf 107764488110136) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 129754720993336) (lf 286725)) (node (lf 6510092321) (lf 107214866579514) (lf 6510092321) (lf 6510092321)) (node (lf 58829040082955) (lf 138546787221544) (lf 58829040082955) (lf 58829040082955)) (node (lf 139104396091627) (lf 14966931530) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3260747) (lf 8707746009480191049784) (lf 1138699)) (node (lf 131403384938639) (lf 117657408552976) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309248211) (lf 16643981388) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867061) (lf 6789032397843495747592) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187981) (lf 3506553) (lf 1187981) (lf 1187981)) (node (lf 9076653869361651826838) (lf 9297978751853001097240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 1135012667535753280) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315284664) (lf 1062926485121302540) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 927827290380402716) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 14966390792) (lf 7047258181) (lf 7047258181)) (node (lf 2056383) (lf 12348489748) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3506473) (lf 127556503011396) (lf 1204363)) (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 98967723868206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 93464864423978) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3178841) (lf 945866977925742652) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 1134986279256686608) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587159) (lf 138553095848026) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641205941) (lf 108860778528776) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944596496389) (lf 3539327) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638497305) (lf 7896134288639582126104) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101304989) (lf 1117005965339246668) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 7231871351402665394188) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 12483584058) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559289) (lf 9150566931048665137180) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 122604941901836) (lf 16577798375) (lf 16577798375)) (node (lf 8657838145) (lf 1044932977064558612) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 16375513176) (lf 1006706695)) (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339946054) (lf 123157382692916) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507192107241) (lf 108858027212870) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79174300680324) (lf 3514795) (lf 909834882774548548) (lf 79174300680324)) (node (lf 64325524299827) (lf 8855139800492854706200) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287348761) (lf 927840484519936052) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130775) (lf 6789203534629336137736) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 10939990040) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184537) (lf 1080949679992406044) (lf 136902151184537) (lf 136902151184537)) (node (lf 106390194929471084095537184) (lf 8043744299713359953998) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245805) (lf 76971720015884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 16107044931) (lf 270351) (lf 270351)) (node (lf 11953940561512599404548) (lf 16107044904) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803303) (lf 122604942458892) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260675) (lf 93469628776486) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 891810588660383794) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 9297861653864642740240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1974497) (lf 131953878499386) (lf 1974497) (lf 1974497)) (node (lf 7718199347) (lf 990907373118521426) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3375473) (lf 8707908148962381332554) (lf 11745222795)) (node (lf 65424633258023) (lf 113259898847256) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 1116992771199696950) (lf 138003542139083) (lf 138003542139083)) (node (lf 66527500640313) (lf 74772696760328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84626873552489231146975240) (lf 1008913529116033048) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109979) (lf 783712102170083356) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 9150593984532266614870) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 8117477196528920117260) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 878304193998700596) (lf 1564827) (lf 1564827)) (node (lf 15503777927) (lf 1135007169977434152) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 115455096930324) (lf 15906726059) (lf 15906726059)) (node (lf 3244301) (lf 11945869362) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 13556596796) (lf 155659)) (node (lf 15100813469) (lf 1116994973108994106) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 981902372551442472) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131957302051044) (lf 1826904) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033271307) (lf 3408207) (lf 8707908139066776682552) (lf 5033271307)) (node (lf 16174669969) (lf 136349106503696) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 123159127523406) (lf 16443482323) (lf 16443482323)) (node (lf 13724936101522781798452) (lf 8117197971152999383048) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 7896071238244798824472) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057693) (lf 9150548936441364922432) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 9395732492) (lf 2056315) (lf 2056315))) (node (node (lf 14698127515) (lf 1335336) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 1080949679992700956) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 882780300131205128) (lf 15906709733) (lf 15906709733)) (node (lf 1958111) (lf 13556596756) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3309867) (lf 129755660517446) (lf 1597587)) (node (lf 56628540137479) (lf 1135020368882270286) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625469003) (lf 117659421818926) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 107758515421244) (lf 16040943791) (lf 16040943791))) (node (node (lf 42332338626571) (lf 3391835) (lf 1062960569982206012) (lf 42332338626571)) (node (lf 133603213615283) (lf 8265105194513416765456) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 136355548954736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549813) (lf 120955406614536) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182836931263069331474) (lf 13087408144) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524816023593) (lf 8265105198911463276568) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 1080981565829988428) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 801717703512834060) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 1335372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 9298239962830412316700) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 828739303625916428) (lf 16040911015) (lf 16040911015)) (node (lf 17249050817) (lf 108856349261844) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 134155988795496) (lf 4764852231)) (node (lf 10920940896786378440712) (lf 1117024662070427760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893198023) (lf 105565330604086) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 1062972120894373958) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 3228003) (lf 8707809066472044118084) (lf 1171471)) (node (lf 64325255864341) (lf 819738698689347608) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346977304) (lf 1080962874132234292) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577781975) (lf 7748434226463977652232) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 878300893584719896) (lf 14429642899) (lf 14429642899)) (node (lf 1116994424628740248) (lf 98966515908636) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101304993) (lf 8855419053356566134862) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719069) (lf 1098955282677465100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 16643981379) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 819754091852234792) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 1062926485121916940) (lf 16175145189) (lf 16175145189)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 7748542335944778924082) (lf 13745036271621)) (node (lf 25841409253391) (lf 79169937801232) (lf 25841409253391) (lf 25841409253391)) (node (lf 131956429406352) (lf 113262583201856) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 1062972121699680338) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 3482023) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 131951596797976) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 9150666024534118629430) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643491687329514818043960) (lf 8117450172732132589576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094462601) (lf 1135014318682636312) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 8264952078723155656732) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 8855446081551400173658) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 990868890010189836) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 837769597188259894) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 1135009369000722472) (lf 13356277897) (lf 13356277897)) (node (lf 16846250155) (lf 129749620613140) (lf 16846250155) (lf 16846250155)) (node (lf 3457297) (lf 115460666966066) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 15570108476) (lf 1138821)) (node (lf 12953329809) (lf 117660831105100) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 1080983764853276712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 15571083368) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3162451) (lf 945863679390810172) (lf 9597722763)) (node (lf 16107552912) (lf 7896026197850478526480) (lf 16107552912) (lf 16107552912)) (node (lf 14765670596) (lf 119861129461846) (lf 14765670596) (lf 14765670596)) (node (lf 136905641320629) (lf 74770817384456) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570453523) (lf 3506557) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 9298023787849274884120) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861148) (lf 8855446067257749012544) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255332411) (lf 115458116829196) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111115) (lf 123156241842216) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 8265069172313467502620) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 945830694914506760) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 15838576660) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 129755928952906) (lf 1409359877)) (node (lf 127005875364007) (lf 1080981571400237142) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 138550143057966) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 945863680263340100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 3178845) (lf 120952453791804) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 702645107438092312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 837765193303277614) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147479) (lf 6272640657369000624136) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 927848735286345744) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 819740897712603164) (lf 101717107974297) (lf 101717107974297)) (node (lf 778319) (lf 1117012562409111628) (lf 778319) (lf 778319)) (node (lf 68727329366077) (lf 8117396131735627300876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971467575436) (lf 13826023502) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630403) (lf 12214255656) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 891789698409218060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 129749620326420) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 8707664934791293583398) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 684626313297985552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893165199) (lf 123157516910646) (lf 13893165199) (lf 13893165199)) (node (lf 1974509) (lf 122609103208522) (lf 1974509) (lf 1974509))) (node (node (lf 5301739535) (lf 3178857) (lf 8707908145663846449220) (lf 5301739535)) (node (lf 12349513906) (lf 1116976278524985368) (lf 12349513906) (lf 12349513906)) (node (lf 67626206978131) (lf 8265105214304626065460) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 8707664918298619166728) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 878307490654584856) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 10469605404) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 9298167932724164952142) (lf 942181) (lf 942181)) (node (lf 1153060609606975724) (lf 882782498684698636) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614215221262) (lf 878301994572759086) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 963869282075574312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 91265840758804) (lf 1925227) (lf 1925227)) (node (lf 3178761) (lf 120957419880486) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061023700435124228) (lf 3211591) (lf 9002956961756329164850) (lf 9740061023700435124228)) (node (lf 11142328850567594852366) (lf 1134986279256391696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 131954281152576) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 129749620613208) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3195253) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 7084360455804573614104) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 9298167921729048674362) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 8707773004689676255240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101165338640520) (lf 13087506460) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 8264979100320919928860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 8560280119092047478796) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 1008906383028650038) (lf 2214830097) (lf 2214830097)) (node (lf 1908933) (lf 1080969471201902632) (lf 1908933) (lf 1908933)) (node (lf 68727060930667) (lf 12348547128) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195157) (lf 129754318340146) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 111063828348996) (lf 1138823)) (node (lf 319523) (lf 131954482479180) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 1135030259721961512) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 16376389748) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3342675) (lf 1062957271447273532) (lf 11476787339)) (node (lf 32439284441139) (lf 963849490866470928) (lf 32439284441139) (lf 32439284441139)) (node (lf 16376365252) (lf 138552827412566) (lf 16376365252) (lf 16376365252)) (node (lf 139104933028069) (lf 97865662087176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 1008889885857775640) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 9298276011418640646208) (lf 16980353243) (lf 16980353243)) (node (lf 16980599003) (lf 129751768203276) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 12080021539) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788228421268288241696) (lf 8855401011470265925660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 1004423672310235144) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 891810587452260372) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 129756465823826) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1008926176385433690) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153036) (lf 12080218164) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 1062957271447494724) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 3408225) (lf 1099008059235991612) (lf 86321394720907)) (node (lf 33538930286643) (lf 702645109854011416) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951382) (lf 9150404814656219037748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 6567806576947399835656) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838675991) (lf 1116999919636250640) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297241) (lf 927827290380107804) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 1135030259721961548) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 882782497342455820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120956816408716) (lf 15033720928) (lf 120956816408716) (lf 120956816408716)) (node (lf 1459221259950268482) (lf 13825065000) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 66528037642281) (lf 945832893937762316) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162371) (lf 990902974870536212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 8560172049193664806954) (lf 13355835527)) (node (lf 129204361715851) (lf 85771570872336) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695889) (lf 105565599039546) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 1062960569982378058) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 3178861) (lf 8707809069770579001418) (lf 9731956875)) (node (lf 16376070325) (lf 100065759117336) (lf 16376070325) (lf 16376070325)) (node (lf 104576584825608357357895706) (lf 7600923349557583544374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077785) (lf 7453313342881852227592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759285257) (lf 963859940656201752) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 123155772080156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942115) (lf 8855419057754612645974) (lf 942115) (lf 942115)) (node (lf 1153060609204256988) (lf 7453376395475658784780) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564833) (lf 981891932828155950) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 864791188308672552) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 107758515421204) (lf 7181262891) (lf 7181262891)) (node (lf 3293449) (lf 97867943788586) (lf 3293449) (lf 3293449)))) (node (node (node (lf 84122371432581) (lf 3342663) (lf 101160975827000) (lf 84122371432581)) (node (lf 16040452267) (lf 102264245534736) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 14362001484) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867123) (lf 1062977062656868447) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971768328) (lf 3375481) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968418967) (lf 9150395792063801491480) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555817037) (lf 981890277923455040) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905641238713) (lf 828739301008375820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946378251) (lf 927848736091652124) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 8265006121918684200988) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 630578720997998600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 9003074034455920082956) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1116999922186387510) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 117653516156968) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 14966882372) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424537) (lf 108863999754296) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13028fcc53d0faa478436784c0a3ef0ff422783eaa3eb14c43d3854722de0e828f9c3b90be215fa8f8cc7906ee31a28f7c539042a1eb42a8436f87260dba8f6c2150aa1338e671832d062e2f92671cbf90636338a8f5cb0515ae0c5458a51e9803a009404251e7a3be47828f2c0210109478e15d803104b606541b851e180b208fa8efc5b30b5e1e4a152c22305494776390836ea2c31eac8b051db8f5e0ea28ecc59f009a17148ebc07923ab236c3efc8bb0fbd474e11285ab047547461c88213075144a606a838d0c3e1e8c8bc8643106344a441851cf81aa09e21b8c39306e147361c9872106e1440e0c681bc9ef317c405382689ed31e5434387409ecf18cc317857e9eb7128c2684f598442023412c4eff87fa11541f54cc5998a05940b08efe998b3cd40af8f04997f32fc6628f5908563de2662ccbf198a10a47ad4f538b0e0f12662c42f197f3da47b384351ea52bfe8818aff198a32ec1988cbe998b0c5c18f8cc495ff440c57f8af506322bda8e5c7810eee1c2a8e4c7970e81471e0a584bea1ab10c421690d4a38b00f41e351c383b2078c0b951c18442025412c43c78b160f1a438c8bb10e105e60ec81e302f11fee45d87faa37f08a40a38119047e15bc15b51bd90e61ff642c87fca37715b42b7872c8fab16d43ea482d8f0e1e0c3c08237061207ac144481d87221eec10d83a88fdf1ebc3ad46bd840a1e8c298861f071e03541aa88bd11862474477880d1062246c3f788ed237209e407d80fd0c82190c12885a10096023401a85db0b060964417882d117623f43e588cf103a004c2b0823302821af40eb877502fa1c3c1b851b98c3e0e3c06a8276a36f1e6c1cf51b58a621e8c2a451b38cc6043c09882a5236320e43fa51afa3161ea43c951ad876e14fc29e83eaa3571be43808792a353058409851a7851202840778422a34b025412b4839921620e28d1cc830bfa32b2815cffd04863f3a0bdd0290b1240aa0bbc17703b605ea8d0c12109150bae1c682eaa2d70e248b5519f876e017c07783ea847b089403282830479467604e8420a337063c0c58420a33314f430a8031031207ca8cbc91d1061465629885490352464e45f91919226200a8c7c6b922d14636894888ca3171c7438d857e819b140c64040c98192005c0665189844a08f28c3c09d08451f5611287d4a30b17b4211841f00521c8c2bf51838b221bfc2ea5181839e03ea8bfc71f0a461d6a617ca87051630ba8bec18309bd45ee30f8642a2f3187c1168278a2ef027421251758e46121c27b51738b1e179430751718a62081c8b5854922df218c462c8c7118945b61c6831522d7081c1d15169871a08b430f827903a20bb28b3c14904260cec0bc51658e32061c1af516387261ca48b0c6250f25457e29c85270aa1457629d83930e561e4a8adc5cb0e0545663508758838319e409082b6837f06fc0ec81c0a29315848a48602a2af0cb418d8cdca2ab168c02983d88fb324343ec5153808204140625151820e031a8a7c0f3052d1c3639087928e131c343bc8708a29b1eac3aa514b8f8221a21dfc3ad077d452646f890b119544fe020913ea28f0eb41e35145841205d28a1c10310410f0e1e18603228321b4470c8fd11c144fe08180c6a2771cdc3474829a27620a23e4c7c911f21a3a89ec6d302aa0c12440c8812277242c43451398b1a00fc1e351378cee1cac15c5135822204ca899c6d302aa12fa898c1fb03ae151c406891d11791fe647287f8901f075c4578913101d44ae37a86fb0f253e0e40088c7120d23fe421891d11fd21de38f84f69043026c06147c587721f12302c5ab05ea018411f46018c0a155430047c58be2029c211475f8e520db2004c09b04f6099a003c0cf01e6001c8958821006e00cc06680c7013a00247cb8dd507da195c308860f0a56178422c846f0f5a083c2a84009806e165c7cb400781aa035c079912b0ebe208401b8033018e026c7c183ed1f1a002443b87c51056001a897c53f0c6a11623afc03710420fdc7ca475d8eba1ddc3af4821807200dc7c547d18fa22082896c81f10fb22ec43e512b806a00dc77e5129923a239a43ac90b11011f063e08874a24f242c4144883a23e220a003c0070006176c12b5125829607ca44ec7c91139002600480012247167c1eb51218b8a23663e288d8907b1f2441e511f8f8a21da3e6c7cd105d447601c80351e220fdc78e511b8c064466440890b11bd22263cb86429037243440d47cd8f9a222240cc90b103120ee41d911791fa20b288ac5a10b89444e100853100e61524888c0ff221f230c886c8ef0fdd18560a781530061184630a85650c21442e0a8814d006144260a381450061441e38f818f09ed441606a80fc8fab019411f43a187120e823e9c61f0f4614cc06a82050a9222f446187d50fa622b43f788ed09be03ec2198640a207440c882832b06262c02882d10319c60c4458a5103864a0c341918b04a203076c0f181bca1ff43fc842842d211143fe2188437210543f65918d3d098e34c287dc18b031e109287cd0f9211610e484150f9886610b484350f78872425287ad0f51e9a10dc85d50f5887210d47a442c3a1ea43dc161901aa1eb43d416682bf1ff10b0e1618fe6a1ef3fec87ad009058e3f92879c05d00c207ca1e0c3ad078143c68788f73086e43aa878c439086a3dba877c207073d) (ReplayFast.packedGroup 6 0x21ba917c897245d496e38884dca4b323642e092578c720a6a92ac74324a723e445f5251a486493e88780fca49b49241d0524b873e492643188c50a91491e4388814a477015402b81f2a4531f2c40a52118b1e17528c0d181035944468889242a417075c46a520581f619043f9c7f311e547e602080c323ef007c04251e78b1a48a28f1c20902e5473e1ee84c0a38b1c4448251bf81ae03f28dbc1550da644cc241830902420ae28d9c7992353143c2a3485790ae23228d3c1210cf20ae28d2c8f90e8946563a085890e851af61c986bca31f08a48f14287872e0a1a8c2c3b923ed44c6298913087870eb41e147d389fe1f4a8bec225247545c611291f8a2db08948f35161844646ca8adc1fb232945661dc91a6a2470c748c750ef806e46a286ac38922e13d4e29c92109d1314ec9054ce3872e4812493c43321a9249621c91c4924700e47a949218e3a458248ec38f239d244e7448ce2922305248df490d871246da1e3c3ad078d242e2ef91a4920b14cc8be48fd875e448a477c7a722d9231e1dc918491771b148ad48b38f524562004c22700110e8e1c483a284ef0e3c13b42558442095212cc22104b1095e1108256882f0ec420b45498a6215221e9c3af07a50f661d783d885db0e341764233843e08ca118c21f046109e61c7827888270ec420942e9871a0ba213ac38f04e9094e1108252854f088c1534867871243ba1cfc389073d0e761c4839c87370e241cd447d876611f21eac3af07a90f5e1d783d687b70ebc1ed4479876611e223dc3b308f5136e29984da89bf14cc26f444b8a6e112a26cc53309b12046433881090cb219c432485790ce215a426c86710991fce43387f283af231c0eb4809918e2022449c8c71125216646388b28fe3231c3f84801918e2002009c85900251fa642c87e88fc321643f0483f90b220fa3e5c8bb0f9523b647788ec912323bc448483591de20d2412c8ef1049210648288409147241445148f992262442457c913115d222e489888a90a3244c42848d1923a23423e7c91d0f9d22b648e88ac91432474450488d923a2232427c91d109d210e48e884291cb239447c48b991ca22e2455c8e51155221647e88848fcf23f43f348a9921a22a2465c90b11951efe48587be912f242c44b477592461dd248fc9270ee9246e48f877491ab24943ba48d392421dd2468c91b0ee915864688560919f233c2b048cd919a1582465c8cb0ac1205e46a8560902b234c2b041d7902a075a409c81303ad204640b81d6901b20440eb47cf901a075a009c7cf00251f2e3e580128f8f1f1c00947c38f86004a3dfc7bf0025200e0fd85310a9222fc4898803030206ac48887130e8222f448e884f05920d7e1c5835e86c30e2c1b044dd8a661372256c535095912c629a84b0895f14d425744498a6e1122223c537088d113629b844c88230ec4208441587621052207c3b1081d11fe1d9847e8a8f14c42a345438a62150a2a2c5310a89488e1139222a43b14ec90e5213840e484a903c393240d21de29d8876a3b70e448ed51ed8a7247b28f0c22523c1471e29e91c6a3e7089c8f951dd87264772922c34123a1490e10291b4a2d71e9c8b551c18bbe47028cdc3b9233546761dc919ca34319e48d05177877245da89cc3ad2271457e107915ea26f08a489b5165871645928c3c3b9230d45561d79154a2eb14ec8ba475f87261d7a883c523220d0a261cb828888b314fc22c4263844e098a133c22704cd0996113826489e714ec27944278772109a210c3b90841107e1dc841e86070e541814307872a0c1a184c39506110dce1c9837286db0e4c1b6436b87260daa11fc225047d08ee112823a848308941204269844e09a2159c22905650ade11482b689170eec2454239844a08e2261c53d0985130629e84c0897f14f425f4301872a0c02182c39506090aee11482ba856b08a415a42b984520ae2135c22704d50fae1db83ea88470ee421144258772109225dc53d097512f629e84bc87530e441d445518a72154227dc53b09f513de29d84f689eb14ec27a44f98a7613e287dc3b921f548661db9218a42b0cfc90a4f79844e3de2899c53d2265070611481c0a27b0e5489e4605844a1812920c5910d6548fe0b4923d91821ffe48287fea4771f5411f85ab07f908f62da823ca47300fc1e25237826646f68de83c4a46b04448f552338b221754918c56f0d6548be47a868c9047241441151f9829647e40b948a5918e2292423c905108d48b602e81f2a45706340db52298d1a0f14913c87111f5489608791eaa44709f404f8266a4431fec47d521f8c0e18242bf521d832e21da90dc05900ca0ff2143c793050e07ca90cc0650b6a0faa90bc2290e421c6c15d40eb81d6039c01843c5875a0f1290ac3950d92052418252138a621e9c2a352118a4a1542907c14b23f548360c081aaa417065c06f81f2a41307ec46481ab1017219c40551f5840e47d2903c72106d9481612e836c8a9714c42a552038c4e18942bf4e99872a05241804e8f9182240e48289029d133a247478ad106322b3a747c331063e2f7a744c333063a0cbc5804e819d123a3c0d281a71d013a3e74c81a11d1d48062d585d49d133a5c74481a31dd13dae21584391ed547fe3bc87810ea947ae1d6803f026246f41e24ce399c647aa8fec3bb076a126a8f8d1f116c547ee29e86cf07c6)) (q (ReplayFast.packedGroup 6 0x4ff604a85df08294fee32986108d1b1b7c34653f986fe317a9fbc1210cf20aea9f8c393072e4fc296bc393072e4b5a9fac66f05694fce04680ba9eb3176c7ac53f18136098a9f7c59f27db01341ec53eb8cce045c23e53e982c604c29f3c39707224f96149846b05294f8e9ee834aa7c3198c34653dfa7be0c5418d8af6a7bf2b3418b8bd2a7bb1dfc3c68702a7b70d140ba53d9872a0e5c9ebc05904714f5630f8640a75b13249d653d3870624329e8c38b0e2623429e7c37902861b0414f830d05d62434421885aa56b1e9410192b48ce719dc33947438e261d0a9e6c215029615443bc84c0a67316e499c83fca5eb037497a53cb913a15829e4c14b02e54d1e9a3873ca693231442c85490386137a96ec5010e221e640fd92dd070e4d229adc20501ae4d6c2a553c784024f160b487ff278723042a553c183321cac27b53bf8f521a84383534b8f324d2a9dec7b30e0d4eee06f80e1006149ce29387b324e54a3694683a2a77306041afc71306bd4ede3688308a76b1e642808548a767081498953b1840a152a9d7c6c102860bb29d6c13f0d6e12b29d5c29d0cfa0b72929d2530e894ea646088c3120623b4378876f0c754e9e42688c8a74b187432053a3a34632a29c8c31f27214e8618f813d0d720bb2847c5bf211d4e7e0d281a71e09071635b9395120e2314452854b038a12b29ced39d194e140c5b2539d8a02143c5ae526f8b7e49ba9cdc15509854b3e10092cea7331c4492a5397840205aa9cac6b70dd94e4e09e813f18a94e4609e9380a1cb06240db50c9997e249c864843921c94e3e26590fca71b047c08d81f2a71712242965389a1c63dcc21690d2a70f17f4659538595e617f45775383890212ea878d0f121a14e063cf820109964b3a9bfc1ff07061e6c191839ea6fb1e6c388850525a94dee1c9818d03e54de60c68370a683050c9a05289840e4a22957c719255d4dde0c691dca6eb07dc3cb80b7262146060fb87f1101246029b8c0b726e14dce06b937183ee4b749b7d10f01f54db60a186c103ae212c1755305a60a03ea9b5c2050a6203f43f5910d0f9e230c0ad854aa6d301040615367890212fa9aed35d03260aca9b2c04b04654d760e0935d05694d8e09481f503554d860fd92dca6bf1c443a14ba9a6be2ea42888d3ca6bf143c2858b90a26f0ae489b867909ed4d7633b84f6a6b7112c9acc89111854d5e09f81d6a6ab0a7c8b251c9a4a647229a9c8f10c814d464279164a69f0554260534d829613029a5c5472693494c3a0491f909a247a92ac79924a94d1e9298548a68b06340dd534383a203f29a0c6c105d54cfe45e8548a66b4cd40b5533d9022225299dc1430d82482a99cc06901f94cde95881aca66b1ffc40648038a1e200a999c14b239d4cc62409132a65f06141af532d8fd221ca995c7cb105d4ca646c886aa64f48ec042532586e2037412892f2a64721640c1871103ae129c26e5321829205d210cc7ad04314c7e45188c0a5c74b8c22552e18a92443c970531d915e22fa98dc209036d4c66946916aa62f07f403980fca62b0e840d6880910c54c4e06b80faa62317f4972530f914222f42a551998182466241ec13b02720a9441e87c686c306041b0530d8c3e45e44188640a61706240c5803086c30dfc1b05309827a05aa983c18f03790bee0f982fb05114c168868812a60722bc44753018412470c0db52ff831206ea0b6c54b247a05b297ec88107891f4e0c387190fa54bee3bc87810eb54be63658792a5ef100497ac623089519ce3398792a5e7188c13b50fba1f61162978c86325df23142a552ed8e520dc2975c48109ee1e0425f52e98e3e146c3ad52918f5a4a42973c7ad1ea54b9606a861f24094a8e1c292a2a5c749a407d462186fe1882970c0d501f54b7e3c48288a5bb143c96dc7990a914b6646188ed221a22f48cb80d50c3e45ec48e824701f94afe1c292be86c31c4c1b052d78bce0992892c53d22494b561d0874325a723e442e47e591b21f92926c20724994b4693a8640a59f152c91e816aa59b1ffc3f652cb839e4ad2964d10f0a954b1e8cb87eaa58b1c6420084dea587442c18352c181ba113295fc1f90a1e493295ec72b09f54aee46181cf2573443407d48df8d82050c25746218e2606041c5850f0f3207ec29888bd117e213c8c888f906c20d7c0d581ad0e861d048ca808d0bb6198c08780b70bfe237c89388391196095c15286bf0c42234295bc14906094a0630e9280a56b0e8494680faa56749dc32052998bfa1e5c28881830e2210043a1929909bd4ac64058918a4bf06b492f80faa55f061c26f52ad83ba07ac0b952ab82920c1a954c0592311495692a8548a54f16ac8c452a5827e05aa951c79b07414a860c784f8a53f1874225529d8306142494dc71109bd4a6642c8916a52f08240dc464583321cac27c463f8c8a1d9431f529583f61522949c1f9251d4a4610d8f52a51f1e941d0528d8fe2218a945c52924e54a263d383a0a50f1524942c8c5106d49363d3924ca50705dc0a4834aa503035c225527fa21a03f293ec8ed0c8549ee04e80caa32706b48c98548a4f31c7c27c527790ca23ca10cc2191ea549d6935854aa4e7083c2a852719002218a937c61d0c8549b62a4926b918a23c2934c88d0fd5499e3118278a4cb16ac8f0526381fa49863f98642a4bf4434403525d913a) (q (ReplayFast.packedGroup 6 0xfe40b98c111b31296624884930db63754a6f84a307f207bc29c853d03c214ec0b98a591b2a30460b08b1b165a13fc5974a598a7214f429d84d51aba34ac596850b282e358c35094e28db73754a6f81ef0a7a078429d853f1cd2396c25183f902e6367c0b08b1b165a1004593404f809e3752268c89708f9013e0278e0e80a30b5415b404f982254640348dff29da161c01f83c510de22ac43987fd10d21f04084804f09460144705819d091e546c01393692a290146096810d2a36382a027d4ed29de14f429d83d909a2133c0068051009e1b9436d86e7025a07ec52c8a978a1a140c6954a5983de14f40f090d50a9223044618847221a0bb407e8a59152e2a64a8ec33b02e9546e29e853b29ef19b42454c119be6546429e853b02b23044336848b00324e3e02c94929823383ca8c8dff0b0e00fc1e2886b11b253bc60884c90b8218e429c853f29ed3046a8d81591be6546402c8dff29da161c01f83c510de22ac43487c129de14e429e853b0a7e0f4c9c78d5d099a30446b2846b1a5a021420080170842381a608c5390a7a16fc608538f8b0e00fc1e2886b11b2057443487c129de0f4c1ec804f001a132c2e0861d0f46152445e888d089618e424b88970a7a14eca8e8105271e34ac23d842d1b814e3e29c81e103d214ec200938f0d4253a2a8ec5390a7e11baa8dc4fd092d5466a7683cd0b720ff2a8bc66f0d6554566d581a31c25535e02094d6aa2737d41628dfaa9af0164a6b551189221c0a99fc7cf267d543e00083c4a7974f2c23e54ab82c252aaa76c53d0a7e53b28a1c04122854fa608893e8aa1b122c24d550b85de0adc0109464aa13007c065550790321f5aa77c53d0a7e53baa82c09b04cd540ea808daaa8f71f04a3d4cd78fc221fa57dcafb19ae2bf257dc4c509962beaa80c5390a7e195ca7d54ff8e5e1842a7ec09b22a153ee083846ea2230814888527182d249c41cf4821820e2082a7cc4ff1ae9205e08b8667102d17de2fb85c0a65b451c99680baa9c3538443554f7821211baa7ac5a10096091c11854f38b0e0f12a78c5e704d153be2d0859f29db37cc90c8e02a9d7081c3d383a322de484a23bc7bf08ee232aa74c1b70a59539e5c885031a794cf699e844a87a311d41e887bea9cb035c10292c9a59203f2a71c53d0a7614fc6b08d4b080234c2a70c8d90b81479600c91e4a7e74fcc99683c6a9bf14ec29f919ca9bb240c46954db8f82225c23e847b0ab610041e954d989fa07840f481baa9af041404254d580a6168c1eb54d38996352a9c7c1590a7214f49c747c7913a1f1aa68c2010f3e151ca67ce8f0de14e3e9c78d2ca82f14e429e853b0992505aa66c13f0402131c3cc923f0a8d532e21583bea843158ca1054c9999a2dac2818ccaa98f14f429d853f0842107c01394c58aea122aa61c33b0751530629d853f014e17c421354bf8cde0ae2a5ec44d0eca1522a5dc0d901b61efaa5cc6570c1952de969873ea96b14f429d91a0a9670fb424b54b18a062c72a55cac529562b0aa57c7850efa52b63578758a95713fc55f48e391c621c41df54a981ba4bcaa53d1a1093952960fd949b0a91528e26788a910d552860f781e102e5527e3d2861d040649f693e83a2a93b1e8c921949ba4d6190aa4cc7a5073949f693e8860a92f081c3d387110a020e0c9e99495a5a61d02a49c1090109335e2648cd6a3430eec8d054918a7614fca47c5e5083d4a2e3d6928aa5971444965531581060a6a965c0b703ee1e5c1c292cb26295236395819906e1522e2a983c4a5ab1e6c38892d4a913132c28586ed1d1e151aa43c7b10e151c363d5870ca363043c33182c9026246c4153548580a608c2a41c5ab28c9520632b8610a8ff3a7c1648e94a8fb15d4134547b801a0f62a3cd41108f151de36f84cca8eb1c7c27954738bce184aa38c5e70c1d51be32b860ea8db1794211546b8d1217f42e054698ada4622a33c5f10849104e04785d9082544ee2cf804d07ad23ee168913b034223ec3fd9134a8cb0bbc11f54638e421d5aa30c5a126c9517e2cf85c49037206c3e144138866104aa2ec2ef056d516e21c9146a8b31ab43ab539b8da64e6aa2bc01f0845446e04785d90866446c20954558f4e1522a29c1f92629514608380c8a89f10ac2ec8602a89b30ec61e8377169d512e0b08078a893003c153544786f230f2484c865121151161ca8391069120fe2ab83c4902f0a9c41f8816a8871e84376890910ca0e8aa20c7a1074550fe1c28c6aa87b10d41e3543b889e02742708420a87300640139150a86f006401380c6a86b007c06354338032009c06254318a6a11f289dc661227550be2fe9204a85b00640138107018950ae03b91d50b8550a62cf85c2a84f0444098481590fa2052a12c7c1284721a41e247c98f9221ea414c829228d50862b68612901b211c406541f8ac615b430753dfa7be2f3aa0ec04d00f1506e2ba86b2a8330e4c1ca83970472008415d856f04754bbe87e8d2d271e2c6a87ec4a121fa13142648b1ea4434bbc42550ef821e0b24346922121dd505e2658d5c8d1b1614164868ca82b0f642ad847ca82711f4a08c89d10f5502e3bf83950f1a0e44a05540f8b0a1b7c8ec540d8a6e03740eb540b86a20d2435487028d1b198c34654098ba61c0aa03c5e522ed501600f80c4a807059403c54018b3e0f4a9ffc4e122ed) (ReplayFast.packedGroup 6 0x576e1648ff0abb30fac0318308abaf1c640c384dcabab05847c055d38c2a1302379c483238d1bbe37987630ddd574624184baab9f120c8995249840e1e9c285924906424f4aae4c7992b91573607881f2ab9707ec530524b840e0e0492555c98a16150aae3c43b1ead571604f8266ab874b1498192f6ab831c440c18741256206aaaa5c3312a9556fe3cc92ceab7b56f4198832515b956f6571832b187956ee1c28b5eab731e9c0ff850b24924dfa950c523254156de3cf854aab37009c01080f0a47f48fc2a253c582520cac265879f2b364f12adac155061156ce0a184acab631dec3c48702a41348242a455af867a1c12ad6c20103fa29caad5c79f184156a67ca904f05923fd2ad3c38d0d82247c9d755a583b213da433c50f070a219aad1c52b0eb1568609e831f02d602f2a9bc79d2a6d567e09e92ceab3b0aa48ee559b839a456aaccc2a923ba565e0f18308a98304f4a6047c38fb21f0a925c50d249556563d3924aab1b1e7cac655938d6e12ba480c8f912015636100958cab231e8c2a5558f8f46150aac6d3a109964882ac5c6b9063e1bc2ac4c3c90d62166a8d2c11d03e53e0e8d2885c82d73e0c0b54efba1f23cec798842b1e653bd677d8ef508663a421e3c42b078d561e088847cab0b132c3cf816b1f061bb2ac1c155060d558688780f6a90b168ca4250e7aac255727bdd0e71ef610b486b558183f20e14486557f915e217299bc183266e4d7a0d8c12902cd06be0d781c3036151663c1877b28b155f60e681aa90071e644015329a6520efaabdc061047d55e68d38308a06f40a478f842d206d55de6a084c51a5d55d60cc8372817302e481b90290852412a032c065231155660309558a8ff51fc75a55738d0e4e52ab8c20109961ae409e879f0a9623043ff8847120653040b482c90dd955be3ca86870dd955b62658ca8aad71ae409e920aaad31e7c10084cb0a95501600a9404aacf0c8c5dd556595da1314574556386562ed2ab0c4cb09923262aafcf8105923f22aaecaf11956131c64e555b903e21f48aa555985ea08faaabc4330895555626492a4aa8b081caa2555390be211c9d75551806e3a92aa5c1ff2a95553e18f8333176d553662685fd187d552e2659544aa932edc5e4831f1595551e29580c890cf484c8b78866aa8b1e9c9788866aa87149c237554189aa310aa9fd38d0915533ea67854aaa7b132c5af553b978a2b2c2638bc0817b1ae437840b981724094217901e817310ac21a9032800702f400180b8aa733a3c2a5518f80c6463aa9bc63b0de2240c4755535918623b431d5533aa660e0c1ba8c6aaa67317c1be8c7aaa632eec5e58379177154be7a1842b1e7d54b6a96901f08663c42a96c43908563c527a6c42d1e9954ae04d80c6a1d33224630837918d9436e36f91f09eff436c874842d1efd54a601c804b29ea541c03b55278082031aa92c20b036d548e09f92ceaa432f2c59983851775547e00f8266a7b3028c13348178766205a9b6c53526d905b6100816c838b13140e243c38b160f0a47dc58911f54e66280939890070df4401516da7b245b28b0c2c922c145661cb9158a997162ca65522d8b4a48b2739c11d1ce525860fd89609ca7081472947e38a061f8a26ac4c509a9546e2c392388e1b0e4c386544f8b16513aa06c38f28194bde06e92f6a58b061c9625179871e45e2a30c24728c14ee61bf93b8a54707e49514ce38e52338a492c3ad1249248e1d689229217088448548678f4e219a922c7af2489441e29d9106a4f7010c93d5519811a176c12b55158b1a0f12a71c4e108494d3e369934ea9bf16942d38792a82f1484a0b54c18d720baaa55c54926b21132a0bc481261d494e3d185fd24a64d82987c18f09ed48b62f0858f0afd017e02f81f2a1fb035c22450d59f260b147f85095a3be08fc0a3922c9ce707a40f38e698ce60ae2524c1ff02d12586281854692bf257c4b0857e8db7131436d4a399472131c5244e659cca10d421590aa9ccb426c217909485a70a7c1694e5b8c5a15fa729c0d526de490a714c7a721a9372e06b861d0899367e10d87bb0aa1366605284e90849358e04d826899af1ea43814c1189fe490a5cdc20d07512e26354870896371874a4e47e383061f8a560c1fb0355296610293b48fc707ec0d646db8f3e4e52152c663054913563cf8201261e4eb21e8c2c91be9013ea7683af03c207a429d853f009e124436d8a591b8e39946ea803b092606e473981a3163e135472b94c10842524471480871cf2088421d80bb17162e1c1e887e289ab13542188b8a94b3013c2488a591582124c7344ac1a9da128ca7794ed009e1b6c52c81ef0a7a07840f484931baa06e458d8b8907f205cc6cf816115812c6e6ea81ef0a7a07841fc81731b3e058458d4b899b9600ec05b8b8907f2367a5c4c04d02c20f6466b8074965f05845974a59a9da1b6c29c853d03c207a429d84fd14b2128c0dc8b1f152e34b42838d5c952f14f429d8a96963f14e429e853b17122e6c27f8b9c94b313f436d804f092207840f48dc11baa06e40d181ef0a72078429d83f902e652ac6cc46db809e0fe402784911c1e53b424986db14b230446ea81ef0a72078429d81731b3205846b18b1d21fa2c7c35085011649358e02794ed0922124c7078a590db6537c729842f2a0239ba608cdd503de14e429e81e10a76)))) (q (q (ReplayFast.packedGroup 6 0x17a420f566198da59845ab56b582de07ca2d2c5a50c6d5ace1ee934ead0b0164b4256b183c613da5f6c10917d95abe78881a11f155a86b508f0e97db193c5f656ad978a5aae56596a989962f22a9bc6b90b7e54dab53c1f92a695a9674081a72d3533b60d08f9499c3338418a832f19d93f5e7eb8eae8b5f16bc11d5277a4ee59b2b2ec4c71a195926b248d18a4db1e8c9368640aa6b5974b364e918f4654d42a44e859d22091474256a395a62fc418b8be0ad272eec5e48319176d59ee6028bf106322f82a2ccbbb15960cc45e44fe3a00e3acc1218fda97db2fb4a2c8fe2878710e41e15667977638a45e255f597e238a460155a3ad263acaaccc5ad08aa18daa94c5bf2b1d48fe100923ea4ef49dcb33528facba4a3a670cd19063a33825f1cbf517c60c6460e54f9840e07ec59d518fac66396a7f1c6af2be92fb672d86ad05be1e0c72d86ad08be58cc7f1810b0b2e163c1fe828b01c609b42b4856708d2041c079804505ba53e48c795a317d9463e0b98337231d2fb672d86ad06161e0c3bd875909fa1e242c78cd70b2e17d430b963506a25664b3d952923e22fb4509879d0b7e18f447888f3118a21942a4966d18e92fb65f684cb1c522b42a94cea3202e3f34a94900aacf75a8cb3d967cacbb49dcb2e4a13942631dab50d00b085a403ab3dd6a12cf5487690e946cad472eeca758bc4ad4359acb2fd65f18e95a7e10b91daad3b165c72d569b9e3a091c7844fd7a092091c7eb4fe38b5e3f8c141821705295a2eb458350ad332ffc2638ad2ad2f2b4c602833117e15a5681a82471fa55a4e7ed824720995a46025804d1fa15a3e197831d189d5a3616f968b85de0b72b44c4930eb53f667ec8eb11d3609147504fd9ad1209241218fd8ad133f2c1239004ad0f162c2c3904cad0b16bc8c456838b5e0a0c8c45529848e54a2b40d0271f9e091c752567f8cc21a3ab3ecea3202e091c7e642338b7e08ca34dc7830ef61d5ca2c869b24052fb65fa8b4506ee2fb2b3dcc771c5232a2016c02d0452481c0cd4fe385060a5411d833523b53f1e7f182471f8d59e67c9815f200159de01f91e6acb3162c0bd5635acb258d2b3ac7830ef61d6ab39c7a329354d669ac92f4ace3321c2658ae4a5a31e8c10092d0ac7307fc198966cac6b58e4b1a566186ee3182119c7a104660e8a509d66116c1255e4ab8a129583060c2818ac0acdf27e45148985143a283451f86b90a0e57c2b36c7a50745592668584c91621255eb24833112ad568e3c1877b2b45563eac7964fa4d618fa978d2f122d509d6176964f04e959ae3d192d0acd3081c3d3854b22de4a22b2fd65f16bd599e3d2863c9f5705847d556658d461c12b31c6a30e0d59861bb8c66acbf0ddc6325605a40e58148ee565d8f4a1902695c50d1a55596e1db83b507f95966b1c81ff03f22b125bbd65906f20e145bb565999ee0ddc5d556118242126a67cc7110306142426e4857a6c2215c1b04b79a6ce14b2509ca1312d921064208379070a2de2420cbb106ee33e2377c3830dde5842169c84105a5595e28585488db71e7c26295390db5464e0f181eb01524422865c5e908a2107a864c51f0ea93e0e1028f82997f14445514927997e4324493843b086e432a7c1c0b70a1a464a377c5111f0508ce48486ee80a7014c119416b827e05ac9ca5655816e141c7a451a98f2a132c8d456538a32367ab28c1db0aa1591e3d09646ac9f20d442452b1870e4ac2530c1ff03ea2982b26c2070a95492e3d3924aaac355842a454cf8f3e1adc26294ceac470aa4b11836eac970f84033564992ae0c644a856478f2a346a509ca13062e27faa7cc7910f1e04648d250a9a15253e21cfc7a1073d33c65bf8cf106fe346ab22c50319fd53e65d48d78a1532ea46a28ba929f142667a390a9085a4262b21c13d05d159062168fbca73317f49cc563f8cde0ada070c0e100cd58f601083eaac77121425f4ba58a1a13fc5d24ceb8d6e1ae46755639840e07ec1008abcac6f14b424684faac67158cb1955d3abca574ab1acb1103ea2dfab10c66f2c413bfe77f85ad07f958ce2b28636ac6314442848d32ac5f17a4211562d8132025c0f9562b8bd6099ab14c29f2681589e05181f2ac4b0aa48ee962383c60c12a84c0152a115886af1849aac3f07941b9561d8f2a132c2858546ac3704dc18452b18e2214240c192b0ac33015c0ab49f18a1a456a4abc957063e27c2b0bc933063e24a2b0ac22d275d584e3bd8789281158460fc8381073d583e06a8c2cac1b15bc2ba8636abe314dc96287192be1582e6378c6d080231ca958c1ab25623da2b04c3231895568e35795a2ac0f581c5a783771875581e1c0837516a54f661b693d906dd58160ca8266aafb1e64094850f2af9580e0f18876ac0312ec24883fc902f088c40b523da47a151aaffc471275957f61ee84baabf714049a555f9844a08a418155f79d1e1bbaafac7830ef6396c3ab557d83ea151c46088bf0ffe4644abe8168abe74f44389837f121e1d02af8c8af123557be2d285d49cb7178430746318c62396aaf6c2af06dd57ae5b0838519613d368578f4d213d49c61919270abd30e1c5aa527183fe04a41c092708cf7121c33d55e7a6b2111aaf2c3bb076e12eaaf1c229077619e42bf494b928e252c2bf55e1939a27442bf49c1937e27042bf55df863202f2aeec2d1208d) (q (ReplayFast.packedGroup 6 0x3fc421284230946134c2219751aea211eabd7d7af11315ede7f897b5807605847f58fef009a128c9f7811110fe5ece3fe87e1025a02dc03a57b187da41a2bd7d11f07a55c163649704a233446498f480d827a2034a604745870e1a1c3a2529386ee4a4a0d6c18106fe06b299bc509266d47463da91d0a63b07ec28191b5263a1372984c31726110a9624981ba845f20e410f8663021e232c3df822f05494be629e92f8af5b19cc15d542f8f2e50baa71c49f29c6126abd5c28123115ea625c83eaa8d3082c0dd40ff84f651a400440f981f2071c07f57a7871a04f440841df83be07b40b957a583c60dbaa29c79b03061424a2952b581ae4ad2bd1c4ff08025e862a4931d09bd5e7e12182470de157b639295ecaf3b1c843f7551f847608e42b6951eaf370374986484d909a23cab27d64f24855d8e3da9762af33063c29181baac4f098c04f9626af2f0cbc8b55795866a560abc9c7830f1e1deca6f9182af230cf4364870aaf1f187c4adc7a329365be24acc95b12b200c2591d78f2c122c8abc7c32506622be2bc6c5e508495e2e2c585870b1a43b2305c58f2f12182a9c3d387195d5e262b685650ba95e1e2b9856b0ba95e162bb85690c155b7e11396deaf0744cc3ea57818b7e18eabbfd34f00ca560a8d2c395029a4694bbec6c90609206e98581b68463206c118577b8076068405d5779889e108a52dc1ff0406296ab89c4cb0f3e5c4a739c149072a1e4c9558309066e0d9c73957598d465d62bbbc5db0c055dd629c853f29f55dce25193ee90a7196c8c142d385a6214a9a5c50f03f64d2a8b7d6f922de59b2bb8c18f041e14740dd576f81aa4c12bb6c6c709755dae35286950afd065e1cb86330f25064e0cb8192ae730104b9c57698142108abb3c14b23c50e7e3a092d3073d5d962ca860aaec70cf45cd5761866a2072bafc1990e560dba8e8c34723a15d7636391ce92132424375574b87721654ba54193832600c2badc34502ed5d663d483450e0d107624095d1270612f43c086cf03c618542bf841d09f55baeb75857eaeaf079427d52bd83324af2baac7230e4e15faba9c4811a655d46a0883d4ae7b1634b9e574f8bfa38faba6c27b00c95d2e2f2857eae9312046914411807a104444091468c97192c3c945df8a6e14cc04a85df082d5d1e29b85330a6a14c46ae83dd1a9922de20788b72e6d5d163d89702ae87027489f54778a6a14c4a3b5741813a031a208c5370a661042b9fc26d052d497692e83c4ae7b0f1492e973b8cc214cc29a8478ae6f14cc2989736ae73027401857378e6a144ab9ac89d2e515cce29a853102c2133cb948897114d5cc6a089728ae5f22ac43d440f8a6e14cc2ec840ea80314dc29a9400ae5b22ac2674411811e1042b95c03f07824974b94451583461452b94c5330a6a044423d5727882222de43a88b6ab2b1f049f74185809a0f52049d127012609640c287bea63f176420a44afab224c7c25754678f6647b2959c0dd256543ce1039594900f0e5436487928b9b029ca3345c78b9a171c2bf4241803600a406341afa1e6090207bc1fd025202dc0d78805100e1ffc886816703a203dab92c6cf09815c8e1dd848501d55c8633982b49f7b3f147de84291f815c7e33a86710f255c762d5823eae3707d40fb8a56920324047b457198cd619a43c95717a2ee1ca42f88370a4cf037493357158c4608b448e57118f4e5c42b89c863118a4ec2b88c20725e15c3e36286c30afd5c3628e91ecae17179c6b157098f6a0d0c5cd528d84064a32b83c6b709921bc2b82c33f25555c0e3638702ae0313f471456ff8ba6521ab7ec20300e64a3694680fc85430a841755593827e1324ac956f78b965bdab7dc7af06865992b7cc7a327615bde2e8918aadeb1ea43aa56f38f3a4ec446088c3120623b437496f18ede190ab77c33122d55bb677e82c91e155bae0148424add31a4c66b56e78d8e13029f9c43927e55b962d88792adc7470c0dc56e18f661542b6fc22505115b767bc8288a9ef127ca7b8496adb7080c1d052b38c464bd49598278adb34a3407d56d78c3a04d2b6ac66f0575511e61d9447189908ce1978232ada70e0c3cd949526fd5b462f6841ead9f0d045cd56cd8d425b2e295875caaf305549a7913300ca55e2b64c6af0eb95b1e3508cd6ad8b17342e3918aad8705241a952b3912620da027c04f1c2d04d63d292b3073904be09a8005025d5a762c7856d0bc646ac2ea54a58f46529231dc4010c3a1e5c2fe85050e2218ec47888591126137c678c1cf08952ce61bc8b3897d32cec5fd837f17d12dde5bb8cf091f700ec47d46498c925a72b2cc5f52cb1591e3cf964694c307f453054c1863e5302ae8c6cb2ba13d4e10a8f52a583188c960565b80725452950c71f25411bce36586f2ab071b4cac140658b6a019223bc3b308ed4c8e2999322a67b14dc99e54898f2a5222986c38f26190bee1cb82fa907b04f441e4effacb63bfab4bc6af05bd59ee31a8629052959ce1968c6c99bb59ecb398cdd1a0959ce18a832f19cd337618e8cdcaacb59ccac8555da08609147ea50e7aaba439cab24a39ad2e5b0c51c8d04ad870cbc1998b0aad831e7c2a356bfa1a23dbc21690e0ad7b539c69b4a39865a2c8a519ca33147225aa519d6bd12ca132451956bd899613144af56bb89ca066ab5cc57f1296270426389b8ad6f) (ReplayFast.packedGroup 6 0x2164bfc41ab83f2060c0d5491589fa525c8f489151232211c43293412b0228d42938980a3d31c443cd87409fdf15ec2b485770ae2257c5188a3d0e225b4a7d0c3b707763fbc2518fea9f3f0edc1dd8fa109463e7a8e0c1e90f253d9632b829a90771b2418142a7822e0d5c153883b238126ce0c6836a92af04248f445438752255a065c543005644fc1da83b913663d5c06585690aee52e41da83b90a563d92065c3b50776126c4d9802b076a00741dd8497019615a42bb83b507723d5c3a986129eaf4e24bd290c708663d5a7b2d6bf1eca431c2188f568d7b4b6435e57a588565e927b2c429086e3d92bd2c4391ec9598e154830306021e04bd2564d848e3f524eac52b0d65272630f861d136f2764be08a14933b1e043bb8706925f1ea4b314543876e0ed41fe85b90cb627242bd8569005615dc1da8571003a0ee430789b30a865f04be289b70f4a187432188f1118a1fc4449964d138211a4063892f2712080c06b80fb08664a7a2a1c9b30ad215dc30789c90af60ed42b883b9133a187c4ea8469020e270449387a309fa150a4eac99d136615a42bb860f139215ec01583b50ae200741dc80c7125e249c9c4978f2fe2270429289d480a7168c02957ff805600748a857fd8f021d5abfdc4ff2b855fe6482876120c95fde06a97f5840a03eabf9c401111e222c21f536f840a12a69b78548894b235425284a9101e1372be2d7c5051626aabf8c5fd13655f66bec81b6a4c71e7493157efa21a230c2a4524fa49e1522931c0d70c3a16fc93157ed8c3a49b2be2d7c512ee26acbea97c1051a550abf5c2f7047d5fa6102926cafcf40fc2519044afcb084c19d91daafbf0a3423757c593565f14bef57e3876e0eec29a853712ba5f2451257df925e5f7c05b89b2afc304fc26392ceafbf5f044db80d713aa07dc14689c90c3a50bc4d957c593565f5414685252f895f760ec83a8a937211c9d04929a3a224a22a1d49b0a85293ebee8a4b0f46293abeec79d0f3e291abedd5a31fae1cecb3e57d9831a0aeabebc20d23b55f561da83bb092d5f4e3f880fcafa30d0c40e57cf8c3a59aa310d36110061882981d29f26062412be6c0b703595f2e1db83bb2f93052c25e57c78d8e57923a1c37f0e855f16be0846e9ea71eb47a957c3816e4442be0c635076e0ee40778458af7f078c0ed81baa25f03bc897577d841206eab41c2a92ef9054619e86c9072a0c1418181ef02a25a0c3c957bd8ba65d12bddc20d03755ee619f9320af6f17f4936552d84124dea81bd52d206d5ed6199832f162d5ece2ca860e9ff33fe47cc82c71f093fe616282d11ff142b621690acaf631d443a58792a8db113ca3657af8a5a249abc8c33b1d31407e0fd850324113c5678a803d203d2f7e191831117bd5e0e2f085e30f255de6265813d063e4e5aae6d62d2b995cb62f294e30b2a5d2c34c8612ad0f1d1c3a5849eace31d343a8849eacbb1b249df563b8d4e166aa0dd6711905345e2b2941a96272c4cb2e8d16ab9f04848995069829e41a2adbc6c72c7556d63c4877b0e1540a6b4390290b06409aab6c6930d3e15faa5ed0430dc2411aa3cc7b52f2151aeab68aeea8c7121424d5449829e12faa01c6c70da60d3a9e5c7af28c54c7613382630bde0dba8dec5b10d8e0faa83dc4e10a5941e67ca82c51fe941de1db83e32b9e15fa83acd01098a33f2072c03f228d037e07280df084541c680286df201141be0aa83eaa0db0d5ca248258a0d7052c834c6c7097d419e0c1931ca0cb07ec28185489fe7035ca5e4fedaed65c0a7d4c2052b6d3e9e0a4957a9f4b46f40974fa38da656d276cc72906e53b360258ecc9dab5e0c90c4ed1a8f24fba767c45d05353b361219402802310e40088fe89d97029c2f882669d7f5cb443d48d98142114c21045f789ce5b42008c3f71d963afc21d8fa71f4a3e8c2c185f71f4200442498fa88bef3afc21d848d1f490046251859f075e1b7c33088d9002200341ec887b0f82447c47288d7119a17dc3444ecb9d7e0fb47cf4ebf9d7e3b2c1fb83ed20d53b2e21d8ebf1d9a11c41fc83ed1d965ed48334ecd9d9e1234bd848d98cc2167c2c484a30dbe11f444c889711b223d4a354ebf9d9a162483c848d075e3afc2198fef1fe23fb408886610946029c23e8fdf113a0fdc11085db0ac2167c7fa4ecda0f21234249907b20ee157c1fc8ed89d7f10ec75f848d1fe53afe7668ebf1d9f0fb48324ebf9d9a3afc1e683f72f6e41d2766cff11d7e10ec7668ece8abf058408883b30076157a767c16102220ecc01d83ed1da2157e02684a31d9e157c2ad83d910fe1ff43f08013025a02b403a4ed1a0d2124c8364ecd9d7e0444837803b086619841f68ecc9d9f0584088803b009a128c23e97b3113d3b367f68feb0be23f7c110808d076601342518013113e11f275fc43b20de41c424684930bae10cc1fc8ecf1d9a3b6476883b3022217c42c4866107da3afc1fb8ecb04423b54251859f279541c61fc8ed2a0df10ec83883f920de3b4c2468ecea0df41c483c848d20e610cc8378423089e5ed41fb9074a0f310ec7f95071886610ec088977920e2109421183f909a6110c2278ed320d241e4ba8c04d09465d42bbcc1110866124cbbc83f907ee0fb476c8ed11d9a3b5476586610846167c25184432f5e11f2bbcc4332f723fb4bbc8feaaf730444219804d1fda))) (q (ReplayFast.packedGroup 6 0x24544c284a7098a262248ac4150a86155444788350e5e056449491fd14421aa44bc89e8911f00bc012802b003a28742638958906b13f441a8985098a26248e8924d135520d627e82090a42287450c91fd036e1e64388867d031a1d045039351121d155620a8543106a25dc2aa8929111e131c2bd8569129e25b4528820923fa06dc35981e3031a05d448a8a10929f155420a883512ee25044bc894f13da08248e881b7135606341bc89e692f325042bd802f1f420adcbb189ab070625bc10497b892831aa48fe49298af615a436b84c9098a259c5268209036e47f40f1818d0d6605d4506891586820de44d54555882a14ac4bb44d3876e0ee41dd84d28a870edc1dc83bb0a4e149428c897d1306262c233845b130e5e144bf85fd0802134e86f84a321b9129e1da83bb23a226ac1c189790d52126a20ac4a7082a24544ff8543007a20d41e088730ffa24a426486d709fa149428c8a2314321e540c184d2894f24a448a84a70aaa06844a08525076a0ee42339785206d250629289e914460e148fe8f9f13560b5440e44a787020e1cbe2846908b6149451184fd0a4a14644f28941145e29140fb8183094d24a620a8915098a223a41ac83513fe10b42a144d38e2215ec2b491fd09a619f43598741057a245c09888590222137248ac1c3137510560e183b9082a245451d85250a32285c51e8a3112522704512840125323d0c51b80b708da24e24e0d7c108c611844ee893926ea28da494c387070a27acbe889aa922b245420a8525125226ac40e89d10af600bc1a1833d056e3e7c0d0855492530e14511855508d202dc4a04915882a070c01780250056007441a89ff0a8610b429285191442288c50c91fd0cfa1aa44f484d3025225648e8821513565ee44f988e5861a2452269c3b707763ebc2518fb0882b070c27e83b90776134c20a8a3514624af428f8a09147a1c4c9dc879906fe213c48791fd0cfa1d0220ac4d3125210542aac3bb0aaa128c78b4555876e3c4a20ac5550829177686284a3218115560d083b70aaa128c7c6455583420eec7c8441583f613f41db83bb106a023c2a1803d085a0f04434886f10ea225c4728415263e15542ae85dd1382495434490b514421a8451149c1894611fc0888fae8a870ed41db83bb0a8524a61da83b707720eec51f92bd0a3e283450e8a4d06fe20d44ff842d0a87425c251909289a7223c0e189bb0386134c0c18543125213f426389fb249a0ed41dd897b138127fe1db83bb1e82128c7a249fb8f4e07ec27e8a2d08be5f0449f89e3144202dc970492983f6067427e97c5135627ec2638a0112da278c516845f04260e3c49480d513fe476c29649ff86160cec9b689fe940300bc012802b003a47444a6895d08be24a422e895913f225a24fdd7c513ba289422f893908ba285c51b89f9816e394a494c929127d27061c2838114a225bc4f689198d520d1416f454389a606740e184fd0a5a150c447c57b0ad215dc2b889c0906b0edc1dc83bb2146128c853454383060ed41dd81fb0a8620d4447897b1441223e0fd8183111e26ac48c91d1094e28ea447c40103f6060c3d38549117a22b44fc888d111d27e61da83bb147625ee350849a92335f144d591d113c5223e26f84db0eda128c22348358af600bc0128569005615dc2b8801d12be256420084a7129a5f143d385492f4222f43b6888d115a111c25184da894f10041c792f70c460374447933d115e129c26d4543898e26ea0e1c4fd076e0ee41dd939b2bca12f4be397cb0d6a1de43c08789026e078c0ed81eb09f611642a1893305d6212c421885b106a25b45218a2d038626240fa8183281a278cbe2958114a214945108a4b080224620e1d7c7076e0eec25e81eb077257943c48459145a078c3c084fb14865f2c4b686b5026e24cc175884310b6212c4498859118a13f44288a4b0a4a294451092f70e2210044f184df2f8a070c3cd83a290a3080429593b514a120d61db83bb27365f1cbe595e50ef212f40ed854303c620d42658851036e250a428d7cb09960edc1dd84bd03d60ee4af2878908b225740f1878109f6258c35a813712660bac421885b109607ec0c1940d13ae253241ac8352bca1ad41db83bb27365f1cbe58779097a076c2a1813712660bac421885b109607ac1dc878908b2078c3c084fb12ce28fc51481b7130a07d40c189d7281a278241ad5e50d6a0edc1dd939b2f8e5f2c3bc84bd03b6150c09b893305d6211c1c681eb07721e2422c81e30f0213ec29288350a4e260c4bf898b0a661c443ca88d308ce18744c348458a4e25f241ad5e50ef20edc1dd84bd03b61ad49cd97c72f96150c09b893305d6210c42d884b03c60ee43c084fb03d61e2441a83b7077211640178025005600744ac8a19142a07d40c189d7281a276241ad5e50ef20edc1dd84bd03b61ad49cd97c72f96150c09b893305d6210c42d8849106a2114428884b11262164423838d03d60ee43c4845903c61e0427d84fd12f6258c4b7895112b925ee1db83b908b20eec27d81f513ae25ec4fc8795277227ec5139325141527ee29992f70e22234c233861f145527e651792f71489275ea2097c492f727944ed89df12a310048e24933876e0eecaf287792f965f1c9cd895113fe132c4fc846708d2457c29289fb126625ec4f98a0125964dd4be289d68a870c2c2a14919918a) (q (ReplayFast.packedGroup 6 0x5c349a684fd12e612ac4dc49d186f25b6a4e4c5fd13a5270619696fc921f03bc31a96de895706041c581f70a6e1c4c3cb8743122e243c44981d711a212ac6e549bb88024c0a4dbc5f50c7d26ae2b5857928dd262e28491e89313143492649878f76457a180c30306021de44c2c1db0751260e3dc83a8930307f4039816692ff02140398ea292fb5e1c2df90169273066449c497b8c5e0a224bcc7a1251925de2df895892df24ac38486c9069125b619a8b9a92d31e043bc97dd06dd259e35c8847120653049d586ec92c718d4b17496194ea29c42628a7292bf007435087812dee335a4aec36f06d617bca824959840e187449a495784f60a524aac6c50b6d253e3cd9495073925363d3928c92870e0c5c949418a5a53da49fc50f1c5124f600e87250e52171a49dc1fb03f207dc54d49398452089c3958372926f07ec28680b72ac124d63d2927c9267042414d4931840a4b92495c7b1281124a63d392f090a31b244284915819e116241ac7a3106923963da888f842e0ea2428c7a92cc921163da8b9a906b035c96447c98f061d623e3c7990a8d1f0e10991da8bbb1ae418c86ec8af743fc79b45778f021d622b8cf7f1ed643342198f5c8ad33994857909f085242ea23ac7c300f10f3e1e784752451134e0948ac0894f1db422544a58f3e25821ddc5850f9223f21dccf83016e0b2c8ad43b7864e0ccc62543b5840258721d5c7b917350e264498859080233c494d42a786fe48320e1c7770751032e0c697ba803b007406540db861e585200ec01d2fa903661c29452803b5ffc00e402f8cce0a9a015c209036e00960f18174803b007406c80db0ad215dc30780d9003a195c06d401d8712036429a81c3053a00bc012802b076a00741dd8a1d098a131c5108959242a27cc360897b143a13f41da83b714461e641d58a1f0ba60ff422e846b00d2285449a80d7040a493a1d5ca1d14461e6414e921513e60e3427e89c90756286438888d123fa243c33e97f10e790eae27e83b507720eec95e8521140e25f4af9867d09350e2606c84670a4a5e1406d83890a4a0364233978501b6288c2348935143e27243cb851914321c441d5853509fa149c4be81f703064c8c25243ab81ae03544db40db876a0edc1dd83ab01b6129c21985711ea90eae1db83bb0756134c2168f6d09463d822b8c4a31ea1129e1da83b707720eec2ee40db887210ac06d43ab876a0edc1dd90cf0946430a1c4c389071e5f144ec40db876e0ee41dd8f5f09463d8a06cc9bb2f8e5f2c06c83ab108a00bc012802b003a036c4ac43ab876e57941dc83bb097a078c3c084fb033a0eac253852c8aab187474844a7af9600bc012802b003a256449981f5076e57943c483b9077612f40f5845903c61e0427d838d2f8e288450c8a15144614cc0c187950e22119c2348a1f126a272406b956a87571494be5802f004a00ac00e89592f8e036e50e84cb144103661db89bb2bca1e241dc83bb097a07ac22c81e30f0213ec499838d026e5f2cbe3939b038613f41d583b501b6155452784a70ae207d42bd8a4b148628b48328401117a3c5445680d88af706741dc83bb09f60a742658a29148e18741b7966e8aab036c4dd85550a4a57943bc83b7077612f43c483b903d611640f1878109f624cc1c686b508d2457c4c1897f130e262c495853308021e5c30e871101ae2354449929e8aab14944dd81c3053a036c2bd95e5076e0eec25e81e307721e0427d813712665f2cbe3939b09fa1f1c2aa8a45148211a449d937525965f144ef47c7876e57943c483b9077612f40f58459145628bc234893726ea4b2cbe289da8aab07d41c684690aa915ee1db95e50f120ee41dd84bd03d611640f1878109f624cc1c686b52f965f1c27e896d12c625744b4879d0c3a57c41b7895481b7119c06d4555876a0ee42008f15030614cc1d580d9116222d4448886510224bd406b8931127e585c4eb40db838626ec2aa83b72bca1e241dc83bb097a07ac22c81e30f0213ec499838d026e5f2cbe384fd07560ed42b881f501b6292c5218a2d08023c5406c88b1115a224445e92f50a92278c3d397c481b704dc1da83b9099628fc51484011e2a060c29981f5071a0eac06c88b1116a224440892f501ae2784147893c81b3060c111890509b61db408b93eb267a227c06c80db002515c611183ab076a0ee44b3896d12c62574bf1879f03f6060c20090651e2a22f445687cf09b6036406d81170f8e4faa2aac467094f0edcaf2878907720eec25e81eb08b2078c3c084fb12660e3435a97cb2f8e13f42538967128625b44b1895d2fc61e7c295840112de1c449a4886311aa188c4a697c5040e0c641d144a7876e0eec25e829d094e132c4c2854383b6078c0db44a7876e57943c483b9077612f40f5845903c61e0427d97c709fa292c4c48a43145a214445e88ad258a0dbc5084415885a42c21cfc34105ad070e27e857b0ad215dc2b881c3082a129c4c0852b147a149c2908a3514621e6438885431476132c4af8209036e47f40f191c3031a19f43598175010628241858341127226ac1028379073d150e29583b50776126c4a089eb0a4228f427e83b5076e19f42a18fef13561ed410683a90dfe255c1fe45438cfa25044f58521146208248e897b9135627d41c188e4894f10542aa84a712fa14ac51144a7882a150c2aa888f106a) (ReplayFast.packedGroup 6 0x3541ad838f06b21f3c0eb827510b620dc42a89a52db60e6c8b2876505c624721acc229044a0e744d28fa3137204fc1ac439d827a0d667a98946833f067c137835b137a195c139427585ce03541c78229044a1f3c42d96db07361e84185883b139909ce3d692e8833f0b9c0798a1481eb03d40cf83771351067e114822706b6481c07a89df140503d61ad8229044e481c4ff826f103a0c2c0fb82e701aa03cc114822706b6481c1c78023044a006cbb089e7248a021413989ef1326283c4a986b9045a01cc09e82ed1b12212c3f881d7033e03d2139c0f30046006c137835b248a02144f3976103ee0b9c1148225030209cc4fe899912d608b403982e506ae3ae2139c26f2ec226940798023003609bc1ad9245010a09cc1ab8275131e0b961738225044e08b40398eb684eb0d6c922857d0ad615e42b9894a84e703cc011801b010a15f42b585790ae6252c17380d5071e08a440685371b1601cc22d899484e31a841a9426f84ea26fc137853112e607ec114822706b6481c4d3818105ce0e3c4ff89df06ae0d644d4924513ce251c4e6879f099609c41858335134a1ae44b3880d04e6234a138c35b04522842137c9bf0a6225cc0fd8229044e0d6c90389a7030209d4173838f044a3f347f3827104de0e744e287a305ca26945068a090743263c4be89cc873b08a4113835b240e269c7f3835d05ce08947e6826f04e2008c00d839d134a0e844d4829113ee24b44c7897f128d0e8629882e7071e08a411287a72512218c42d81d7074223421cec9fb05cd0a56281890484ef5cfc1734275852a0b9c13a829112e626fc4c7892d01aa0e74255883704ee1d9449b89ae8957263c148892d073a0b9c06a897303f65f4a1cec229044e0d6c903857d0ad615e42b989d700e627fc922894a84eb263c14a8229044e0d6c90382e704da0a5c4e282170c3e476c13a89ff13ad09d6185835b05ce49144f38335128e273413a89a4852b08a4113835b240e0b9c13689a9137e0a4c14a89df0f4e0e7442d919709552856136829884eb08b409e86b904e9284635782d893a7218c1cd499b8a124d8a4cbc7b722bd2596173826d05251ce62178eee86b728541ad446585ce09b4236829486b7266c39c82e704da26a44e9898f134e26fc3cd8379040e4a24431885b232e2834149835b24ce11921add19705ce0d6c255d4a908cb11944da435b84520894173822d134a3e8c4dc89bf0a6215f42b585790ae609c49e886b72bc228441ad8fe687431ad4b0d439d845208941d0839d251207fc18589970956259250ac73905ce09b4506846d05252846173838f04520894116826f134a3e8cb8289b9128e14d49ab4a0d85ce09b414a499b93a608a4113836b031a266c4b94a0b88ce14b24cdc73913360e144d4499b85ce282c4cd89fb845a263a4cdc2251f991ce61738229044a089c39c8291141a28444c789d3045a1e5c4fd89b306da25cc3878777073e266c4d0838702523e724fdca0d0e72274c3cb82e71422263c1168291045208944d38713073e27ec4d0829f20a90e7e173898f045a187c1c7822513ce0e7cbc389cd128e16fc35c93a11c42247a508ca111417282c4d24a11934a0b9c506861f071e08a41128fa313ee263c4e98947134e26e43cb87130a6a28244e686b711a6240c2df83332e0d282611482251411283639c82911389282e1148225044e0db41b587812b2d2766265923e921f0834983473985ce09b414b890f137e0b9c011822500361ee44ec898f13a624b44cd820502b202147518739134a08b474d4739803a05642be82290ad615e411285731f4626e4b5c87392bc2282619e883a8e7304fc3cc83330d6e56149cb8739247927de11482252f212766496898f0f7201cc4cd49d7844e3f824cdc2e70afa15ac2bc82250ae6274c4a5821323a20e7c1d489cd0d66268419d8687134a08b47ee490f85ce09b4233829689570c5474c89f685cf12ac4df899b121e038cb6f828b05ce27644d489a706f20dd44e98bed13410b9e4c7899b121e038cb6f86170516041c084828f138a26a43d1820725124934947886111da190c2dc82e713ad281e1218fd4940316fc32149e1844a59f241ac1fd00e620d21cfc229073d243e255899b121e5f7c4f049e784520d0c4f349ff9342269c1bd897293f726844e9837d134d27d6354974493d308a41128fa30afa15ac2bc85731d3220ec51949e1933627a4255890f044a089c237862b0512278412089eb83ca07740db49e993d227ac4d449f38d421c224f6c7a30c3a49849d949eb9336243c25597de93d30e6414d928910c61fc4926820713360894113862b0cae196c14480cf048224b407e898f00d20894b4d95a305cf10ec4d742e586ba0b94173920a93cf1aa416c49e581ae4a324f1c4fd037d27864ec89a913bf25cc1bb89a693bb035c4bc49db840659b249ac32f0b7e24d24ecc229044e0dac1b681e50f065b7a255c99b135e119c25549d7844a2726b4d8e8292731874b5344ab88d215e44878029084615ac120860f0956271449c928b125a25cc48780b703ee26d44de861d01ae100497149398f5a146c38f892709e612443aa44ab938a2724487857d0ad615e42b9892d136a274c06b85370c3a1e5c9d288f111ce23cc3f8889310ca372c94f83cd080226f449c89a727a21ad44e889a90f76263c98b894b23da))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3c3c28b930efa13f4561861d0f4607163ac853b0f1e2e2c54b8b930a5e19f435786a1165e2e4426286b71b6a071436d939509ae0724a6e4db586522cf26d8c20106561b6a6c0d7751b0237526cac4fd03d20784bba81b91baa1e3c29c8b8d1b0306940d18db097271e3c29c853b172634fc699850917192e4e69c8b930a022e2a69cc5030a1e34e2597c78f0a7214eca6443d19baa0f4470f4ac58aea159c3074ac38f1e14e429d853f1a4634942818b868f1f2b1456184312a061e3c562c53b0a7e5244597841e95872b0c6da8e351cc210dca808dbc95871e3c27e81ef0a7207840f4853b07f2365472b95011b7a37540d1816102e606e456284ff15851e3e3c785390a7e53ec6c0478f8a7614fc3c7841f1b72381a6e0c04b009a53b26dcc657085e386a3c7c6570f1d369e00a943499b3013466c478f8f1e1e1459785f31b02369c6da8e61085239026dac435085e38d26d3c04308d654aa6c0cd811ba210c47304d81887610bc6de4b2f8ada14ec29f94c7233a108400f91ad1b6a13f40f081e903722cbc73c8df11cde374472784a303462c7a597c4fd03d207840dc81ef0a7214f421d8db91b8e369c6e083f9094605cc6c08a97165d36d67488e41087636d2748c435086e374254bca97163d39962858e289c43035c9794d8b89fe46d2407c1830a66035c407880c9b131b04ad94985a58a22b445e95c892d30cd44b49623060a1ddc4c2464b8caa192a042c017003e028c04281712d6933c602093269657020cbad46a78a1643ca34bc6a70d2e15fa593ccf1165613145934cf1898e534a66cc4a302c2044426788a70f82225ca0a48398cc6162439b85db0d1e23d4893883920d92beea4682ba8d971b2c0a784bc9583164437f951694eb0664395948d06de3b2c538c1c12579296e5b7850919b12946b618308949f142c9264a4d8d8e1c1a525c7110a12253a4cdc1831335291e1048025252d29163d1864294871bdcb004a4187f253da506c0d5141928fe2fe9534942314245084a3d83ee1444be649f98a1a27e251dc481097928de26486b7065655ba51ac13d027e27fa519c96b02e5017e031805e946317442e5857e945f1e8c94a4a2d816e460239fc7970d0e0c9439f92d3293128ae28591b494531ebca564a27938a06e2512d28323c5288ea0384250bda1d6a510c8c910ca5bba4b7c5d312dd0b4e1699354943f406c1648fe6943b0834bcc447788ee508a076c0ed0061286619b9320942f14840c7977c942b12049b3851f2c0528460c1925b2afe5602507c18303f65e82506c20524a11b2e25d934f0d960ada40ac001001a04c21ebc81507ad11fe088847e8ae715cc2d585a900ce00c21c4c5050c3a0e22502c5190aa2076c9b34a038a165eda4ffd55b00a527f601b944a93f716b4b7249f7a25a52124f7c3212495007600e956c93cf00747f649e1803a5daa4efc01d2e71275e00e96ea93a30074baa441d803a10720c9c01d0325206e00e881a939b00748cc49c5803a4c2a4dec01d2ded26d600e96c4935f0074b8749a7803a4b0a2e3c01d0b8d1a6e00e869a934b0074b5c49a1803a464a318c01d0c61266600e922c932b00749dd4993803a3d9a4c5c01d243d260600e920292ff00748d7497d803a462a4bbc01d221525ae00e91088c2b007430a4031803a00c22bfc01d0afd1cf6282861d0bfa1e5c3888389122e1cf24b3c37d26a9259657d8c4a92a75bb479046758cea138c2454951803a44ac2f7976a929704f44c04831906245ea498cfc71d3924b62e986c7290d079e0f391c086b7159c1ad48d38f2e4c4242ac79b13a120f61c2898a90770cbc4bb480d8a0a25420a8c7b502a11bbe3c89792882310b420845298e3e4322255c20722dd0a860a082a088db0ce4b4144658b625ea2231c20714b50e8636196e881d7007413682e701d50e7e3cd86ee873b07ec904435d840a55821adc56f2c410d6628495c086af08049e242e584025222171c223107909de1c3957c84eb14d4ad342738a16494a0e2c79f038909060fa91a883af03b4b25402d8f42577a014c32b2ae1006e00d845d06b600b42bc802908464a8400d81d705ce26bc4da89bd2ff626fc294846d048206fa00dca0d04e627140eb801b05ce08a41128227131e08b4829905506ba0a7c4d089e7073e1e744e64273938a00b400d89a52ec60e8200dc35b005a008c083801a804714ac0df401b92ca24b44c7802d06b609dc3d5820d2f325f5c0eb82e304e60b9c1168229044a27344de8533030e006cb6789a1053e3f2200dc2e701aa0e3c011801b010a09d44a3427385ce0354185838f045208944e689bd134a14cc0c38fa313ee26e4139894685c700b40eb8023003647444f39763010a26941738229044a08b44d08947053e01cc75c427583fa20341ab82e484e7132409f81fd00e64cd2137c7a31261067e265956901eb0c7c4b388c0805b25cc137802d08ca0a4407a8463136903d64d78229044e0d6c90389a705ce15ac2bc860f04e626f428395c2805b24b407980f5033e263c137821b103a0e44173826d052e00b432d89e0805b0d6c137853905ce09b40118029044e006c04291ef08b605bc28d80f1005a07ca0ebc229044e0d6c90389a6833f03d4079826f0452089c1ad92070052006c0cf80c303ae2814292965483af067c4d480f504de060c29982e703ee) (ReplayFast.packedGroup 6 0x96ca464df38ef215423d6c7ad0a3615426f8c2151bc7052c0ba4ddd93263756075828880c3018402e81f29ba3048433c945c9b833edc8528eeb1b821f844398dd12a36427a6e8cdc10fae1f04124803702be42e4bb9940f2166124485f4dc1809a09246e04dc78b0a44526e0c15f006e01e26dec36303e536c69db814d091536ae2c6923891ff1e7418e85bf268223fc3754d878e421d626bec0a303e5359e36495ae9ac31c4c1bf934a9abf08349154d4b884610842f684f69a171b1c3854cf187e61302669ccd319ab33540b281611f0d335675081631d29334eb3c8eac80bf035c102910d11da4ce4522404f809e017a604c04f264d2e4e0278cf093f7013c4fd4085809e0212325c04f0c952e2e027972096cf013cae64b2d809e5e0a593c04f2a592b0e02797b0957f013cb134aad809e5eb20cbc04f032d25fe0278e7292a3013c8d24921809e39a2403c04f2c591fde027971e8fb3013cb8c41af809e06ba3c9c04f2d391e2e02788068efb013c84a470d809e537a36ec04f0e1919ce02786728d77013c9bd4555809e4e3217dc04f05f514fe027923a850f013c143453d809e248229dc04f23bd14e6027916c89a3013c8d544ad809e25fa239c04f22551116027916287eb013c3c941f3809e07ca1aec04f2e3e54fa147c9af0e0d078602785eb12a107161989710809f013c707407588e61aec256404f87ea37543ec807503c2128c0e28e17009e387c36f828e838b0714709848f1c1501d65c5807483c307841ae8e070a7e14ec2228421003e005ca498074888b01d41fd81591c2e37543ec858729de013ca8d91eb28f621a20f7c22d2565078602781c50efa14e429e878b0a7e334c6a481e10d521c1c18583431c5234220f0c53d0a7e14e46a4804f19a601d40e281ef03c2352c268879f01062aa4604820502ea15241a088c91a122194bcb435d8a7214f4222835d0aaa4bbc36e807503de14e429e81e10fee359c0418aaf02ea01d403485390a7a0c2c1a089dd1a151fde36e807500d207bc29e81e101062a7c0ba830b0682253467e46dd809e14f46644555888a0d74027853d199201d43be878b0d521b721aec7d9009e07bc29e81e10a7610b4215840119aa0d746b0855527b62cb22aac53d0a7614e46ae804f19aa07143be878b04021aa4381892b0b7215546af435d8a7a14ec29c8d5d00ea01a40e2879f09960d74596808315591f663ec8dfe89a314e429e853f09a235223ecc3f900e91b761fd870289a314f429f8b2687eb0fec03acdd51b0e383c0e28e1300ea0fd424794b51726387a1facd871586383c0b280751afa385c6ff8037009e382c55f8111246a0fd43fa855716ce134203acd87006e383c5618165009e071470986dd1c164fa43fa87f70f82225c3ec88a91d9a01d42498e1e851f0a3cb3b4d7d809e07147098dff0b0e48d4705848f296a387c2978df49587383c6c38df9158652846be4d958306407a6bec53d0a72439a5c9cdf51baa37fc0b0852e963f159c2ea4ac38dae2b0c37f8e1f1baa0a3c027967707ee37fa561c77d0f161c0c6ea8161038a384c2478e17009e124c6ff8e0b1baa161c91a4785898a312a36ec1c5091a384a297c58d163d0fd60278ecd0fae1f743e087f90f0a4fa41f88de285234804184411395de00a462c404f82261b7470783f5009e0a447058e17038a384c2498dff0b0e375401f83c510d21f043c28b8a87eb383c2978113038a384c56182bd1baa544c560875309261b741fa82911c16380c70d8dff0f0a162c01f94248a5f2b0c36e8dd52a2614bc6f946dd9b0e383c36e8e170226013c1238dc1038a384c2498dd513fa1f8443989231bfd1b760898ac317260af40e28e1303de14e429e81e10a7614fc37f8df515821d4c2498e1b1c1e05cc6ff92ef085610e4703919d1b55044e70f81131bf514be02c948282270b446ea40759afa19840e2852f29da2d9c0268f5b08fa0f5426780750dba044c08a80d7040a4cfa148c1c51c2611c424782909b03009c1344b9397260b146ea4b93853a544c6ee4b8b87e6380a5b3ce0b094653b2597d21b047d2c7e164922494b7296c287850116d92b0e6fc8dd5059637ea55fce0b284e375254bc16323d52906251878528224faa213d4c5084d1e3e01f8fa48f0b128c8aa43d1988a311c2808c4c852314ec29e83d12342382a147c6610cc6382ca5a8df48393009c24541c58a721e3c64194d9172614ec3c781c9152e0714520828f165e13f414887850efa14ec55f86570ea92afe33e86a11b6234da148c53b0f1e53640e48b93152e0714520828f165e2b0c55f813f09fa1e143be85030522195c5318b3d0eaa01cc19386a127022e42561c13f098e1e9c9388b56851f53641478b92957f59145bd4a41a9622afa26bcb231a0a2c2c1958cc0851f13f4a5741e9954e140455041c583d207143b284d703921e3c27e85390a762b0c5c98b1f17162cf46c0862329ce2d9c2628a41051e0a345bd428fa2d6218c46293b1051e298a520c78f1b2a0cbc5bd41c5838a07a627e81e914824a5a6dcccff0a02341a520c4fd03de14f40f0853b02e60414a1b8a409b6b301c2808c009b2b2e4c3c784fd0f0a28a46da8b2e838b135c3c784fd172636045c8879f172613f43c2877d038936063c288b289af1e3c29d80cc83931e3c27e81e103d25dd40dc8d951b02)) (q (ReplayFast.packedGroup 6 0xddc5f74b3996962ce459d42b185620db286ad0d520254e2678c843320614dee3cd94b712194dd63558980a12b425416e536d9ff240529acc615097d43761058ef78a4206f2749c98121b93a3677b8e8d08563a4a77bc439085a3bda9abcb41070a30522aac4970aaa53da895d12b093d4d56271849a970b142c2868b84a68f1e649a3535187062f2a97cd5bd15e2582463c498b8c121eac4c5897d25f14d2e5658bc9178a56345db534995da32ac1988c749f633ec41fa52d3989a4b4c61e533faa66511a978c72125e14a7e94f8ae2a4c34984af48c7aa6072b8c576929f26054cf64d796c69bf73e9c10880611bf6462299cc7ab0eb54a6694c8c74a66b26bc853874707e94ca619492e918f14c9e0528420a64b01848c445cf8b9e15fa060c0bf018200c2991cc471896550456e53218a1a142c5b2531798f6142c6365271a4e22b8a988c22d187127360a989cca617315c1168c30a60f0cb418a8adea6074ac487952f383f20e8a970c01b25c14bc6357910a92ff37fc366897ea5d30c841978c4aa5cb2d8c1c28cb2a5c70ddca1f52e187421a84b6387810d8a262c88552d3870a2d3a965c71f07e94b261969710a5875c4465552b7ae222bb2958caf30a162b9294fcaf306f22b8294cd5bb19594a565ad8385193d4a2617982dca5073ab493ed64d208549c65798385157149861c1838116c9496e7fd901704923a8a92acffb1f9a091480b525386a24d3c87348e3ad1e31e418a8c5a8bff162c47185fea05740ac76e52519596132c5e2524fa49e31e41968af0a49f0cbc1998ae2a48f30d49338c92a47b2eec5658317176d48ee11d853ba7ce14ea3c2cc470f0a310a91cc56d0aea1b54222494f8e22253a87bcc8318622f1462b8c8f21ee3282917c521084124f63d8864d0df224f2916cae518fe131c64146258c4e189274ec5851d390ac615782b1069148960c984f492ef078c0548976a4130aa41b54f618a16482232ac367023a0aea325c6090c0e195432989af1ec21d1c325521f86e2064470f836c9c0f064c7035215afb20b72672cbfb06363392905d1972415483660a8ad9098e307a777c53f1ddd482e11692669fdb0aa47f652098a222d128d5c5872355480e01f8efca19f053c8674fab8d9e3eaa8fec2451f9d47be1c981f2a3d3006c00e8756a3bf1a84b7a51c596922cdc18c8b3aa383155424d51af92ee25ac1a84e9d848e3a728d6d6951d5146ae99485c0a3530be40ab51a587ca00c28cfc4cb29a146664b58174a32717bc132518b8b46491a8c0c5ef07e943de20081eea0c34184a97509387260d8c8494fb7983e59a45fd4f2fa3365492297cfb720c23cbc79f852f1e01418621990f69f6f427c7db852f20c145be1ae849aa2db410c1248eaca2cb2b4c6018c0514422fc28b1c36903cd12de25b849aa25b055436982a9061144ae33a849aa22b169c36a510b8f561d5a884c7d90ce60b7282ac6070c1225f482a50e38d8e055a86fc1eb03ba05d286ec5f30afd09a60518268a19f121425e50cd890e14b2394c7290e4a28c2864c58f0c1d431638691828de31e743784d778f3e1e546bb50c38b1a596482850c18b221f6435950bf813a116285ec7d90fee126a85ac42921c542ce3c4877b0e0d42c6ae7913c9f830e4c1fa84451f8142be3c681ed0981425e3c09096a14f26bc38150a58bca2682851cb2d0c19273605f89cca12f17cc3665095a7ee1272849c1f32103046470f507f8e5655d2836c5951a2e1832312c62513c2584a7b1c01f1ec53dd602783ea9ee304a495846e19ee21b847ba4d678f6a359a7aec3dd1eb9416e0308238835f14ec0d750558d9a0fd27bbc39707ea1b4c7bb50538f521e2a80fc50f29993fbe59e885717d53fb619b92b697cf0c5c5f34fd58a7608fa7e3c2f707e91b2e0e086ca9a23344468d4fc18e4a15fa7d8d2f90d9e15fa7d7cf932bb6411a688cb17098e34427d5c3e30b6d3e96a8380789f43117490c4f9f8c5609b417383970c123baa52ac20114a9261628589849eef0e5c4fd919e9e6b3dbc3738f769e0f3cd436f8f389e0759047e04f019e023c1c2158f028d9b1b44366857e9f3b09b417386330c5e2784ad84f7f8bda0fd27b6c4930e113dae37b86fd07e93d9e2f3857e9ec7009c0ab4f5d9b3e11ba0b1c16302ca3d726e0cdc121013d864d787048c272cb456186129ebf1b545614ebd9d7a3e740b0905a9dcf16ccbf54e979dd618320b1ce9702c63b9a7aec15f1f653b6e76d8fab20fd3d6e9f3867305fa2cb42bf4dc19b8242f27aac7a90ead3d460f281dd03753d163c087770e092fe65fc84c517e53d0e0da81b303e53d06b4583529e2b010ca954eef82ae07ca775c9af09593b3622c846e9d97165c30740c78086031a75cc17102de201a75bc17102de07ca74ec04b0b4250aa167c2cf20353a6e40380c69d3327140f94e9192fa1d5273cc96b228939ce311935a9cdf00842454e698232055a730d22f08f9395e30a84bc9c9f5cbc2664e419156133271ac78d0efe1c1a147c9e1051d387e33982b689f3274427c426b86d209aa70dc71f033524f61c9893d07e9385e8d386452341296e52d8c4c9c271ed43834e0f832a382e0c880309c0f02942124e03a6b24d826ffc395029207ca510ca212ad137ee10880e303e5287e50f8f889bf31064393975708b125a615489689beb) (q (ReplayFast.packedGroup 6 0x5c92a6ec61f2cd50edea6e83b715e20ca456e55678f6a538aab1d2890f6a1e2caa09561aac20c9c1878adeaac32b2c1888bb6940f281c756555b823a0dc2aa0cadd176a540e18d8c38a9c71ec414d54d382320ae2a5cc8e5108a0322944d4e32972534a929c65b0535429eaa68c48960b0edc1948b04a0e7070424c4f9fad5e402a705cf1f03423e5a67bccf706d9347e2348467053533de1b7825b1c1533d624d84e1093d2c265848cf7098e33d2679c72906d91566a818cf306fe347a149c10f022241ca0b5c16b072e4f920b5c30b00d204248fb83f907e60a6c149845d08ce193c32b865d227e15641a88353269e3e7c33e82d50d5e429c3e284231efe338c92982f726060a240f281dd036e58d480991f1249e591c0b54f9f82120a6c32b83f90ab20d4c1f9835123ee44fc32e846708ba3e7c853d2531eae52227cfd1f708464a247bf455987f604241f9829b07f21174233865723ee44fc7cf94af0d520d249a786d70c7240dc91685589f3f0fec084949105361974327878b12561b0c32b83f9003625bc85397450526479416e8aad04ba3e7a2acd04520861564811553f8b9a2dea47dd013208a40ec7c9904711f63c62a97d2170eb154b602094d71ba9549612e961f12f5545e5528a9f1642527c67e55138d8e2fb43d4895f07e9541e0c9932699fb33f458584c91a09541671484c718e146ae81d86671fe13a5e38187f714612dee2b691e112f52dae2c785cb1d2d2a7e6938d2109922c624ebc46b0c21250e4a18cc116d60e1466843df9efe275c1ef94e68ab346ac2ac85fe94af295c55184c7153d287e7fc8a1e9287250c683838716f5250e1c08942aa0721045c14b159fc23c3ca8c9018961f2c3c2628b1489b7060c26d54df893e537c24d55018bca366227dc19309f553ee2778494a9831c24248976ca12f1e2484b52318ac648c2566cc4b2982312c5e7831f15994e36aa7831b18b548de01f9236823304649c654ef88d652b430850ff9f5625f2799c6c90e052b46567830d15a11c163c6877f0e093c8ea6389e08af743fc2bd8f2308523ccaa60c33329813c0e2118efa97bf0c9c5ef4f019e023c0c21984391f7118362ca8b2d0e8e1832a76c4c71935536e11b895495f3536c57c54d9965a5362a73cf7f083d538e61e8add065a2ed257ccaf9065a3302a70d63f0cde47be08e811923de0ad29d4c5bf275255a2a6fc4e509152c161878b0497cb0edc1888be49a5f46fc3f993a496432c8469784c91a8152e6193832115c5298653094b896030c9c190830f160153765e49563159517a62f485ed09a25e22a6dc32706422c2a965c7af2595536635097649eff17a47bf5183a3061ebc3a3870ca96358bca5854d3aace2b2a143c1972ab20a1aa68d05306914cd63c58fd49a130e844c99334961b2c342638d08a19b433424d54cdad32300aa63c5ef0bd63daaa62c78b0691530618e8af4a97304a41ac54358dfa50d282bc6110f5251ec3814f23a1fe3cc2008cf230022415a853d63b214d52de3d48758a96b0fcc7664b07865a0c5458354b1918e0fd2a57d62f084610843938f6a9f873dbc0d08fc2a95b2fb456154a5a342126a3c9c79321912f9e5f38b16a60f2b94b398bbca47b4c1c91e54a198ee5266577832d178d52568fb95d2a60f4c1c627831b15c5480e01e9202a56f4adc57154918f021ddc3815459a8b22e3aa44cc8715ca31b45108c82963f15bc58f5485a2561342581cb032d45520e897846ea66b1ea499a52d18c3e4b42433cb8f1a0634ec4338d42a8f716543a68b2d0c1d51ae6028ad309922ffa5c8cd451a0a0e145c84aa594ae2a942648a9ea8b3350c6818a111a69514ea358caea8971e6c4f254479fd23e2c162900aa87f536c3fa53fd8b0e50fa3e6c90b0f9a4ff2a1fd4e1078950d637b8b2d13c14fce6238c43098e2b72840cc89190630fc5ab880318c13e7e24d82dd02422bec2454a0f969e31341bf8c3a91ff1b0447f48398a06283a163c2c71071206e00d881a8c0f181c7cf41ed83da420269cc50d1a7117763d085dca36700f49f9435b8aea0d6a7f7c7251fdd35de3ce8d769bf307ec8d9462d8c5a37e2028c66f00a1361e3d78d8695830b5456046558cee19520a7c14f2b6d119603184648c131824303942b803615fa99dc535267508c610f8230877314341dc53a98f3a4ea2a13c5e529c50886084928281270884049526f8f3a49ba7f9c2051fe5508e28694a48e8b1e543a241c589920712a0ac6d32af1504610496e28f2717843c9469b80361a6aa07cc832e2231b2972d13d046e578a8fbc01723ed4a569728c78a49f4a546385157a49e516283ad5d121cd3a4e00d8e929ee341d46824085813e021268dc49b093e14842454ce599ca300a581d15716052f861888be099b707d47b84b6f99b6346c1c1838516dd5026683850f16f54fa6b2387991a3d4f6e9ed93e9064a4ba460253e997e20ca468253db97aa4ba466053c58ada4eee00f91889a37330c1c38b7e99b72eac68d838119b53bae29684e50935269eafc89a689f313ec24684f89c6b3bac00e8e34a763300caa28bf0a11310ac844539b9c0e07ca9c6c11d03e53fbe157836c99cb3fbc6034b0396160c545814befa73a43ca5f4c7b10e092dc65c1831d16e12ce676e84391dc50dde1bb8b38962f339458b4be797ce2b621bbcbe9070a) (ReplayFast.packedGroup 6 0x1ed438381e111ca093c34987310959093e9f386c90ba2174c94487b52146411433e85b9049e2b745798a5315de0814bc78adb04ea11cc0a8866f1325093e19390a683c3311c1938aec812b025438495b52396558c7ec822b03c21f541fe94c1245a4fcc350824f24761844ab79007270a0b0e26394ed0bfa327a127c2c3049e131ca82850b193d0b0e5768c7518ae3264656955326fd078604a87091fb256d48e5956328f21b2482993e504f6078489e90b1297e496c9bc948d24c22dbc52d8e2918790786b7f93f3245a55bc0f0824f95c6492457941e1898e31c49248c9e812b02540f0821faac2540c56e41e1812a087c33e82c327ce174c2e88a0925ca4fcc34a86a1064e20945764095843e1a842e580950586087c127857923161bd43da93e70ba617448518fe303c22bbc57985fd15c907862e5918b0036174c318829727ce172c4f081e112f607ac1f896e68c63174c3da828b0c623164619822d1d7605847cd4631a7ce1bd42e885d321463f8c2dc845f0c621e8c62e8c37192a08b441892668c631e8c2dc85fd185645ec47888e707ee041c462919720563c3463e9361236652a22bcc6f50cfa1ed49f385cb0ba617442dc93f30d2a1a844d290a30af23dfc0f0863115de2b7c5798ae90c7a294c102912904ea2b6c4c984728c7b0a2c56d861f01b6213452246318ba616e410084c729da315464f863d150e01cc8948ec11dc63b7c2fe87cd07ee140496e8edd23664442127c095043e0b0c12786a10b9612842e986f50f6a4f9c2e890a32af1093e37a87b527ce174c2e8824f0d42428cabe4095843e1bd433e82c30f6a4f9c2e585d30ba2282497293f30d2a1a844f081e10bae3dfc3188095104b2bcc4728a53040a09d4239873193260a5a13ac5d315de172c2e8870f0e5227445708aeb06fa14048e493b4812b4f9c2e885d30f6a428c10084c729da327c31e8a8700e63b047718edf052e02541fb826d04e918f60798c2f0c3e280c63f4631a7ce1ed42e885d3214623945768a8b00e655b213ac2571dba20bc43894ca843f0b0c3da85cb0ba617442dc899d21661c1cab1878b0d6a1b0c36393f3134a175c750821f2fae48b413a863115de2b7c5748ab903f614348da88c1108e58a406d934115c22b6c14e8ce28c63131ca76807316b630bc30f942284eb2bb403988e51515087e2e986310c7a2bbc56f8af315d209d4529873120121a0c10f4731840a4ebcac2884a84eb2b7c0a185b905162b6c8e982748c7b14c42dc84c7272653b40398c9f18aa1e8c543838d051630bc8e9861f045a18f482c82ed0e62247a318c5b915da32a462b8cad1932093c9c9807315160a2c61882758f2e187c116863d04ea1cc482c424f9932315c57685b90456474c9d7828b10922a2c4128073049d0b0e2e585d30ba216e494482c30dea251c31889b6928f4f9c349801b22d118c64df82c30cfa4a249f385cb0ba617442dc8631128e2bbc5718af3292e25645758ae713a259ec2394631937e0b0c4f492890b96174c2e893e70d2a18c48c5801b05364f944f081e101c625ea318c4c70cfa16e4a768c9f18e226e4a4b8959192e18c464549bf85861bd49f385cb0ba226fc4f7869322d355c425649efa5122bb44f482c3195a4f9c37a85d10ba61bec8518c7503fe315c65489bf0b962784abc84a1279e49dc3948c6485874a242e985b9058626de6238c49187a256414d845f18810b0e85989e925124f9c2e585d30ba216e4161894715da2bbc5718adf040e59b44ac885f10b62b9c4239197136e38d425686b50d8e45a45748adb2c524ebc0778ae10456097414449b78ba62bbc9448ae32b2e2bb2161c99d13d24a242e585d30ba216e416187a90e0e1b0c36389a529da48b493b8201098e31c44f7966d16b6218429588ed136e5bd293bcc7518ae32640ff966d10be211cb1480db275e4d046328c3104560a74a9242c393d24a242e982c329da49dc263957ea4ef174c16194ed053616e463a937b03fe17d493b845f2b4f187464742c38b96006c2e8814f058615fc1f895d0a6f7174c9bd8ca8858715d415b82c2aaff080462a8c9f18e223bc43188c5145631fa9bdc5cb0ba631d462b81ff2cda217c423937b2af332648c5957ca6f74ebc115957c93d34a249f385cb0ba617442dc89e92afe55e433e92e50d2a1a849bd8aed15de2b8c579949712b22bac573863193a218c4239537b853653b422f937aa9db53b4654537ba6f6131c638895919154dee6568c7503fe0e0c9bd876d274649da9bdd3a326f555fe9f98c47189230f4b598959188155e64f493e70ba2172c36490b3095a4a242e9957f2af22bb45778ae32b2f2bcc103966d10c656164628a2b15c955fe4f485d327ce17442e586c9216612b430855798ba655e465484c7075a326aabcc9e92af2131c94493e70ba2172c36490b3095a401c1d68c9f0bfa31faabcc9e927ce17442e586c9216612b42e99578aafb4e8c7f1557998ea32b49bf886111da16e49d1863eaaeb07ac4bd52e58ba227a4ac1977f227a42c489992e5297e18bc3948472aae3264c9f2463d8c3e08b431e884d05d9462e3ea957b2dcd0eb61f8934e843f087c1fb83f11ffa3ffc1d6858d2316596aab7d3a30c22401aab6d3a31dc555ae89987d5097612f42d9957aa4771ec47ec91cb28f20a3491d4153aefe08e4032823b02a6)))) (q (q (ReplayFast.packedGroup 6 0x230c257890311da1ba452286610c3a186c30c861f119e0f5c88b800b009a095c761405f8556071432d85930b7240041f8915724021644bc4805f020e117c14592a7003e108c7ab8473990e0ccc572405fa08a455c14b805f225e0ffc2398333151e01cc756447395da2bbc5298ae5040a56442fe88bd11862bcc45688ed2fae1ebc52285290eba2ae43b68aeb09fa241202fc05f066632ac6578a8f106a324a02fcaed15de294c57382052b22187402f88c2838b02f415585b9012a27045e48bc515962f04100865b2f122f1c0e28bbb07e25644a6788c32a9e23b44b48a450c2e187430f8bbf176644bc7bc9158817b02f42e582ab08e60fc44db4473812a1b1c497801b0b96174c2dc89c1178a2b2c5e38bcb04020fc4ac896e7118607ac47682d90c7e291422f85fd0c3a31f205ec2ab017a08ac80083f1269e39049a540bd855616e44e0958317922f145658bb70f3e0804aa7953901790f664268a8a85570fdc15542d9a7ce0a5c14d8e130d2e11cc4bd42ab9d0a196c00d93e7012a172c2e883d907e219ec13189b70d523aec2d1829b247a0404085845f2cba4c1c4a890371d82269415582d88cf70254354867b2a763f8c34994a1247a597498393a30bfa0b0c57946938d5242cc4ce87b50f161a4c577922d0bfa251c57946938636315c2638c548cf71b1cac187070f6a48f21ecce850cb602541f8867b07b22f14a9d86c7125e4e0c3548bcb17861c1c28087b51c522eea33dc3f10ba2172c32d801b27ce025413189b70d52267485986930b460a6c080810b08be48b48e08efb1d4245f4364965d1d82269420f82ab0cf53b062ba8cf50916125499394e89d43007c030842109d253ea2d1c6a9216626741f885cb136e17443da9709266a0a3c3c580210aea17cc8e9828b08de10642458495128e14b21ecc0951fc640ac2c58ebb1e1a10e401e91471d423f2c7ff88692d22168c3e083d9094248b275dc10705365c240644e85a1ce5ab474283f1269e3902742d0e70942196cb569789012a3aec1f8934f1d0a098c2d5971d240255acabd801f0b2213043bc87811d820a6c1d482d903b20dc49fb4ec188be3c0ca0d4ebba1ce1284b56810707e24d3c7428da72e393a167f1902b0b163a847e58fff007250948aa4e41a71a2bc418e8ade940f1c342bf49c1940e4002349c9c10d25164e2c992009977179c7654c97a8e2396c1444be5ad3e18425efc635131d2de632d8b888f9b1f3457a4b6f88564382580c46b01912bde8b69000931f03bc1444243931e3a1412482431e55296e24d8a5b093d098e13d8acf27ca25a413293c504c52bd67d083fc95af124416f4ad180e62a8a567c27b2a3d296e2598b7893df0fd44fd86d493d3007c01096bb009d066e00f819b00c127063da97090f165c748e9828b28091bee0838f148deb164437a86fb0d46428a4dfc1dd12f526e62c885d488e717ac2f78472936f4d3c8c5498f9e723a1c1238f24929b046415d4947925e1ea435197fc90e30a6c43893e4923f01cc0fe926290e3040414447cd87fa44f43ea46e590de1b7c72042db89360b6c24f851f23411a4e083829a8d2351e43ea468b8d22155c3454095812a0edc8008095076e1a4c23590e72d5a1f3422e941b0dca21344388ae71fb208acab5848115d613fc2008e2925662b8c1468ada90e3081426580731926035c4a68c791926035c7ec828d045603f49639246909b2a3c2658a528dcb1a4c22e87cd012a5ab487383b708d632ac5768a8b191e01cc06b8ee10dca270463a8fd9051a55acbbf848121ed21267838f3c8f9b196c349c095076e40044268aef1596025457885bf076e401404a90e7109a2bbc56e8acb076e5e243e6869310924804ab585910b2612044388af32836127c29583f108be4d3c20f917d2a123bea424c84928351f3604a90e7109a2bbc5658af10b7e2b7457683b714a61f34900956b0b1e1644238848115d621c4579941b09fe38a4a4e8ae30eda5f5c8338ab890e32bc434390910bfa506a3e6c84d1596025487383b705360fdc81588710f9a5f5c7f1941b019220c2438cadd15e20edc9198af30d0e4022426c095076e335480048499fc60fdc083902b106310e47864825899640023e6d21123f61cc60ed91db05351a4e04a86308c7b0f742374631af124322256c4ad15ae0c4c56744ad86562f9213ac7830ead053e90883a903b647ea04ac14f2b6a472c13a8095176a02540a787090d422f2c5e28acb2a76342c3da8bbb2b722ef21d6cbdf15a10b4e04d815184fe58aa0a7c095176a2f145658201029e4a24ab083910f6a1b2438382d30d421ed436487070cfa0e442e98bc7176a263c2e885b917960eb423981510cde264c5d986312f1e29a21d6c98f0b961744387872913a22ee45e1837d2bf50b4e972953a829f053c80041e18bfa2ef20a7c095178a2b2c10085d3178e2ed4a9d86c7277e053c5e583ad176e07845dd83910f6a1c1c33e963f05a611cc30b84ac85a7263c2e585d10e5227445dc8bc306fa0a7c16981611d8d18c62e98bc70af30a2c5d9861f095b280c5de41e18d8e4efc5e58bc50402174c5e3937f10c623145158bbc812b02540f095b5239609d6ab19000843f2c0410f8af7062a2bd210fc32d063632ea0f0c1e1043e0254800424f95ba01cc53d41e18b96174c2e8809527ce1b24afc90012512) (q (ReplayFast.packedGroup 6 0x3f8a7d6c19b231125fe1a9897f06953b967d681611dc9428669f85071ae129c653882b4a13f0acc33b8370a1371ca41b75099aaee34ea848c29f2c8542363b6926ca117083440d4fb1abb63e4a762cec51f611bb63cf86eca1130e44965851f0aed3d2e10a8172882b426420a86df1e9642b484e4415882a42826d8c56f234236c2843c039007e3a525c2cb852811115e22b83fca10b584418450839fba0ff282cc2f105e60d9e1b381e703e540c6b4687d4a05730941c38b48a00b404c36f901a8b5f019411c85af00ba11627ffc1c1092d3f8e1c38bfa87c308e48e9921a81db0f8401840e981d203b27eecb2d2b320fd27ecc4c517fd1f263bd87c89f97459497792829f4304645564d6ba94e0b722bbc7790aed33be4d0817294a329441a54ceb99d633bc3608d6a9e9f4874a474415882a3d3a7cdc0b713913a7e7fa8fc9048e3a7a77cc0a90c293bce4be87589dd319dc9bc436783e60d9ca694ec58f0643fa366d6a51fad00be77c8ed31dd23b140178ef285231b341484f3b8ef23cea7bec5bf0c7d3cfe0c784f49bbb2f7c2374655a8321952156c2ad1bb93cf63908b8a9e771e043c48fb09e73486c11c4f37856e05140b94f3183da05ca32ac23b20b6195429d4f2b9d6a413c1238fdc9e4b0e3cbb74f07816e03e2781c61d285d3b8e7ca82d1209d3b8636f8f1c96130e1c1bd8b089dbf126c0e08a1e9dbb1e043c4878d1f613b1e8f782b69d873c64811842d20613b0619b833502d53aee5ef87d5225d3a861cb846f225e1794229939a9d0f40547c481a31e1d0c4ead88e1f143d0b6e16d831286db0aa47f6878106d9318e64a8c6f06f2318a742c5ed230d2d9e0da81b316cd386e11d853b0e424f9c11d823920b614ec00f80211c3539062f783651b022ab25b8cb712389384e6368e291905291602585a114892dd659d80b714d92dc65b8832f062a2dd26deca8b1afb02dc5af4d198dc61b9c7be4cd5a7ca193c144431397762f241928bb4813f027c6be42ab86260aac625831d1871334e2b6945699873904aa448cf88d6233a382c6af2299192e32586a10e092fae5da935117752f9e21981ee97cb31ecb888cac8cf70d9433d4b6ba37e583c07e44d58d8a135259ec097217d27de4fb94d496734fc48c08d6296632ce47434b1795025c44545497783d625da56bca81151e0cc452940eb81d607ca566cad7162e2b345884b1786560c8c68c4947928e2c5c21b843921192c5e79d84351e6d2c1e8e6948d264d2c1687a8f3f213e10ec84d4afd8b6e3f0257bce691b792b5e6258cc306622bf2566c3251661296ebfa93b32c1d254652d8951086a422252dd087211a10a484543ad875a2c14566447388e62ef2522d1d70b85270634c86ab0afd269624d84b514b5267615d93f72891260e2818e2892a342142179082818b201c0624947a10e421421d8f30895b2f545f58b3d180e200c60143ad895a2b3210fc21f075a4f7a420c01b07263f043c08e930ce60db22acc8410ab1066e010819a91c7238cb49492f890212cca7348cfa4e603220f0cbc703c22f2a426ca83177a01cc5724835990e2ef418e8c508f9b321448f8c7c8deb1d4c30846e9962e2c1c5f3400b80161a5e40e8d1e8d27119c064928b0c2119ee2f7872c8c7b14ec992463782320ada2d1c5250eb9164e10989828b0308d49f244d58f021b0c749431397922edc1898bb487b318d4237400b82ee002a16dd2e9265230f216cc25f05110aae194830f18b5053e1fa870d0c6d038e5e297111775002e0058cd3159502f631a912f01de5b7204ac3dd1781002e04a800b15ed025600580951712053c05e90e72d5a0a6ca0d93e500164f9c8ab80951fb2098cab582830902042c0838ad708be55ac07183fd0faa12cc89e82fb264e3beca77857a84af16fc578414f801602545c4809521ce002cb568fd902a60a2cab580bd15ae053a121c3ed269d053e31e83fc817b02540058b89017a002c57b814f038b2f145658bc914422eea0a7c7b917360a3405e846b00162bdc5e28acb14d256b45e48bb3166603542358a692ad22ef446180b7257102f600580951712195c00590e72d5a02547ec956b15ae439c00596ad1fb255ac04a9589017a455c9f383fd0f9a0f8c3ea84b30552578c29e8cd5260502f6005941b08d60f64b5690e70f720a345cd81530192090c05b8b632a7a2ae2005c14f001602540e28257017a4f9c37a90b3133a1844829923d2001053e0a781c517ca002a0a7c257012a07149f3800b0dea42cc14b801b16d617940a74257838a18c400541c58ca6002a05ec00b012a194c00d80bd27ce18c437a83f70c22544c16d40bd8016194c04a801b053602f49f386f521662dac2f28297029f0fc4a4140bd8c16439c3d7814e80bf320c63e956924d649ba005c2ab0b72025400585d300be2f145658bc70f4608042a588c311da18fc5de85fd128e2f2a02fc00b0ba60aac04a805f11ca400498394a1247a02f4364892e80bf0fdc04a805f04c6002c2e9801b27ce168c14d40bda08a17f4579832d18f5017e00585d10b96174c00d82ab0b7202544e08bc515962f1c10083f12b22230c4768a450c2e187430f8bbf176644bc22f80ef05120b6436191f2801702f415585b9012a0714131865b2402160402f8bc9131a2f144c88acb17822f1cab4879f09aa080409f86b71182) (ReplayFast.packedGroup 6 0xe44233909da17a3332831d545262d17fe2ff8bbb26062f145e495312a95417e5af8cad06fe3192749d0cd0a5a4d547494ef1af1647aa776d301041248722ffd5a32d0217fc76bc42b23590b1e163909c9da73b5c21a8ed2858f4364831905f058e435a39ccef10e723bb27dfc43508563efa842cef11dda3a2e2198e8a890b009c24293588d974d3c365414d872a0fd4895814d21093b867708f209c3f4ac45764db989fe329a68acdb90a16345252ac20514a907260e484249a1342fc70f4a8994fe29e45428a8915165fec541449d988230fc6138c452b8630ea1e7c3cf093a174c14d83cf093a0e442e98792893b127499483cf1eca0e843a386f70dfa165400d8391165a3dac6848981052d4ca61e7849d00364f9ca109434893b0f3c24e83471ec94c1e23386108e6330f4a758c46893b0f3ca4087a929221d641e7948119ae1b1c1d0851f093a4794a86449da90214ac32b83cf260e1ea47998349252211bc66b86c5165e0e8424e8730a60f195c1e7834305354ba61a0829a96fb2e0c5bf84c516f902160428030a5cb30f46238c3f1cca3132042c027010a3752965cc4b189a29ec6208c470f2a5392963c0d501ba2a1295cc09701e1460e116958c879f0f3c7b24ddd8936147c1ad96110915182e3fb89ee879f195ca4091830c161d4c6cf8ddd0676165432b829725721a641e752b98cae507a6eed48123061d4c6cf8657052e0e446ee834f0b2a11bca38947b05ee2f7a6eed4810d5e460a1e7cb2f079e37728c1c6570045182e1c891830c1533364d2849f199a126a7b0cbbd17662ee45df95c3178535e683f82f322b934e62d093fc976314c429a85371a912ea65d48bb11a892a9e03e8a3294cf143c2868aa694c70abcb7349af94ca298c2858a66803b00744d781969a2717242da83fc9a03344c2828d009a2b36e427f8d1497f33d8495c8b4a975734e49ce8b8d175614145d14ab3a1e62fe20f4c1e9156235e455141e9956607a26bcc50515692ec65d48bb10a1a35e25d0c50d170a13143538ba0999b14b427189ee882b312c20a8cc121e6333295cc50d183d2da65b48c4a9567142c27f8ab28f670e4ca46836b03ca0d72385c7b30e150a3e4d7870b0b960a3a850c2af097941561ca905493bf50144ef4d399a724282583c7c5160d18ce31994daa1bb063c86e51818d9e460292fc7b31a153d9e1c892ca85b3039c16c472589fa249a1e7c2271ecd0ece1d983ce8d7b1e8c35e422f859208ba1ebc1f724bd0ebe1d783d689f3274427c42b18e4a0ac282ac7ab20a9203e0fb880e94470274511473f87061cfa8f4c38d267533863d491e897c733845f152a78c32186c46552779896311c2658adc9df35374be78c2c855f078c0f58ef8855b0abc1565263870e2f2a92dc37b1771485615b955b05693a860dd8189031e122a720c1df01d912ae5aa8b5f16c212ac52f498f8a0e2d7a318c0b71779008e308802309734a4414d4455897207ca011c0231d42263c14d83350c221ebca38859725ae0b74318941f158a006c14b83a504fe09f47208fa108aa096cb9694b4a34f11bc7cdd12f052d3dd68729214931f11bc01182dd1d420a6c19a8391283e2b1414b83a51d7603bc08c8afb131d3d6e72083f49d430b7c011473181922ed453d8c3f1f362d3a076d1c307fa4f247ba402381da008c064941f158a184400d87311d42165c1e5860f28e225f42f2829b07221ebc19d82130eb22cb4677848d0daa0fbcbe44ea18c2203b431887311ea62b14b389687234e0d2c1c8821308aa0a5c0b7808100fa006c1f98ea08e631cc47ad51a781da05247ad833b05353d6e0ba8213053511561fe846f08aa0f744f7449d943e126c24f8edf2c22147cb59848a86cf4a0c5da40ed8c220a6c948829701da0d3c00591f707e611bc1fc9427225d03b60768367189612744b28e5bad6611ba24ec30b0bea2b745da8c4727523122076c29706ce312c308829b0f5e507c2fa801b23b6076c0ee849d234e03b42cb8e5b1eb6325a8d3d1db03b60c142bb84fd24b512764b2800b0da633c2076c6110536476c14b80ed04f609fcac19089294903b60ee81d9158a18448e691a70572127400c80270a3e5e34237863501d9496e5da8c472a5231221b3c61105361ebc5628a1f059e0d3c17982f108de0e4414b83a50c6a03bc1b3411d856e0ad408e91cc8047008c308829b041a496c063818b0a5606ea92dc52b093d49266258add188e288461e52478a561842804c3dd225d008e0118610931f523cbc686352012263a076c01b08de1164b0880eca43b01f440d5003a43a400a804c01f047d0b3e80482cd859a0b3c7c442cd859a0b2c7cc50099ff640241688f86a477020490fc07d00613b763bc8edca43b3ff421b8f0ca4230fc422c51f3a39a0aea8f7c50d2f85475e10295ca974f143427f8ba6a3931de4b284b6996d20cc455d51c582320aca8d9d0132bba3e4a850d631214146061f184baa2d335b41c28b9ea2cb2a9c53185091541332666482b4a29b178c1c9875f243e33261ca82f316592d265a494c896db33342628cc8969313fc2868b6c96832d145a484c5168116be3ea912f0b5d451e2388a109d9b0fb476650ff872a4f8a87ad45d0ade5192870c2050db542fe1c982b2a1633e149f58f90a15b120c24d50a39e164fac78b49df803650cc4ef4fe38702))) (q (ReplayFast.packedGroup 6 0x7ec1de846b236a22fc4458611270e3f1485d81a10881138e2a080830cfa11ac9188c4b246637ec7eb8b412056309461082731809118e04191c3092651a411986af0d42312c24980832386124443b8211255a37fc9e4846b0696118c6578b63145e23044238bc918b6327406d828b1869118e2a08462817f08cc2a0808323860f2c24984910b32138c05f86a92efa2ea482040bf810608448e18547068e1acc2be9175208228cc05f90a88a8f020c10891c302e605140a390410a8e166e94b801b0181151e5d593c1267e404a271c2330a82020c8e1849309221a8443b94692082118e5d396bc84671504108808302e6051c8e193c907960c2c24984910b3219f423586d708c608cc262854706825df400d8a3309c6343484c8d6d22d2142c80a44e38036131427192250836322c638883b1781138e26285411756166c262879f0dae15042eb91b509c6081c5be45d78b7e121a2cdd4f917e630545ff8c0f26ae4e622a3c5990926020c1e584630466131436b8541238608449e481df0cfa11ac35992310afa45d451980bf175648cc6fd8fd7182630545eb8b4117fe0e1c13942338dae150410891c304660d04359857d22ea28cc05f8bab208108ce3cf86d70a824ab410891c31bfe4f24185867d08d608cc67586ed120e2314bbe88670a8e142c2868bae8a8f484c2a381fb170108ce2a092ad0422470c6ff8173028a0144185867d2efa41045d58b852ebe081c119837720c5118e24984910d5e118a272ce2916f902fe05f929688c7020c8e188770dae4ab41088dff02e6051402893c9061619f4235946908c633ac27286ed120e23142cd8ba52081166e5c784a51a6913962628c9a88c7020c8e1946910ee150423190d516924102231c08304224f242628463098a020c8e194690f3e08449e4830b09ca121c27144e5898a2d6a271ca2f20ca34aa243c8c11186240c47696f10dd5118e2df8bc0882b118c52a439788c6175c0fe8a9a86bb306c60185fd183d048e0f5812301d1087646c9327224905c63278d0881d7498c5994085810a139407587ab0cb6193c4b790ff217a05c490797bd0cb643fc1e7801b06961b4c29e859b0afd05c632780eb0f56021432d84e512de43fc85e83cf0a52126c22e92e10916009c210811b004243fc3d583cf003646849f2834b0b3608740b8835d04fa0a0420a830881d7126c24f84e508ba119c04283cf0036196c075852d072e43fc10489a500fa02040b793e50b3627140f9828111b209f4b9191a1082a24ac528441589aa425c1a540eb8c9e197432d849b093e1394233808506161484064896f21fe03ac1fe84151e66070450f92e481d703ac9f24415893e126c27183f50a42121c67a84fd0616333457b82f3267e287c20a496f89ca02141cbc96f06a503ae1cb80ea89cb117404283cf00360e443dc849b162213949e585290cb6193c1d2828d217a442c38e8b6d282a3ce42cd8ec496db0d74acd848a9623127c3dc839108ba02140648da7286e193c14690bd16ce346c0a581552f7a0d3a272c49b093e1ee41c8845d08ce021432d864f074a0a34272852d1abe27ac1ae97bd282a0d3c4d286d181023bb2272c3cf010a0a341d2864f0cb6126c24f87b9072211742338cf50902148424484e509c60fd43688a7516220d1c45d89e907fa14fc8fb80f11ddd27a64f483ea8da32bdc3684b11893e126c2718481217a27bc1fe80691dbe1e1496546d18da20be455f859b1d252bde8ae82f32ebd08761fe821d0b620faa4d2c2092ece4ab472091c10ade346a497cb6d1895182e262924e8bff4c2c5e245d788c6295458843958f32152a16ccbc3178a14045e542c7872a539c210841f05ee0b620a6c1fd1e49021632d865d029a0b1c10483370682006c32793e527ce175ca31976722e201f404080848baf4f9c85e82091a3650dc87242c78cba0b1a075c17102de02040754571a532493c26291f0858f053424d849f066e119c1e782c7090214b497890be8a5f317c63792c518e50b1e1e7814d093e13f424d8341068a056423382bd0616193c9f293e7217a175c0b8816f010203ac29492f11bba0d7424588d904fa04340648e131eae3c042b88ef10a5e436c16340eb9dd64e2c07545d789360cdc1a292ad07fa2bd4144909d0c164bc438e8d812255053632d865d029908761fe91a115ea36c4aec414d843a3b041fe8339072a053424f852b09362bdc22e84670c720f3c185801b0c9e1fdc4d283e30da624bc2cd90771f82175c81885fe934b0ff424f852109362bd468d8db12c79087632e814d15ee11741a897bd125622ec0b586c307fa58f468d414d879e08744d28ec107fa193c3d5801b0eae1e0438e814d2b1241da0a6caf50299269610e8af725c20d4210ecaf708ba119c86c83951d820ff410e849f09363bac4d2938b009e44ac1f5865d13f5436657b8467043a117424f8eeb06a224ac9ee816b07fa013c8de4af7866a0f3c57b93cb21af126c85fd3f705b92bde32d83350f720e4432783a5217e47dc89f8af7217a3dd2616d1bf01fa4b1c6164af7a17e47dc8f28335051a0e9432787b907222bda866c4ef08412bde22e8467093e126c16e8eeb14162ab429f8481291a03c457b50bf866a0a341d2864f0f720e4422e83fd217e127c24d90bd0a423dd416e8da716ce12d48d050bf87fa0cd432787b90686) (q (ReplayFast.packedGroup 6 0x5847ca406380c6055a5a4c2ef1d8d2d065af966916a90d8e178836303e52cae9618c7896271b1c66b4b11abd631da57bc2c327452ace286835c94ab01ec2358b128c2b127c24d91c10a423d0c30a848a8467581c119944c94a300dc74e467189360ff410886708cf719cc33d83f494234fe463d49a193423d5a4d2cc6d21e6320a4d0c8ff02c23c02338ce6f07d5037e7bf80de8b6312cc2d886710da909d63bd8274931f2b14a0f8f5e92df05140ba49598ed61baa4aad47f2b52091caaf8f2a87430e8479b49419f464edc1f5492b924e420247fce8d2109219e74786f08ebf11440f3426b88b2079e052875f03cd028e05181e70bde09aa0bdd0c302f520ee5da925b16651df605284228ebf13c4212473186420c3c62746ef97da21c2376c04513411a261418fc686c7028c1b1947d29a5130e76e84c28ab304642ac407b8212041c980807a8c6f0cec9558779075118361b191c484e71d7c13946038b12180c8a091388c1749849694605886a42d203dc10700f515f65d590148ab318dcb068d0880f7042403d800a89df348c67d8a111a510f7e83c901680f7042403d43778f9242221adc4e9264d08ce62f837b16a908462598fdc828f257c7aa40a7a0c23d3203dc21102e605240a38145279201ec022830b08d6006c519835b068a0d049f283df0c22117c68f917d128237d411984ef0b722c7c15d82dd0dde21c4053837721d247c4b2f860b1ead0dde308901920264e8c83095771ee20ddc4ac8d2689df45f42358eff0afa21c21efc6af05ba377424f435b842205cc0a291c3279201ec23584ef068e0a2c1d383df06b6117c2ac978904ca0dbc8ee9233225515660b98149028e05148e181df27923bfc1fe80ed217a27bc895919323ba48c21adc17302920d6c79b43df842205cc27783a7068e01ec022801b0292051c0a281df279211ac677845f07be2c7cbc49115083e33d491986ef1ecd0f7e77f918507fa42f42b185b113de0f7c895871f246113be108807b008a006c5198173029205148e192ad03be4f24235834b27ca1564128895704b609fc05384ef0c224cfc2eb967d2032347c8308ce48baf1bfca4244ef89de1a843d4851f22dd15660b981490696006c0a392ad03be011467785591f3a45f414445598dfe181437c870119ea2f7ca7344efa4f21552213c10103e501fe08f807e81071e043bb860c80ff0294277842680f7042400585590206156403f807b0106084440d459ba7ce07ca2acc1070ab115c620f89a08ab34c04041441b8b0a106a2a3c4e5209a162482744e58b0a160c8284377898a20ec690435d9942263c64142ad8c22507c77942739fde15fa119c37704662d041398ba90a8e300c2888c1e84e72acc5fa8c1b18160d74b6b423389ca42e2041c107010507b684f8f36810708440848173255a051c0a291c31bfe020c156846903da43d411c8acf143e0a2c1b58b4f187a30fc623944d131107b608492ad0422470c6ff817304e60fdc235801b07920f2c2ac8a3308d20fb422f82ad2792020c9418233068e0a2c1d3878503da287a119d3e506963e7411982888ab3183ca3890a4855b09cc108810902e64ab400d8145238637fc9e4808308d60d141a082dd27ca0f241e5845f07ee11a451985590afa26841568fa70ada15bc57d841e855b006c235967d250621c41568bed0ae115f69f28acf0f8a096cb3e89c92b46598427cc433235909ce08492ad042205cc8e18dff010611ac2be845f08d209cc14583a70b3509ce1858bb504e62ef2119d3e51f3a006c56787c504be096c4aa84f904664cfc5d5852d2029166e0f68a1f176915f6108810927920c2c1a283411a3e118a2acc611158a51c48f9446397922f0423180e28a8f2e847ec44e586ba4ec47db95450bfa2fda271cfd31fb610cc78441ed9e6e58340f64463898a2f1220dc6df0d110e7e3c2873084e72eec599924b178908cea488ce0817f18dcae292148107020c08481768107124c1088083238605cc0a281470b36124c2348233017e084404191c307960c2c248846b04e645d49e084f5073e0d0400d8b771466106c9d18c8f18ea5b5c654439f88d60c2c2cc867d0d660d1c9d18c4718ea32b45af839f190509ce2498469046602fc2358bab04e60d0430893a3253242ea139c233092611a45d580bf0106470c0ef846b08c60d1c919923120da37ec7eb827288c708cc2498469175602fc04192ad0422470c6ff81df079611ac1a586ff0dfa1bdca6c854704e70d748254233817e084435086af25ce020c9568211238637fc0b9814500a24f2433e846b23ba311c6548cab178a315c64c8c65053e23fa05fc0832386124ca348463017e08cc2a08493092209cc9e084e316560d1c99f908126424052271c541010608448e193c903be2ea427183410ab24052139c463017e08cc2a0808307960c2c249867d08d62eac2728b2b068e1bfc37e85470afa09cc5ea8c0117e2525c603457d982e2f6c5fb9497184509cea7c91b5119221941398b3516964f4c59d427384e62f4cac08bdc84e7492c1394547a55a08448e18dff02e60514028814703be006c7eb8a331f4e1df411c91bb04b60daa139cbfb1fc609ca272c5411756020c10891c32792077c185867d09c60d042728d051a6e35145c8894e89cb15045d584e508d615045d585471a3a35ec1c28bee8a8f) (ReplayFast.packedGroup 6 0x13445b0800b0f4601a49674a3f81261ea44f68b330f162d4418d813d0d4219045af94b709fa28fc46087ff24fa4e5a51fc9ed0c822d7c1008544914b080446288a51b1211c424c84fd0a8927b63208b5f012625cc26584c716c62d6c3d4895f0d8e1f969f383f48f5b0cb41d146418c8211a452f470b83fe132435b83312885190623380f3052e11a432092570c2d19066728b33051a2d84320828b14bd190610d81fd00e6035c07e87eb0fe22234478928116ae10045ae87ad16ca1e5c2fe93a48c2f119c5b045c58c3a28fa27bd1051699121e1e6934e812725cc27b8b61012618945b1409381261c2c03d84f716c2119c5af848716b113de049870b16b21dec30b863909ee1e742e28b5f23da2d5c7a9851916ca2d742fe838926a5171631c84f701261c2c5ac807b090f121c52f40938fca2d842e28ab90126116c5ac861708d22d5c52f81fd01ae19045b2929116aa0cc4b1c88f3aa6a218c3f888932aae03ea320cab90126116c5ac8b570b8a1f945b0879d0c2e17f432088f111e60e244328b5d2c7233aa3f2cab908ce024a2e2c97316c6189427bcb6316c217142dc89ed16c21dec3858b5909ee47b47a9851916ae2d9431d8b5c8e171e2499987e48b8b2d8c2e28b6116c62ae4049846914be116c5ac81fd2b6219f43c4870b0616185cb638b5716ca17f439e953516ba33aeb298b5493db2ae404989ed19cb116c5ac49ed95722ccc049846914be01cc0fe85b90c2e035c8df87eb0fe22234478844b0c7e0fec1fb80c916ae10ac74544f781262ae403d8a5f01ae2d7c5b087a30c2e13dc2e285b90c8627b44788893089618262188b568b8b01ec7ce829689ef024c55c8b3316be1e8c03d8a5f040a185c8da949d25b216e47ce8b4c81272d7c3048ce516c22d8c10084f714be024c2e28b5a99cb18245b189730c4918265af84f714be121c30444f7840211ac27b8b6116c62ccc2658ce108be2d62670c7a324ea49ba3f2cb5b088618a431a845b16be2d843f286b7098a182452f807b157255a44608b33120616fc19986f08fcb2d8c8a78a5f00f613dc55c4093898e024a304c7e503fa2d6431a8b4d0c522d843ce86092ad11f965ac845b0fca2d7a666c4c51f511f9655c8b590c6a2d343148b610f3a1e24102933316b613147d48609a5b22cca243c20501ae121c26587e51571121e1028609237e33342438ab8999b3ea4464886516ae00445aa891daf2e2cca3f2c79f0c2e1e242628b5b238e4d3424083cd16ba52ac379c4ff16ad182606b86170f121fac886888d118611347d49569079a131455c934d16b513de2358b610f46080430b87890c122d6c2639591118623b432185b92d8e13da304c46b16c217165ab87a30c2e1e245018b652d8e28542dc8b5d0c8649ac6c544f796ca05065018b56812708043d1861712ea25c4b7c966b117a230c4649197111a443447686430b0613dc0498b4d0c6a2d64a72935b1b964ecc0378433011e517c3f280ba8127160c1008531071e035448e91b92fea03f402585a10bb600d404685c511ae20643df809326ca050440844f79186443403992d9237e2d3431a8b58890f01cc59942b5ae265bba008cb330f3e01ec1098a5f040a13dc5b087b900222d942858549075222f4146833b232e3332008c4f716c21ee41099245090e13f427f8b5d2fca0a345a68b4f00f6297c1028b330f3e2d4470d822d00222d6c262922101b500465a88b4f00f603243798481241e4f043048b53056a0a7c00844f780f6297c1028b330b7e059c5b29245090e2d3c27e84ff06522d74a67871f16b612049988a15278213dc279956b16a21e240f28f7922520a245a644878f3e01ec52f82050a92230c47688bd232e2ccc2438f7d16c21f0c146833b199b2d3464e8b50890f17d49228b4f06521e7c03d8a5f040a152445e91970f5e1f0c19d8b51090e2d841468b4d193b5c54346c45d16b1121e46188ed00f6297c102879f0b7e49bc24394cf16b219f45ad97fd266508be1468b4d01aa03f4034800a82cf297c2858799040a152446188ed0bfa230442387ff12ea280c31f876f0eda18642dc93470cfa16145998f7d16c647446b38ab916a2444c039831b027a02d405781672b3e0bb4175822f11ea1a32353c72f042608549308b550d4e2d7a645c79f0f3232ca60ec5e52f65306e2358c8b18361e8cad54c1b98361e7460e4c8b80f62f6a1b4c0f52d81028e55f8369014617ac9ec4c7380f611a48734c5f80f611ac5d2958f233e2bba5f8c33d02d52be661393111769017e03d846b190e3214572805f1779053e7bf814e95a72be45f88ad306462f524dec9bd1ea909662ed825898a72b9c56f81ef15b530a601e932c984b55ac96f84ba9843314c97a8c28982f1abc2944c13a1e2304cae390d2982710dc21a8f72940b14642408a050aa21e04ad24c0f87ea0bcc5c541df83be502a602d52f05b9015602a80f097ff2ffc357948087d30fa4260412383ca048a5ffc65717fd3006a9d80e297ff3d941a1802297ef0bdc11d419f8f3e067a5fac1f7016e06a25f9c2472ba92fbe0308ee697b72edc5e48acb033e2f125d7c3cb00892e9e7d082dc974b01ec23585bf18b22bbc8c18c32971f1e7c5c74ba197424e7c7e14ba19f663d1c0d190b6971f1e8c6574b85a3ba5d7c2964b81885e431a5bec7a904ea3cf47aa4b779d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd41a18217072216542b583670e9652b44c784650b620f940f984f72a0213ea27bc6570c22163c2ca82110212002c2b1828b08be58cc08083670e961ebc1c885970ace19c21b3c7af066a085c1c88d87174d0bce08485970b1e117c2ca93e7020e084427b86570ad615942b1849f00f658d418585f509fa52b428f841f05e60ce4a898b2f06ce1a063408c750022323c49c8ca88d0301ec7148b0d2fda29521b3d28301c50bce03d835105ee1b4c7e58c731d850846084858f0b2a1a0432b86110ea2185c35383910e9601ec2cb85670ac6042c14586f3069e08441799189264a0084a6f4211a69e084489942f38b1e165434086570c221d4430b86a700f61bcc1a7828b07221d2c2cb846921061b4c1798a1f12ca0d9a379c4f70c2e163c2ca86810cae18443a886a70202042c14583910b2e159c2b285632b62415c19086c72c0a117c1fe89e909351a9e03d83531e660d22346c381002113de27b86818b2e165424f464180f60d2230bc109001518263bf87870eb113de32b924685ff0bfc7d044ab92da3dd21c4c5110a1a32b2190d0591d8d08be2b385632a15077e0df8167974200420a0c1c127824d72042c46b010903b63c590e2812701ec14d401182822ae403d801105362ccc0b3801116aa024c0a08ab900f6297c0768b5f0f4e2794346416780222d540a08ab906422d3c48c832f16c503b60088b550126050455c807b14be3d4c2308b6528962d62008c141157200448e88b628023050455c801116ca3d4c076401182822ae4008846701db19045af401196662d845ab8141157200442fe8b5f1efa594c478845b16ba0e245ac409382822ae4034817701262d7c7a98b6501da0d1cb298b6316662d745ab846708b62d84bc08b5881db03b45b181411572024c5af8f5316ca2d543cd807b14be080c034817706162ccc1d1886108ce23b45ab8b610bfa3df2076c141157201ec52f8b550406024c5af8f5316ca01a4a33975b0a32182c5ab8b5d26fa17f430b409382822ae403481770616024c5ad807b12e603b45b1833f068e5d6c5a88b55169e45ac42f88472c522d4c14d893d16ae39949708b6481db13140b3409382822ae4117934d0f02052c51d90af269e077c5b0846716be03b48fd806902e605dc109834b16aa0c2c04989731c5213f49ce898b0e0908be0a08ab903be2d842338b5f01da2d8c0a5806900f6297c1e683dd16b205cc0bb821306162d5459997971c52218c3f888932766182487e41df81da2d8c0a08ab900d2077c3698b5127921e740a08ab9029601ec52f8213042a2d545af83191c52276c43188610fe208bc5ac83dd14761bcc5ae422f91da050455c807b14be4ecc9d2843b16ad077e0a08ab9029601a403d8a5f239e4d345ac83cd1b962254432817302ee084c18589db16a903b60a08ab9029601a403d8a5f2dce08bc363975d079a2d949b38b5916ba03b45b08dcb111a22f452c8f4b16bd03b60a08ab9045e2d940a5975d20d61b1c8fd80692f7a5bfc2e986a909220c2c5ab8b4f03be1a9c076439588024a02117c141157241ac363809312e61ea44af97590f160fd45a781c116a20e441c98b5516a6581c14f8e2c82cf050455c807b14be08142558b6109ee2d941ca88bd232e059c1178141157201ec52f8b4d16a23274599422f89562d84117828d16a908be0b38b5102822ae403d8a5f040a13dc5b28395119221944778b3282cf050455c807b14be081427b8b65072a23244328541045e1a045b186c902ce2d02340c22f16aa050455c807b14be081427b8b65072a2324432891c845f050455c807b14be081427b8b65072a230c88684ab16c20cec11744f789562d840a08ab90f561a0427b8b550426530a27bc68116665c4419784f716c51a06599814115722d44340924516aa0c54b88468196a22ccc0a08ab9169e0c3cb888b550f5a2d8c320c01116ad12ae320872f09562d8c0a08ab900f6297c10295911192219446188ed12ea25c459997971efa16fc5aa95652de6004492286190c3616248a48681169d19065b284ab16c6050455c807b14be0814ac888c311da2ccc7be85fd16ad12ae0a08ab900f6297c10295911192219431c85410c822d443d68b5509560c3448c8b4e8f5b05048e88ab88c831e8c0a08ab90d9213dc8e88141157201ec52f8b5502ce5b6a27bc6c902822ae419f93be82cf2d540a08ab900f6297c5b2860b10aa3fb45a9414189ee2d843208b5f0de22d943cc8201166605045aa87ad10c623145158b56828313dc5b0864116be1bc45b2814102ce2d5a2a5c3cd097505061458b4d09ee2d843788b650c822d7c100861f028113de2358a5f166601cc27b864116be1bc45b2879904022d5c2858e650a922d54461828d08ba443461644f7947e2d8c27b8b5b061624b227bc64108d6297c5af86f116ca1e6410084c70a96230c8868b3300e64b245aa828d09ed28fe2358a5f166619045af86f116ca1e6426582010a96230c886807306664d0cadf49ed9186074493f48a5a0a626d46b346f1914a2d8c59983330c822d7c3cf89ed0402152c4608903147e2d842df86f10ede559251fc64116be22945b1879f13da08042a588c3221a2ccc199846b14be01cc9a192ce914b27b4599864116be024c4b987a90d42257c3c593e716a20fd409e831b0d6a1b1c5ad88a510960bb41158a3f0ba6) (ReplayFast.packedGroup 6 0x18de1098636882b0174bd543e98d9e0fa21cbc3970a821052593c0a521992c36235879a960f081c2a0963500f6475a189c2bd06251b36366967c858715041614a61870e298235ec2050d792b1615e8ede8bc317848a64ac38036426a527c5751991289e00d8cf693db006c6794999959601ec53448b38e4214ac45949958a325b824c0c7531f6925de0e78f8292e7085428c85508eeb0e343ca86b90ee9099e04f8266921b27b49c0485580e64d0c9c047ad98b6131462a4631802218c4534479b842251c2395d3e70f251c5e1048a268dfb1ec414746a78d4a174438446818d021e943cd8d428d03340c3cb8d068ce35f2424693cc8c8b0924373816523b11826108860e892b13440054489851a0cec9eb435d80825d02066c01106ba2acc066439399aa0a6a151c71705464cba015c177072600aa242cd6304d206da213c49307f90e86104801b2636439491d91c28313082400d81bb037e470c04c81890082487a1c9c07b10a90dce0c6931b06e601ec104816f164e0e4c4b94373868a0824bdc837307424dda1b9d1e3028a0824bdc842700a20dcc4d9439b84060e6c43187f101f6035c22a84851a4a14146a64485949e140469144559a52354c27f8d5686e7109c37b86fd07ea0dcc1a3834506160634104801b24e61a9434a898122ba4f9413d85cd037659f427e845d25ca1154b0591ac88ab0e0c7148cac884f0d1c03d829b2b6252448f18145068a0824bdc818d0f6234241b74373a55a0d1c1a28209072601ec1b995b1084e538c1904427884e0dce8f18145068e0d1418582092f7206341c9807b0cfa01449bb8beb07ea2eec5348bcb04061e6c486885b10ba465c47c845506e63dac128862b0c522ecc7108bbe88ab2f2c387872b0e8213f4a3382d8884f0634a48836e87eb0d1c049434da3fa3ff2156c45507e908be1a6800a83e701ec1a940a98152109c0f940a981c2006c235861701520e9c6c38335055a165c84a40a98c2e03840c8822f0f9201ec23583511e820aa443885e728e23de41348597015249e46b541f381c218242358ac503e607640f294d31d8e191424c91a10486127a213c0e10bca117c3be948f1e9e2c1c244913683e703840c8822f020e127c1e5846b0212084430785e528e2006c15687af0c1201ec085810103e625dc157c351001502a60708609032215dc00d810708d6117c50a8211291e51c421383cb055e12144ca84c101524692213c109092a0ff425a810b084d08bea4888b281c303840c8c61727ce1eb2070c61701c24f9c3a587510a7614ac28f852509fa17d403d846b06160644b8195b120a62cbc99a87d504762954a84828b225e58d434090131f2600440d08f1883234f9c3a587510a7601ec2358191165a52b43078353045e085c14593d91f59064603d82f7139a0a2c1a840e1821211ac33880e11976179c86483fc81c319c400d81090d4e47340f18191032a038401883cb07fa1a9c1c9846b158a006c4cc846b15864322353c46b158a006c35390c913324f9c561d78910e21e4c47246a78202042c22f87510a3e1d2c27e846b27ce1a9c38495b120a60a244388fa10686263e50f849c8d4f0424005807b08d61a9c4388bed06a51a9e9f381010216117c3a8852508d60a2c8c78ac30d4e263c19a807b06421bbe50f80768d4f01eca019795174d19c630b83ed0d4e2fb43a88b0d0e9627ec28f846b158a1e4c377828b0ce11bbe235821128e21bba586c46b07224b5c43846a780f6511423587930e961d4428f846b158a27ec353828b07da19c6084846b08be19c255ccee11e31297e86a8bb494b31b1ca88976c864319cc1904a558bca3b2a17fc1f306e20bfc1fa40779896311c03b8c42947f383c8e64a2b847e15bc4a64a0797122f724f4c07b22be1eec3db829a80331e243c08779002a006407649cd8f021de429d8bf680cf27ac845854300cd26f62009281231a49ba4c5c52b0f5e0834357896d25fe30124bad1cb2b6a4cd24b9c1eb1d36010495649719b4e2d9c064493d9e7612ea12dc027002e096c6ea49398342004248ec30b001523be0d2812e912b1e4489f4855808254aa3f3c09d28d91eb623587928f233ae48fb40bb811a445c3f388e11eb202ec1bf97768f0f1e1c1c3838517a51e1e59a838316751dfe030971c8e0b0b647b046f3889e0ff22e3cb6f21d516c6ab484cb2bed15ce3bc97fc8ad7006c4de45678e9e1d243ec8a0689f707940c4857288971c843ad440d9f7a3efc7dd842f1f7105365418c7d18a22b946158537027a0532205cf450ea9102600d89cd22010ece3c487910f9251ecb3a4377a33a4c9c0dc417f8a460dda03bcadd099608043cf85410dae268c4cf84a10d6e04fc27d8c490ace55a499184af0db6548ca6793c7117a167c2c28661009a16fc01b8111111a22b422587d70fea23d403b91352cfe143c1d9913b075e21fc43d8013113a05fc23f840d25350ece2388531133e18749ad93d107fe30ec95e8c45081610241d9444b822200dc2cf87c1112e4a9c465913b08fe1024a5d844a8acf1b5c1db44fb8dae0edc2358a7b15ba132c3cf952300e62ed227bc5c7292108462cb8211079e195c10885950b1e1c2401143678c3a187c65c42f3a0e21b9c371904e8423042400586570c2211a41798597042204242c7800b0cae1844083804502020a2c22f963307fa)) (q (ReplayFast.packedGroup 6 0x19489643d98c560f623dfc209041a0d223c9c6610222128ca0993ec8d6b1d243a7853a8ccb1e949794603809627f436f86028c2b05ac1d28c088c0747541238dc68bc3113c8c345bd898a5b022d2c08508dd162627085cc8ad706d404e84e127fe23642ba861481233b4c7644047808e02443df4559841a06da243c1f9288108b6116855d0c050ec6087923687230a6c03d816a86cf1794a37422d8b121a3c913892484471734baf8f78842f040c44a41ef85ea416a06ec6a1028d019e145821708d60e440848107020211a422f80dd0446019c2fa89ab0c22463c3d781ef0c2e0c8411683b11df231241b38a1f00221bd40df43b187220a2c084846901ba019c4d5846b08be463c30887af03de185c10b8101064208b4111807b0402435456e422d88d61e4ca0f861100f608441fe860f12fa0194596940304590d9e586846b0c22481c03d8c8518ce3124577850d06f6287c09489808587143464241ef88d6019c30887af0516117c8c7941f01ba26ac5868469021201ec1c883f70b2e3b2c005897d165a178452789cd280608b4084806707ee002c145846b0c221ebc1c88ecb165a273494181ee845b01eca9d8c7327e63dac4aa4067845a040406e810900ce002c1d383ed07ee117c234828b042e01ec2358391187e017c19e855921aa287c521922c845b041c08080dd0212019c00583a707da0fdc111845f08d20a2c10b846b072208b41b3833d0ab20ec452c807b08d64fcc50f86a1092606fc008850d0b7a0b0c82543b1a1aa3c648228c39184e2f9c620436780160fdc234807b069e090c03b8c7321aa0bbc941422d81ba0424033800b074e0fb41fb822308d201ec079899903de132c005953b1792500cb00870283df041c06e8bb52366124c0ef40678446037422f8469020e0a2c23580f30c2e0e9c03381ef133208041168bb307622efc5e39591117a465c44694a925ea4bdc12883ff1786029ca46917f107508b6079822301ba019c4cc96a9176a03cc23582170516117c1118617020203741d3806703de26641c8833d0ab211ac1008a1f17662f1c350861f14062f2a0f7c0671779053e1f183fc80cf11a422f80670c2e053c19e805e829f185c033814f08be0a2c03d846b205232145728c7d185607bc628414f874e088c06e845f02020a2c10b807b08d60e441b3834f0ab21bfc50f856b199e331c65a8cbd0f465534bcd4067820e040406e8617074e117c23481090516085c03d846b072208b41f8804506ce474c033814e86cf03741f88101074e117c234828b042e01ec2358391067a4d3cbc480770b4a0c8463990d4829f006c1a785590df21bfc2e885cb143e15ac1b3814f13422b721b3c9d1118e5eba116c10702120a2c1fe80652b46272421c9680844704240058469178a11a41458c3108be11a464782230c460c2c234828b00f611ac6548aed0bfe0cf46558a010f3a16fc47588f11206224cb8392c1090e3262111c30b01ba11a4145807b24ce4acc4199197108e239c111926f188e320c6558aed08020cf46508a7518ae4244632422388d632a20e3c333211d037622f8469051601ec2358b4d00be071cb4f8335044632ac5e48caf186a2bc46498c5b04021e8c35a80dd250e45e2111c1c72d3e0cd4234845f169a017c083828b08d608b41b384fd0cca088c5e28763837e1bc6286801084471e742df82230d6b14344c586f08ccb2f1c6198ca9230631621b3c28b08be071cb4f8335045a11a42358367178e32a43cf866486cf0a2c22f81c72d3e0cd41168b4d08d2306c3ce86650b7e088e6188c57044645ea116c07b08d603cc4cc8aef15ce2b6c56f926f04471d8c47341c788d2117c5a6805f020e01ec23580f3045a071c578899915de2b9c57985bf0c76437457541c7820e11a422f8b4d045a278c145846b0d6a071c6558caf04020d9a0e3c6b5020e11a422f8b4d045a278c084828b038e0cd400541c788d635dc03d8cc30446071c41b884384022f1241bc46b0cca32a4618930d18ad1d8e8cb884322451ad6235846908be2d3402f810905164e1c0f093a31aee0cccab484cb1182240c0058335174a19942d8958b0e6a3172332d569118623b4460890309960ccc2358ba5233e562c3b78a0118b108b6235861108d2117c5a6805f020e0424145839100220e24005830b074e0cd42de81f504464e1c0f093a3045a132c5d283f7233e3d5c60986b50bee053a111c22306ce30c46478cad18ae32ac5e280dd0f2a4c32111c07b08d632bca298223178d0d9e9368ef909960d9a2dec38900f611ac5768aef15ce1e340fd97ec876311ac0f08b32844711ac1118ca9191e315c30e9536844711ac111422d88d64e1c9d19569174a22f4098919f111a0ffc35c8c208447317c77c86b918b107be18d813d01ba08b40f79179076220cc41b8823108e224c126824b05da590c9d792c10b7a1d8c332822327de4c3488f85d911992d3e61f838719112476084891c969b0d0c4724b41ad92329a599c46b01e626645e28bb325a22f1a13cc61f04f128063ce8a0092b31d844ac4b2f8afe25f4596875a947f04140644131a06a10bc82490350856409c09883f91d6104c681a8f95092612341f69043207a413c816813105a2405a098c111006e0584251943f02611e3603d846b27091b3e00d8a3e81c31d4c07041f18f1a2fba06fc1f101bd) (q (ReplayFast.packedGroup 6 0x103c73b879b020a006c0208e1d1bd200fcb9e83c71cc6225472a440f970200046f7856b1bca103c44094ca8ad71e6c082801b0082277c2b5849a970338743cd810500360104000803f2e7a1b941fd8e7f1cd60f1c72e88958ad6277a3cdc4111b51145629a85312cb60584a5143c7881e22041e344318a6614d429897531a59023e04785370a6610c4b9385148823000470c84111c3a14dc29a879b112a37f41fb83f91c96368402683d510f622741fb973b1cd61234328843b1cf522561f683f11c791e6e3cd83ed1c3a104470686df0a6e14cc29a8531099a229c43a889708265cec7198e37089e194421d8e3b09c232323cdce1d0822383436f85350a621e6c71884cd114e225cb9d8e45091a194421d8e488f373834289c6df0a6a14c467a44118002387401e84110a261b9473b8e470ece2e02289c4110a2600f40008e1d2a2a21a43e08651087239fc72683fb030a368a328c5350a62157422d8ca1090234b22aec5370a6614d4ba48d208823144c70e858d082200f400085370a660fc4a8a865110de39fc72e88b908725cdc227855d1cf5194670e858d082200f400085370a665454372886f1cee395445c84392e6e113c738855d89c2348a289ce1d007a5cf40008e6d170221a43e0841b1c8a0fc473586e51cc5106ea008185042339ac1fd8d9680033874289841b0ca216341088001007a1044676973d112a3942000c5370a6a36fcb9e973b000200e444c8d7f223e0fcc1ea8db684233874289841b0aba195c47b83cf1b5e14d429882110f3637143078dad0dc617942668dbb114e21d42ef48f78a6e14cc29888f68abb1574679cced112923de234845f1a9a22a62408bb08abb387420d86510b1a1044702441b8b2e144c70e83ed07ee106c1b38cfa88370fdc1f685970a6e14cc29a853119e6391c6db8e4b011e1b7c26688a7115221d447b85df082e38942ae94730e5e106a679c3f90a6e14d4679940107aa01346d04cf390f621e445588850bbe340ca3b8cf31c55340e6798e2699f714d42988e5d1c86395436f8cf59c9e5002328c5370a6a084467a83fb07e2363c718804d07aa21e4442865128e245cc67bce230bbe38ca67ace391c3a14dc71e86df19ea11a422d83cf0e12324a67ac53119ea0f3c3848caa99eb14dc298846b08be18445d88b131aa91b9629a85310dc91456299853108621452435c58d2a2a479c435855b22411dc676e93828ecf452ca0046e58dca5452289c1070ecd10a629985310852144a3b3c65719ea02ac2fa945103ab18440e5c7710a66072c0ea87670a624a2c9508d6f240a2ac267ac657280e1844064817f053533ce32b879a99df27a40644ced8a6e14c4233845d191d3286299853119412e062c5945a830b14dc29a8184881f10ac20742af8f121e043bc83fd237a3ddc15746058c0a2e0486945c78b8e4342581c0811cf128e61858a3916061b24b7f4ceb9d063a9421c8eb299cb14849874cd58d762f9a667cffd0872401a664ccad21e631ea553c015003e2a9a663c2032db120c6104807b23c601f40408beb10350e8698d818b07410d36418834c9977116c1f883f31c8132e62388cf8996b052c8a24c9d8fca1c7c5d04c65a5f616dc5974c5f82523e22300d1190c01315662a8f0c869b0d3481348319062315421c904d048a3f6a62acf1d048a3c22418c831200d1f365728c870f9a2a0a61dcf1d19da405a0f7d3e703dd2cbe9f38b2e8ad74f9c2b54c2da7ce3ada30ad3e70c2925369f3894c85ff4f9c17f4a2ba7ce28aa156d3e7055925c69f3897081474f9c051409fa7ce027a2b3d3e70acd24f69f3893c92eb4f9c4ba477fa7ce1dfa204d3e708112df69f38b7c981f4f9c6074363a7ce0d8a190d3e7064118369f3860c8cf74f9c33d4c21a7ce3c8a344d3e70d11306e9f391c4843b4f9c10e40bfa7ce02fa2ebd3e70bad2db69f38b6c98134f9c7ad4313a7ce0c4a602d3e71f412fde9f390c496cf4f9c5b34befa7ce3d0a5f5d3e71d3518f69f3863c93df4f9c4f74be7a7ce534a0cdd3e7033504669f381188bd34f9c2f44083a7ce020a5e9d3e7298d2e9e9f394b0974b4f9c7bf4ba1a7ce539a5c9d3e7295d2e2e9f3933496df4f9c74b4555a7ce15525b2d3e728692d8e9f3910896c34f9c85e4b5fa7ce43020d7d3e7035d2d769f38fd496b74f9c7b54b59a7ce416a030d3e700c1184e9f38612809f4f9c0274b57a7ce2e4a4fdd3e713f52d569f38b8a965b4f9c5964abfa7ce2afa556d3e7155924869f38920900f4f9c40347f7a7ce1fda3ecd3e70fb12d4e9f391248e1b4f9c3864673a7ce19ca5a8d3e71d1114fe9f3853e8a7b4f9c29e44d1a7ce13425a6c28d00c92cce9b384812d612b461fc800a823b04749034a4f867e293c52cc3fb02ed293e8e8833f0d9201eca43829a948708dc9f249db83fe4c22479c2030c3a035c47989da942300449718a10892b4f9c24a4791a7ce1e449b44a0193821d724fed15f08dd26ee9f382091d3126ae0a4914493031b1c9b347b78f6e25ca492c011151e02dc643490b938a0a9240dc209103508b616884390e6e08b2478c75327f5239e5688c029053162c21588291215233636e8b38842f4f9c10b48958bca1822165d3e500ce0a5a133d3e704cd0afe15f82cb1f0920de19595728a0f141c4dd42f385e652f480040c5a7ce010c0624833a69e) (ReplayFast.packedGroup 6 0x21e444284e1227d045e00681171c7206166c786e51bbd045e002858b022e10d41df88690f82194420d4117800a00042b583c510d21f040c28d97091e3672047c03d020e02ac73694510cae0752006c3f9000200142488de71cc61b946cb400588e200340028de907f2145c6cd4005801a001471c400d800a003444c911f011e377c3728d8f28020fec71e408f801a226488f83f707f2144a006c0050a6e14cc29a9729085211ec23c800d021a156c32f83db10fe21ec3e888ab000214d429884cd1bbe37641fb8ded07f21b9c6c18ddb00a20b54a2e82e1010751846eb40058a6e14cc29a808308f611e40028210810714dc29a8899113a447c43783d307aa154ca87403d811e020c21683c7022e00f429b85330a6a068c23d8479042300342ab942507a9068e08b8083085a0f1c01e85370a6a226444e911f10de522c1e9408f810610b400083e9091e045c6f38e630dca104410840838002023c1f480830a9e123c2a68117077a0f1c29b844f0bee27ec1f98cbb08ce1bd40d18de71cc6365c736816108722c620d1c00101060fa423386f5022e0f1c0d18de91cee10e4b9541a38002020c1f484670dea045c1e384311bde10e428c81a28863000404183e908ce1bd41f98117078e5cacb9984391b4510b600083e9091e0f1c08b803d1bc2391c2168e450a2a392a216c1171bc2023c04183c70002116c23383fb183a364472697330872157472243e9811e020c00085370a6a116c2338c1d0a3a15743348d20811f0f1c1f4808f1ba50fa60418519078e045c0d1842d0872397c04180010ea64c1a0d1c0830a6e14cc22d8d22810714cc298879b01062e8c29b8d4d078e117c1f48d328107020c2988c8281071e6c1e38531010611ac6de4083878e10c405b81170872020c3cd80010a6a14c421b801b03462abc37a83dd0dc637bc7268419082239fc2c88770886f14dc298845f191d10c63cd85370a622e5c218845f14c910c61e385310f3635f45c6408381060f1c3cd846b0a6222020d1c5370a622e5c69280b71555020e29b8531086e349429884371a761e6c5c68001098610c427994750106468c0d144c38a6210dc3cd8b8d000210642278c1d03464e8c29a85311a5a286c00084310d5621dc0f184c2886f000421b8c1d0a3922066de8c8283470f1c6f781a31cf91e6e0df852119411d9e22e8610886f045c1e3842d086e3962371c117078e00042168439086e397c37a8e588cd314dc29985df089e348c0dcca050ef206e22efc4bb239212f2291cc1d0001147608b83c7087210dc73e408f9c22023c70243e9816e2ac20dcc7771665045e00081170bbe11741f486f51c7e0f1c08b851d0a4606e42ef845d07d219a429985310a4214ac6b885fd1add19a629985310a4234ca1f4c1170a3a177c1ee801b03720f1c2918ddf000238ec88091cf07d212f4334808f1c665d2c71f843b0861177e0dc85df19da11ba2efc1170a6206e429b8ddf00f604245948d8f02c238e20dcc3c7022e147429185370a66116c233928b260e38fc0dc8d4f1a4617f46a945239bbe14dc299852308b611a42ef8b871a46068c28c8e3a8bbf004429b80b71509148e29b85330a62148c6a68b971a4a02dc71c8481155638dc08497331b1d148e29885230bbe2e32291c45f0a6236f228ec3c70a6a14c428e8523173a2ec422f8d2d016e2aba291c5370a6a11a422d8b951a4202dc554451d822e14dc29985350dc6148c22d851d1a8d148e29985350a6235745d8852308ba34b46b486112e9e3592371c11713c638ea0dcc51d031e083c0dc45df834238ba08bc001078e0fe41f683f70bbe124c24881171b0636446cb97310a25045e08b85171c8e199eb998e448a2f0614372887b2e6a398a08bc0350002166429985350a6237a46f08ded1bd6379c0c28ed1022e21ec2ab865f1bb222ac45c8645099a145c6ed86d70e5e0b5435945df8002124c1fc83c7000212442ef8deb034e3e2208bc5370a66045cba8842e8bbf068c7388d9d2e66399a289d401030a36821e3c3c71b4910a6333811728610f1e2898db3085237242ef8869112e5ca46df83c71b9e10d432845df8a2636cc01f84291b9250f46e783c7878e33cc6dd44298a2636cc01f8001091e36fcb94889d10de53cc6e688f11b9e162c1e243c78a2636cc01f8001078e373c2148dc911e2123c6e68dbf0a2b161c92e9728885300042898db3007e0f1c6e785950cae51c46d685df110e22e4a7f84288a2737141f683f91afe1b946db44118ece546a082c5f70a9a1f92000c4110002041470e8dc507da36dc28983f71b9900060008e0c885f0fb46f040019c3a0414371848d0002144c28a8e00800304141fb80011c3a39fc6f68e751cf610bc72e83ed1c961b94ba18da08dcb14d429881611d7e0612371c10507ee38547068e1d28ee229c44b973b1c1114561f68105820a127a217c42f116d138604e809b19ed04160828dfc881f2fbca2841058f36387408285151b3600e46f4840f2e7a36ac731886909c21f048ce8185089e391a2b5c0391b091456082879b0ad614546c98d831c3a00fc3728da10a6a14c46d5973d10de365c45584e127fe13348ce86e31b1a11742f445159c3a00e4b2d851510d25cf43e081851bc23794a1d8de68ad738740008d85007214541e38dee881f000473b8de91caa00fc1e341058002)))) (q (q (ReplayFast.packedGroup 6 0x2cb486440098cb604ac467810d0062006c0da81170136002489f800a822f1a9432b846b022e1bdc26a835d0015045e35287b108d60324b7f87e5042e0ff42498189022d06d622e86570f6211ac38487030b4a010c78a83c92e821352095c01b0c49043632d8b890cb611aca1b8da706860d140b580310f620ff40218f150c9e4f946ea8b8b0d52524202ec05d05024ae2078c7a1198d018e2358063019102e635785a481234d9c24783c50842103443987fd0121018e32e806308d6369c1f6845d07e20fcc2f0809d2336130c2b6846507d6478c2598d4b12e22fbc14682ae80c7197432783ed06e6119c22e83f107e600c403180f108d60f3c146976706a60d440aa810d05022fbc05c9488821b3e8c16a808481e311ac1e7828d205250dc6d3819d0616006c57a83eb0ac615b42ce89fb01e206d433a812b03d60a244bf8485057a0d541b2810d02b2118cad19681235a1e3c2ec8f85102e3e420a6ced72d0104ae8f1810d9802439c94140f1af7e478c12a406387da0dcc1f8865d0c9e119c22e83f300620f9c032846b286e369c1e793e501e2043403197be821b478c4b882b881e34f941d2846b1b4e03c403283cf01565d9c08689710b361aec0be818f02560534217c335282905361a7814d21ee142c27f8b40821b5d9c1f1846b079e119408697be87cf0dcc032865d0c9e11aca1b8da707da0f3c233845d07e20fcc01880ab012e026c04c8393074a06ec403846500c60f8cbb3810d82aa0d3c27e846b00365624290852b1f8243dc544820519165fbc52d406387d6158c2b780630682275468d406380c6439c217833502190dce1f9800a8573439c047928317790956a4490e7011d04ae7eb8f608063193c32d86570f62006c1f6845d08ce00c4095921b169a48648de8d0b2f7a279c26187e50a7a0c2c33e86a9088a1c9c76a933f091e15a49728c8118da320ca4b8c88825700c458087b10c9e0fb45b0846708ba0fcc32d846b0036002c2d286f70d422d6c35486a51f822744005830b0cae1b5c2358639079a02ac6d3943707d60ae4bb38fa302560a3487b8a8914b61fac886888d11861c14ad1967d04aa1cec61b8455191231acbfd8ca684ab08147f985490f323252095d2e5267e4c0c86a83df1f123af4772812b1a7100c658087b10c9e0fb45b0846708ba0fcc32d801b0ac615b468988bb07c60f9c14785e10d5200c424b8e172f7e3a844a087be80630c2c3d889fb0ac611ac00d856d267a1b142ce86570dae14848dd8373286e00c4a3c828d00c62d9a018c355205211ac00d863927ca09b412d80310066138433d8c012b464a0c49885db245a095409892591055138697290d507be54ec9fe9680899b193c3f244c3974a178223ccefd1f2e10cc7c7444ba71241120d1d133133904ce5478a7d03462a2a048c12f02660584048410f935e299c65f8ab48123043c048416d840a1e7c03984cb066655949c0816d0ee607440e6936a886f02f414b443588d60b2a138c06700f60b5413844318dfe0d4a217c2f10015013e08483fd0216040422f804f20de166a192cac9157a0c9455d42298d5608a2216c2fd0b6608fc0108aac845310bc3d5852b089608a4b6493f4845314ac21787ab08963d44bdf866f04524bec597842d0d4210c45f3820906a60c1a218c2d5060f290c183442f8a560a6c216c66f041a1ebc1d4979d05aa4bfc15c4429a21e5be220dc07b052d031e3a981bf020e195c3a997bf0e9a0a6c10683a9100e031c1e7441184da0b9c4c943e9869208dc43843db88962ce21ead649161e131c2658d0e800300043ba43d380025e9a1e8c00126090f1e0008812877f00043e7439b8002204218ac00112350c3600088d485b7000446841d5a5120b6c0ea8a4f0e622eec1868bb68423018411f41d5976a30f494482db062a293c61c41cb829226ea0d1c79f14a6132c10093c30d720c7c09e879f09961ffc4238903272e0bb4bcf8a68830b2a2c0b2c07b15d9002637b8bd3184200242db41178d4219ac3c187b10dee0c2c235801b0156117423380c91b4e50dc10b8e8507fa58040218f150922242c79f83a5022e517457e8920822f26cc99f901503d20f441cd90d51a2a3404688410da506297a047c6050b8d00f63c0846b0192158ca1086130dba5c2c7a88288801b0c8450f40058b221f642bf40019c1a000470a83f10009000601e800d000205846c24001801a000401f85350a62528ca79403d87e600160028e00800300340028001007a38c41fc8d910922199a041c213279100f61f68dfc801b0014006842f1bbd003601e8107001a0004247803d01061a4c6f7845b001a37ac21a855c8107020c6c180051bc20ef401e85370a625d1c0478def079e1f9c0bb8ddb0192059495087671651023e0028de12e8e003445480051bc214d4298844f07ba37942158d2c801b00146f083f30019020e00283f31bc100360028de1001a0fc46f6400d9b0615ac6f3800d010605946ed4083800214cc29a892310d2206444b847b085204346ec805105c20bbc041400d8a6a14c426785330a6a229c455889710de20fc23c40059ba6003400284111c2900360068e39030a00340028e3d2802068c01e4005822e0fec0028e771b461b946f74005800a045c01e80ab0ca6148c9fd88f703960322002c117000a39b43298523011d045e1fd81168347) (q (ReplayFast.packedGroup 6 0x8e40e8377052e0bfc01185950c1e17941b9912e85ff27cc8ed81dd0b1e0d9c17f835886cf476c0ee858f052e18d41b3921086ef019c2374359992e0a5a17fc067052e1ebc1ac85650bc60bfc34487d5252214721acc60f0b2e0f3c17fc81d08dd0ab613d82ca852701f40408e0e813f2cb4911809f29e209fc8b1859a84e702dc00842618c7e1fcc78341ab8ea606ac384865701c2008a0d5c653035506be583893b16fd06ae07084b30ea21d2c386858f00361d4c8598e350f16179c00591e102120a6c14b89bf23b5065603183fc821b195c28a410588b60412048d19b041e5dc48ce81b68067119c08683e300665b8435286950d8e006c247857f097e0fc489981eb24be30843ea897b059500ce08681b908b600ccb6893272d6e2364156859b0a9a12d4130405d857a0d3a019c09100ba04341f6803308d212e42b4852701910246086803307da12e4053805d821a0fcc1ac4033821a0fb425c845b07e6119c0dc80330f76367c8af805d28a240dc2fb93272d6e2364156408f807e5542019c697021a0fcc234801b07c60f9412880330192182c358869d05aa15fc5d78194806700cc34b89e906a100ce34b810d07da12e41f2845b07e240a41f9801b04a206e40aa86d32266123c9e48d9f035606740dd8377031606344e29533253e43a499f8033081a023c16a816101221ce20d5d133091e15443bb8d9f0d2e04341f9846907ca0944064860b14222ebc16a8a2710650656508819504e6338c707931c821b135c234801b03561ac449e84bb0f121e042ef854d089a07ac0f1934f2ba2433c233810d05aa0aec17f881d0825043626b846903561ac42ef84930a4e11349a781b909de51440a58011003624f425d87890f02177c2a681e30972128414985f3021a154c13d81ae821b0af490183c110d21f0444b90a3021a3e440d09010821b4fac7fb8feb1f0a3fc42c5915502222a5c7e4810d1fc90a4e22d84b90a8212843e28421002e156c90183c110d2225c85883c110d2225c2678293235611f481d44cf878221bc4558869112e21b426781610aae47dc7554557ab0e4fac2ab8ff71fbe3c2c05d8fe68ab73e2c80e90210aa6408c66c938f1d4913be26b844d0296119c0dc845b09de10848c0976d0bbe124c23489b923ee0ff2277c4d7003606ac358893d09761e243c085df0926149cbb6918108ce12e42f989b909dd154e2a9902289df0ff48a190368357135c2ef84930a4e5db4226814b08d24d3c12881b908b6345c20f81ab075a12e406484ee8aa7408480e8fe914823f3a277c34f1df506ae26b82510bbe149c226814b08d219f423381b90355135e24784879b3e347a226c4bd0982123c6f9441384ba0a621acc46700bb08bc02e86a908b611a43e68bbc845f08549e4405d8cfa09440dc805d0f7611a4233915f03570044b8d8ae5187e04a46428c8919021e5c1c3835880bb094422d81ab041e49cc293846908261244336924107fa12d41178353227a560c0df805d19a9104e2938261a966177a0d5c26108ce06aa130c48f2266087c27e82511286004433e81b904c2317c6608cd1129e332a0d5c2510d02250c008867d0372116c0d584692dc21b1c0ed84c1097e0f341f8847124be0c2c130945909de104c43186651a0e33fc5308cc0882718740088809112611346e581cf22ca4d8c54941ab84a2250c008867d0372135c13081ab1f1109865858b2514962c720d5c681094204a42a98cc103563342128d2911a3d06ae198848710ba23e4431885910121e840fa84a1070a156c0c1850919f220f40d5929d01b24d7c238867d0cfe04941ff80ab093611f444d88850826216c427886300360fb41e483cb097a24f48508e57026e0944130825f281a0d8465b455b870a0cc4243886111da218c44987f10f4207d40dc84a11a6a116c691861d08d254d43218aa10b764ad48df92811b9602b49f68883263d154e0ce8d051a8a2e44951886310ba202442c88f91a6e266c28481ab19f220f438881250cc2465473041b98a3206e229bc14b25d514d68dd870c8a671ea4294453182062d5a15bc2b31dd20ada006c2bd001a0b3a291c3a70f79046616f82dd02320bc415d451d8c1e11bc2f2912e8a2b0fb452a84b9234e14545688ecb0bc61844324807b00ce53441a9451799d24ebc6a445158c222b445ff86af015302a416e45138e1a27ec1fe44f38e1213861fd800a897311a498386570971135682a860706a112ce37a802288cb142c6dc445581360e4a0cdc19b047d102e06a80fd24d24bd21f3c09d06cb010c8a8430785065a120caca110c160654af6857f04c24bb2181cc9315ce0cc463740c1af6a2b641988bfa807b0c0c32d830b007a1a84181846b00365f5c32580c086070c2cbeb86170535030629587a90eaa102c00d89b5053500f629583e70182006c1b2830b2fae11149f2829b0f5618ac3f2871b007a1d7411486ad060608dc597403d888a1eac31587e52fae41541838237007a4402222d2fb018e15da1f5c7490e9e1f92060c52b01825b241f3c30b2fae4be2060c30b06ca031c29597d70aee030400a801f0b02269a060c20b25fe006c06081be86cb0c2cbeb969715fd0d76641850f19110ae62629710855f465cb8a42558eda4a3a012c1d9004906d60c083d08257084c0a4951c822f091c301410d8a765562018c77b0f12) (ReplayFast.packedGroup 6 0x74407942e7840a03dc5c7854925763e0a07bd1d1178e2bbc03980f685770ca41878327195e31645278aee853f0e1c118424984e63212079c903108e01cc034820501e613f42958c49053e2b1c5cc800b22ce0c2c1a38b73175a12cc124879f299e1bac5cf867d0ae64cca14fc903108e01a4577916700163164185834704920bac6578b8f053e1bac8d8915a8493092412382ec85270a4c61f4255a70e321a0dac38f01aa050c0da4215865e16fc49a83a30ede2422060c4fd042a030412a84cf25162f0c27f8bc484ab095408384fd037e085212ac215018213f412a81bf286e4f9414d862b088a1b743d584df05762484a9697bf1ea20e4c173834900150b9e29e862b04da0b9c182823709aa280215dd3e5053618ac3d584450fca1c6c36e84bb2d2e0aec7a882ef0725095627e81890429030627e82551b3e030212ac33901830954060435f839e0d7a19cc3390536265c10a40c18672085427e8a7707a227a49398bc91b3e2fec0608447132e308a223c8f3088d0f4619c84fd042a0b641e884cf831e5eea1e8ca77183e2fec92b8c23142e133c2b483d115b2307c90684cb26622f241a4892c8ad32b6460f8569241a132c2408bc90d521262267cad917f60c2c198865b06461ba45e484cf17b915a656c856906160cc432d8323140e2f222b4ca7707a308144944339842a13f423482d9031e51a212ac50b178908561e88bf908d20f445fc84fd04aa2d2c2828b431b3e085212ac3d117f213f42888a77016e367ca908568842b297459d8215156e15e412a8323062e2cd419c8b3684ab29742338255168d15e652e8bc90af2119c5a34579866209564798578842b2cec1019467042a1edc5e48b470bfa095450c8b710b8a15e622d8b3e84ab2cec59a878704aa1cfa2b4cbfb14ee116c60692b508ce308a223c45b18190f46378825117890a3e4af844682bf1ed41a3828e812b02545e284fd02be2eec926851f2a41057e04a851f07a229a40088bc51796057c5da8387177a08c63cc897726e1057e0088bc517964d84461910d117e464446088470f320f44534809513222ef43189371147a3c1c0e781d101a603540688007177201a44f889692ebe2edc14e85691596057c09282eb2c861afc1184569868205da1e8c09500222f140fd846b178e147c2bc8bca812b00445e281fb09fa2f0c296809514d211ac03d8bc7177a362c464886500ce2eec7149293061607548ab923d17721b24b12409581e614b40088bc303062f140fd84fd177a18c406480950ec21da43d3879f0f462eec5e48bc70d420f4448288b1116a22b4886880b117a03e45fa854502c217aa1e8c18308022efc3148569176e03ec1e8813d0bd7474456540fb81aa17aa04acbc5177a03cc5e1818303f626344c884fd22b6152446088bd117e230c45188ad1116443407d80f92766033c0e880d301aa03440038bbf176618d42f783ff225e17d422080950222004c43989232c9e11745e34095879a02522fac3cd07fe13f42fa809589ba1dac25880948beb17d45de898d1322044422e80691d9a268423a45ef83f6152445f888b117a22b40c1915b09b610f421f81110b16004c43983c48bd70a345d943398d921aa419c93bc8bcf11c488345e193d231d2148d7890521173e0c48081175e0204bb38177008601ec2e784fd06820c2cbad89e90a42179c33e85e11c52326465582032882217c48187a10d6e1bac2dc83fd00c60a6a2f3d4a505b9178e26293951d1e16f22f0cc7918ea438463845cf810205dc1a0976704125d6c2ef8a1913d201ec2e78a6d15362a7454c84c50bc1173e04085cf02ed17865d7804322fa494c94145df80362a9a2ecc16f1061173e1a28341061627a403d8a8b151e173c2628a872ece052cb80808100fa082403d801b17d61c5a2e7c30b162d14de0c785368b8f124c0df45b78f4e4fa226fc7ab119912e63508f54888f149425c91de850f10040c182872f46137c3b288b11122111a143c7610eda579c832401d8f5200720f8c1f1050d154600d855082db16fc0b6442d8ef210b22cbc1030f2107be0f181ee89f7078c27d440983b6102206ec01b01b9079e5d281e68a67040c8fc403ba40600ea114c6a10a65031e06382288063191c018455d83ca1572255c20d09550c4e799831281470764051459582de1bb22c7c7f716d903b607687e484d7079413542c7ad6e0b1a143c2870c7916068498c048ad71a9c37e45678b22159a27dc18b09f515a650488a4881307ac2044565974a1d7a147c6a7051d15760ec860c844f089c610455b929a0b722abc07b06a1154e1398a8e852709cc53d4179852605e22a8c2750d324dd20e6c71f0a3e28a20d4c7992cad05a646088bf0ffe46440b481cd035114768af80108a271b1c50a44ef905a270226bc7a91e65133e36486a917d112fe5f08bd487b72ef46438c8318fe1314941409f85360f6c3d780c70aee1f24bdf8f51013e0a221edc29b0f5e4becb3a81bf1ea20f6c14444bb8d5e0b7225acac906462e0a212ced920fe109223ec5eb0bde1342226d1bb0a25104e9a79516881b0bd42cd401d8d3e00721f2c5c90b9d0016326800480773c4401d8f8a878318ac3138629277658ba1bbc657097211ba1b9cc7708d62a021b3c1290021044e6548caf022631221acc33f17e10bfe32b834c85833e247fd82c11fcd))) (q (ReplayFast.packedGroup 6 0x6e4120884a837332a40188c9b098a2a340dc8907048323147d441b986164d0414e8fb1272905de65480311936057c65784c5057a024c09582ab2001057e049821300f6006c527834721be05dc0ba815f01020a5c5bd825f12d501c66548031193601c463b8241189224640dc8caf06160ae2120c68d06ea0e0c1048c67196214ac9a241b980e232a448c8caf0062326c2628c77200203cc18c820914323162038cca90062326c8e88caf098a01c46248341025640040dd8c5880e3084c03891db075232c43bb838706fa0044633802b26f101c665491d1171e32bc03d8a8d040a00c464d830b00e232c41c386870022178c0b4c4fd031101c603d8ca923a232bc0188c9b098a01c400881138a560622038c30b151a06740648070813f4744657407180223214124850d00e23dba041c2bb178d00c60188aef010627a4654809f0225020e0188aef02d200440dc8f5319520b0c1208c77010649141f78c492f921b2c246849126d90906008803115de06e47a98ca9058601ec54681f70f4e38a4185817700d23214117d7ef1e0d06e60b4803115de044c654867107de08ba0b4c03115de01ec5468169195227a40088f53037232c4651824118ee092406c424182d232a40188aef1ea632c44f4801100f62a3406482491be20d0462483871e1d05a6089803115de05a404fc52b013d05a60b4803115de044c03d8a8d0022090428f8ca3190a0a1c3638b8f20ca230c8868f0700d205dc041830b05d50a1e008803115de01ec54681130482321428f8ca302d208140a584c1079a0a1c9998c90848300440898241194605a40188aef0a8201ec0a58e5b08de4cccbae83dd0ef21e045c797c920ca11c445e88ad0aee1d6caeb86ab0d5e3ffca38920718cd0906240849682d300c4577811309fa027c1618010813f052c03d820908365d9c0ba8391067645c404f411380622bbc658811309fa143c28080110a6e328a089c11302d231dc588924c83770c745e34169802200c457782131bc600c4577807b151a32c41a08c49053e3212089c03115de052c418403182d22a340188caf022632a41009569118644345e3833310a905a60b4806718ed05a6089803102d232ba016c331027a00b42ee89db27422944524403183760fec0dd8bc706722a340398031022632a412097091892002c37f83f10d9651fa19cc113195206ec033824184822f1c2e585d1003631dc1968e2909fa0a6c084800b190a1cac37f850b1d2232c2120c7770ef61ed4499849483771b1c01882410e060ce4b73976d03c6076c24781ba86731b1c12087031a160c2cb638cb1022632a4018801b07e60f8c1ee8b65055231dca3c8bc70faa019caa197da8553399464242418d8e5b1c6588113195200c43bb87b5282e31dc65185011c520c2c1918b891891044e0188987006231dc0ff9273195e0cc4a20886310b2224c9458cb10372328c388915f0ef2116c2348c91151a321420080d70a0a136422484710a9500c600881f5006232c40898c771622090462c8317127e32a41d192a310c6216406c850925aa4a742198c84848300c46588011022631dc951886310b205541208caf13020ce2120c031196200440898c772546218c4628241066232a40dc9133228e328a089c369061600440188cb1055231241c3811307a232bc6cf846909fa2a3407b8c8487a30aa46248113006232c40088cdb074706e46514369903a044a19cd1331972328a154c113103a044c0188cb100220cd462c838d027a06e46518469190a2a3410cc80f08b63242089c031196200440ac8ca90f32044c10c8caf28a6090446087ff108e240c154833506710aa60188cb1195200440898219195e090445e884f1182240c42387ff02b2514c3cc82a9067331649d086b92ef25e7c5e342a9855244f210cc6c70d521ed41a18706822700440188cb1189203d61c38c5e806300440188c4901ea1ea4351811318ee0d0c526411398921a8c3d48399022632a42898a4d19460c2c4c1411384320a6a07ac0f504a232a207accaf022600c46248011171e03d462c9569117a232445688652dde31dc4b481cd18ce328c0c087190a061374238913285db132c42f88c12dde129463b81cd194503d62658a15194603d425241138d8e32bc0898c7704a205a65108ca882271b4c62c86c70f0200c4624801102264a446544113995e07d45c784cb145213f41b4403185da019c1ab82ed0f5e094415e801102b20ce41bd8c670e4200c40b486d3022505a6546835704a232a417687af00220ce41bd8c670e4200c40ac9453195e04a40fa8a151946140c252824902d100c636386a11eaa5b1c01887e486af0c9c5e34339951a32a409482bd0672328c6ca84d3171e201436393bf0ffe0cf45e3894b18b10ce60ac8513090244cc08942ed84a232a40088c7706461a3471485031946144caa58cae85530a7415493b918cd0bae7148c7685cf4d049d385bc83571d5c0d5875881e731dc3468c4914262c44079830b0036078c173817915dd0b9e1988317195e11b462c40f3ab3a316418b831915de24646574071990a492c63b820509fa0a7c65882e706f6319c390807123a22bbc079833d178e3164039813d1e0e4b340d840f3835612e2038c29f1962081427e82bd195e2e3c1ab854915de230446197e5221a2f1c62c80f92fea4ecc35c8071039e) (q (ReplayFast.packedGroup 6 0x441ed86cd0712039480a414986820a3419d821300f6006c0a483cb0192369ca1b952b138a117450b8189056e242c4ae84fd131d052604287b906820d1c03d8217019206540a1864d16bd04fe55f923904cd040e1bd8c68817f195c327865b051a0d1c1a08c4b17921ee419d8213003604fc081814902de01f4040821707f20fcc40d8b61158a1aac632848f0e9212f43f286d50ada02fcb028c6906f600420a4c07b0286032449289c8828714acbdf91e2827f0a343dc833b042612240f791e31c35040eb3e901907f2085c8058f0f0872321a07bc10300824d34a4a40f3874a0c82075cb35179e29ac5ec8bd117ae2f340fd81b481cb03ac5da40e1802649cc32b820d2ec60a34004846b2d9a11745d98bc514d22edc5658bcb177e2ef41c780d5040a04f40d488bd111a0efc97b817d1dee2f0a06dc1f90a06515206cc015003e08d44d340b181fa44341e340a9805a0f3a04fc00b0102027c2e9800b23a24c5204fc00b149e559c03e809f003656d46ea8289004e07748cc409fa4ca25d2041c0e510e61fa40d0977b001e48da03ac2df189501c63848bc8808f058c76d403194224824305402d8c2e019c0c8802d13ae00c4054807b09ae0d4a018c46b283e00c44eb8b0d0c82155c5f680470e421c7c085819b10e1011e4eb802d01c252da018c9d7020e03840df402d93ae1d1c235875307662d6c033807b06a61abc4eb401380e22bbc009804700260c2c016819d190a01c4577803118ee0c8c18b8c4918b21aa436493bd1952143404f4031805a067403a8a8d0492004c1858c8500e22bbc0188c9b010620746544083833a03240fa84c70a1a1514461910d198a3c1a03ac013061600b40ce8c8508d232a4286809f11ca01c45778047828632ba009c013008e01d4016819d00360924948845b18ee324406b8cc70f420a3c6574075805a06742348a8d049203240188c9b00e22bbc03a8caf099232146588511027e370c7b785190432328a03accb100ea1aa4624802d070e01c462f8aee80eb32c42798469151a0a6c642802d0a220d0c624838701ed011e2348a8c802701c4577802d03ea06746428031193604fc4e389c31952131c286809f010601d46588df90f32407c46088bd117e049c09287ff109e23e49528013195e03cc1c587131ac24ee41b0818106fe44c48ca93e1008e23d2009c1f5098e37e446087ff254a22fc44588bd115a240c451901f024a049c3cc850d0d6e0b9433f8685275a564cb83804d0b3e036423f889f113a004c437856101620f14203843c81b34a744068405075d01d60418c49195200b40ce8c850a1a027c0188c9b00e22bbc26381f5027e271c4e1872f039a328c0c180d9195e2e3c35b85e30b7a2764176919f117a049c09287ff1146161444695552b2601d4347804d077623d420097a32976129a06cc08318921abc654802d033a3214286809f0f5e006c1a1895f0355020e654802d190a14340188c9b00e22bbc263813f025248fa016cc85002200b4657815f18ee0834b848c49010632c494586a102fe5f5c6548ca3067a13fc29588b325fe0acc9b64083829200440168caf02be31dcb848c4900e22bbc0188c9b24e632a410084c70f8e23043ff884701060364952833d178e316403980db151a0a2c6194083802200b4657815f18ee5c240418c48829300b46578011190a142c0a4415f80e252640168caf002205dc0af8cb082ef00440388aef0062326c9458ca9098e5c420afc2a9029349cc654402d802200c464d807115de00b4654814918ee07fc3858331288219f442f8527114657fc24c4149802200b44c38ca8805b00c464d8c8500e22bbc09f82010f3e0524658803d005a31640af8c770f5e28744b68ca3189213fc4ec85e305a214ac80a415f80e20524658803d190a2bbc0188c9b2dde38a442f84ff1146328c2f393ac805b00c464d807115de13240af8c77056a5bbc42f87ff108e240c016415f80e20524658803d0f3e2bbc1008c850062326c09f8a1d194613fc4ec85e305ce19f414e82c905ba31220a4c79f00e22bbc10080311936132464283b50a16230448188371892052462c831f05ce4eac2f1414980e22bbc64283b511922194b778c770062326c264879f1182240c41b8c491146564c1e688bd115a142c100813f12d225b4633877b071605246518985255e061c64883ff122a0efa0a4c031193601c457784c90f3e32141da88c1120620dc62488c910ca5bbc63b896d0eee228c9d6847119c9050e1998bc681e700c464d807115de131c6fc88c10ffe1ed409f8c6701e631241a18969111e31645468bc7063601cc9cb40f38062326c0388aef098e0d5c13b40d980e22bbc0188c9b098e400204fcc770062326c0388aef098e47d40798e2880e301ec54680711ea632c404f8caf0f2a27a406c8b1118ee5b6c4318011190a144451640d980f62a3403889e900223d4c65880311936594c6428ca3025631641c681430431027e03d8a8d00e227a40088f531962519c28c8ca30492036463b8347103901c6049809f0126057c624924519620d04109807100f62a3465482050062326c66688bd1186213c88683a90ef205dc62c814922ce25a4182806918ce0a741af80fc82ef32a40188c9b098a024c0af8c49068206ec800415f812632a403d8a8d0062326c0af8caf171e13140bb833b18b2) (ReplayFast.packedGroup 6 0x77c30584cb0d524a52023cdc1008e046a0cbc01b04ce041c033859907da0fdc234807b0926077c9f2819704d21aa45ad860b069218cc4e8857c84d3019c1f6807b06a24d3c6394267820e171a132c0670aad097e28c80ec84b74b044ff926681db17dc1ad8421219623642cd801f004e03b2127c1311ef509260ff85c4832f1e0c3bd8789032e18bc4f083530d3a1ac4208422d8b6a105210ecaf70f19078e17783a5074e19520e0c49105b9047e046932b2a31046e03d878d15c9030e819904b08663c6a051d3f720d20aca03fc109128e0ddc4a3857b0bca1174304401589c2019c37c8343067a05241fb87b50036126c0e080a3002a11f4132827f16dd005603f83f70292174c24f849b067a0d0c56280a923a2006c1d282970efe2f7c1f8811f002a166c14285d723ca550ca1981e2802b006c24d811f17be127c2e9811b2c323d8c0ab80152a86030c0f1c2350459047e24196e72aea28c203fc33d068605241fb85d30936070405185cb03ca047c14b81e300fe15d44bd918b29bd01fe1fb8149067a0d0c2e980a923a2126c0e087b507f60a5c37c801b14622dbc856863500fe11bc8af9451049208720f1c47d04d1028e37c87b5003627b4561872903c6028c13f84d0845b3a8c7598eb51d4a3a0c1168e94849340dc426424180e62ef211ac24f1769087647f947f187d086613f8c0884233a8c74a82d11d69083e2f8897a840f2da4192832b096907e66678f0c8393187c4fb41bb8bfa142cb274017803e005ca4941b995ca12fc193831b1979059e077921082930fec002800a80672964002c00500f6196c974865b0dfe1644af786ff0cb648cc01986ff0cb6006cbc4856680671bfc32d800500f600cc974923280671644002865b0dfe57bc2ea85a707f6483c1fb807b255a0a6c1098032820b28b44e940838406081c54540339ece1552002c00508ce0522002c1490066006c00286ff015216441fb85d52bde5e242d381b902ce04142a685671eae2d7c15e8083202506e600280c908d205260a486ff0b2211acaf7845f240206e401980a903760a2c438810704460fdc7ab805e837710d40a4c65b0536001401986ff0b2217541d385a90b4e5e24af7920102920b54237826b037610dc5c281de837700140644083a08a408c78c8f930b16020a0a4c6ff0b220d4c1d3865b240248cc2ea8bf70b5206ea019c65b029200cc3d792910dfe164490083f100ce2fdc0ddc46f0e4210da019c6ff0376196c1fb820f029200cc00280a90392019c06489268393083c24b86ff029226e42d485a72f121a7456081c923f607e49c181e30b9a0daa0e4c1c909da0862107c6ff029226e4019820f000a124c296821109ce08661d3870c842302a4a289036841f052401980050dfe02a46cf846708d2116c1fb85192f12107c06490368293196c14d81b90b221bfc900816b0066006c002843106a257bc14886af08be052443887c527ca006c05491af1042096c50883f7014d07e600d85910d3a15fc2d485a70d5e4e0c1d38534837748cc37f8d17246206ea019c3f10dfe0c2c2dc80330d5e07e4977846908ce4a4410741f9a69e0d3a019c6ff061616e401981f908ce367c234845b08260d420fcc6ff03f21244977934f0902196c1a883fb0dfe4bbc5608591137257bc8fd81e303d6148c033844d08de0dac2e6921083f300cc1fb84968067006c00286ff0b22123c019852d25de24f420e862d07f6196c2378149820e2eba019c6ff000a004457281f5061616e428c846708b611a42a7803316422a7c552861d293e035c0a48cfd1a6234dc6a281830e22214c3cb91e924620cd467341498dfe214c57285c9164251ac22d8469153e247c552400583f2052437f852b003648c468b80052465083e5528b2119fa527c22d8a9e83f3052421881490dfe16440fc85d500361bfc0548005036a345a0fcc20d02921bfc2d5834f01964bfca5f97bf276d05260a4854300360b5437f859107ee0fec32d80450baa0a4427d855906a1073600d80431215052632d83f70292083cbb8852700663d442aa4149820e1bfcbc485912bde0fc416a846f0292073429091771f35073600d97bf2f760a441a841bb80360012047c08f1f1506e61388ac0836b4bec29e41ab866a156a0cdd79d0152476a0c8c7990a1612a20bfc7610eda190a0bec1611d0105de19083de8153195c28a80a882df08cc390860a800b196400241639c522d120afc2811bfe08420a4c1e521f504fe03d8cee81d74a0c04a40bf829202fc0408bae817f03ac0428341068e02fc918865b08ba084c72080eb010a0d041a380bf01520cec22e8149051a1ee4109816f00fa206c1f98d1704ce119c03d864f027e33c451d86cb0f02282c10e93d9125504fe3ec92310daa1f9409f8a0b0bee29d481b9080827f3ffc24b858f09da1ecc49540bf827e020405f413f81d602a42a883470676021432d87b904260ff434c93c902e627bc0a287490e3e53da05fc0eb01521ee41a3833b010a196c2a880bf0d321aac22e828d07c2119c109807b003601a40b7807d07e620c463284fd091e147cbe4813f0d9e004487b8a8903f61e7c2a4910f16d503ae1fb83f9079205241a08467051a1ee419d8347042601ec00d93010cae193c1f68f312792177c8e1823901d6057c3ae869918c903ae2498b85143e0a4c4e480ea82bf))))) (q (q (q (ReplayFast.packedGroup 6 0x4e40b2c205263246fa09ccae318f24e44627412f9926132c5734087827208241d581751356196c7d385b3290e238c09c820908d6006c02c83ab02ea196c9f28263050226ac5bd815904da0af40ce86571f0e051c0209527010e0b5c09782df14561fd44858355224e40a4129878f20b9051e00d8a4701021174290857082730eac9f2828104c6535c08582df027206fa09dd0e7200104e623383f322ae4004873848f1849042e02c85d30f6225d207cc37318f603e4102910f25b5042663a8a8b13ca323a083c6b52551040605b931281bf49dc800404f85820afc7c382c51fc900860278347012604040a283f923c6040424983f72922037c3d8804f068a56c405487030d8600845c583f9028a0cfc7a5845d020e2df42964107809e0d1406f92ad067e0d1c03d8a710f8a0e4a080c7b101be013c19f834502e1037e027849307ee02a40be804f068a124c06f83470616287c23392e481bf0fd4027c3f71ed9011e09c813b0f9500b6846934680530bc4a70401d923a00a400e804f005a051c48e804708d2320a033c16f1ea9017e2b2877c808f0594027802d00be011c234807b00ce3e1c08389470a56311c1b38aec80cf041c033802900be190401681f30d92013c11487a902020594023846908d6304c0f8849b188e162406f90cb03ce3ebc08582fb059504060b28029009e019c016805f08d2311c08481f30f5204040858275001904260b2802d008e11a4084807b1f0e041c598816115d90596014801d009e00b40a3ce2909fa1d72014c04f0d4200a4234807b00ce5222014c2250cfa00a400e87a508d201ec5768cab03fe08545e2402980520074714850d002200b4014801d1c52065c27e845f0416466c08381bc80530074027806700be11a403d803d159a2c8c10389890d1a492200ec06708d231d403d806715c6019c00e805f18790076033805f003a313c188802918f2051c3209000828f013c033805f00f6131c63886c706924efa00ec46b0596019c0278147003a1b242638c71269e0fc4b63401d88d6004c1009591117a22b40a386c9009e1ea4033802d08be31bc636861d2aca16e400e9053193a1c7c39081970a5d00764d487830c5e007466b414788d6004c100806718f2132c22f8c6f19c22eea027c04f028e019c02f807b15a5051e033805f028e182c234804f00220d744d24147828e013c033846900f652246448c83281e269491684fd0a02059464041478216041c027806700be11a499f910309fa384a027c61700360c2c234806700be4b940858107028e00b4023804f206e01ec033805f06920fc49a785d10b961c04002845f0d9200b4234846b0bd21f145d08ba714622d4415882f12a663ebc0ef9018809f0874083802d008e013c127421d820e00b402385b9206e013e22f87c500f6019c02f834908d60b2c08080470212117c1fe821d009e2c9c3be8ed5041d087623582cb00ce017c03d85ad07d10596363840926cd051e02f8164826b00e41e2405f826a1abc083821d026a185c054801b08d2117c0a3805f008e40da10ec1350c2e02a43ae857300362fb422f81470f8a0d6c64e82650f5e04d45f6846b0202042c206887083e3011c0838f56832f011c0838724826b11ac0098197026a11a403d846b08be4e8c0339299178a31d45768c8f065a5b5a0cbc1350022065c5e581f100ce31ea0f8c07b15e60cb4714850d1911065e09a801126c2232443292a300ce31b400893611192219495181fb08d6004c501861d08be31ba09ac1090016041c03d8469026a082c9158067032e02a448e81bf2d9613f487489a4832f1aa4a444135820e02a4023903708be3cba038d04b1e3610e48124047832e07c40388067044a011c22f807b08d22b8c63a8c6f262e0804bf6404787ee00b4023807103e2019c112845f0e120c2ca488469021201ec235821d2b46255c09a861d044231f210ecbbd043a2f2a112c46b002504d6a9a81352c6a07fc9bc929e844311a430e95a71cca325210ec0c11c522b541248c0a83e3011c01683f7032e05f6a488f5480e301c4234817d03e22f1403d96aa83e305f4038846900f654ec02383f702fa11ac58981e082fb0fb41fb810902fa07c40cb976d043a041c4e4843b091a3f5a10ec3ed03e2065cb7381db2eda0fdc023870908be08944db81ef0ada041c13d83cb0902107c53141f180e211a403d90e700e211a40ef804707ee52440168f5482fb01c4234807b245a041c033810900160c2c02383ed07ee11a4235817d2dce2c4c9d18c8918da24fc714801109fa44020efc07b245a11ac10e419780e211a403d90e702fb019c08482430aae002a071ce291a7d01c61fb807101c611ac82185bf0025038e1fb804700e211a4a5e806701c5059603381f280e300b4822816500ce011c1fb802d08be01c4234940f08d6019c23480e30442004ca48810b020e40042fe8be50f525bd40f8835b27110596033804707ee01c42348b2a80e30424185916d00e1046e1b38ae4808f099c023810700ce0fb401683f708d2042403d811b0926037435792fb03be58041ea868d12c9046e24980110236041c08481df02fa3e2208dc06700f611a40b2811b09fa4934571411b820e077c016804725f60fb41fb802d08d2042403d80dd2c02439a023c46904ce124c083806707da00b41fb810900f6065c023929924e2) (ReplayFast.packedGroup 6 0x104a49424195ca090403d4203821e43ca06fc20301bd04ce3448b5c811f421c047401d803a04ca11ac01d2a8d020e00e808281ef007411a401b803603da0bcc01b02f1027e00e809e85f700742a942f180360f920d7c01d035d008e00e80228527007414942ed803a10da05cc01d01710bae00e88e685cf00743e642e580361dc20e5c01b03950b2600e88808587006c58142c1803a18c215fc01d07b10aee00e89fc818b007406242b9803a169215bc01d0c290ad600d8e0e856700741c942b1803615aa02ac01d00a90aa600d8594853700741cb41238036048a087c01d021d07a600e81e88533006c91240e9803603a214bc01d16e90a4600e8bea851f00746d3428b803a2c5a143c01b2a0d0a1600e8a5684ef00748f242718036381a135c01b1f8109a600e8f5c84cf006c51942658036257a131c01d1275096e00e89608327006c0c94253803625f2124c01d0531089600e8a6884430074537421f803a29b210ec01d1521085600e8a7a841700745454207803a294a0ffc01d150107ce00e8a8e83e3007453e41df803a29fa0ecc01d150906d600e8aa283470074539417d803a2a1a0a3c01d14ed041e00e8a9481bf007453240c9803a11ba03dc01d150501de29084ce80d71d240c4871f019a02a43578749031205bc03d80c906161e0c3bb87811e9242ec4d2843321563b3c64e405380a6002c03b86a100ee1abc02987c323b6076c40e806b0f0233c4037406b88d6014c3e191e523b607641468077103a1eac32b875b020e01ac8ee963f2efe01be1db813a80d752fc180804f075a037a029c0770d4201dc0d180bf022a014c578846b14a6195c185867d018e119c5768ae5040a1b6c5749403048605f481b40538346045417080770f56195c22e828d017e0c2c33e80c708d6014c233806b151e29e45428a8b150655a410086db0b6222f454391972806090c0aa926719e2091c675406b861607f40398b6b0fda1ffc03581172aaa30c46478c831932102ca01824302aa0ffc67888fe80d71fac4468c93186a321c97b8ca50e3e147c3ad405388d62f245d98bbf258e188c2358a6903fa26444c68467028e2f145de806f00d61e7cab484cb01824d6ca5580531179068e3578076832f07f4039819716d6324c61a8c5b24161faa0cbc1fd00e6045c5b58c570bfe526c3f640778cb6048403b417d8c9e03ae3d5845d193901de03b82df00ee195c2b996fb27960a3488587ab0d360b74339875d018e11ac1d28335035612ac90b899d23ca566c23090e701d501de0be828d0cae4f2c00d849f09fa442c38d871d09ee065c1d2834f085e195c885871d08d6006c38d84f704ea1eac03b800d143e46cc49090e708c2566a03bc5a300ed065e32b87ab0a520b3c22e849c82fb195c9e580c700361d7488585730b46123438d871d09ee0fe40be81a321ce23ea075ce1b01d505f6146800b069e10bc37740c7818e11acaa341758a66002a063c0c702c105c603f800a818f11ac06497bf0cae1d7423580c70cb6002497d8da702e208340e686af051a085c08a830900ca0ff20b8c6570eba4ce439081b51ac611ac063800900364f94b6484ef022905a68178fdb207e29047fb416188d6002c03f80c8822b0d3c05f834a80a7100c1c791971142499c4ff8053146a4eb440f83bf022a1f2a0a3c1fd01fa1fb43f587ff232e2234aaa825a824302fc2c94117921a55a2088c01d053504368ab81d51796214491e406780ce182a084c109021a4062084c3f91d460fdc80b81091e1e0074088881f105e045c31c829704da5464a7a8fe104f63f32088c11107f20fdc1f6900d202e404c751887d2ee61234808411787ee405c1f6900d0222167c2c188db0b82124c802411181fe04261fb83ed201a042400e9015202e404c1fc8ea31f1200dc0b0811720361244808811109465dcc66c887f10f61ff444e812d0a0611ea08bd0172026160c1fc8ea31f1200dc3228ffb202a010c33e86df0e6a045c87784991f9a3f9c090867905de3744a958afb057a122c34584a12b2a23d2084d0170b3e404c1fc8ea30926406c2468f890f26404207fc1bf1d0e0042048c45b012102760b08f88810f018407f407f80fe082404e818d0a7e021c00d808121be2c0c0e5922b004e026c32e864f1a1226ca04ec07f0b2605f40b8807f00fa006c04089c5196a05a40848209010e119c32b90df160605d46ff8c1b1f4e15b41fc8acf028e02744a884fd009e0e7a0bec07f08d6006c58190df00fa020422a881a82e301fc00486d0821304240b4c07f010e164c0ea410980fe119c0848cb52002320c63f84c50012321a084c6d100ff0eac23591f72a4e042432b845d07f205a477d922f00fd05a62339489027319741fd900108ce342c9164109810e196c327865d07564be410f91cb0f1503e613d93e4810f119c5bc83ab010e03e41048cab18ea1e842358a8b00d2117450c8c8f17c6279207cc467195631d43d0846b00d24d2422e8108810f2de41d5846b010e2a3c07c8ad7104a294a07cc46b16f2021c547863907560dcc0ac80f9065e266207cc1691c51021e5bc80870756119c23586570c7201a422e83f90272082486f8cb50312286447184fd0a56400471480f907263dc43e290f882732de404383ab08ce01a409c958321ce400401e83031916539209ccb79075601a44899001025e)) (q (ReplayFast.packedGroup 6 0xbfc149830f18a1019e06080fd052e02dc0b140558032002a013c009177a0254801401f82e200663e280a50032007c31591590512039c2f6842104c61de402a89730032007c31587c5014a45642f682630ef2015414480e708420794067830b0012196c0138067022a1b4c6bc846304663c3cb3e82c9062e01a480984c50f3e31c4946817c80cf1f1400c801f0c5602948ac85ed05120794073842104c61de402a80270616195c5ad80670452004431c92ed00c60e2406f4055a98a0d4a013c0092635007e9f28019814a0ffc1d280bf051a007c32780bf00a61ee405d87812806009c09f801903ca003200fcadd184e310410a80f703fa102a00cc05301761e0405f9403004e04fc3dc87c506e2303c00f84210032015403b8a1f141e03dc7514019817e014c3dc859b05f2045400c82b700ee003456e8af9141e3af2013c4230efa007e00f8027014246a42cd40bb817e014c3dc83ff00122e845d287e5084617dc3918017121e004417886cd08ce2ecc5df8bc51c062f2a052c3c1014a1ee41d2828d139a06c45d281e7017502961e087c50012195c9f280a502d60d4c1a487b10d920b1c3c58d79193a17dc99f8ea30482042458240a58cae057c1a580ff014a4c9c27484f10332466c5c994672dea08cc00890810712405207fc15f06961f549f282810cae30b407f86f90dee1b1409b806702120ff207fc15f06961ec41e0800904c62e8464e915d0bee4cfc07f415fa7ca002417b8237026e0044131816f0bee3a1a09bd19b0412057a099d02f0abe40fa08cc23b19a608e207ec21f1c52068a07dc50d045d031e69e89790369025e06980fc80c726c4182400982c2085c004404d96c606aa004c65b001100de0998288801300240ca402f97922f2c3ca8bda80131174a288997009a00dc1b286fb012e0acc08480090016018c1b280990df60a3c1f3829b00860c2c06380ab06a20d4c7a082ef057a1244249836b2ad60a6494f8c6303be43a498980730fda1ffc01790e7254a119464c406380120712026d4510086083414897bf0a4e5144106800b051e07343dc8365012e193c006804305225efc27e828d0362026437d800907ce00dc32b8063009a4a0c873907524ee56247d581370231013606380ab178a089407d8c8b26dd00de01b8467001608c405f80c7032a470c026403788ce002c1188337018e00dc0c4819523865424a168bab008649ec8ba94fd05322bec0e04037806e0b0c7eb404d80860cdc249808305ba50b42968249104219dc57d4037857e002c1188345057a056432b86391792018c01b804d1d663a9c74a85832852236c3fd81951d5a1b7c4778eb509263aba026ceb1006f119c03182bf001608c415e80bf02b2195c11f904d205a3e54026803700f21f743f087f910e60c8c19383c5204d0c9e7ca82bd02b20c2c47795f5209204c4249808324f50c8e8148547092623bc824423f80c6002c11883451792195c31c823f011e00dc7c68f971f26167c2c186df0b863e6446b84910f825dcc7c8423f80c6002c1188337057a056432b863906463e348178583148a3f4411f859d0b86236c3fd87df102a01e211fcfa7047e478ca8443238cae18e4a0e87d70fc21f0446e93ef285240a4272858309225f9a161c00b046202fca28828f0412020cbb381cd15e90afe084819483bf08740ef837903fd092693d96368463002400580bf144a2c02101ce8308663aa202bc05715c9063e1058207257e288410e80dd03e5041663781ff18ea31b406b9371126e31ec3cf80dd18f1037e008846701be33241018231020a31d209fcb5b1a2d03a606e860a80af117403f801108ce01a403d8c8318fa46fc88688c32ad24d8464389f3191101060058323001628fc0058325077a0fcc09f80c900820b0c15f8b3c8083010400b82770602535ca7e915301d2015c5ef8bef049208345cd85310ef2063c00d8554827f002c09f8017227d0c965688ffc864701fca2843059906322403d89ad0c423182151c159057a0c9c09480f5191203741a78f8684b31e542df82590ede1db448086ea84b31e5432188eb11d2240c47c830481775da42cd404787a60efca308047103d00d62ed808d006a01e423a87d70fb6449c46580bb05460962132c26523bd0c7e4ad95910ede219a171c0d71e0506be3689410835b131435b84af03a206ba08fc50f248622fc47c9191117a213c464879907161d0c9dc8181035a1c4c42b80ad0e82198c1718303023e0efa174c2731349047e069811e853b1af42a4426782125a820f7c0c11b6904060fb810080bf2e9402f41678c6a059a0edc789085906c60ed81ee830b008cb6540dd8046037209bc6571081041e01192f0813707d40d8409395660042041c09308ba173c1048267255a0d1419b830b05ba0e8404d82b3074202ac14e831f031213f4bb389e902b208ac0838e2901060614655944101e2217c06b88470a2d041e8f1813713d217842db8107040a07fa083c5491182230c423910d05d2041c9898cde863f044406383a084c7197426642038c72082c101837283f707ec0fb820a835f10a4bfa40df84c62c1c06f81ae857f0afc16543198526312c4248d190dc10c5e17d8c868047195c30886570152008c08841cfa2b6073c9b743118212402a08cc1190b350c2677a83f9049d0c164ac8f6886070e3c06a839a8603) (q (ReplayFast.packedGroup 6 0x1a849f2862b00ce16641f6863304d64cfc08440678032002432b90370cb6119c22e801f00420d4c3d8809f06923ccc350830b18da019c0678ae50cb61ec404f8f330d42007c18580c700e638a4142933103d1019ea6695f502aa260416c40278032002432b80c28043009c00f80bf0012119c1d080210c160422010c021004e007c05f86570f5601acb4440278032002432b9037004e119c22e801f00d202fc18580ce804f007c05f8c6d0cb60c2c0048639004e01fc03d846707fa035c64183cd1c5245ac3d384fd10c6331ca0888c5112600449b080db089202b43004027804e007c05f865b0cae568c07c8009003e006415491e30022196c32b80272b46002478f801f017e31b4185807b187e117423383fd15ea0e041748ed509020332013c02700c7088400f80bf18da0c2c004845d08ce2ff460195f501ae1e9c0b284fd198e01a4a0882c080430294042801900c6019c00f8021022a0b8404280a502b2196c00c80090cae0284098911d21da568c177907d22c23e5a050c067003e02fc052809f0042289408a80850032002432b824709c60bbc05083170dbe40e406fc43320a1028632d80091572254c6254067803e02fc0528021144a119c042865b061600245e48067157100860528085004e00240109411003e02fc32b87b10cb652443aa80190012182c133408588ce00241d0801f0142021400f80bf01be0422050c011003e02fc636809f022a0284121892f07020422052c3f90143021400f409f813e006400486570895027e04f8467003e02fc185940e813f028404f899700210286050824100f6039c0528c8281cf014c64440a58f32539403f40a195ca007c1858c6d0142007c0b58eac813f007c04f816b1d5a027c6368ae5003e0c2c05240df81ba250a063cae508ce0baa04fc09f15ca007c19e834301772ef41518c3e814b119c050d71105d5027e00f807f013e05ac1208eac813f014c2338c8300f6322c12094e480ff117463e401f803e002a031c0090cae080c75940579a4a06d469e8c0301ae0cbc063405580224afc02a8c07065e351202ac0111c5224fc08781651a51007e1fc80190012195c00f903700aa117423380691472033a00fc05527ca0fec1fc807f00d20064004865700ae09ec031801f014e27cc17f952080c7015422e846700d2033c02a83fb00fe119c03189f317120ac4074825d24aa12b2031c07f00220154233863919ba4f6cb31969700c5015e02a845d07f60fe403f846700d2006431c809f00ae00440678cdd27b65a5c1b6806280af002432b8efb06123d5c05386e723e24a540bc91cc803f002432b8efb06123d5c3738bc905f6091400f40558062015402b812108e5015e090900100aa00c4233941a80ab00c402a8121027101561fd9479171204840dc403187f2009e00c80090cae40da00fcf291e5a10ac793401988ba007c00c800908ce009c01880bf00aa015c27e850d035e004202ac3450616082c6478cab18ea035c02a80f080af0d141858e2918de07fc63c80d70f3e4dbc02ac27323364c6a018c019003e119c013830b00620154038805701270304b3340718cae2bb45718e2909fa099470f405780aa00c400c801f08ce009c185865700ae082c0ff8e291cca13f4132821c80af00c400f816b001201cc7418019003e119c013800904e606fc01893e50f8a193c0048019003e466c02b828900aa17dc1318b5b26f2076c16e405783ba3bdc46c405588ce00c414d801f0616071402a8b2b05164adc0398117191e277463a40558062007c1a8816b08ce006432d865721ce090c0a786d32b12231c131403188ce007c00c830b07fe014c1a18335051a00740188055032e2f145df8bb31916132c739405598a62b2a018c01d1792065c57840278616320c03d8205004e2b941208117019e0d0c643402799060c2c05f8345281e31b40678c871c5201a426284fd18fe06240a591c325d6033200fcad10016007c23380190cae01fc02a8011004e01c432e8093182e0e22013c01f08ce002432d805500fe006415e807d00ae0ffc3e2802701420bfc1e08081050e056432b90290bee029483d80310f7204ac29c403191c600c41889011246a3e22052c2d7239a076c07540718012195c03840a18012030404a82c11e6a2f22013c07f0022119c0fd80690012195c085809f004d015e004865703f1015603f80690022119c3e283ff19062ef403d8c7d03f6102c8df8c2b221a0a3404f886118da5e5c643401f8cb6002c233807f002207ec02b800b08ce01fc00881fb002e108c2b680690cb60ffc0048657003e0a349548027869a029200fc46707e601fc0088069020a063c783910d10c24a8c00f91e102164d3c8ab813a803f002432b8027069a043200cc0550032028480083f307f201a4233865b003e002405d802700b2033c80185f70cba25d4131853905fa4d3c0278784819f033c6414027804e002462a82ff0592033e636807b02ca31f205dc019003e119c050805507f2009c00890010cb60ffc0048053051a02ec62a82ff059231f46448e03185502ee14687b900b2054c08c89750256439a050c05507f201a4233865b003e00641ff800903aa00443dc8053051a07ec05280a1255201642b1856f12ea1acc16783188143075400480a12aba0bfca3c8637283502961128bbf08162eca050c00918aa) (ReplayFast.packedGroup 6 0x4afca7a8ae30d223cb201fc011040e304445f888b232209cc27f8e530f46060c8ad87e300ae17f44a48af3128a2b6c06e8af1015a0ffc01f843c815b150410382730032081489783cd07ba025e0d68ae8807f17e42fd8183182222f445688c1120613fc3d1842b007e0f1441c84db10d21c5491a88cb07720b442dd895880af081c1398c11117e13fc4458441087e0ffc1de9451004640da029cd9f09fa07dc03a82510616116c029801317921e7402a8c07181a02dc06b861d0126481202ac01300662ef41c38a2d0bfa245c3a240539b3e13f4019805300ae00cc6cf84fd00a609440098097015a015464a40ad8066025c1288c8880af09440098033070e32545a7805582021fcc937405380ea094402983871965014e03a825100a635146ad80b701ae0f5c0c196531ae9014e03a80ad00a6015c05b80d707ae060cb298054815b01d4643879703ee01d405b85fd05c64cdcb298d50812f1a1c12c4033802630fc019845b1882085404b80b7015a07dc17140978066025c61e87bb0a3902b60198251189900d601a8125073900d692188bf2322081408f8127054d00ce0098c47042a00cc56e80b3012e30f43da803315ba311c10a80130162490c46188ed040a1e8c06e8c4d01ee02b431f802d0b7219f46b397032a825f846214033812e30f48e88c4b019200cc08980ac806700d46228c4b0192004c04b8c3d00462ed42df80ad0526514428f87af0e3e3c740198754806b311c10a8013133e268c05d8011019a00d461340cd989602ec00880c9188e085400980b12486230c47688bd115a2ed42df926f02fe310414a83ff225e0fc40988c3e8193311c10a80130162490c46188ed1efa2ed205dc1131896311c10a80130162490c46188ed176a02b47be40b189fa02c40c48c4701760374626850b187d02ee56e8c47042a004c059cc4b02da2ed2058cc470022143461f4097873200c2036c06d012d029601392a0811b11dc97e841680eb207403a8347067a0d0c9398ae50176004203ac07524e6514203acd9f08b60d1c054821b0f7602349398995091a03b41f683f90a8201d2046cd9f08b60d1c10d87bb04be02a481b408b97be00ba044cb4f0021012ea7a804b1f4901d6084847900ea24e49c482031e26336478b4075a08a3acc0998f1e808302945de402983d600a2007c003059a0bcc38480748007000c0208f0c80070c947c38023200e0ef466790011bee023401f858b078a21cc3f487fd00d230a4001800f01160224096815d02b602c2046cf8703423fea023c26d005d009e0188185004e011a024c01315e22bb42df8205063d011e01192fb2cea28743d7820d1446079c0de40358f46419446188ed221a22f442791971192060c2818205071e187c4fc80d5060609e48dc97f7141a4b649ea949d0092168404680b30b06011c01a40c78c3a0722004c00904a9004e0048012818700245c740bf80120bb205cc009083502b600490a6814b002417340a180120aea04fc0090721024e00481e0810b002458f4083801209a203fc009055901c6004938680df0024abb406380124e8a02bc0091ab101560048d7280a700246a0403180120442013c525001200c4064844f004e147c2e691cd05d900c600480c908a6009c6cc820f005f002416540278d5e00243a787490a76009c1f586a10d56149424980c9089e480490d86f31dce47849a781110f8601ba013c00908a2432c28d80c880434f2c3d7833b16a9007e12985f3285500660648009803e008401780bf001200646368027074204240089661070a041c6444027801200c4013865b003e0084017833707fa1f544e480bf003231b4233830b074259f40089661070a069c08380e2804f0fe4034801f005e02fc00c8c6d08ce117401083450616002402b8e2909fa06bc05c805480330064004865700c6014c00480190cae40dc0138021003e00bc05f8083068a0424038810723e101c600f8021005e0d1405f9294804f007c010802f068a119c02980090032195c81b83a100e22ea4249802680e31abc01040538032002432b805300c70fe481b405380a600640048657206e018c249802f0042470c00480190cae40dc23386af092213d45d580c280c7006432b865b00c6019e098904c80c7027c00c80090cae1b7c81c80df1e41014e0178009074100c600f802f017e0c2c233809300c600be233802f01ba008400f83430616196c3d880310126027c004845d00e2019c02984fd0ec5019e63a820b191e32b4039944a80a7131c7148c710d525c0a017c021003e0c2c033816b1d8211742338053051a00bc00e819715da387c56f8adb15ce2bcc10292db250a5c52017c01f00ce05ac029846700423b040174067813e119cb5680310142002401880190cae007c010903708ce027c87382432ad60d44248828d03c60b72018c09f08ce506c2338021013e196c4fa922c8043027c033846708ba00840188ae5051a007c120807b177a30ac03f941b03fa2dac19e87eb055e3142018c467006200640048657206e019c00f80530042002431c8085022a029407082c101ca3c3a052c085003e0454033865b051a1ee400c80090cae042405089cd0e06124c0df80110186069423c40a18cb6006400486572b4613e44e4408580ce008404f801f067a01ae12190e680cf008432d801f06a60d243d886c91e66)))) (q (q (ReplayFast.packedGroup 6 0x31c0099013202e027412b404180620d0c1a080cb1316010401883410686032c02192832b4600f40048b770b7e004a021c043006201bc017828105060134030404180620d041a180cb00de27ac0df85590316013401782832506568c31a803d12c601040338bf30405032e0849451018f004c0088c3b0b7e2bc40f980731d2a068474140bda04e3fd41d88f94816f1f541fe406d83c60a04036409d813a3a8a057c007068200c2055c27d06c50156003866f015e00bc5e4809f025602ac9fa811d00de3ffc1128bcb002213f402a40af800e0d1c04f40ad81de44bc61681932a7e09c2055c27d0aba30b2051c07d01020af41838ee727ae47848b882810ac615bc616800d0d66064c1f58554809b124c0264087971200ca013c1770065001e0438bc5000e00440518031004e01dc0f740a3844a02ac01e8031010e210c003801100de2ee4389838b0026490c45e888d1182240c4518797004e028cbb180ad17922f04ac986b7146e0f3416d80330c3a00bc5df80bd2d1a024c33e802c814702ac0188007002201bc5dc87130026490c45e884f1182211c45188c50f2e2edc065830b016e028c5e088df015e031c9d740cb908a002c661800281472edc5dc8007002200c401e80b701462f240cf834e81475c2405190d5006502de00380110156021c018925117925c2403b803312ce2f0a056c013269e5acc1e68dcb177d02ae0138bca800f009c5e58bbd010e004c11280071789021e0138093004e121c293851908b6004427e8013010e051c6038c19181a02dcbf98394810f00c403a8bc9090e149c28c845b0022021c009879d015608845fe82411a5d02ae0098bbf17861cf4388879d0c3a203431d8507115e1b640e98314804f00c40658033007a009c1b380ab004e51441608f048157094406e96ac804f5f5c06580dd069e2f241288a1d007a009c928802f1086008c0098bbd178a08945e19569117a22341ca8bbf2d6644bc0568bc1079a02ac0d640cb8062262c1288023012a5b2203cc335006500d61bf8034800f1e640529371000e034c06880b726e6143c0e7829f040a06a445f888b1182228c2fe81bb2fd200b4220843f0eda18646d5886910e621ac3e08875112e1f8433f88fd082e01e4ac9958720cd03261a18032817708141008206816b05045d5408d8bfa01ea027c04f011902ce655820503e5015e5798057043902c622d8040815f0e34360830c815b44bc1f68f56814b081407d404fadaa013a050c5fd04c1026630e8dcb231a222201ac1810f2e143c4018034812f0e9c079408783ee07d4103406f800a357a036c2d51691013e16b804f0065013604683a7074a0132030d15128a20264bdd404d801a01340194051801216fc0494005800a0634a28402b8066004c0088bab202a03941c385bf19650016002800b00a208345cd85310eee00ac1b84051800a002c0ba91430426070c1b84005a8a201440368023041a032c27e8061012e00cc05289e906760e9c04382d3014200342c08b53185a19f400282a521aa088c1ef806f1792024c12d8bc500261314102802d182901bead18063001205342df806e814b025c019806101960834028834f01422fbc1b1815521aa261c87340a184fa00ba04bc061005e09f403083a701962fbc1a0833528720a3c0ab809706de0b743c0848f2bfa028204bd43906820cd414781570df60e9c017821905aa12da030c20d014a0d0419a93790eee00bca4680cb22be26cc16a93790f06025c5f7828900c239a4ab59717091a3aec15c40a5a6f21ddc106878313660c848af802f012f03bc00c40518f6a52e419e83470686025c10680cb002a0294a1c8050814b00bc019808705a609f45f7800d28720a3c0ab8fab044d025ea5c834300660d1c19e87b500ea02aca168051005e0e94169801500fe09f406e858106265d7c1ef90d50cfa00445d5809715da2bac96e8af2812f004c07a8bcb043a32b45f9911080a30d0c019833d0f6a00541b580510625023616782df006501b60118721046a1fba02bc01319662f2c0b68cac807f25a4019403d95ca004c01f803d0bfa2bb41288af2807f00f4576803f040e09cc128948128a23c7a01fc03d15da261c018403d840e015c4a28949016a02bc01f8205007a2bcc95885fd035200b4501964f1182230c2c2876f0c361864423910d00622b2c2df806d15e25c24bb1803315be558434182a1245100f601f803d011a2b8c71484ff014a2baa046c03f007a0234103854101ba28745788acb15d626f40248ae721ce009c804408d840e25144a4803f040a1e8c56d861f14062bcc9f28a1d15d613fc3e9829d15c1015e1038205128a015c57992b10bfa06a446988c1117e2b6c451888b088210fc1ff8097088644bc1e683dd15d206440168a0303a20344069858d0ede186c30c84b12222001c0464097840e081402b8af30352230c47685fd0f464e945734057807e081c1028541003202940138aeb09fe394c56d912f01ba0f341ee809715e100fe2a08023040e09cca288019007e015c2fe8af300222bac4fc850d15b602c457880ad0832113c059938305ca147c35591fe8167439c28f8f6e8163008c1144057807e1504103945104e60064011826f00222bac56d850d145e22fc4458441087e0ef41ff912f02ce0f741f9824f1eae23fc2c390e7026a08a44348af31032) (q (ReplayFast.packedGroup 6 0x17487396b3269e0f3404c812f191d005e01880010016000c00d812b003d00260188023000200548e8800528f2002cab08002800300c400480a9000a05242dc80c900f2005c01983a70616004c00e825107f600f422d80b100020874659891f1929000600985fd203218fc8288eb311da1ccc03981f303e2076430e8000803b00c41fb817b0b72007401280570eba14a43ab93cb09fa1c3c013802d005207f4024402d87ee08d4a0d803d07f601cc675402980261e7400e8049063e01ccad08c56804f004c65580b315e231a465280c32c9e2c6c03981872f42446c888402580620074007802f00de004c008941b007a01cc050400fa08a404c39b9046801300c440e84e1004e00c4005803b0012084c86f8087001e000c012812b16a600b401481f2805b004c2df831d0f5a410a014c0310016000c109896f00d204ac014801100de013a014c0130f46029441a400f802608945e58bc9040a0bcc33e8bbd0126030401640098016001c0438057007200f401880130006330c01f80bb000e05b44e589cf18d200d4389801117361de40148301037e003c27e867d00124d1a01dc0310016004c5e2803b21be021c65585bf0006020403e831d18ae00fc0e5905f202d00ee0188bc500162bb4001831b0666315ca3c8caa8073004c0f98023040e02340e3403784560932019c051006500be86b803280570af4029402981b200ba013d6970065008615e8f36803f0af4155401b857a0eda00bc3410065003615e82750042287a002c0050082003400b85d904ee01dc1d282bd003e0c04298805b03660fe4a7b94030035007e1d3915f074a357c0db89eb005e007c7bc804d0031007e0178019011618d41f980591dce017c22c4017800a00a400b9153005e001401b8029000e09dc00b800d074e01a402082bd003e009c13e8151012e0af411190370056013404482510031009e136803b20522f7c0088f9f078a21a4436912711c22c541c38e0b289e004401e804302520c4c5c98f8e803f00341368005006e00ec0148007074e0e940348041057a0c2c1158307003e0a0413d824b0022009ca23882729e620044349127162a0e1c0088069061600f4021809b06b2037409e8c5c805300142cb80b900820014006833b006e2b141a38069057a00a40218054805300340208005067600dc562802901020e942ef834721aa00e400c83f3015900e603482511b3e123c1f981690086024a01bc3f9000900a600683a5000a0d1c19d83a700820fe4051400d813e001602082bd000a00c40068987006e0e9401c8061008a19bc0148cd4808b010415e8005006200dc006804b00c601140034063930e0e941a381430032345c05c806f090a2f7a025c077074a00e41fe921b22fa08b417a8bef0106155201cc28f039900360188041057a287c00f804b000e00c41d383a50676003201bc00500620e9c8af80370072150c5d7908b03ae006201cc1bf175e422c249921a806f00141d08041006e00c402082bd003e287a01bc04b000d001601883a50072001402082bd006e0d1c03a833d000e011402594e10926018622b8018806f00c401c800500820af401b8007069e01140258493011e5a04017967d2b460e9402082bd0156514449889c90022176c1c383c2809759f477182111e56091c1688f80806f00c41d383a5000a010415e8159255a0cec8e1800d29c20114017826d006e03948ee883a801b05cc0a291c3255a010415e8a1f001a07b413f802e807300c46cf8005008200e41a3833d01ba001c7eb82bd016a011201cc031000a00e400397db2506010415e834f1b3e0e948738057033646da01cc031000a010401c802e808b0114b3e403982b20e9415e826d006e00e4072819b107500e695682bd0c6e0e9401c94e1008b0f7c74f82c500c100e61d28173028a470c95682bd0c6e0e9c4aa800d04fe07b201bd67d06223a8c01c804a80573e24053811a800b001402082bd0062007c50f802b067a1f54213402b857a007c50f83a7074a019c1a782f705ea124c1fe921b045a08f4032974d006e166c3ec83eb09d6345c207872d175e0ad200fc1e305020a0c04b4005803e00c46cf8005067a1f541fe801924f616ba002c031003e0e9c1d2807f00820af40338007069e0bbc17b82f507be03141fe808f288e0194261826d0056004c008800500c500ae80c8fe11052403a00fc0410062007c19e87d507fa04241a383a7074a00ac37b8491008a19bc0364045aad6042406e8d9f21aa2ebc00c85af0246017c5ac859b04f63d8c0088425161100ae15e90731ff1007e0188d9f074e0e9402082bd00ce0d3c17782f705ea435450f83df00d60ff4022921b0b6a08b411e974d0b361f640c9802b00be1aac00f4067874a0af48e181730676177c5ac891122fa09ec1b583df0212004c008883b00c716fc08140619d2a091c7c040418066010405740518682001a025d0171d46012c7e640418082085c018806100820fe40df806f033a00cc814833506860d04031898b007a00740fe801309fa00cc02b90d70cfa0b5405e85bf00a200b46554063812240dc05840618066010401883410686005c8a98069008501361f9912e8087004c0088c3b0b7e07cc18b8c871e3e47bc038825119550106019803106860cd41a083a70082010c4c580b72b464a0c01e80090996457c0314043a8a2) (ReplayFast.packedGroup 3 0x7cc1948002802f00c40058225000200540019479061e07c2004c0310046005c00d830b000a16e40a4801d01860814004875d279613f42a483f11182208c0c28019012a00dc05f40098062008c0048017003600140008149010a0e940108056803b00c4011801b000a05240008017001232b48d9800d178a32ac009805d15da439c48f96b3191d006e018801700120004005800300361f0c65983291795005e01880090046000400a8005001627cca3c800317960c3c62e40098062008c0008009002e0e940028149010a0074010c33b003e008450f401f80460fec002401d804600040048017000a052400785b90026))) (q (ReplayFast.packedGroup 2 0x3601889e900560042005c03100ea004c01e8007016201cc2fe8eb2801300c440e80038062000401180090416000c0028015029207cc005821d2366132c0068206801700c400480030046001400a81f302920004023820b001e1a1c26584c52036081c6178387003e5d9c008400380120004112800b002e) (q (ReplayFast.packedGroup 1 0xc1288075001202a4002814907f60fc4003821d03e601ec34385fd20a1001e01880a900ea0944006805d007a001c005934f00e632cc64f84c91d59) (ReplayFast.packedGroup 0 0x1880010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36365 : (runProg 6 (evenMask 217) (s36365,get4 s36365 0) p36365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h74 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R (R (R Z7233 u18 18) u82 82) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z765 15),Z4468,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1873,(R (R Z5280 u84 84) u102 102),Z1873,Z1873⟩,⟨(R Z2777 u22 22),(R (R Z6199 u18 18) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u100 Z182 100),Z3661,(R Z7641 u94 94),(R u100 Z182 100)⟩,⟨(R u88 Z1161 88),(R (R Z4788 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2969,(R Z6713 u74 74),Z2969,Z2969⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3859,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1388,Z4980,Z1388,Z1388⟩,⟨Z2351,(R Z5721 u102 102),Z2351,Z2351⟩,⟨Z3115,(R Z6891 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,Z5145,Z1512,Z1512⟩,⟨Z2541,Z5956,Z2541,Z2541⟩,⟨(R u127 Z3253 127),(R (R (R Z7037 u18 18) u74 74) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3506,(R (R Z7251 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R Z5310 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2824 63),Z6283,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z7696 u94 94),(R u65 Z233 65)⟩,⟨Z1238,(R Z4871 u102 102),Z1238,Z1238⟩,⟨Z2189,(R (R Z5408 u22 22) u86 86),Z2189,Z2189⟩,⟨(R u106 Z3003 106),(R (R Z6752 u18 18) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,(R Z5026 u102 102),Z1405,Z1405⟩,⟨(R u106 Z2381 106),(R Z5790 u102 102),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3154 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R (R Z4258 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1630 u24 24),Z5182,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6019,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),(R Z7101 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R (R (R Z7283 u18 18) u82 82) u108 108),(R u65 Z62 65)⟩,⟨Z969,Z4700,Z969,Z969⟩,⟨(R Z1950 u40 40),(R (R Z5332 u22 22) u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6564,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z284,Z3760,Z7733,Z284⟩,⟨Z1291,Z4915,Z1291,Z1291⟩,⟨(R Z2240 u108 108),(R Z5533 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),Z6781,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4048,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1432,(R Z5067 u84 84),Z1432,Z1432⟩,⟨Z2454,(R Z5814 u102 102),Z2454,Z2454⟩,⟨Z3200,(R Z6983 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4300 u22 22) u86 86),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5202 u22 22) u84 84) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2668 u36 36),Z6080,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3318,(R Z7150 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,(R Z7586 u94 94),(R u65 Z128 65)⟩,⟨Z1069,Z4757,Z1069,Z1069⟩,⟨(R u104 Z2064 104),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6624,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R Z7808 u108 108),(R u79 Z331 79)⟩,⟨Z1341,(R (R Z4940 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2326,Z5604,Z2326,Z2326⟩,⟨Z3086,Z6826,Z3086,Z3086⟩⟩,⟨⟨Z580,Z4100,Z580,Z580⟩,⟨Z1471,(R (R Z5085 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z7007,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4356,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R (R Z5238 u84 84) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),(R Z6135 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3359,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R (R Z7237 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z785 79),Z4492,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,(R Z5286 u84 84),Z1885,Z1885⟩,⟨Z2790,(R (R Z6211 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z3668,Z7663,(R u1 Z195 1)⟩,⟨Z1181,(R (R Z4794 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u106 Z2116 106),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),(R Z6720 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3864,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1393,Z5001,Z1393,Z1393⟩,⟨Z2358,Z5726,Z2358,Z2358⟩,⟨(R Z3121 u108 108),(R (R Z6901 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4184,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z5967,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7042 u18 18) u74 74) u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R (R Z7255 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4636,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,(R (R Z5314 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u127 Z2840 127),(R Z6332 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3726,(R (R Z7707 u94 94) u108 108),Z244⟩,⟨Z1262,Z4877,Z1262,Z1262⟩,⟨Z2199,(R (R Z5412 u22 22) u86 86),Z2199,Z2199⟩,⟨(R u106 Z3007 106),(R (R Z6756 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z471,Z3976,Z471,Z471⟩,⟨Z1409,Z5032,Z1409,Z1409⟩,⟨Z2390,(R Z5795 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3165 127),Z6924,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R (R Z4270 u22 22) u86 86),Z693,Z693⟩,⟨(R Z1655 u94 94),Z5188,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3291 127),(R Z7106 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,(R (R Z7287 u18 18) u82 82),(R u1 Z90 1)⟩,⟨Z990,Z4714,Z990,Z990⟩,⟨(R Z1999 u40 40),(R (R Z5337 u22 22) u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 Z2888 104),Z6587,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3764,Z7744,(R (R Z297 u86 86) u102 102)⟩,⟨Z1298,Z4919,Z1298,Z1298⟩,⟨Z2252,(R Z5553 u102 102),Z2252,Z2252⟩,⟨(R u127 Z3051 127),Z6808,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4059 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1441 u84 84),(R Z5071 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2478 u40 40),Z5824,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3209,(R Z6988 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4304 u22 22) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u100 Z2679 100),Z6087,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3324,(R (R Z7175 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7601,Z141⟩,⟨(R Z1074 u86 86),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5361 u22 22) u86 86),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u113 Z2940 113),Z6660,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3827,Z7817,(R u79 Z341 79)⟩,⟨Z1362,(R (R Z4946 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2330,Z5628,Z2330,Z2330⟩,⟨Z3092,(R Z6835 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z588,Z4112,Z588,Z588⟩,⟨Z1493,Z5104,Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z5859,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3236 63),Z7014,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4388 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5247 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3380,(R (R Z7217 u18 18) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R (R (R Z7242 u18 18) u82 82) u94 94),(R u1 Z15 1)⟩,⟨(R u79 Z789 79),Z4508,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1893,(R Z5299 u84 84),Z1893,Z1893⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6219 u18 18) u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,Z7687,(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R (R Z4798 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2170 106),(R (R Z5394 u22 22) u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2991 u42 42),Z6728,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,Z5008,Z1397,Z1397⟩,⟨Z2368,Z5742,Z2368,Z2368⟩,⟨(R u63 Z3127 63),(R (R Z6907 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5163 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z5995,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7047 u18 18) u74 74) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R (R (R Z7267 u18 18) u82 82) u108 108),(R u65 Z34 65)⟩,⟨Z940,Z4676,Z940,Z940⟩,⟨Z1933,(R (R Z5323 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z6535,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z256,Z3738,(R Z7711 u94 94),Z256⟩,⟨Z1274,Z4894,Z1274,Z1274⟩,⟨Z2215,(R (R Z5416 u22 22) u86 86),Z2215,Z2215⟩,⟨(R u106 Z3011 106),(R (R Z6761 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z483 u42 42),Z3992,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,Z5052,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,Z6972,Z3182,Z3182⟩⟩,⟨⟨Z697,(R (R (R Z4279 u22 22) u86 86) u102 102),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6060 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),(R (R Z7122 u74 74) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R (R Z7292 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨(R u104 Z2006 104),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2897 104),Z6607,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3771,(R Z7759 u108 108),(R u15 Z302 15)⟩,⟨Z1307,(R Z4926 u84 84),Z1307,Z1307⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5558 u102 102),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3062 127),(R Z6813 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4072,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1445 u84 84),(R (R Z5075 u22 22) u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2503 u108 108),Z5830,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3217,Z6992,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4308 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R Z5223 u84 84),Z1783,Z1783⟩,⟨(R u100 Z2687 100),Z6096,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3328,(R (R Z7179 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z153,Z3639,Z7608,Z153⟩,⟨Z1142,(R Z4778 u84 84),Z1142,Z1142⟩,⟨Z2083,(R (R Z5367 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6675 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z3831,Z349,Z349⟩,⟨Z1370,(R (R Z4950 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2341,Z5659,Z2341,Z2341⟩,⟨Z3096,Z6846,Z3096,Z3096⟩⟩,⟨⟨Z608,(R (R Z4125 u22 22) u86 86),Z608,Z608⟩,⟨(R Z1497 u94 94),Z5116,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),Z5865,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3244 63),(R Z7028 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4428,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5259 u84 84) u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2745 113),(R Z6164 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3397,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R (R (R Z7246 u18 18) u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z793 79),(R Z4604 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,(R Z5306 u84 84),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R (R Z6227 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3699,(R (R Z7692 u94 94) u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4853,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z5404 u22 22) u86 86),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z2997 106),(R Z6744 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5021 u102 102),Z1401,Z1401⟩,⟨(R u106 Z2375 106),Z5748,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4246 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z6008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7052 u18 18) u74 74) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R (R Z7271 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z4686,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1943,(R (R Z5327 u22 22) u86 86),Z1943,Z1943⟩,⟨Z2859,(R Z6551 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u22 22),Z3746,(R (R Z7725 u94 94) u108 108),(R Z271 u22 22)⟩,⟨Z1286,(R (R Z4905 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2235,Z5486,Z2235,Z2235⟩,⟨(R u63 Z3025 63),Z6766,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4028,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1424,(R Z5061 u84 84),Z1424,Z1424⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5810 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3196,Z6979,Z3196,Z3196⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4290 u22 22) u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6068,Z2647,Z2647⟩,⟨(R u127 Z3299 127),(R Z7129 u74 74),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,Z7342,(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),Z4745,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R (R Z5349 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u88 Z2903 88),Z6615,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,Z7767,(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4936 u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2316,Z5577,Z2316,Z2316⟩,⟨Z3073,Z6817,Z3073,Z3073⟩⟩,⟨⟨Z565,(R Z4086 u102 102),Z565,Z565⟩,⟨Z1456,(R (R Z5080 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u49 Z2514 49),Z5835,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3226 u94 94),Z6997,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4336 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R Z5231 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R Z6119 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3352,(R (R Z7185 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3645,(R Z7623 u108 108),(R Z165 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z4784 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5371 u22 22) u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R Z6684 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3847,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1377,(R Z4970 u102 102),Z1377,Z1377⟩,⟨Z2345,Z5707,Z2345,Z2345⟩,⟨Z3106,Z6870,Z3106,Z3106⟩⟩,⟨⟨(R Z616 u108 108),Z4136,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1504,Z5136,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z5871,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),Z7032,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4456,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5266 u84 84),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2756,(R (R Z6188 u18 18) u82 82),Z2756,Z2756⟩,⟨Z3417,(R (R Z7226 u18 18) u82 82),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,(R (R Z7234 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4470,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1875,(R (R Z5281 u84 84) u102 102),Z1875,Z1875⟩,⟨(R Z2778 u22 22),(R (R Z6200 u18 18) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u100 Z185 100),Z3663,Z7644,(R u100 Z185 100)⟩,⟨(R u88 Z1162 88),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2972,(R (R Z6714 u18 18) u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z391 88),Z3860,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1389,(R Z4982 u102 102),Z1389,Z1389⟩,⟨Z2352,(R Z5722 u102 102),Z2352,Z2352⟩,⟨(R Z3118 u108 108),(R Z6893 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,Z5146,Z1513,Z1513⟩,⟨(R u49 Z2542 49),(R Z5959 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7038 u18 18) u74 74) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3510,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4620 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5311 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R Z7697 u94 94),(R u65 Z237 65)⟩,⟨Z1254,(R Z4872 u102 102),Z1254,Z1254⟩,⟨Z2191,(R (R Z5409 u22 22) u86 86),Z2191,Z2191⟩,⟨Z3004,(R (R (R Z6753 u18 18) u82 82) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R Z455 u74 74),Z3884,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1406,(R Z5027 u102 102),Z1406,Z1406⟩,⟨Z2384,(R Z5791 u102 102),Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z6919,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R (R Z4259 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1631 u24 24),Z5183,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z6023,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),(R (R Z7102 u74 74) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u65 Z68 65)⟩,⟨Z978,Z4704,Z978,Z978⟩,⟨Z1977,(R (R Z5334 u22 22) u86 86),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z6571,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3761,Z7739,(R Z294 u86 86)⟩,⟨Z1292,Z4916,Z1292,Z1292⟩,⟨Z2241,Z5538,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6788 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1433,(R Z5068 u84 84),Z1433,Z1433⟩,⟨(R Z2475 u40 40),(R Z5815 u102 102),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3201,(R Z6984 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4301 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u36 36),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6081 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3319,(R (R Z7163 u74 74) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7594,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4759 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2065 104),(R (R Z5355 u22 22) u86 86),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),(R Z6655 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3816,(R Z7810 u108 108),(R u79 Z334 79)⟩,⟨Z1343,(R (R Z4941 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2327,Z5606,Z2327,Z2327⟩,⟨Z3087,Z6827,Z3087,Z3087⟩⟩,⟨⟨Z581,Z4104,Z581,Z581⟩,⟨Z1490,(R (R Z5086 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z5856,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z7010,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4364,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),(R Z5243 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),(R Z6136 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3372,(R (R Z7199 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R (R (R Z7238 u18 18) u82 82) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z4496,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,(R Z5288 u84 84),Z1886,Z1886⟩,⟨(R Z2800 u102 102),(R (R Z6212 u18 18) u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3672,Z7665,(R u1 Z199 1)⟩,⟨(R u88 Z1216 88),(R (R Z4795 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,(R (R Z5391 u22 22) u86 86),Z2135,Z2135⟩,⟨(R Z2988 u42 42),Z6721,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3866,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1394,(R Z5003 u102 102),Z1394,Z1394⟩,⟨Z2362,Z5739,Z2362,Z2362⟩,⟨(R Z3122 u108 108),(R (R Z6904 u18 18) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4188,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5160 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z5979,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7043 u18 18) u74 74) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R (R Z7256 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z917,Z4640,Z917,Z917⟩,⟨Z1930,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1930,Z1930⟩,⟨(R u127 Z2841 127),Z6339,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z247,Z3729,(R Z7708 u94 94),Z247⟩,⟨Z1265,Z4879,Z1265,Z1265⟩,⟨Z2209,(R (R Z5413 u22 22) u86 86),Z2209,Z2209⟩,⟨(R u106 Z3008 106),(R (R Z6758 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z473,Z3980,Z473,Z473⟩,⟨Z1410,Z5034,Z1410,Z1410⟩,⟨(R u106 Z2393 106),(R Z5802 u102 102),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3166 127),Z6929,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R (R Z4272 u22 22) u86 86),Z694,Z694⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R (R Z6036 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3292 127),(R (R Z7107 u74 74) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R (R Z7288 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z4716,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R Z2001 u40 40),(R (R Z5338 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),Z6591,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3765,Z7746,(R (R Z298 u86 86) u102 102)⟩,⟨Z1300,(R (R (R Z4921 u22 22) u84 84) u86 86),Z1300,Z1300⟩,⟨Z2261,(R Z5554 u102 102),Z2261,Z2261⟩,⟨(R u127 Z3056 127),Z6809,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4060 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1442 u84 84),(R Z5072 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2479 u40 40),Z5826,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3211,(R Z6989 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4305 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u100 Z2681 100),Z6088,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3325,(R (R Z7176 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3633,Z7602,Z146⟩,⟨Z1075,(R Z4770 u84 84),Z1075,Z1075⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5362 u22 22) u86 86),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u113 Z2943 113),Z6663,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,(R Z7844 u108 108),(R u79 Z343 79)⟩,⟨Z1364,(R (R Z4947 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2331,Z5640,Z2331,Z2331⟩,⟨Z3093,(R Z6837 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,⟨(R Z1494 u94 94),(R Z5106 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z5860,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),Z7015,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4400,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R (R Z5249 u84 84) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z6155 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3392,(R (R Z7218 u18 18) u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4548,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1894,(R Z5300 u84 84),Z1894,Z1894⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6220 u18 18) u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3686,(R Z7688 u94 94),(R u1 Z211 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4817 u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2179 106),(R (R Z5395 u22 22) u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2992,Z6729,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z421 1),Z3875,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1398,Z5009,Z1398,Z1398⟩,⟨(R Z2369 u42 42),Z5743,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z6908 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4206 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5164 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z5999,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3263 127),(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3539,(R (R Z7268 u18 18) u82 82),Z35⟩,⟨Z941,Z4678,Z941,Z941⟩,⟨Z1934,(R (R Z5324 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z258,Z3739,(R Z7721 u94 94),Z258⟩,⟨Z1282,Z4897,Z1282,Z1282⟩,⟨Z2229,(R (R Z5417 u22 22) u86 86),Z2229,Z2229⟩,⟨Z3013,(R (R Z6762 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z484 u42 42),Z4000,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1414,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5807 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3184,Z6974,Z3184,Z3184⟩⟩,⟨⟨Z706,(R (R (R Z4280 u22 22) u86 86) u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6063,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R Z7296 u94 94),(R u1 Z104 1)⟩,⟨(R Z1044 u22 22),(R (R Z4735 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2007 104),(R (R Z5344 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2898 88),Z6608,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3773,(R Z7761 u108 108),(R u15 Z305 15)⟩,⟨Z1311,(R (R Z4928 u84 84) u102 102),Z1311,Z1311⟩,⟨Z2295,Z5560,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z6814,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4074,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1446 u84 84),(R (R Z5076 u22 22) u86 86),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2509 49),Z5831,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z6993,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4310 u22 22) u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1786 u36 36),(R Z5224 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2690 100),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3335,(R (R Z7180 u18 18) u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z158,Z3641,(R Z7618 u108 108),Z158⟩,⟨Z1145,(R Z4780 u84 84),Z1145,Z1145⟩,⟨Z2095,(R (R Z5368 u22 22) u86 86),Z2095,Z2095⟩,⟨(R u113 Z2953 113),(R Z6676 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,⟨Z1371,(R (R Z4951 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2342,Z5661,Z2342,Z2342⟩,⟨Z3097,Z6859,Z3097,Z3097⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4126 u22 22) u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1499,Z5124,Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z5866,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3245 63),(R Z7029 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4436 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5262 u84 84),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2750,(R (R Z6172 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3399,(R (R Z7223 u18 18) u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R (R (R Z7247 u18 18) u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z794 79),(R Z4606 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1912,(R Z5307 u84 84),Z1912,Z1912⟩,⟨(R u63 Z2811 63),(R (R Z6228 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R Z7693 u94 94),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4855,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z5405 u22 22) u86 86),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z2998,(R (R Z6748 u18 18) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R Z5023 u102 102),Z1402,Z1402⟩,⟨Z2377,Z5749,Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,(R (R Z4254 u22 22) u86 86),Z669,Z669⟩,⟨(R Z1627 u24 24),Z5178,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2593 u82 82),(R Z6011 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3268 63),(R Z7056 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R (R (R Z7278 u18 18) u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R Z965 u84 84),Z4688,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1944,(R (R Z5328 u22 22) u86 86),Z1944,Z1944⟩,⟨(R Z2880 u40 40),Z6555,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3756,(R Z7728 u94 94),(R Z272 u22 22)⟩,⟨Z1287,Z4907,Z1287,Z1287⟩,⟨(R Z2236 u108 108),Z5510,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3030 63),Z6767,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4032,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1426,(R Z5062 u84 84),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5811 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6980,Z3197,Z3197⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4292 u22 22) u86 86),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6071,Z2652,Z2652⟩,⟨(R u127 Z3300 127),(R Z7133 u74 74),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7348 u94 94) u108 108),(R u65 Z118 65)⟩,⟨Z1063,Z4747,Z1063,Z1063⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5350 u22 22) u86 86),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6616,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,Z7768,(R u15 Z318 15)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z4937 u22 22) u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2317,Z5583,Z2317,Z2317⟩,⟨Z3079,(R Z6818 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z569,(R Z4088 u102 102),Z569,Z569⟩,⟨Z1464,(R (R Z5082 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2515 49),Z5837,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3227 u94 94),Z6999,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4340,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,(R Z5232 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2707 49),(R Z6123 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3353,(R (R Z7186 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z172,Z3647,(R Z7626 u108 108),Z172⟩,⟨(R u88 Z1156 88),(R (R Z4785 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),(R (R Z5372 u22 22) u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,Z6691,Z2961,Z2961⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3848,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,Z4973,Z1381,Z1381⟩,⟨Z2347,(R Z5717 u102 102),Z2347,Z2347⟩,⟨Z3108,Z6881,Z3108,Z3108⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4140,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1506,(R Z5139 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z5872,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),Z7034,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5267 u84 84),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2765,(R (R (R Z6192 u18 18) u82 82) u94 94),Z2765,Z2765⟩,⟨Z3418,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R (R Z7235 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),(R Z4478 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1879,(R (R Z5283 u84 84) u102 102),Z1879,Z1879⟩,⟨(R Z2779 u22 22),(R (R Z6203 u18 18) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z188 u84 84),Z3665,Z7648,(R Z188 u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z4791 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2113 106),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2976,Z6715,Z2976,Z2976⟩⟩,⟨⟨(R u104 Z392 104),Z3861,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1390,Z4989,Z1390,Z1390⟩,⟨Z2356,(R Z5723 u102 102),Z2356,Z2356⟩,⟨Z3119,(R (R Z6896 u74 74) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z630 15),Z4176,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1516,Z5147,Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3255 127),(R (R (R Z7040 u18 18) u74 74) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7253 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4628,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5312 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6315,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3722,(R Z7703 u94 94),(R u65 Z238 65)⟩,⟨Z1259,(R Z4874 u102 102),Z1259,Z1259⟩,⟨Z2192,(R (R Z5410 u22 22) u86 86),Z2192,Z2192⟩,⟨(R u106 Z3005 106),(R (R Z6754 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨Z1407,(R Z5028 u102 102),Z1407,Z1407⟩,⟨(R u106 Z2386 106),(R Z5792 u102 102),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3163 127),Z6920,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R (R Z4262 u22 22) u86 86),Z690,Z690⟩,⟨(R u88 Z1649 88),Z5184,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2621 113),(R Z6031 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3273 63),(R Z7103 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3574,(R (R (R Z7285 u18 18) u82 82) u108 108),(R (R Z87 u74 74) u82 82)⟩,⟨Z979,Z4708,Z979,Z979⟩,⟨Z1990,(R (R Z5335 u22 22) u86 86),Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),Z6579,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3762,Z7742,(R Z295 u102 102)⟩,⟨Z1294,Z4917,Z1294,Z1294⟩,⟨Z2248,Z5540,Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z6789,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4057 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1436,(R Z5069 u84 84),Z1436,Z1436⟩,⟨(R Z2476 u40 40),(R Z5816 u102 102),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3203,(R Z6986 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4302 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5204 u22 22) u84 84) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2671 u36 36),(R Z6083 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3320,(R Z7168 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7599,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4764,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2066 104),(R (R Z5359 u22 22) u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2927 49),(R Z6656 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,Z7813,(R u79 Z335 79)⟩,⟨Z1355,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1355,Z1355⟩,⟨Z2328,Z5607,Z2328,Z2328⟩,⟨Z3088,(R Z6829 u94 94),Z3088,Z3088⟩⟩,⟨⟨Z585,Z4106,Z585,Z585⟩,⟨Z1491,(R (R Z5087 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z5857,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z7011 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4368,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),(R Z5245 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),(R Z6139 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3373,(R (R Z7215 u18 18) u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R (R (R Z7239 u18 18) u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z4500,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1891,(R Z5291 u84 84),Z1891,Z1891⟩,⟨(R Z2801 u86 86),(R (R (R Z6215 u18 18) u82 82) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7683,(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R (R Z4796 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2167 106),(R (R Z5392 u22 22) u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2989 u42 42),Z6723,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨Z1395,Z5004,Z1395,Z1395⟩,⟨Z2363,Z5740,Z2363,Z2363⟩,⟨(R Z3123 u108 108),(R (R Z6905 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4189 u22 22) u84 84) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5161 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z5983,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7044 u18 18) u74 74) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R (R Z7262 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z922,Z4644,Z922,Z922⟩,⟨Z1931,(R (R Z5319 u22 22) u86 86),Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R Z6406 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z249,Z3733,(R Z7709 u94 94),Z249⟩,⟨Z1267,Z4889,Z1267,Z1267⟩,⟨Z2212,(R (R Z5414 u22 22) u86 86),Z2212,Z2212⟩,⟨Z3009,(R (R (R Z6759 u18 18) u82 82) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z3986 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨(R Z2398 u102 102),(R Z5803 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3175,Z6930,Z3175,Z3175⟩⟩,⟨⟨Z695,(R (R (R Z4277 u22 22) u86 86) u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5190,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6043,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3293 127),(R (R Z7118 u74 74) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R (R Z7290 u18 18) u82 82),(R u1 Z92 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z4720,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z5339 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),Z6595,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3767,Z7747,(R (R Z299 u86 86) u102 102)⟩,⟨Z1301,(R Z4923 u84 84),Z1301,Z1301⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5555 u102 102),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3057 127),Z6810,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4064,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1443,(R (R Z5073 u22 22) u86 86),Z1443,Z1443⟩,⟨(R u104 Z2494 104),Z5828,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3214,(R Z6990 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4306 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5208 u84 84),Z1765,Z1765⟩,⟨Z2684,Z6091,Z2684,Z2684⟩,⟨Z3326,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z147,Z3635,Z7604,Z147⟩,⟨Z1129,(R Z4773 u84 84),Z1129,Z1129⟩,⟨(R u104 Z2076 104),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2946 113),Z6667,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7852,(R u79 Z344 79)⟩,⟨Z1366,(R (R Z4948 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2338,Z5648,Z2338,Z2338⟩,⟨Z3094,Z6840,Z3094,Z3094⟩⟩,⟨⟨Z591,Z4116,Z591,Z591⟩,⟨(R Z1495 u94 94),Z5110,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),Z5861,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),Z7025,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4420,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5254 u84 84),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2743 113),(R Z6159 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3394,(R (R Z7219 u18 18) u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R (R Z7244 u18 18) u82 82) u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z4592 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1896,(R Z5302 u84 84),Z1896,Z1896⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6223 u18 18) u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R Z7689 u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4827,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5396 u22 22) u86 86),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z2994 106),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z424 1),Z3876,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1399,Z5010,Z1399,Z1399⟩,⟨(R Z2370 u42 42),Z5746,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3136 63),(R (R Z6909 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4222 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6000,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7050 u18 18) u74 74) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R (R Z7269 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z960,Z4680,Z960,Z960⟩,⟨Z1941,(R (R Z5325 u22 22) u86 86),Z1941,Z1941⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z260,Z3741,(R Z7722 u94 94),Z260⟩,⟨Z1283,Z4900,Z1283,Z1283⟩,⟨Z2230,(R Z5422 u102 102),Z2230,Z2230⟩,⟨Z3018,(R (R Z6763 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z485 u42 42),(R Z4016 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1421,(R Z5059 u84 84),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5808 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3194,(R Z6977 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z712,(R (R Z4282 u22 22) u86 86),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6064,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3297 127),(R (R Z7124 u74 74) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R Z7321 u94 94),(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),Z4740,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2009 104),(R (R Z5346 u22 22) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2900 88),(R Z6611 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7764,(R u15 Z308 15)⟩,⟨Z1318,(R Z4933 u84 84),Z1318,Z1318⟩,⟨Z2300,Z5572,Z2300,Z2300⟩,⟨Z3068,Z6815,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4076,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R (R Z5077 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z5833,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z6995,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4312 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),(R (R Z5226 u84 84) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2695 u84 84),(R (R (R Z6104 u18 18) u74 74) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3341,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3642,Z7620,(R Z163 u36 36)⟩,⟨(R Z1151 u24 24),(R Z4782 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,(R (R Z5369 u22 22) u86 86),Z2096,Z2096⟩,⟨(R u113 Z2955 113),(R Z6679 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3842,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1375,Z4966,Z1375,Z1375⟩,⟨Z2343,Z5697,Z2343,Z2343⟩,⟨Z3099,Z6860,Z3099,Z3099⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4127 u22 22) u86 86),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1501,Z5125,Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z5868,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R Z7030 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4448,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),(R Z5264 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2753,(R (R Z6184 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3412,(R (R Z7224 u18 18) u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R (R Z7248 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z810,(R Z4608 u102 102),Z810,Z810⟩,⟨Z1917,(R Z5308 u84 84),Z1917,Z1917⟩,⟨(R u63 Z2814 63),(R (R Z6231 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R Z7694 u94 94),(R u65 Z227 65)⟩,⟨Z1235,Z4857,Z1235,Z1235⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5406 u22 22) u86 86),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u106 Z3001 106),(R (R Z6749 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R Z5024 u102 102),Z1403,Z1403⟩,⟨Z2378,Z5750,Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R (R Z4256 u22 22) u86 86),Z671,Z671⟩,⟨(R Z1628 u24 24),Z5179,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,Z6015,Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R (R Z7280 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4692,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1946 u40 40),(R (R Z5329 u22 22) u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2881 u24 24),Z6559,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z273 u22 22),Z3758,(R Z7730 u94 94),(R Z273 u22 22)⟩,⟨Z1288,Z4910,Z1288,Z1288⟩,⟨(R Z2237 u108 108),(R Z5512 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3031 63),(R Z6768 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4036,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,(R (R Z5064 u84 84) u102 102),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5812 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,Z6981,Z3198,Z3198⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4294 u22 22) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1712,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1712,Z1712⟩,⟨Z2654,Z6072,Z2654,Z2654⟩,⟨Z3316,(R Z7135 u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7424,(R u65 Z126 65)⟩,⟨Z1064,(R Z4751 u84 84),Z1064,Z1064⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5351 u22 22) u86 86),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6619,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7774,(R u15 Z320 15)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z4938 u22 22) u86 86),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2318,(R Z5599 u102 102),Z2318,Z2318⟩,⟨Z3083,Z6819,Z3083,Z3083⟩⟩,⟨⟨Z578,Z4092,Z578,Z578⟩,⟨Z1465,(R (R Z5083 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2518 49),Z5853,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3228 u94 94),Z7000,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4348,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R Z5234 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2717 49),(R (R Z6128 u74 74) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3355,(R (R Z7187 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3649,Z7630,(R u100 Z176 100)⟩,⟨(R u88 Z1158 88),(R (R Z4786 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,Z6695,Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3854,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,Z4975,Z1382,Z1382⟩,⟨Z2348,(R Z5719 u102 102),Z2348,Z2348⟩,⟨Z3110,(R (R (R Z6884 u18 18) u74 74) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z618,(R Z4156 u102 102),Z618,Z618⟩,⟨Z1507,Z5142,Z1507,Z1507⟩,⟨(R u113 Z2538 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),Z7035,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4462,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5277 u84 84) u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2767,(R (R Z6195 u18 18) u82 82),Z2767,Z2767⟩,⟨Z3420,(R (R Z7228 u18 18) u82 82),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R (R Z7236 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z768 15),(R Z4480 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1881,(R (R Z5284 u84 84) u102 102),Z1881,Z1881⟩,⟨Z2781,(R (R Z6204 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨Z194,Z3666,Z7650,Z194⟩,⟨Z1174,(R (R Z4793 u22 22) u86 86),Z1174,Z1174⟩,⟨(R u106 Z2115 106),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2978,Z6719,Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3863,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1392,Z4990,Z1392,Z1392⟩,⟨Z2357,(R Z5724 u102 102),Z2357,Z2357⟩,⟨(R Z3120 u108 108),(R Z6899 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R Z5157 u102 102),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R (R Z5964 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7041 u18 18) u74 74) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3514,(R (R Z7254 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z5313 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6331 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3725,(R Z7706 u94 94),(R u65 Z239 65)⟩,⟨Z1260,(R Z4875 u102 102),Z1260,Z1260⟩,⟨Z2193,(R (R Z5411 u22 22) u86 86),Z2193,Z2193⟩,⟨Z3006,(R (R Z6755 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z470,Z3886,Z470,Z470⟩,⟨Z1408,Z5030,Z1408,Z1408⟩,⟨(R u106 Z2387 106),(R Z5794 u102 102),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3164 127),Z6922,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R (R Z4266 u22 22) u86 86),Z691,Z691⟩,⟨(R u88 Z1650 88),Z5185,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2622 113),(R Z6032 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3274 63),(R Z7104 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u1 Z89 1)⟩,⟨Z980,Z4712,Z980,Z980⟩,⟨(R Z1998 u40 40),(R (R Z5336 u22 22) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2886,(R Z6583 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3763,(R Z7743 u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1295,Z4918,Z1295,Z1295⟩,⟨Z2249,(R Z5551 u102 102),Z2249,Z2249⟩,⟨(R u127 Z3050 127),Z6806,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4058 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1439,(R Z5070 u84 84),Z1439,Z1439⟩,⟨Z2477,Z5823,Z2477,Z2477⟩,⟨Z3208,(R (R Z6987 u94 94) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4303 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u42 42),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2678,(R Z6084 u108 108),Z2678,Z2678⟩,⟨Z3323,(R (R Z7173 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3620,(R Z7600 u108 108),Z139⟩,⟨(R Z1072 u86 86),Z4767,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5360 u22 22) u86 86),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u49 Z2932 49),Z6659,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,Z7815,(R u79 Z340 79)⟩,⟨Z1356,(R (R Z4944 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2329,(R Z5623 u102 102),Z2329,Z2329⟩,⟨Z3091,(R (R Z6834 u94 94) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z586,Z4108,Z586,Z586⟩,⟨Z1492,(R Z5093 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z5858,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z7012,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4376,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1801 100),(R Z5246 u84 84),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2733 113),(R Z6147 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3375,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R (R (R Z7240 u18 18) u82 82) u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4506,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,(R Z5298 u84 84),Z1892,Z1892⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R (R Z6216 u18 18) u82 82) u108 108),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3682,Z7685,(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R (R Z4797 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),(R (R Z5393 u22 22) u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2990 u42 42),Z6727,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,Z5006,Z1396,Z1396⟩,⟨Z2364,Z5741,Z2364,Z2364⟩,⟨Z3124,(R (R (R Z6906 u18 18) u82 82) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5162 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z5991,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7045 u18 18) u74 74) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R (R Z7263 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z937,Z4648,Z937,Z937⟩,⟨Z1932,(R (R Z5321 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u127 Z2847 127),(R Z6495 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z251,Z3735,(R Z7710 u94 94),Z251⟩,⟨Z1268,Z4890,Z1268,Z1268⟩,⟨Z2214,(R (R Z5415 u22 22) u86 86),Z2214,Z2214⟩,⟨(R u106 Z3010 106),(R (R Z6760 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z3988 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1412,Z5043,Z1412,Z1412⟩,⟨Z2401,(R Z5804 u102 102),Z2401,Z2401⟩,⟨Z3177,(R Z6960 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z696,(R (R (R Z4278 u22 22) u86 86) u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5191,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6055,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3294 127),(R (R Z7119 u74 74) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R (R Z7291 u18 18) u82 82),(R u1 Z101 1)⟩,⟨(R Z995 u24 24),Z4724,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2004 104),(R (R Z5341 u22 22) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6596,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z300,Z3769,Z7757,Z300⟩,⟨Z1304,(R Z4924 u84 84),Z1304,Z1304⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5556 u102 102),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3061 127),Z6812,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4068,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1444 u84 84),(R (R Z5074 u22 22) u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u104 Z2495 104),Z5829,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3215,(R Z6991 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4307 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,(R Z5222 u84 84),Z1782,Z1782⟩,⟨(R u100 Z2685 100),Z6095,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3327,(R (R Z7178 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z152,Z3637,Z7606,Z152⟩,⟨Z1141,(R (R Z4775 u84 84) u102 102),Z1141,Z1141⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5365 u22 22) u86 86),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6668,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R (R Z4949 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2339,Z5650,Z2339,Z2339⟩,⟨Z3095,Z6844,Z3095,Z3095⟩⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,⟨(R Z1496 u94 94),Z5111,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z5863,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z7027 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4422,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),(R Z5257 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2744 113),(R Z6163 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3395,(R (R Z7221 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R (R Z7245 u18 18) u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R Z4600 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R Z5304 u84 84),Z1897,Z1897⟩,⟨Z2806,(R (R Z6224 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R Z7691 u94 94),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4832,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z5403 u22 22) u86 86),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z2995,(R (R Z6737 u74 74) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z426 1),Z3878,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,Z5011,Z1400,Z1400⟩,⟨(R Z2371 u42 42),Z5747,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3137 63),(R (R Z6911 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4238 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6007,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7051 u18 18) u74 74) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R (R Z7270 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z961,Z4684,Z961,Z961⟩,⟨Z1942,(R (R Z5326 u22 22) u86 86),Z1942,Z1942⟩,⟨Z2855,Z6547,Z2855,Z2855⟩⟩,⟨⟨Z262,Z3742,(R (R Z7723 u94 94) u108 108),Z262⟩,⟨Z1285,(R Z4904 u84 84),Z1285,Z1285⟩,⟨Z2231,(R Z5445 u102 102),Z2231,Z2231⟩,⟨(R u63 Z3024 63),Z6764,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,⟨Z1423,(R Z5060 u84 84),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5809 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3195,Z6978,Z3195,Z3195⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4284 u22 22) u86 86),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6067,Z2645,Z2645⟩,⟨(R u127 Z3298 127),(R (R Z7126 u74 74) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7330,(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z4742 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2010 104),(R (R Z5348 u22 22) u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6612 u108 108),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,Z7766,(R u15 Z309 15)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z4935 u84 84),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2301,Z5573,Z2301,Z2301⟩,⟨Z3071,Z6816,Z3071,Z3071⟩⟩,⟨⟨Z562,Z4080,Z562,Z562⟩,⟨Z1452,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z5834,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3225 u94 94),(R Z6996 u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z741 15),Z4320,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R Z5229 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6107 u74 74),Z2700,Z2700⟩,⟨Z3351,(R (R Z7184 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3644,Z7622,(R Z164 u36 36)⟩,⟨(R Z1153 u24 24),(R Z4783 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2102,(R (R Z5370 u22 22) u86 86),Z2102,Z2102⟩,⟨(R u113 Z2956 113),(R Z6683 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3843,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1376,Z4968,Z1376,Z1376⟩,⟨Z2344,Z5704,Z2344,Z2344⟩,⟨Z3101,Z6861,Z3101,Z3101⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4128 u22 22) u86 86),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1503,Z5134,Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z5870,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),Z7031,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4454,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5265 u84 84),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2755,(R (R Z6185 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3413,(R (R Z7225 u18 18) u82 82),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R (R Z7249 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4612 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R Z5309 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z6232 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R Z7695 u94 94),(R u65 Z232 65)⟩,⟨Z1236,(R Z4870 u102 102),Z1236,Z1236⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R Z5407 u22 22) u86 86),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3002,(R (R Z6751 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R Z5025 u102 102),Z1404,Z1404⟩,⟨(R u106 Z2380 106),Z5752,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3153 127),(R (R Z6915 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z679,(R (R Z4257 u22 22) u86 86),Z679,Z679⟩,⟨Z1629,Z5180,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6016,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),(R Z7098 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z7281 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z4696,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1948 u40 40),(R (R (R Z5331 u22 22) u86 86) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6563,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z3759,(R Z7732 u94 94),Z275⟩,⟨Z1289,(R Z4912 u102 102),Z1289,Z1289⟩,⟨(R Z2238 u108 108),Z5519,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3036 63),Z6780,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4044,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1430,(R Z5065 u84 84),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5813 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,(R Z6982 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4298 u22 22) u86 86),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R (R Z5200 u22 22) u84 84) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2665,Z6079,Z2665,Z2665⟩,⟨Z3317,(R Z7148 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7450,(R u65 Z127 65)⟩,⟨Z1065,(R (R Z4752 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z5352 u22 22) u86 86),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2912,Z6623,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),Z3810,Z7806,(R u79 Z328 79)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R Z4939 u22 22) u86 86),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2319,Z5600,Z2319,Z2319⟩,⟨Z3085,Z6821,Z3085,Z3085⟩⟩,⟨⟨Z579,Z4098,Z579,Z579⟩,⟨Z1470,(R (R Z5084 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2522 49),Z5854,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3229 u94 94),Z7001,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),Z4352,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R Z5236 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),(R Z6131 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3357,(R (R Z7189 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z178,Z3651,(R (R Z7638 u94 94) u108 108),Z178⟩,⟨(R u88 Z1159 88),(R (R Z4787 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2966,Z6703,Z2966,Z2966⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3858,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1383,Z4977,Z1383,Z1383⟩,⟨Z2350,(R Z5720 u102 102),Z2350,Z2350⟩,⟨Z3112,(R Z6889 u74 74),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z620 15),Z4160,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,Z5144,Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z5955,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z7036,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4464,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R (R Z5279 u84 84) u102 102),Z1871,Z1871⟩,⟨(R Z2776 u22 22),(R (R Z6196 u18 18) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3434,(R (R Z7229 u18 18) u82 82),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36365 ok36365)
