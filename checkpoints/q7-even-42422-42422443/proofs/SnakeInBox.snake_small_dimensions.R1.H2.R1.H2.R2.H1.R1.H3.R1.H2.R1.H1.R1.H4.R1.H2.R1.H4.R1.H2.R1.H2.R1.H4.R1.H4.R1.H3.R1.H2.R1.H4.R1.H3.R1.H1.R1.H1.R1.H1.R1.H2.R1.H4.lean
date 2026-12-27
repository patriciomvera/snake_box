import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 801722101559345172) (lf 57349)) (node (lf 1564815) (lf 1135014320561684532) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 7084387479601361141788) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161893) (lf 74772696784904) (lf 7584161893) (lf 7584161893))) (node (node (lf 40133852274697) (lf 3227975) (lf 91265371176998) (lf 40133852274697)) (node (lf 1941645) (lf 1008923977362178134) (lf 1941645) (lf 1941645)) (node (lf 59928551710789) (lf 8265105211006091182126) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 6376063036) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3309941) (lf 9002902918560800620594) (lf 11745222795)) (node (lf 101716973740181) (lf 819734305072136208) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 7896071256936496496698) (lf 118211661586583) (lf 118211661586583)) (node (lf 113038991888536552793096246) (lf 666607517547266056) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 48929945346069) (lf 117658683621400) (lf 1099005860212703292) (lf 48929945346069)) (node (lf 138001260109995) (lf 1080963973643681816) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922144) (lf 9298086864632337252424) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 9003056017858387312648) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3260709) (lf 9932603412) (lf 1335435)) (node (lf 15100813457) (lf 900827140340645946) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 7527172387765978988572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 122605479100436) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3539279) (lf 11140792358) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 131952335061104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 8264979113515059462196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 13288333382) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715081) (lf 3441021) (lf 9003056040948131495986) (lf 10805715081)) (node (lf 135802102669491) (lf 9298059812248247402512) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691792317210438467608) (lf 8265123232001670463546) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643749955258445950943320) (lf 8560054936911655288840) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361555) (lf 837759151358033948) (lf 134153572876356) (lf 10537361555)) (node (lf 68723839311901) (lf 105561169854488) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 8265105227498765598796) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 8560036924712169029644) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 7748542319452104507412) (lf 10000343173)) (node (lf 127005338427527) (lf 963877535526600768) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 8043744272225569259548) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 14966636582) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143932939) (lf 3539291) (lf 1044928579018129450) (lf 42333143932939)) (node (lf 11289920815357093109778) (lf 1008885487810838544) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 63228026216531) (lf 9298059832039456702516) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 1826904) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 878300893047848976) (lf 12348751928) (lf 12013756563)) (node (lf 66524279136309) (lf 900805692213133336) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101288653) (lf 8265060184905422045248) (lf 15101288653) (lf 15101288653)) (node (lf 16846315707) (lf 891787497708158984) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537050976269) (lf 107212853674012) (lf 9002956972751445442630) (lf 33537050976269)) (node (lf 11806492703664705601592) (lf 1135019264605519896) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 893029) (lf 8265123247394833252438) (lf 893029) (lf 893029)) (node (lf 17248821441) (lf 1044912086343712780) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 801731997163995174) (lf 10134560903)) (node (lf 7046897673) (lf 109964249989192) (lf 7046897673) (lf 7046897673)) (node (lf 99740291179273090748661770) (lf 7527136368864564609070) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484325) (lf 105015708975160) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472325) (lf 3211625) (lf 882803388063383602) (lf 13758472325)) (node (lf 31339638579221) (lf 7600842263873569800208) (lf 31339638579221) (lf 31339638579221)) (node (lf 14161584277) (lf 9298167918430513791028) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250566708) (lf 7231754255613330292744) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537312389) (lf 89620666875928) (lf 108857557303356) (lf 10537312389)) (node (lf 8120639513) (lf 95665565057048) (lf 8120639513) (lf 8120639513)) (node (lf 1679517) (lf 8855419045659984740416) (lf 1679517) (lf 1679517)) (node (lf 139105067245805) (lf 891787498916200456) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 95668451344430) (lf 16375513176) (lf 270351)) (node (lf 1613893) (lf 138546787581976) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 666607518017028104) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 909804096448970764) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 7748434233061047418900) (lf 155659)) (node (lf 2214830097) (lf 900827140072210486) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 8855274910680699322396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 1099000913752653832) (lf 8121032777) (lf 8121032777))) (node (node (lf 110510650499207) (lf 3424585) (lf 7453367402570055188518) (lf 110510650499207)) (node (lf 11142112669538808283150) (lf 1135024764781297750) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1495254455082893380) (lf 8855446057362144362542) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040714415) (lf 134155384815676) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3375481) (lf 8560199075189475590194) (lf 13892968591)) (node (lf 101167217918100) (lf 7379562399781945344016) (lf 101167217918100) (lf 101167217918100)) (node (lf 1108007568553853078) (lf 9298023806540972556346) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 747672308961034248) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 123158389325848) (lf 7748524331441874059332) (lf 48932092846101)) (node (lf 1126004372998078634) (lf 918836583665713176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 9298122893429356281928) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 7231790286609372577804) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 1098959680723976212) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1008908582051905594) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 900805695434719260) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 14966489108) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3293523) (lf 1044926379995103270) (lf 10403029131)) (node (lf 12953444497) (lf 138551552344184) (lf 12953444497) (lf 12953444497)) (node (lf 12322920488879339946054) (lf 7379562419573154644020) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 1044943978019749958) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3383707) (lf 101160975827000) (lf 5570207763)) (node (lf 100617327796375) (lf 8043744265628499492880) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 9298239979323086733370) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 113643749955258445145505848) (lf 97865662087176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550627475) (lf 918823944650850332) (lf 9002956971651933814852) (lf 12550627475)) (node (lf 11658900734477227950108) (lf 963880277192015896) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925283) (lf 1008918474770874444) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 7231925394598193938444) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 129752305074196) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1008913531800387648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514207752328) (lf 9298167905236374257692) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930637) (lf 1004410480452206634) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 8560172049193664806954) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 6420169578360718196752) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512451469747699730) (lf 8855355988668131672116) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 15838576735) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1044936275599753272) (lf 1220629)) (node (lf 3825655833) (lf 1080949679992307736) (lf 3825655833) (lf 3825655833)) (node (lf 2072795) (lf 7896134310629814681664) (lf 2072795) (lf 2072795)) (node (lf 9298289549712696230074) (lf 1044909887320457224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478020865789331144716) (lf 819750800632234030) (lf 13556711498) (lf 10478020865789331144716)) (node (lf 12953526433) (lf 113257751363608) (lf 12953526433) (lf 12953526433)) (node (lf 15906709733) (lf 9298167937122211463254) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 107761535320076) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 801731999043043366) (lf 13355835527)) (node (lf 1342130966965370923) (lf 981896882039767116) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 129206509478091) (lf 864786794020339758) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 12348809272) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 3309933) (lf 1044932977064640562) (lf 1140973579)) (node (lf 64325524299827) (lf 8855220860888101011472) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007189) (lf 7527109351664846848054) (lf 2007189) (lf 2007189)) (node (lf 16980549861) (lf 630578720528236552) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 107214061027352) (lf 945866977925742652) (lf 1237015)) (node (lf 105565532897460) (lf 900818886352863256) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 9298167925027583557696) (lf 794719) (lf 794719)) (node (lf 17249050869) (lf 8707773004689676255240) (lf 17249050869) (lf 17249050869))) (node (node (lf 86441664369572614215221262) (lf 837768497676632116) (lf 1098993765584666706) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 783712105122873372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 1004400582565707784) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 134149814779916) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 9002812830075578630164) (lf 1204357)) (node (lf 4362346521) (lf 1008913531129298998) (lf 4362346521) (lf 4362346521)) (node (lf 113812943986823) (lf 7527136358968959959068) (lf 113812943986823) (lf 113812943986823)) (node (lf 1080992019110461640) (lf 9396019212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900799099506311300) (lf 3293515) (lf 8707745999584586399782) (lf 900799099506311300)) (node (lf 11745452199) (lf 119859854639194) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 1135002771931463726) (lf 130305886871749) (lf 130305886871749)) (node (lf 70926084186217) (lf 13154115652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224988445433233416) (lf 3473785) (lf 127555295051826) (lf 1224988445433233416)) (node (lf 134152566751380) (lf 8043645186436697161744) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348761) (lf 7896125300132025040954) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440393785) (lf 8560036922513145774088) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84628054252200188107210772) (lf 13087211544) (lf 111063828348996) (lf 84628054252200188107210772)) (node (lf 35738222026805) (lf 1135009369000722456) (lf 35738222026805) (lf 35738222026805)) (node (lf 13060808272824844976194) (lf 1008916275747618888) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056415) (lf 666609716570521612) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3260715) (lf 882786896731209748) (lf 4630585349)) (node (lf 160535408967684) (lf 107214866939962) (lf 160535408967684) (lf 160535408967684)) (node (lf 57729259986953) (lf 8043699236229295472668) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1099000914557960212) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3490135) (lf 7231952432688632627242) (lf 13624270987)) (node (lf 1974465) (lf 819734300642705424) (lf 1974465) (lf 1974465)) (node (lf 113813078204559) (lf 8043645206227906461748) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 14966931530) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3506559) (lf 107764488110136) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 981863891657768976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 7896107289032050409536) (lf 14698569931) (lf 14698569931)) (node (lf 8389615675) (lf 7231952413996934955016) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 963859940924637212) (lf 9003056050843736145988) (lf 14698373275)) (node (lf 516151) (lf 109959216431128) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1135019264605880396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 101164465455116) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 6567806593440074252326) (lf 2617319431)) (node (lf 319497) (lf 107215269593152) (lf 319497) (lf 319497)) (node (lf 127556839309448) (lf 7084360467899201519662) (lf 127556839309448) (lf 127556839309448)) (node (lf 13429788191944845590604) (lf 122607492366386) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797112474236461060) (lf 3539297) (lf 127554758180906) (lf 9887797112474236461060)) (node (lf 133603213631667) (lf 7526974222785304559632) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 9298086853637220974644) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 115455096979538) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931263069331474) (lf 918841536031588368) (lf 13153894460) (lf 10182836931263069331474)) (node (lf 35737953542169) (lf 819750793317302296) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980336797) (lf 927847084408291392) (lf 16980336797) (lf 16980336797)) (node (lf 68727732019261) (lf 7453367386077380771848) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361549) (lf 878307492130979886) (lf 8707809069770579001418) (lf 10537361549)) (node (lf 565315) (lf 117655797940248) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 8707745985290935238668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7231952430489609371686) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 112163273244748) (lf 11745452171) (lf 11745452171)) (node (lf 129206509461643) (lf 900815591039369262) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 1099000916973879352) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3408241) (lf 107764085456946) (lf 3154239499)) (node (lf 4094107701) (lf 7379508356586416799760) (lf 4094107701) (lf 4094107701)) (node (lf 48934106587207) (lf 918834387595395126) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980596) (lf 6272559592575707807752) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 105564055535640) (lf 720956) (lf 5838921751)) (node (lf 1531963) (lf 1008905279020367896) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 7600977402648716738632) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 129751499767816) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 918841538447507508) (lf 1564833) (lf 1564833)) (node (lf 13490495621) (lf 7527082315773431414812) (lf 13490495621) (lf 13490495621)) (node (lf 16577781927) (lf 882810539452432392) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 6567788569145960087572) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8560117993903508357140) (lf 1204359)) (node (lf 6510092321) (lf 1135007172595253302) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 8265006121918684200988) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582792) (lf 1099000914021089292) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1138699) (lf 3359055) (lf 7748542329347709157414) (lf 1138699)) (node (lf 16040452263) (lf 123156242038880) (lf 16040452263) (lf 16040452263)) (node (lf 15906480325) (lf 819754096281436212) (lf 15906480325) (lf 15906480325)) (node (lf 1657395039200723052) (lf 1004418178778546244) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956877) (lf 3219847) (lf 8560235103986494619698) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 9298023783451228373008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 9298077849736501100602) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528306077785) (lf 7231889363602151653384) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269787) (lf 810737553593761820) (lf 115461874925636) (lf 1269787)) (node (lf 68723570860085) (lf 963875879145439256) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 1135017065582624840) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 747674507984289804) (lf 2023615) (lf 2023615)))) (node (node (node (lf 172037) (lf 3440943) (lf 7453376399873705295892) (lf 172037)) (node (lf 56628003266567) (lf 918841539252813888) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745161) (lf 9298077833243826683932) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 122606687060006) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 9002839863767970807850) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 918813493921251344) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 9298023803242437673012) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 14093639762) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 107212047581200) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 1515577) (lf 783712100156669976) (lf 1515577) (lf 1515577)) (node (lf 14698504347) (lf 9298059838636526469184) (lf 14698504347) (lf 14698504347)) (node (lf 16980599019) (lf 8560117987306438590472) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025421) (lf 1008913529384468508) (lf 127556637229126) (lf 33537051025421)) (node (lf 1564855) (lf 981896874993221656) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 9298122896727891165262) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 882782497342455820) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3244349) (lf 93469628776486) (lf 4764917767)) (node (lf 7046750217) (lf 981894683016511560) (lf 7046750217) (lf 7046750217)) (node (lf 58829979623499) (lf 9297969756748374245422) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 1004418177570586674) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940485) (lf 3260771) (lf 7231952437086679138354) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 6641611572038928285712) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728709) (lf 8855419039062914973748) (lf 1728709) (lf 1728709)) (node (lf 13724936103172250681444) (lf 134155384815704) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516339626131) (lf 1080953530431176720) (lf 1062957271447273532) (lf 99516339626131)) (node (lf 66524279119897) (lf 927837185984806936) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980385997) (lf 8855401031261475225664) (lf 16980385997) (lf 16980385997)) (node (lf 114852675792889672658419772) (lf 8707745983091911983112) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312397) (lf 981880387217866798) (lf 14093582418) (lf 10537312397)) (node (lf 1614019) (lf 123153356161048) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 122609640030271) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 8707754992490189996044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 9002839861568947552294) (lf 40133315338247)) (node (lf 15771984011) (lf 1008919579315667022) (lf 15771984011) (lf 15771984011)) (node (lf 8634004080183119200394) (lf 918829989548884014) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 122609103093820) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3506545) (lf 8707746006181656166450) (lf 5301985295)) (node (lf 4094074901) (lf 8855247882485865283600) (lf 4094074901) (lf 4094074901)) (node (lf 48934106488855) (lf 1135007169977974838) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 112161125400600) (lf 127550328864828) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 864791188308672536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8855355999663247949896) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 1044909887320686600) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 1008905283517022260) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 8855247889082935050268) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 12818907144) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 747678907909849108) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 7231925398996240449556) (lf 90117)) (node (lf 8191210140627507527822) (lf 837769597188259894) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 7379535384781250838556) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642313) (lf 122604674023432) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 4899086345) (lf 3260743) (lf 1044926379994873894) (lf 4899086345)) (node (lf 15839084684) (lf 1080981571400237142) (lf 15839084684) (lf 15839084684)) (node (lf 42336231399437) (lf 963865985822670894) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 14965997628) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3342709) (lf 111062620389426) (lf 13892706443)) (node (lf 134702591025331) (lf 7084387473004291375120) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951430) (lf 8265006138411358617658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 8559955857719852957704) (lf 16577880279) (lf 16577880279))) (node (node (lf 48930482233365) (lf 117660831105048) (lf 1099008059235991612) (lf 48930482233365)) (node (lf 138001260109979) (lf 100063611633688) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450662432) (lf 8265105225299742343240) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 6124985642184786214924) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3309861) (lf 81369766526996) (lf 1597579)) (node (lf 15101075617) (lf 918836589504331834) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 7896107269240841109532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960523) (lf 1004410478975811604) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885804043) (lf 3162451) (lf 127554489745446) (lf 2885804043)) (node (lf 1581231) (lf 131954482544752) (lf 1581231) (lf 1581231)) (node (lf 1695823) (lf 8855274923874838855732) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 14966898758) (lf 16175194345) (lf 16175194345))) (node (node (lf 720655664502898824) (lf 3506557) (lf 882806686598266936) (lf 720655664502898824)) (node (lf 101717107859607) (lf 7896125277042280857616) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601495359512) (lf 1008908579166224442) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 113643749955258445950943288) (lf 8707628889501600137224) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361547) (lf 864780749122306076) (lf 945863679793578052) (lf 10537361547)) (node (lf 68723570810909) (lf 1135012667535654936) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 8855401037858544992332) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 9002758782482003574796) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3227955) (lf 909808494495481876) (lf 13221568645)) (node (lf 127005875298439) (lf 981890282822516800) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 8265105201110486532124) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1004418176765280294) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944059559941) (lf 3318163) (lf 1062942977796046890) (lf 15944059559941)) (node (lf 102816619602099) (lf 1080943082922508304) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 7600977391653600460852) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 15570821224) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 127555697705016) (lf 14161240211)) (node (lf 4362543159) (lf 918820090991050776) (lf 4362543159) (lf 4362543159)) (node (lf 16980386011) (lf 8855355995265201438784) (lf 16980386011) (lf 16980386011)) (node (lf 16846250203) (lf 909801896486076424) (lf 16846250203) (lf 16846250203))) (node (node (lf 10477894764999764770828) (lf 1134996726765027356) (lf 1062958370959065158) (lf 10477894764999764770828)) (node (lf 96718788228421268288241696) (lf 963883575726948376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 981902374564741206) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 1098955282677465100) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 7231925408891845099558) (lf 11208302727)) (node (lf 1333122668064718856) (lf 1135017070347386952) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 99740291233316286277107722) (lf 7896071250339426730030) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906676941) (lf 122607895019576) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758603405) (lf 3178861) (lf 909824986230259762) (lf 13758603405)) (node (lf 64325255864371) (lf 7895990169053459496976) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400341) (lf 1080962874669400116) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 7305541231908302716936) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147990677) (lf 107212852920344) (lf 1044943972181000252) (lf 12147990677)) (node (lf 106115288719541) (lf 1135002771930857496) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072733) (lf 981890279936835648) (lf 2072733) (lf 2072733)) (node (lf 16980599029) (lf 8707754990291166740488) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 95665565229102) (lf 129757942218856) (lf 221207)) (node (lf 11953940561512800755778) (lf 6641611578635998052380) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 9395961868) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490077) (lf 801722103438393364) (lf 9518817189505810874372)) (node (lf 4362346525) (lf 918841538581725238) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 837755300651417628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820872) (lf 666609717040283660) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 110510650499205) (lf 3539273) (lf 107763280150566) (lf 110510650499205)) (node (lf 11142328850567594852390) (lf 1135024766928781398) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1495254455082893324) (lf 1008901982096457774) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8855513644349823500462) (lf 891820491177246788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 9002920932959310135346) (lf 7600842263877932630150)) (node (lf 134152768102578) (lf 7527136352371890192400) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 7527172404258653405242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 7231871349203642138632) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 131952334995480) (lf 891820484265033796) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 963872580610506776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942181) (lf 8855419050058031251528) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 7305577262904345001996) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3506473) (lf 7305793440084505690132) (lf 1089541)) (node (lf 1466531) (lf 1008913531397734458) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 9298059818845317169180) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 945837291984273428) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3342675) (lf 8707908129171172032550) (lf 11476770955)) (node (lf 16174817455) (lf 702640708586242064) (lf 16174817455) (lf 16174817455)) (node (lf 12322920488879339945998) (lf 7527136372163099492404) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153054011731837160) (lf 1044943972181205062) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422740499) (lf 3408255) (lf 1044936275599523896) (lf 3422740499)) (node (lf 135801968418983) (lf 8265105194513416765456) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844703002650) (lf 1135009369001230394) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 113643749955257345633878072) (lf 801715506368626696) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698111123) (lf 918820090991370268) (lf 1044942872669519940) (lf 14698111123)) (node (lf 11658900736126696718364) (lf 981894675969933336) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1990851) (lf 9298167931624653324364) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 97865930522636) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3424567) (lf 134150351650836) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 1080969474624847936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 1080949680529866780) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314408036) (lf 11409285162) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 111062083518506) (lf 9887797105876965343236)) (node (lf 133603213615283) (lf 6641530507245635469328) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668770955282) (lf 918833288083767348) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 15839518828) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 1098979471933505592) (lf 15944596496403)) (node (lf 8120639543) (lf 85769960259608) (lf 8120639543) (lf 8120639543)) (node (lf 1794205) (lf 8043708263219759530048) (lf 1794205) (lf 1794205)) (node (lf 2072701) (lf 1062924286098374664) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799912972) (lf 878301994572759086) (lf 127556905664586) (lf 10478020867438799912972)) (node (lf 17248559289) (lf 1135020364117164056) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 1080981566367072342) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 7748515293456293724172) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 8707664934791293583398) (lf 11208417415)) (node (lf 1342130966160039946) (lf 1008918477656555596) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 113813212455051) (lf 7527172397661583638574) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211051) (lf 14966784056) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3342701) (lf 1062947375842558002) (lf 1140973575)) (node (lf 3557187605) (lf 783705508053106704) (lf 3557187605) (lf 3557187605)) (node (lf 16443285653) (lf 7527136373262611120182) (lf 16443285653) (lf 16443285653)) (node (lf 139104664461493) (lf 8559919828922833928200) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 107214463729688) (lf 111056580591676) (lf 3691192343)) (node (lf 12416630964) (lf 918833285130780696) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 1080969471739166784) (lf 778331) (lf 778331)) (node (lf 17249050861) (lf 115457848393736) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319067) (lf 878304193998700596) (lf 1099005860212703320) (lf 1319067)) (node (lf 11953940561512599404548) (lf 6862999529118679597084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 860288693024784392) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 8707809035685718540300) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 828743699323617300) (lf 1335429)) (node (lf 6509830169) (lf 1080963977066709046) (lf 6509830169) (lf 6509830169)) (node (lf 127008023060679) (lf 7600923335263932383260) (lf 127008023060679) (lf 127008023060679)) (node (lf 131957033582820) (lf 14966423564) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 109960357789828) (lf 3342667) (lf 9002893904764476096550) (lf 109960357789828)) (node (lf 11745452175) (lf 1135026963804553306) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 7084369478396991160372) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242088) (lf 14966882372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784716) (lf 3506553) (lf 129754318340146) (lf 1224996691971784716)) (node (lf 134152768102548) (lf 8265006115321614434320) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526426882121) (lf 8265060181606887161914) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440164409) (lf 8707610875103090622472) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 84628054252196339615170568) (lf 138549404860440) (lf 7748542345840383574084) (lf 84628054252196339615170568)) (node (lf 35738222026781) (lf 900825483422728216) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 9298167929425630068808) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 6272640659568023879692) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 1368103) (lf 1135009371618508858) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 8265060165114212745244) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 801731999512805414) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3211609) (lf 7305739408983605051434) (lf 11476885643)) (node (lf 1974417) (lf 837748699420622864) (lf 1974417) (lf 1974417)) (node (lf 131405532684431) (lf 8265006135112823734324) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896979) (lf 1004418179181199434) (lf 7986896979) (lf 7986896979))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 7748515317645549535288) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 1008885489422041104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119123) (lf 8265042170506912530496) (lf 16846119123) (lf 16846119123)) (node (lf 8255332443) (lf 101164197019656) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 8707773038774536716358) (lf 8043618171440365453450)) (node (lf 516143) (lf 1135017065582231576) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 8043744299713359953998) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 828739303156154380) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 765703200144965670) (lf 4764803079)) (node (lf 860199) (lf 1135012670153392192) (lf 860199) (lf 860199)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358860) (lf 1004410480989077554) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731940491) (lf 3162467) (lf 129753781469226) (lf 9731940491)) (node (lf 6863008549520194945170) (lf 7895909104260166680592) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 8265105214304626065460) (lf 14698569875) (lf 14698569875)) (node (lf 68727329415221) (lf 122609640079442) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10182836929063844724740) (lf 963877532305375248) (lf 945863679390810172) (lf 10182836929063844724740)) (node (lf 66524816023605) (lf 864786790262095896) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843405) (lf 9298086860234290741312) (lf 1843405) (lf 1843405)) (node (lf 70926889558077) (lf 107761266884616) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 88521223348365) (lf 918829992434565166) (lf 9002956974950468698186) (lf 88521223348365)) (node (lf 581699) (lf 1135024762163740696) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1135030259722158176) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 9002893890470824935436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3195205) (lf 101166210285606) (lf 1122313)) (node (lf 15772016811) (lf 1135019267223158860) (lf 15772016811) (lf 15772016811)) (node (lf 129207314768011) (lf 7600977388355065577518) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960495) (lf 122608700391484) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723147) (lf 3441009) (lf 7748515314347014651954) (lf 5301723147)) (node (lf 3825639445) (lf 7527082309176361648144) (lf 3825639445) (lf 3825639445)) (node (lf 65426915254355) (lf 8265105215404137693238) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 105557613084696) (lf 15570108476) (lf 12282159251)) (node (lf 33539064487979) (lf 1080962874132037656) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 7896125307828606435400) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 134149546344456) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 927848737702264884) (lf 1269911) (lf 1269911)) (node (lf 13758931077) (lf 7600869292068403839004) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 1004410478170505224) (lf 15503777959) (lf 15503777959)) (node (lf 3391763) (lf 6789149498030877360148) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 8707691946493453205524) (lf 1335431)) (node (lf 10805813393) (lf 1135014320695902262) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 8855301932278463594524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131957033566408) (lf 1004393986301149204) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1006739467) (lf 3408207) (lf 8707773021182350671910) (lf 1006739467)) (node (lf 16040452239) (lf 123158389522528) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 7084387492795500675124) (lf 13758931085) (lf 13758931085)) (node (lf 1657395039200723048) (lf 122608700555332) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 3375485) (lf 9002956961756329164850) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 7527172381168909221904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287234073) (lf 8265069188806141919290) (lf 53332287234073) (lf 53332287234073)) (node (lf 66528306077753) (lf 7305676339897124077576) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 878300893853155356) (lf 13154058308) (lf 3959660571)) (node (lf 68723570860061) (lf 981890277923356696) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 7896134317226884448332) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 7231871351402665394188) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 108861583835156) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 927847087293972544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532535098123534344) (lf 7896134290838605381660) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9224444023324234301610) (lf 1004410480183771174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3440987) (lf 882798990016872490) (lf 1155085)) (node (lf 63225878470707) (lf 927820693310210064) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998018190) (lf 7527172400960118521908) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 14966997074) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 108863999754296) (lf 14161191059)) (node (lf 35737953558581) (lf 810733698323546136) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 7600977398250670227520) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 8707691939896383438856) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 1080953531236483100) (lf 129755660517446) (lf 18143888187405)) (node (lf 1564847) (lf 1008918473160097816) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 981897976518230094) (lf 860261) (lf 860261)) (node (lf 17249050817) (lf 891789696731414540) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 8560054953404329705510) (lf 4765048839)) (node (lf 466953) (lf 1008916280780783688) (lf 466953) (lf 466953)) (node (lf 58829979639883) (lf 8264961095818015064110) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 122607492595762) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 3309923) (lf 101167015591986) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 6715398548333900709904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007251) (lf 981883682867068980) (lf 2007251) (lf 2007251)) (node (lf 13724936103172250681396) (lf 5460866824533992112136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312403) (lf 89619862323216) (lf 1098986069003108412) (lf 10537312403)) (node (lf 4362543129) (lf 963865983540641816) (lf 4362543129) (lf 4362543129)) (node (lf 15101173917) (lf 963875881427320896) (lf 15101173917) (lf 15101173917)) (node (lf 14020102025499227619388) (lf 9002893888271801679880) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 720662262378037388) (lf 1008901984982138926) (lf 127557442535506) (lf 720662262378037388)) (node (lf 1630403) (lf 1135030259721961496) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 14965997631) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 9002902897670079692812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 882796790993616934) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 113262784872526) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 9298077843139431333934) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 778300) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3539313) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 7852236853) (lf 810727105817378832) (lf 7852236853) (lf 7852236853)) (node (lf 47834326425623) (lf 7379562422871689527354) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 112155286855704) (lf 129749620555836) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 918834384642424856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922200) (lf 918844283200045128) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 1007679) (lf 1062924286098604040) (lf 1007679) (lf 1007679))) (node (node (lf 1237135) (lf 1008913530995081268) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 810733702887145500) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 9127583752) (lf 7584161895) (lf 7584161895)) (node (lf 3293461) (lf 8707610881700160389140) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 7305712375291212873748) (lf 155653)) (node (lf 1318945) (lf 864791194952532022) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 7527109337371195686940) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121098345) (lf 1044940126038065160) (lf 8121098345) (lf 8121098345))) (node (node (lf 4899151881) (lf 3293511) (lf 1062940778772791334) (lf 4899151881)) (node (lf 1433647) (lf 117658683899990) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 8265123225404600696878) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 127556167467068) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3252619) (lf 7748542335944778924082) (lf 11745222791)) (node (lf 134702322573461) (lf 7527109330774125920272) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 8855301948771138011194) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 8707529810309797806088) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 119859854393368) (lf 7453376426261984362564) (lf 31337759285257)) (node (lf 138001260044443) (lf 1135007169977434136) (lf 138001260044443) (lf 138001260044443)) (node (lf 140752589668512) (lf 8855401035659521736776) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105591) (lf 6567707499954620760076) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1044916484390223892) (lf 1335443)) (node (lf 1008911880453062800) (lf 963877535123947578) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1646665) (lf 8265042150715703230492) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 1004411578487455764) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033517067) (lf 3195219) (lf 129753513033766) (lf 5033517067)) (node (lf 1433745) (lf 1135039058432458864) (lf 1433745) (lf 1433745)) (node (lf 61028197556295) (lf 837768494790950964) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177961) (lf 1004418178912763974) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 3539325) (lf 909828284765143096) (lf 1204243)) (node (lf 135802102669479) (lf 8265060158517142978576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9298167921729048674362) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 6789203534629336137736) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643867) (lf 878307490923020316) (lf 8560235113882099269700) (lf 12550643867)) (node (lf 11658630518499585720348) (lf 918844280247222296) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990891) (lf 963882478497087564) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 6789167508031340363788) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 9932832788) (lf 10000375941)) (node (lf 819750800901554310) (lf 981891934036115520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 8265123215508996046876) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930661) (lf 122606687289382) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42332338626565) (lf 3375457) (lf 107763548586026) (lf 42332338626565)) (node (lf 100617462112403) (lf 79172890460176) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668972421186) (lf 7896125296833490157620) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880243) (lf 15570108511) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 129754720993336) (lf 14161436819)) (node (lf 35737953558553) (lf 927827290380009496) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101288605) (lf 918839885153534016) (lf 15101288605) (lf 15101288605)) (node (lf 16846250171) (lf 9127297032) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478020867438799962132) (lf 810743601377476654) (lf 8707908146763358076998) (lf 10478020867438799962132)) (node (lf 11806492703664705601568) (lf 981897974504865816) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 958565) (lf 8855446079352376918102) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 7453286337776762372134) (lf 13355786375)) (node (lf 1400875) (lf 927853686511222860) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 8265006131814288850990) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484301) (lf 1004411580903374904) (lf 16980484301) (lf 16980484301))) (node (node (lf 7526974222789667537028) (lf 3244397) (lf 11945869362) (lf 7526974222789667537028)) (node (lf 4094074931) (lf 8043564121643404345360) (lf 4094074931) (lf 4094074931)) (node (lf 2007237) (lf 9298239976024551850036) (lf 2007237) (lf 2007237)) (node (lf 139104664576181) (lf 7453115184498247565320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 95668450738200) (lf 1098987168514752572) (lf 12147925125)) (node (lf 105565532897460) (lf 819754091852234776) (lf 105565532897460) (lf 105565532897460)) (node (lf 1135030266031079580) (lf 8855446067257749012544) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16980599021) (lf 111059801817096) (lf 16980599021) (lf 16980599021))) (node (node (lf 221199) (lf 107214061633582) (lf 134155988795496) (lf 221199)) (node (lf 11953832472922519257092) (lf 7527055294175667142684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577798375) (lf 1004393985495842824) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 127552744914956) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 8560090972305744085012) (lf 1106053)) (node (lf 6509830173) (lf 981884785264377910) (lf 6509830173) (lf 6509830173)) (node (lf 118211393167559) (lf 9297996768450533867548) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 76972189777932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79174032212100) (lf 3162443) (lf 882796792335859750) (lf 79174032212100)) (node (lf 11142328850567594852366) (lf 1008926176385433690) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1495254455082844172) (lf 9298167915131978907694) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1974385) (lf 1004411581708681284) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3424633) (lf 115460666966066) (lf 1187857)) (node (lf 1098979476296319124) (lf 7600923328666862616592) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 9298059835337991585850) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 91268592222216) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84626873552489231146975240) (lf 131954482479128) (lf 8707755023276515573828) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 1008908577555300376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 9298140907827865796680) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 107762072190996) (lf 1409359877)) (node (lf 434181) (lf 1080966176089964602) (lf 434181) (lf 434181)) (node (lf 57730333745223) (lf 7600977378459460927516) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 1004418175557320724) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3359063) (lf 9003056034351061729318) (lf 13624254603)) (node (lf 16174669969) (lf 783705503086870544) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339913230) (lf 7600923348458071916596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 1099000917913403462) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 3441023) (lf 1098979471933276216) (lf 5570224147)) (node (lf 135801968320663) (lf 963849493148254224) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844702937114) (lf 7527172407557188288576) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056315) (lf 8560090965708674318344) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 918841536836894748) (lf 1062957271447437380) (lf 12550627467)) (node (lf 532543) (lf 1008916274136809496) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1080976068808933452) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 7231952416195958210572) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3506487) (lf 945837291514511380) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1080971125838446656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 9298239962830412316700) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749317144652) (lf 1044940128319766570) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474236461066) (lf 3490145) (lf 9002920928561263624234) (lf 9887797112474236461066)) (node (lf 133602810945683) (lf 6862891436130552741904) (lf 133602810945683) (lf 133602810945683)) (node (lf 14698602707) (lf 9298077846437966217268) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 16375513183) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 900827137522073616) (lf 9003056044246666379320) (lf 29139004497941)) (node (lf 66524279136281) (lf 1134992876326060056) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980336845) (lf 8265069192104676802624) (lf 16980336845) (lf 16980336845)) (node (lf 68727732084845) (lf 1098953083654209544) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 837765199141748782) (lf 129755928952906) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 1008923970718318616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 1135024762164019286) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 882782498684698636) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 9002812839971183280166) (lf 13355901063)) (node (lf 1342130966965346314) (lf 1008918479804039244) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 120410282221707) (lf 8265042160611307880494) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211047) (lf 1044940129259290680) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3285391) (lf 1098976173398392882) (lf 3154255887)) (node (lf 7852171315) (lf 9297942718657935556624) (lf 7852171315) (lf 7852171315)) (node (lf 134154513055892) (lf 864791192066850870) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549813) (lf 8707493781512778776584) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 107214597963800) (lf 1044946171204288572) (lf 5838675991)) (node (lf 12886417590) (lf 927840484519739416) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 9298239982621621616704) (lf 778327) (lf 778327)) (node (lf 16980549869) (lf 9127526408) (lf 16980549869) (lf 16980549869))) (node (node (lf 1319063) (lf 878307492533633076) (lf 1319063) (lf 1319063)) (node (lf 13758963909) (lf 7084360458003596869660) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 105012487749640) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 9002956940865608237068) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 101165002326036) (lf 1597573)) (node (lf 4362346513) (lf 1080971125167358006) (lf 4362346513) (lf 4362346513)) (node (lf 118210990497927) (lf 7896071240443822080028) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 945832893937762316) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109960827576454) (lf 3391821) (lf 108862791794726) (lf 109960827576454)) (node (lf 16040452267) (lf 1080987066810892384) (lf 16040452267) (lf 16040452267)) (node (lf 15906480331) (lf 8264961099116549947444) (lf 15906480331) (lf 15906480331)) (node (lf 13577380161132323242088) (lf 945863679390810175) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 3539321) (lf 134152364916786) (lf 1224996691971784712)) (node (lf 1499191) (lf 8855301925681393827856) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 8855355991966666555450) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926621122649) (lf 9002758780282980319240) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 84628054252200188107210760) (lf 138551552344088) (lf 909834882774548548) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 918839882200645656) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 1080973869785677896) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 6567788564747913576460) (lf 2023663) (lf 2023663)))) (node (node (node (lf 106501) (lf 3326251) (lf 8707745989688981749780) (lf 106501)) (node (lf 3691372583) (lf 900827140743299136) (lf 3691372583) (lf 3691372583)) (node (lf 48933166948361) (lf 8855355975473992138780) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 1004400584578973734) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3277145) (lf 101166478721066) (lf 13624369291)) (node (lf 131954281660560) (lf 864770297587499024) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 8855301945472603127860) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332435) (lf 1044946177043005514) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 105564055560256) (lf 882806687940509752) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1080943083460100112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 8855337980866691924032) (lf 14698569883) (lf 14698569883)) (node (lf 8255135803) (lf 7748461248061741924360) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 981874339434151964) (lf 9002920943954426413126) (lf 1286173)) (node (lf 1581247) (lf 927853678659469336) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 8265105228598277226574) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 8560117989505461846028) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 7231889380094826070054) (lf 2617368583)) (node (lf 3825524745) (lf 1135014321366990912) (lf 3825524745) (lf 3825524745)) (node (lf 50033081294923) (lf 8264952088618760306734) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177963) (lf 1004411580500721714) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 3195235) (lf 134151828045866) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 702640714760290320) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 8855401024664405458996) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 1098993765584617535) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182836931262867980292) (lf 1008895936393117712) (lf 107758045659196) (lf 10182836931262867980292)) (node (lf 3825639449) (lf 900815587817930776) (lf 3825639449) (lf 3825639449)) (node (lf 2072801) (lf 8043744292016778559552) (lf 2072801) (lf 2072801)) (node (lf 68727329366077) (lf 882780299661443080) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813397) (lf 918841538044854318) (lf 1062960569982320714) (lf 10805813397)) (node (lf 614467) (lf 119854821228568) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 1135039055815180400) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 828753596807315494) (lf 13745036271623)) (node (lf 12550758539) (lf 1135019269370642508) (lf 12550758539) (lf 12550758539)) (node (lf 8634058124478226456770) (lf 8265060175009817395246) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 108856349286460) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239495) (lf 3457393) (lf 882803389405626418) (lf 3154239495)) (node (lf 7852204085) (lf 8043591143241168617488) (lf 7852204085) (lf 7852204085)) (node (lf 48934106587159) (lf 1008906380142968886) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147507) (lf 6789068426640514777096) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 107215269134360) (lf 15838576700) (lf 14429642899)) (node (lf 67624059232307) (lf 98964099989528) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827031) (lf 8043699260418551283784) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 945830694444744712) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 963877534721294388) (lf 1269903) (lf 1269903)) (node (lf 15369543813) (lf 7896017197248293535772) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 891817738707189768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 7231871355800711905300) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 882786895388966932) (lf 1597575)) (node (lf 12953329821) (lf 864793393975787578) (lf 12953329821) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 864776898415689756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227))) (node (node (lf 1812045835) (lf 3457359) (lf 9002920926362240368678) (lf 1812045835)) (node (lf 96218744414351) (lf 1135030262339436640) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 7379535397975390371892) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200706664) (lf 1044942878508122180) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731940489) (lf 3391869) (lf 1044932977064869938) (lf 9731940489)) (node (lf 101717107957927) (lf 8855337954478412857360) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 9298086856935755857978) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528305946681) (lf 93467615510536) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 127556503011396) (lf 6107144219)) (node (lf 35738221977629) (lf 1008911876090232856) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 8265069198701746569292) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 7453232280287582666764) (lf 1958079) (lf 1958079)))) (node (node (node (lf 565253) (lf 3506479) (lf 891794095985967124) (lf 565253)) (node (lf 100617059360903) (lf 927848738507571264) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098123517960) (lf 8265069172313467502620) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941613) (lf 1004411579695415334) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 3473755) (lf 909820588183748650) (lf 15944059559947)) (node (lf 11289920815357227335731) (lf 963849490866044944) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8781650092016033906830) (lf 8265042163909842763828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1564760) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 111063023042616) (lf 12013723795)) (node (lf 3825655861) (lf 837755296490422296) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 7896125303430559924288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 9002839845076273135624) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477269) (lf 1080971123422527516) (lf 134153707094086) (lf 33537319477269)) (node (lf 1581121) (lf 1080976068271767576) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1008919574282502222) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 9395732492) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79187223900077411688054791) (lf 3309885) (lf 8707628905994274553894) (lf 79187223900077411688054791)) (node (lf 860217) (lf 1080973869248479299) (lf 860217) (lf 860217)) (node (lf 50033081278475) (lf 7527109347266800336942) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980517101) (lf 1044940128856637490) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 3342691) (lf 8560118010396182773810) (lf 13758505101)) (node (lf 1482805) (lf 7379481334988652527632) (lf 1482805) (lf 1482805)) (node (lf 1728661) (lf 8855446060660679245876) (lf 1728661) (lf 1728661)) (node (lf 13724918087124272316468) (lf 6124949611188743929864) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12147925139) (lf 107212048367632) (lf 909835981346619452) (lf 12147925139)) (node (lf 8120705081) (lf 1008901980485435416) (lf 8120705081) (lf 8120705081)) (node (lf 16980385949) (lf 9298122889031309770816) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227553852) (lf 108860778528776) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270363) (lf 1008913530592428078) (lf 15570108504) (lf 270363)) (node (lf 1663171) (lf 131949449314328) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 666607515869544456) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 111060070252556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1140924421) (lf 3162439) (lf 909818389160493094) (lf 1140924421)) (node (lf 1400973) (lf 981902379597906006) (lf 1400973) (lf 1400973)) (node (lf 8634058124478159274122) (lf 8265069182209072152622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 115455096930364) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3178869) (lf 108863597101106) (lf 9731956871)) (node (lf 64325524299797) (lf 9297969740255699828752) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 7527136375461634375738) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 7453151213295266594824) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 112163272884248) (lf 134148203937852) (lf 963870385950048390)) (node (lf 94905178124557991190806554) (lf 963870381587218456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401457315872) (lf 9298077857433082495048) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 974959) (lf 1098953083654438920) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 1080962877555081268) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 9297969746852769595420) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 945830694914506760) (lf 8121032807) (lf 8121032807)) (node (lf 3326229) (lf 6567806583544469602324) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155655) (lf 3391773) (lf 97866467393556) (lf 155655)) (node (lf 2214830105) (lf 878307492667850806) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 8264979100320919928860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161865) (lf 1044909887320743944) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 1098969576328626214) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 117660831383638) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 981880384332185646) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 134148203733052) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3277175) (lf 909824987169898546) (lf 13892706439)) (node (lf 134702591025301) (lf 9297996761853464100880) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 864793391090106426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 6789149491433807593480) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 123156241842200) (lf 108864805060676) (lf 48929945329673)) (node (lf 855786745484361882) (lf 864793387331960856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 963880279473832008) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 6789068428839538032652) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1062930883168141332) (lf 1597587)) (node (lf 1368227) (lf 981886984287633466) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 8855337961075482624028) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 9932890132) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3277139) (lf 134151559610406) (lf 9597722763)) (node (lf 1974447) (lf 1135039060579942512) (lf 1974447) (lf 1974447)) (node (lf 43435743043599) (lf 9297996781644673400884) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952557) (lf 122608834773062) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422724115) (lf 3359103) (lf 12348522552) (lf 3422724115)) (node (lf 135802102669463) (lf 918813496874467344) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 1080966173204283450) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 7231925392399170682888) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698127515) (lf 900827138327379996) (lf 8707809066472044118084) (lf 14698127515)) (node (lf 11658900736126696767540) (lf 927851479636181016) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925315) (lf 8855446073854818779212) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 801717703512834060) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 127553281785876) (lf 13221601413)) (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127556839325892) (lf 1008892086491807772) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722662989) (lf 1099000915765919782) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143965709) (lf 3408225) (lf 882798991359115306) (lf 42333143965709)) (node (lf 133602945179827) (lf 1134986279256260624) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470404365078690807826) (lf 8265060178308352278580) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315731) (lf 15571083368) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 134152767569976) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 1008892084880637976) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794253) (lf 9298077853035035983936) (lf 1794253) (lf 1794253)) (node (lf 16846119099) (lf 74772696760328) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478020867438799962124) (lf 878300895061114926) (lf 9003056051943247773766) (lf 10478020867438799962124)) (node (lf 11806492703664705568800) (lf 1008919572671741976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827461) (lf 1008923972329013334) (lf 827461) (lf 827461)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 97867675353126) (lf 11208351879)) (node (lf 32438747488267) (lf 963882483530252364) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410416455883) (lf 8855301942174068244526) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298240007368016167116) (lf 12819300408) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 3260781) (lf 97862440943666) (lf 1171471)) (node (lf 33538661834773) (lf 8264925050528321617936) (lf 33538661834773) (lf 33538661834773)) (node (lf 1613973) (lf 1135006070466347060) (lf 1613973) (lf 1613973)) (node (lf 16443662517) (lf 76974940848136) (lf 16443662517) (lf 16443662517))) (node (node (lf 810733704834072708) (lf 95662008287256) (lf 13556596796) (lf 810733704834072708)) (node (lf 105565532897460) (lf 864790088797028376) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1008911877701107776) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 909801897425715208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 1135002774548742190) (lf 134156257230956) (lf 188431)) (node (lf 97926681079912863791333380) (lf 8264925057125391384604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 860285394489851912) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 129751768203276) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 8707664924895688933396) (lf 1138821)) (node (lf 2214797329) (lf 1008906383028650038) (lf 2214797329) (lf 2214797329)) (node (lf 127007486189767) (lf 7379562406379015110684) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388489) (lf 122604942229516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 900799099506311300) (lf 3244363) (lf 8560172046994641551398) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980293) (lf 1080959576134516782) (lf 13758980293) (lf 13758980293)) (node (lf 62129856946281) (lf 1004413780731969604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 3449251) (lf 11946098738) (lf 10035172900632860393480)) (node (lf 1098979476296319124) (lf 7896071233846752313360) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769431) (lf 7600977394952135344186) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393817) (lf 747672310840082440) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054144109948558278664) (lf 10939727896) (lf 9002902928456405270596) (lf 84628054144109948558278664)) (node (lf 9224227823600260169882) (lf 102262634922008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 8855446071655795523656) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 7748299120674179547148) (lf 2056431) (lf 2056431)))) (node (node (node (lf 73733) (lf 3244331) (lf 7748515297854340235284) (lf 73733)) (node (lf 827445) (lf 102265521111098) (lf 827445) (lf 827445)) (node (lf 48933166964745) (lf 7896125283639350624284) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 122605479329812) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3424599) (lf 828755793951522858) (lf 11476787339)) (node (lf 1581201) (lf 810727101253746704) (lf 1581201) (lf 1581201)) (node (lf 131405532717255) (lf 7896071253637961613364) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 13556768842) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570256915) (lf 3473791) (lf 7305793459875714990136) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 9298122862643030704144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 7600959383852160712768) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615707) (lf 828737102253850632) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 8707908145663846449220) (lf 14698111115)) (node (lf 516155) (lf 1080973869248479256) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 9298239989218691383372) (lf 1597603) (lf 1597603)) (node (lf 8658034753) (lf 7305739392490930634764) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1098959680724205588) (lf 1543577607)) (node (lf 466983) (lf 105564055994432) (lf 466983) (lf 466983)) (node (lf 127556839325832) (lf 1134992876326813724) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429788193594314408012) (lf 97860763222066) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9887797112474035109892) (lf 3514795) (lf 11409227818) (lf 9887797112474035109892)) (node (lf 102816619585683) (lf 7084252365015470014480) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309215443) (lf 927840487338524724) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 16376389748) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 918823943845543952) (lf 891820483057057852) (lf 10182728842672787832836)) (node (lf 4362543157) (lf 810743593928343576) (lf 4362543157) (lf 4362543157)) (node (lf 14698520733) (lf 8855365002464456196160) (lf 14698520733) (lf 14698520733)) (node (lf 68727732084797) (lf 7305793433487435923464) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537361557) (lf 864786796906020910) (lf 134153975529546) (lf 10537361557)) (node (lf 1597507) (lf 1080981565829988376) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1080987063925211232) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 8560172032700990390284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 828753594928267302) (lf 13356032135)) (node (lf 12550791339) (lf 1080976073842098252) (lf 12550791339) (lf 12550791339)) (node (lf 120410416439435) (lf 8855337970971087274030) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 1044936275599810616) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3375473) (lf 7453367409167124955186) (lf 5301739535)) (node (lf 64324987412501) (lf 7084360451406527102992) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 8855337975369133785142) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 6124985639985762959368) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659591) (lf 102265520603160) (lf 14093533244) (lf 5838659591)) (node (lf 12886417588) (lf 963869282075574296) (lf 12886417588) (lf 12886417588)) (node (lf 778319) (lf 1135012667536113728) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 127552476479496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319055) (lf 900827139937992756) (lf 1319055) (lf 1319055)) (node (lf 15369576645) (lf 7379508363183486566428) (lf 15369576645) (lf 15369576645)) (node (lf 16577781959) (lf 122604673794056) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 1062926485121859596) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 828743701202665492) (lf 1138823)) (node (lf 6509830161) (lf 107214598504502) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 8043645193033766928412) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542600) (lf 76972190007308) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 109960827576452) (lf 3490125) (lf 111061815083046) (lf 109960827576452)) (node (lf 11745419407) (lf 1080987068958376032) (lf 11745419407) (lf 11745419407)) (node (lf 13758980237) (lf 8855256909476329340980) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792662171752) (lf 945863680263340100) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971768328) (lf 3187075) (lf 945853784188928050) (lf 1224996691971768328)) (node (lf 93696104730989123407855654) (lf 864770301345923088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882073) (lf 918836586618650682) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122617) (lf 765686707470549000) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84628054252200188107194376) (lf 783715955829489692) (lf 8560199085085080240196) (lf 84628054252200188107194376)) (node (lf 33539064504349) (lf 927847081589604376) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 9298239987019668127816) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 6789149493632830849036) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 9002893894868871446548) (lf 4630618117)) (node (lf 3691307015) (lf 918839888039215168) (lf 3691307015) (lf 3691307015)) (node (lf 57729259970569) (lf 918820093944234012) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3359067) (lf 8560118005998136262698) (lf 13624500363)) (node (lf 1466419) (lf 900799095143333904) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 864790092555223092) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332403) (lf 1099000918181838922) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 89619861536784) (lf 8560172056890246201400) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1134986279257047056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846119115) (lf 900825486644019264) (lf 16846119115) (lf 16846119115)) (node (lf 16980599027) (lf 828737104132898824) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 1008895937198424092) (lf 13288276038) (lf 15944730714125)) (node (lf 1564859) (lf 963882476215304216) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 963883578008715342) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 9002839847275296391180) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 7453250308979743342630) (lf 4764852231)) (node (lf 7046897703) (lf 963880284506996808) (lf 7046897703) (lf 7046897703)) (node (lf 43435877294091) (lf 810743598491795502) (lf 43435877294091) (lf 43435877294091)) (node (lf 16980484331) (lf 11946156082) (lf 16980484331) (lf 16980484331))) (node (node (lf 13758472331) (lf 3228003) (lf 828760191998033970) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 9297861653864642740240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 9298122882434240004148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 1099000918718709842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931263069331460) (lf 1008913528579162128) (lf 1044942872669356092) (lf 10182836931263069331460)) (node (lf 8120639541) (lf 918829986595848216) (lf 8120639541) (lf 8120639541)) (node (lf 1843357) (lf 8265105220901695832128) (lf 1843357) (lf 1843357)) (node (lf 14020102025499227619436) (lf 8560172030501967134728) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813389) (lf 963877534318641198) (lf 1098989367538155594) (lf 10805813389)) (node (lf 680003) (lf 1080987063388209176) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122604673818632) (lf 1892455) (lf 1892455)) (node (lf 3457287) (lf 108861046964236) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1140924423) (lf 3260741) (lf 8707691956389057855526) (lf 1140924423)) (node (lf 15772115115) (lf 963883583041880142) (lf 15772115115) (lf 15772115115)) (node (lf 8043708269824413548682) (lf 8855355985369596788782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 122608834625596) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3482023) (lf 8560172053591711318066) (lf 5301723143)) (node (lf 64325255864341) (lf 8264952072126085890064) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 1080963974181027894) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 666607515668217864) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 109964249595928) (lf 16375513148) (lf 12282159239)) (node (lf 33539064422427) (lf 1135006070465789976) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 8265060189303468556360) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 8560235080896750436360) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 981891933230809140) (lf 1564827) (lf 1564827)) (node (lf 8412634141899923931268) (lf 8264952078723155656732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1004411577682149384) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 91269397528596) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 891794094777925652) (lf 1204363)) (node (lf 12953329809) (lf 878307492936286266) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 9298023790048298139676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1004403881905946644) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3490127) (lf 115459861659686) (lf 2885787659)) (node (lf 131403384971431) (lf 1135030264486920288) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480269) (lf 7527109350565335220276) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107241) (lf 1099000917779185732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715085) (lf 3416479) (lf 1098976173398622258) (lf 10805715085)) (node (lf 101717107957911) (lf 900799098364952592) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 8265105217603160948794) (lf 66526426767385) (lf 66526426767385)) (node (lf 66527500640313) (lf 765686709349597192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 129755526299716) (lf 6107389979)) (node (lf 68723839311925) (lf 1080969471201902616) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 927853681478058060) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 91268860657676) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3522863) (lf 8560181044298291658772) (lf 9463472261)) (node (lf 127005875364007) (lf 963875884313002048) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147973) (lf 927827293198991388) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 12819152934) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42332338626571) (lf 3490139) (lf 11408998442) (lf 42332338626571)) (node (lf 11289920813158069854226) (lf 981863889643962384) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1728595) (lf 8855337974269622157364) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 778328) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 810737552788455440) (lf 115461069619256) (lf 14161207443)) (node (lf 31339772813337) (lf 864776894657298456) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843419) (lf 8043699256020504772672) (lf 1843419) (lf 1843419)) (node (lf 16846315739) (lf 882780298319200264) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477261) (lf 89620667629596) (lf 8560235114981610897478) (lf 33537319477261)) (node (lf 11806208975238779568160) (lf 112158239719448) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 1135020364117508174) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 945832893065166860) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3326269) (lf 9002776811174164250662) (lf 9597689991)) (node (lf 860169) (lf 1080973874818842696) (lf 860169) (lf 860169)) (node (lf 99739700883462732043010058) (lf 8264979110216524578862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1099000916571226162) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537246853) (lf 3178857) (lf 9002839868166017318962) (lf 10537246853)) (node (lf 3825639475) (lf 7527055287578597376016) (lf 3825639475) (lf 3825639475)) (node (lf 16443400389) (lf 1008905280631341108) (lf 16443400389) (lf 16443400389)) (node (lf 13724936101522781798452) (lf 6789032397843495747592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339626117) (lf 1134996725959720976) (lf 13288128572) (lf 99516339626117)) (node (lf 66524816023577) (lf 1080959575597105176) (lf 66524816023577) (lf 66524816023577)) (node (lf 2072781) (lf 8265123235300205346880) (lf 2072781) (lf 2072781)) (node (lf 14020102025498824900668) (lf 7748524298456525225992) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 270359) (lf 1080959579020197934) (lf 15838576728) (lf 270359)) (node (lf 1728707) (lf 1135039055815114776) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 860268901815189512) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 7748542315054057996300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1677860873) (lf 3211591) (lf 11140562982) (lf 1677860873)) (node (lf 1941675) (lf 1008923975214694486) (lf 1941675) (lf 1941675)) (node (lf 1679437) (lf 927837188803641390) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 122609640030268) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3277173) (lf 7748524321546269409330) (lf 13892722831)) (node (lf 7852171285) (lf 7084369458605781860368) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038939215052822) (lf 7600923351756606799930) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 81372987424776) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 113262784528408) (lf 1062977062656868412) (lf 13745439023113)) (node (lf 102816351084699) (lf 1008906378532012056) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450662432) (lf 8855365006862502707272) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 909375) (lf 8707908112678497615880) (lf 909375) (lf 909375))) (node (node (lf 1826967) (lf 1135006073083625524) (lf 1826967) (lf 1826967)) (node (lf 56630687948871) (lf 7527091322972686172188) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 1004418174752014344) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424537) (lf 6789167512429386874900) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p36927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498291dc3b92475194e1138652a67f01049778166a67b172c378533b80ce4a3299cc191266f23243ffc90f0ffd4cd6900824b0bd21132124c5f30491204640881e8a59b4b341f4533382524bca998c5cb0c264cbe2cf86f09053243c41448b1919e22c2425c90f10954cb61378386a65706940ed532980764c9e36e932587d221e44805323824e4bca990c55319bd4c7e3fd8900a63b018c037844ca63701bc2f984228e6f08ac39e873705b50416082810100510fa61e883e8a633168400e928c8aff15a43da857ea3ef06b48fb531784160e4c98ac19b03894c4e0d780fb04054c462e48616a61f083446881c5101b21bc40652f984324be2986c73d0711160e2b485828cf717a430b46798cf619e42d8530b91922436487890c96f30d841a5835d16f14c262f48612a60f018c982c04101194bce1e8803b02a64b341f44ced99da4bca981c3df07b213b2980c1a301aa076a97fc7b70cba1dba97ec5750e0e104c28452fb976201fc58f52f98ad21ed42bf927107894bde1ee86390b614bd62d0801d04950e2e1db838a906b218441a4ced86b60d2467652f397060d0c5d052f1802a007404652ef80320232976c1ad07194bae031824aa5d317c42f6879ea5cf1cf41c54d179a8a30dc1c98d16879b1eec1e652e5866a05dc049520f844e17a41234837a41e20da971c0ed051d0e361db838ca5c30edc39e838ca5bf1e8c36b875aa5bb1a1c34185b08a4713c42914f91813e09b22c2c7bd0b093e1e28f8d829933145c28885151b21324e649818b030e3e1a649cfb3030a3e423eec82d0fb90cee19d92dd25be324c1af8c98a5bf0d141a68cb6a5bb0cec5ba8b65068e2d9a96dc7a50eb548361ea8627241a4b5296cc03707d54b5e1db86bd0d820e2296ac0a504d90fae2df83ea90f3230c43c52d3825200e417f923725a348bc0a947fb91861fea967c6a90d461e7a966c87b0ffb21843fe52cb8b3a167c3a452c98b2a165c3a452018be648023c9c7930f1e1e3411f833703f60a8225cc57101fe12e2963c3b50f82088c1e652c58ce20ecc076828ca5871a64960c91d123e23c295fc7a907854af62b487b10b0147be07180db01aa47bc0338028a57716f4017924aa4a316f492852b98b82188404f924f04d64ade416881aa56b1ac40938153057e21043fa52b387b615dc2ba8422a5631f0495552af830e054a956c0a504d5486e35881270dbe486c1604841922e2102955c57104461612954c0ff02454a9e12d825120e14a96952919f0b86479a952c5bd0b7e4682951c14509ad0c661d88318a4db0eb493652a180620f9a94fc3db00d204242114249844e01bc14c8248a53b0c74900529ba336121c7f15299815a11da94bc1a7034611da94ac929106d08060f8820102454a4e2b4858103864a46463928f923e201a04bc51d012d49ae37d926a8e731ce439b85b0a51b089c124528b815a11e2900c227240149f6944919f24fa4642944d289090612047f35289a39a121c7ee52879ea63dc42408f64a50b0ed41e652838b96184a940c1e5022549fe0ce852ca4fb12142408fc8a4f719c434d52798ce208d414752198aee042490c5277815a11ea93acf531ee2121c77352738ad20864936858124e321ac466c8cf119949be1d8834324db08641e3526b876208d4338828f03ce0c6a934c735033e0de2933c251211549961db87450cf21e7a931c04907ed4986365814505ad497e177925d824e055292dc5e100b6102a92cc0b30b4616842ce827b035200a23ecc81d12321f6292bc73d0f3d4956472881ea4a71f1c43843e387a20f8a928c7550ca1493e01a8230a49b06d40aa524b85f608c2924c3d107d5491e310864ca48b1d54327524387ce1944920c87511cb2414472523f85f648f63aa86de8f9f1f3c47f86dea4771c2c0bd8332a47304a40aa52378b8a0bfc11852358e1605ec2835233841a07a42bf880f12522312918c155245f20843fcc8ed0ff148b60f488b9123e2042446c88d122e1f72915c04707ed48a60b686f9032a489e39489139002233c4894097876205ac37d831b0e5221244948908812b025c0068094a44b15c42c2522187ba4882329c5e9064601ac125464f8ca616243275223a43a059a910c639016e11e290fc7450711487609b81350405486e420891711f9486634484b8a42f15dc34484bca3df07340e980d5040604d411380e5005207340e991eea42b01b401451fd84560c148fe52138aee12e2442c8c3110948463c0869b124e483e49488ee90fb245c44647c78f8e21f2470c00505d2483a416c9171059229e3e788a68f931f24470520f86e61ac416048458f9e211243fc7c910fd483623087d38fa620ca448c7a50d35209e48c88268fa71f4c4484843908620be482882ea417045c904c8cb0fdb23dc3f6520782ea05e4014520582ee05cc014520381da0452900c06f049547fe427892912350f161d683c4868302bc149827a867f0c0409c82d686770cec19f835906822de219fc33b19da0cfc5d0433b86a60cec1a88b82a3fb04e436082d6a3f72efc6d485111b4947e60d181a708f5437e86f91f923e947c68f882f105be43928fcc2f505be43b28fbc78b0f0609d41c650df85e2437a8fad1f521bf0bec17290dea3eb435c176912ca3e70d441a98990a3e3436c1729126a3df01ac10143e587a20f928f6c2190785) (ReplayFast.packedGroup 6 0x31c9a088cb0fda044c07692a0a7c3315c3f693df81da044a9eec79505414f6e3d38580a7b3232c47a87ed118a4a54076867124f6247c12c8114a76f0e849db53d783360dee398837aa7ab1ea49e9c3c50eba4f464768864a79f020408a53cd8fca20529e5c21926914f269b48698a78f160c99b8194a78b07949d453c3904a21ea9e0d2090b054efe94a87e6a77b1cd422a852ca7770f0c4008194a773481419a53b784164d229dac7470a794ece32d85b0a76303640698028a75f133429e53778cde4dda9d6c0ed27514eae02280e4a7530f149bd8112a74f19c49c0936f0d314e1e32487a5033a1cbc22a875d270e14b29d2c75d2747203449253a1833e1cd41bd539f833e14b29cec3ed09414e6e031928ca69f4d3c2c05281a502071a33fc67f0d554e662f4928ca72f05b40ca53958f520f12955c7bd25554e4e33784aaa723020c08a538f8be610829c6c1f502454e2e397852ca713097c7b8538790c2248a9c2c5c126364954328538388d602e23bac40d09761a763ca85088d2f1a743ba8696a703082c9bfc7b307894df61109224a6f71fbc43553798f6a0f129a4c7b526914dde07784aaa6eb1fb408a53738b96185a9b8c8f50d354dbe43688faa6db1f14438536b86b60efa9b4d3630b052006400886aa6cf19bc34d53658b024d8e46688f8a6c30abc04a535f8c0e49ea9aec677051d4d6e2f492eaa6b304549abd2bf0d354d564538876a6a71cbc295535182aa0024067534f8eba23b4463534da6824d2e9048114a68f4d1c1e15349878a4d1e4359345919a160241ac83510294cd602f806104054cb63e88812a627179c972c5c90c25482e9059340a5c707a446c52d982261a6495fc7f111f54abe33e84baa55b005c04652a18546315a949c5c3264d49fe2e49308a4e719f4355526f881a1422935c72f120d497e0778114a49723d434c524390aa234291fc1450d960b628f7c04523dd48ce2b49232a46f0f449215229844e4cd2906c3b925c947b6106929299db0d2c9354b798a2e48a2499c02d255d24c62e2923e925f0eb49394097869a025a496c3b7265924ae2b993129253121c96c4927814a483248fc3b325c524765bc8cec92330eb495f43eb87a20faa48bc3d12541243e31392ac920f15ac93f4905807248da47bc5c52495233e3da926e918700ec92f43c7875a0f1a146c3b3051911961ea8464917f085490145818ad21602202c3d30809102e1e9840a86370ec418d428f87660a3a144c3b3051111861ea8460862f0ec418b428b87660a2a437c3ad23d90f0e1d683c287830eb41e043bf875a0efa1f3c3d107cd13261eb84c8880f0f4c203440987a61022262c3d70989131e1eb84c68a5315ac294452d8ad614b2255c56f09551fce43787f290db21bc436485590de215241fc86f107d200e43788028fe321bc3f841e9919e07a2405c8cf1015225e4678896913f233c44f4861919e22fa3f7c8cf0fdd2006467880080172184005485f90c2217a412c86110491f9643087e48fb721843ed47d191861f423f1c8c30fc522a646188a880bb23dc02e48f591ee23d244ec8f7113920ee47b883a915f243c4574889921e2222099c91f026523b648f891c9173247c45c4895923e2252428c91f10a1235649488d48fab24a43ea48b7925222da456c929115922664948898909f24a4427484992522122380c8ed0e0123fe47688fe916b23b445a485b91da216a447c905111d216648288588fbf24143ef48b3923222ca40bc917102d1f1648b87c49147245c4514781925e1e0246ec9330f01236e495878091b324c43c048d7925a1e0246ac9270f011c0648387008b2323642c848d391ae164240cc8d50b21205e4698590902b23742c8481391b616420f4c81703d1203e40a81e88fe720640f447d7902607a23eac80f03d104ce3f9813280bb1f5c02e400b8faa002a3e8c7d100151f363e6800a8f971f2c00547c58f8a002a403c20d0ad21604463891f100e066c0e2891d0e621d6c4628929109e0bbc1bc53438b7a492a1bec3af06f90de61d7837886f70ebc1bd452f8ad614ba295c56b0a5513f62b684fc89ff15b427f44a98ade12a2256c56f0959117e1ea845e88c70f5423144cb87ae132a2bdc5690af515f62b4857c8aff08642bf530d876e4c322c2c5710b090f361da83cca5d7089c97552f784524bda973c3b725cd4a762f9929ca683085c95e526d8f6a49b296ac62725a94a5e1ee9296a5330f7494c52a38d964a8a93bc3dd24ed4c6e2e0924ea4d30ebc934528b87ba4a2a92dc3d324b5498e1ec9262a4570f64915521f876e487a150c3bb054112f62bb84bc87ef0f641fb447d87ba11f223bc3dd08ed11d61ee8474867f08ac19f44b78aee12da25ac577096912ee2bb84ba86630ee4198433587720cd219bc3b9066d0e3e1db838e87130edc1c44387876e0e1a125c2270495091e1138246849b089c126434184520d02169c22b05a50b5e11582d689af0f7c26b4245844e0912210c3db0841142e2ba850a8a1315d428445078aea141a197c3b9065d0cce1dc833285b708ac16d42d584560b5216cc22b05b109ee114827a88470f6c211441f87b6107a20dc3db083510761ed841c88f30f7423c447b87ba11ea281c5750a0514162ba85048a7b15cc29e51f987ba47e297ac3db263516be2d792f4a46b15d491a52618456)) (q (ReplayFast.packedGroup 6 0x208c3f180cea9ef16ec01e843329eb507c11854f38a6249daa78c065084153be052862708c553b616e8230a9d7125c07254e9828a1b2c16d54e78c5a199aa72c44529c7010c1fb54e18f9e2082a6fc8e50c955376a6880caa9b712741fb54d98006001413688430581535e41f88dc994f0e4c65354d586e6534e3108f90a9a31f7c40f54cf886a0fa25f5cbed17d60e545fe54cd88621764029840aa99700f4a4754c98bce1082a63c6b902621322a62c18902a5530e47f8820a9831ac436e54bf8dba52f648194bb904a08c2a5cc3b9076a0d92a5bc3b9077652d60318244a96719c434c54938a2e524aa58c3af0e622352a57d4af19520e5464e54af87320e7c67d54ad90da23721bec735033e0df29f8c6c927e152ae398875ca953405417f9146a94f031c10481c6a94b174c9155345a68a23629fac0f927e916464538590a9472334430858103ba14b290ac203027e4852a50c5f70895527e07d80fd005152769bd83c6a937066c3988378a9331c2419b5497842e4a82a4ac2170b0505c637f81710635524e0b686f909f9524615b86cf0621523e2e383e8a74b0e6c9d2548d9192232c48688f50e521df43494dcd8a3a14446e6548ba40a00a41628332a9130b241c554878df60d34391501b9e76061c80d547d8a3214742878503175151d61a694749f0f0d340b586fb0635371e64c8bd9175a144c5e64c9999323e1c6e35479a8f251f2a42c51b0a322d2a9b3c60526cd51e628d9478a90705ec28553c784264f1aa40c72f269d51fe1098194a8fb51ec6c3851d175151ee2878511176151e628c850d17a151de37c8724a8eb05aca3554738342076aa38c51d23f504fe0a1813f040547568ea8fef090646b221dc607087551be2668502a8db058c0ed546b8f5a084c28e93c6a8d308441cf87a906a20f0aa33c3b7034a080a9ffc1070cfa4ffaa32c1a50719504e0409412a8c71a2408484baa707040c9c1546185ba50f486f545f90a221929bcc21926f1517639a939ea8b706949735459a52a218c1e3541d84121e94063941c8c3318642c9861aa50308243f7880b2501515e063820928ab4f6c904d2090225505e0d29416a81f503c0895453842e15a408a87e70fda1f5446581810b0551462668506a89f173c378544d83f60cdaa25c081032951260a682070389511e10693daa88b1cbc3ae485390a60712a21c041011d51060b9832ea87f2274465543d82720b4aa1dc17b0a1150e607780ed18fd4d3e3d3934ea86f23142c054358032059aa19c7f3114150c616c8332a85f06ac101542da746071a429c80b10a54e960cd8731274a071a925c8cb0ef2492aa15c4cd2469508e1198262a843032c9f9c7e510f54c863a2827707193d2e1db93f299cf010499a802899c7010466fd3350119332e3ff8867078d32de110858498af21840ce872f03d213d42954bfb9e9609448424b75a52a0a2a57dcb7515f6155c66f4afb98ae2bea5bacafb055e32dc5ba8cdf0aaa2fea62bc2af16ea32da5fdcbfb19ce4c846658ce715f60abc15282b3196e315c67183a10f5219249d3532197f650841069320a8432feca1093db26415086468886d272a32dc1578afaa80322bc46453ff882212ea66dcf6f04a63c32652c58124124f7a57dcafb196e329466d855d19be2dd63da8b74a7f722e44634cdb994a155c6738afb196e1ea466f8b75925e0d6c5ba4afb8546315c1588ce3194a2bec66d8ce70aba4ffc66f4cdb8562338c1518c570ce22bec0768ca528021e9466f855b1996192434c88f90fde2dd4667c20f00fe0452652cafb17f608249fd8cb72842339c65280bb199e338c1538c5727be1fb446594230f6a1602667d42119ce333c66d5429878a50960e393e1901621aa667d3fb28423294a128ce717f6333c2ac8cde999f2bec10480bb15f6125c9a092191196333c3f692a181de044a652d42119ce329466dcccb28462bec5fd80c727f632dc10487b525424f846714ca5a842339c9fd8cb715f62fec10486650ab2337c9a48393194a336ca13c26f0505336ea108ce727f632dc5fd8afb0412156466f934907261ed423f8c5701da1604497854d118a232c66d9295116e1fb40ce88bf04aa247c14487790cee249c29654258d1a0ad2a10d3fb196e2feca1280bb2841509657d8209272a21ac40587ef07424a02a10cafb04124e5443588cd27b6337c1d08fbd018e154c66553fb97f60ac41518ce318ae508467393fb2847155466f53fb95f608243d893faa8432bec1518c570562338c5fd82090f4a4f649ed92b119bd507e9e183e8a83b192496c541b818e3ef2a0cc8ad118a160a167c23d059e00a2a0bc26f25c10dee0cd837aa82b19c493c88370d31068e0d081a300510dee1cd837aa82705ac0ca488b8fe2222aa08c60701061a5c95f8116a81f1fb4407540d9172226aa05c60701064d62a04c1a525c14cde2c19337032d501e32894058fca23aaa01c27b050550066718afb18ae4ffe3d893fd842e4fee9ec9340a7531ea41ca93a8a7f31c0c3cf53f788aa4fd633b84aaa7e71d041c593f18d8a1e7a9f7c67705194fb68fc84bca7d723342c153e9806e033a9f3c63704f54f963a2838ca7c7206c11852d981da19c496c539587424e529f0c58111960a9c9f052a1818e08243d893412416232c3f6811303ca47b49508cb7125e06145ba52a18412) (q (ReplayFast.packedGroup 6 0x10c024802b001a0174abb82311036208445188ff09921b742778f0109e21c6477d94c91e050176ab985c50d5e010c024802b00ba3bd417a8231104223fc42886dc80bb003c024804300ba0ff4ab983f307e20fd40158011001a05bcaab82391ddd05be6ee8de10b8a1abc1eb85d70dfa11ec77e80a10c360b741188ef71036208c41088a30f8a205c3f188ff0996132431186250dbe1b7422c852702de1d4c37c9567019623640df80eb03d1186e2eb859f1bc6377c16c82d706e20c8418e88351dde3bc412983811e06178c3cf86a90c351bf62e286af0a4a132c45588250df90ffe2f4955687fb0124021805d025255cc1ff8049008604a42e286af07e60fd401582310b8a208447f86df07fa1b72428c71d1e010ff63a583fd1e0a199c78087190d4a3c0a1fec9311ded0176ab986af07e20fd402180490056167402e81290b8a0ff441088ff1e020ffc36e87192ae90ff62e286fc8473094caba405daae6017435783f100860124015800d04723bf42e280a107fa206c37ec23107ff0bec77b43fd8b3a18741eb88a3102e1f1426484ef080655b211cd57329b2171417f805d0b3a187435783f307e200ac00683d71156240c40a84c90dba13bc210823908060ffc1fe89052a1635c434084b484730fc4006859d09de10840218f610a2e4b4a07ac2912519017607a82b7002200ac024804307ea0fc446986390c5a187435783d70b8a01741188129025e206c4108de11bba3c14778882d102e23fc49892b91f221b7c36e86750e621e8c37b88db10a20de207ac0430092017409881291de501762e2800d002200ac024804307ea0fc446986af0c5a18e4118882111fe1b7436f87a30c3a0f5c40d88171146167426584c90ad613bc39784211e46017478d84f11e3d017637e809f25721f141d9867502de03d411c840300ba1e02791cf231ec6027c20187c491a7234cabbc2ed05fe3bca469c2dd0b4a1abc1eb82d905ae0dc431c862d0b3a187417f85c505ea3c147788ef529a60c744178eef11a6176cabac6171e0555ce0218f72aae3179c20f47f982aa1f863fc87e0a46348c498d556fa472132c45187f4aadb108477d556b863a0b4aab4c7950d55559e2e282fb29f208c2ab2c2f9038248c411855638c5a11e2ab0c6d92abf1924305555d8c7211eaaadc0a1090a032a230c0a10c3e1182aacc2fd1bda070448087fb2471555e18e824aaaab1cf43b75553880a54642634461890a1182aa8c31d05ad4b46968931aaa9f109caa6c48707cd552e3c687852a931bac3b754838e16520aaa3c41b08460194228485984620ea442c881eaa8b00d40178ee0aa8709d40d68386aa8304c417282c12a7f54dc118553d80720dcc093826d106220b4422881b0582162c1184827904e2072a9dc51f188d54e62e3803d046154de420881aaa6b4e543ea8862aa67082ca1455278902187c328552180120b02a86c86d1229239e47f88e6a9e7125ca7955078f5e1c9448a886d078d028e3d783c680ab028c02a800a99d32ffc675839319d14ea6076821527515406140876e9cdb093c73654d9904a241271fd5131c7d49562cf85970c2d48f601f95009d6b004400f80e49d3b109404a4e3f849a093c7334df98ada13226fac6c106060b526f6c6af2479379e1598614849b093475a8e3f04be52dca958de6893b4954326424d849a37b46fa849d0f3a1e2ca9086ab07760ed47614df59d3a093471f94b704020eec1da865f056937b671f8ded2a4e097c75a4ded9d6a097c6fc8eb50b7638fc6fa823105ca37b26faceb50b76093423f8e3f2a0e208c43c8df507cd37e671f94b7005e37e2761c0dd05693ad6a908ec29d530dcca6c4e9d9c7e5484a5b879d0f160eec1da82010d560ad2742c3bb1cbb0ed410082b4849b38fca81824c910b22144094e058f8e21c41f448358c4e20d496a40c181821f126f8c3b9076a2472126d50d049a16ec2e38e9c849b543471f824d1be252dc7024e4d90961f5a702d5071d523a74702842b00a600f41dc83bb048a091ca9580170b3a175c72e83b7077609ec72682311d0a206c1b9882d0f8e4b542048eb5094611e2a98c59d0ccd3a2e1899531061537c671f950d2a0e3a2c71f824d1be253d601e94f49be354346f88e3eaa630edc1dc952f82720b6aa59c913032120dea598837123d54b62d286f0849b0b7412682e52a5937b6a5b8decaa5b52dc742825f1bd909361268e5d04be52dc6f34df1a96e097c6f846438c86205aa95c3b707720eec122801905b6167c123424d876e0ee41dd82d505a6167c00c824c9d1754ac74584312a4d54aea838df5885210dc6fa5529813e032aa93d4b71be137d6a5b8df4aa4b0edc1dd95238c7202dc13d550d9c7e54341dd83b90b26091aa38d1fb1b4251c45db5521aa0638faa8fc62708c154765df9517aa2e33c28fdc4ef23f6143c28b8bbaaa37167423c53eba7d62132a8bc345069a3512a86ce3f2a1a0fdca5b95169b8314746e05519914e220aa8bd50707720eec907844e9657145c28e8b2aaa2b2cb456285111665544e1dc83b506d954462b780f903d1543e5588347156954361dc83bb001a0912a85c81b10461f143fd80c102a954264548822aa0f0ee41dd95058be601bc126550387720eec9075501811e53fe00b80e4a9774924a5d887aa9fb4f840e254fb805e171c21a94f4a9f3) (ReplayFast.packedGroup 6 0x2e9c5d684db1bb204a4a3d8ed29bb310041e98567029e3c8c3e2820d033a11746ec8ddb1c063b4c04384fb017a503a6ecc56709f213c46ec922d0a51538636086f0915b22b448453d1807e4f42a62c2eb05f239429e8c06326530474046532787f2111a000c00107d116462c884c8a567241495b890ea45f0a441c64ea78aea15dc7534ea5a45e562a480c9011d4538de01c9564920315d42bb92f51c8122a617c8e388bb704a4a6245d78bee175c2ed85d91152097c6f293d11c7a3a947148e3712020bb4aba9579254713ac2234e378bae176c2ec825f1bca4f4445492a31c6e0bc473b52a3a7a254fa752c5db0bb2097c6f288a90bae38f417582f31202538471b4e4589ae13b271ac31d05ae0064aab49018aea15dc71a48a98bb2176c72285d90bb64accaba88a9264e55ea454c8a909ce38a2454c4d9115217642ed92b32aea1c642c3858d0dba24043fd8ea50252562a454d2b32b0a17642ed85d725464ca40a48187115213b46f293c52a7f38f4a70c0632aad4ca62ed85d9256655d4714932709ce55ea993c7190b0e163499352a38bb2176c95995750e32161c2c685750ae60f7c95188a91c521384ab648a98bb2176c95995750e32161c2c686dd11fa21042eb81871bca4ca4abd93c51c7a3954975812711514ca638c85870b1a10cc99452b38bb2176c2c3858d0bae15d42b994e11d4a0f7c95184e309be1afcabf957b09ae00ec219812500320fa497992b310e2061c71e8df71caa2104ac454e1ab0a17642ed85870b1a175cac3958d29c204a401c81871bca4f1471e92eb062a0c7472a953f057d5636ac3958d0bb6176412f8de4ab1b56142ec85db0b1a175c9e28e3d25d6018caab83151caa04c415f88470ff65384ac5c03902a5562645492eaab0f53dcabd55858bb6176412e8e36aadb55ec993c03d264d38d672a92f51c693a962ba85771c864bd47524e65807e024a6f2c5750aee37dc97a8de49c6f15d42bb8e6525ea38daab5c25304be3792992c6df007a4c92669cb6f19a62dc25b7c50f0a3a2dbaa70c4eb1c51536e18e82d4a9b3174402394daa71f38b45958e1ca6e310b42148e9aa417085c9054eb78c7e182a73cc6af0db939c618e824490a31f94a9445b58b6a21449b88e4981760a0a428c8510b691e2609c81668bfb536492445b59c52392473c8eb309ce3b2c30f80351d8e16d426e85fd07aa206c4118879271e3a6474f957b0d5e205a2fecec71d9600d4242861f07aa02ec3cd87890d563b3c25093431d6e1abc73885fd0bf636b2738c5b5102e21c47388e929d6f137473f4eb389d238a273cc0351d9613a47638eb71cf2137475986af0b6a1d549a182fb29c1392671484dd09d23922738c3e708663b02724c0351d8e16ec2738e491d6e3a7c05084832b0e21ec3f280cb021a094c12f8e47260e3822724c0351d8e16ec7388e492b0e21ec41295151d1f0becab64e499d8e16ec73884e71d1e3a64abd8e5307aa1ae417695151036205c313827f1c9139c62738ec70f2207e478f813909d209fc1c685bb006a39c440d882310f2561c7478e9f1d3255ec72483d50d5e189c40b4e71aa2a561412e825305ba39c4ab58e46ab0f4e3c7585585aa2a097412982dd05f60b4c731831d1c714c9e2199326ab0708643da83c72b0349c42bf53f3a7e60f9aabfc5750aee176c2ec8e1b25ea3892a19d433095555f6077821727834f0408a557b8aea15dc2ed85d91d4f38ec97a8e8c9c8b15d42bb8e4525ea3a9aabcc0412aef018c04955758aea15dc72392f51d5955ce09c82d8aadb0bb47285567a6c61a62a8ac5bb249d542e3608139060a0b628fec31d23f9536643d87e5019d214624a885091af243446b53d780b617842044f1b8d5e3c6c91c48c38a3a36da3e6c8a70f991f2e3e5888f08c122ee10987ad10ab160c985872887fb36ac2b18c3280ab1ac43fe85c307a20bbc46181270dbe1b74103819d07fa0b0415f852b073605ac45d88c1109621543f98f8700aa4f5a6e0c5710aea15cc28b8dc0a67305b410985110f4e4ce42c1542986c22de29e9c7ad24654f4603292b2a78b15d42bb93c48f9f1f3c43b53c580ca110420e538f890649229c6c5a509ad4dc62b98577263f02dc31c847ca4af1b0416c44a5894e12949714f2381e603dc3e24f1f8aea15cc5954f1ba63e1b7a782c0f927dd3bf610688b39dde1602290c521116621ca77dc1290d5e4cb277bc7b30cde08546f0cde1078d3bc63d893411ddf4d8c34d4e018f660f026f0d37110d1377e9e8875a993315c42ba851d1931377622380929ae30c741b24cd38a2e334a595c3df2545234e157836e91530c5415f48518ae615dc41ac62d08e91f46032841c8ea71e9c3af46fd818e08243d283a1278a50a235bc6f902da1ebc1af83c710ce1ffc457890d032a13fc21887288c371d1c0d8838c8a4f0e841cd8b8688b31ea439793d287fb1adc39882c0847301bc9c741bf8f6e495a0ddc1eb27190176595951480af55cc1fe805d00ae0bfc2e286af008600ac98d8823104223fc36e816f1ed9015e01583fd2ae6171402e956505fe1abc02183d7120a4b4c40d88231042228c3fd88ff0996132491c86df0dba15ac0b681bb036e1e8c397816f0df21d744908923115e218427f852d01421f4402b8e0103d105be3fd88a902a6145c264405d87fa55cc2e286af07e2)))) (q (q (ReplayFast.packedGroup 6 0x551eaa38446ac77082c1ce83c2ac73167c2d2868aac3f15bc9de87352c3d4e8e0e293a325bd58de1a88afaac6b066ca88563386660cc40bb928cab771e9c0a695baac6323242c1562b8f1e1e54168962b066d58be2678506ac5b169c345562b83e60e3ab14c40d0a05589e0228166ac4b0694b11c2c307155886113822b066156ee10385831192231c3ff928f2b760642b0fc8b911b558762f1861290a74e541cd819b10a5586e2f186109bbb1a146ee561982921b3c276561785960e2ab0ac5070a0605e420f561387be0f6c28146cb84560f7c36585b0ac230f84250560f858e0ccab06c42300da0cdab05c735033e14aa3b9c6cb09d91cae90385088e4f1cac3b98726ac13133c2815607899e48d2b02c7a70af54d1e10c839d268d580e07c960188aa50ca214d1dd233610a48db55ff9aee147c6d455fda77a57eea0693f6abf31cbc0ce875b2bef4e8c0e253bb82da4eeaafad143227610a489855f38f5a160aaf8d0d1086e4312af7c17b066d57b603f9474a61f4c3c2c055eb80ca12daaf4c0a90365579e1618310ab5756ac6c7851f1b9d57961d0857eab9f084cae755e385864b9caf0c1f3066d55b60b5956cabbf1ed49a353eb8f5a4faaaeec6f909fd242e476890aa7d7084c9f555db8f62160aaecc7b10af54fae7c3851d27d5575e01e9248abab48740be55d38a36147469b55d18df60d3439455cf8f621a4c2c155cd87de1bbc2ea55cb881a1a2aae4c1410405571e216918cab8b1d3446a55c382f60cd2ae0c019011d56fe7b891e3086246eaa6fd4df103d56f60f68508aa9307b4912542da2623ccc215913aa387082c48cc3a1123146b645c88649ec70674a1694449e473c8c7bd8f63084e3d62791cf23231a10bc8d64f23885610d48e141cb83523c8a0e4c1c903ba072a0efc78f0f0e55220cbc4db2469064e0cb81df032556ee0f181c4ab730bfc6c148078f4e201aadbd41300de1a24a3d55b59b9e2f742888dcaab670d845cf55b180d6092a9ddc211277556be91f8336ab3b1eb4ace541380de4a32913c6fb244e504aad6c3c32a1a1ca2ad5c51b0a3a3652ad4c4db0a05569e007801701254b8e37d816b25c556960318061066d568e3d682132b4314742c1559f890a12aaacbc517272d49c600795968e671ccc231486f82720b5a2bfc57f24e221baacec51910a9034637d8728819b034400180ccab37110c0329570ab334c2c2c14693919623d43495597802e023aacac21b03b5564e032841eab231ac409382c08baf049c2eb55418b2e164c18e955700320b6a8f7c22723dd54f635c9540a46300d491852d1806a4b42173c2e72a794cde1099336859f08ac16752378b7e48da9a2d3452339553e01b954e8d6f144c35b4ded85fa37b2aacc5bd2ab120de3388836a827083ca0953a78f664e9a9d6c2152759201e1cc8806a4370bbc90d52b585de4ad2a3ec5e328f94c9e9a29326a45b0504916558f841a160a6edc2171bb5159e2878566837f0edc0df55278b7e549aa88c3b32a214fde07c93f6a77b067c9de53df842a4f7a9a4c21726914dae107936aa4f30ecc93c40978f5a025aaa2c5c707c5526e01e9544a72b0e6ca4d492984164e521e8c3d1125121be3da886eab1b5634ac78a330726270aac7c39507422682ac6ca1d14a60e6c4d14d838b8e360aac4c5c3299d561e298847aab0b11ac08184b6a8771c2ca1d557f8bc617943cf40f58bd203d2a72c5cd29c955ee2e6922aaadb1bec18c556584de186a256c581287e12b2a9fc5a10b321842a5dc06d083951f631485c90b6151ee2f5841ea8ef01a4101500b85f20b94805542f843603f41014f4f9e9e50bc9a28431233950be9938f529e9f50bc9938f4ea85f4d148c354199e3a3b9c95c8f70a81f503c17582ff2229503e82582ed200d4d1621b842b23714c9e7b784291eb939b612682531cd948b60fc81f71e574fc416c4f238aee03fc1014983842206424c0c981130616c278dc20b042a08445554da1a3f6368428e8bb690e7143c4394a85950a144454c4ed39e560b947a34eb3991603b45994e5b87220e4c5fb4ddd8d0216c26edc0ed24124d02497c7b5125d3766077866f0959361e05a853908f5360e01e94ba975b15cca174bab843a4a125d4c66f1de12e9e10681c4916b08340e348738f5a51da3bdc03905fe3c6a2ebc6b1057d159e3d682132832524a291c4e51d663a4c480937107f217dc2b38873088e148c2eb46bf86060b5a291cf1f0b7200ec1f48877116a24041fc86bf0a463aea35fcf1f0ae21e5c3bd45d79202159c74993710b72175ca6292f28baf04942eb86be90e7159c74985b912024dc443986b51cb521ce2b38e9312024dc42dc8f1f1da604a497982f91d051deea3e8bac8d7f04a40938e588d6b049c17592f28c1714ac3bd87d48baf15d42b986bf09ad159e720856712020fe42ba85730bee175c35f84d70022018c6ee45d79d8224042eb84f11d75175e480937107f215c42ba85f70bae111c6c145d7a6e215d42fb851d264e361a2b3c4db174e24041fc85f7089a3a4c9b885b900760fa443987c910e2228c3e385710aea3b040c38dff09e204a46c1821307f2175c2b3879728fa061c288860b1bfe375c20284c90cde1ec435986b526892e9e48083f90bee113474993710b7200ec1f4887b0fb61ff443885710aea15cc2bb8ba91756) (q (ReplayFast.packedGroup 6 0x5bc46b34c3d8f624d9434c4b8d8cc25874b9343fdacb6319c1fe8c651a82357c5ce8d4d1aae0ecc07c960087fb0eb461e856f07fa0e4c68f8d13171a317c690816d2c050ff61d683fd188e310c6038c450f5e47ca61ecc3d0726346a633d5832dd2319c6b5551faa3e5bcaadbd5b72e2a0c746ee966d002e561c36646938f621a4c2c05727854a58b43308629055e5404b9397290d1617ac2275729adba1e54342836d066e0b1c11585b0ae4f09242274f3b86060cda789cf3b04b6093c7894f3b9e76094483b57259ef2094c7875723a14a09447b850abae4642ac1288f7eae47097c1298f12ae434dbcb72537faa3e4dfab8fc08503295c76304860717b91ade10886b6aa3f4dbcb765079814a547a7d0c2511f41087e10f83cc9dd7096c12890789dbb3b741298eeaa83f54e42e3803d283d5c66b8c836c9eef4b4c7bb55018dda54029e1d53927865512a80c78f0f0e5402b8dc3132e330c7418847d9805e021c3ec82309e0f13943b7426184c23c1c12e824f1e213c1e7838f38ae2f16ec2e085c7235d5c562f6928cae2717b414c928c9e0f094c78341df8cc2077ab88c6af0dbd5c3eb878f4904a63c22b87c25104be420ab62c6052d895c362e48614ae173cdc1289074acc70e4cb31570984be3db2459c7b111655c1e7b6825121415c06b80970684c35c24130825521455c268a1825920e55c0612d9700ae0f41cc1288f32ae0b450c83982591e655c0e34092772cd9336eb7e8cdaae03093c78656dbadb635eab7fc6090c0e36b282dc25f04a2416ab7ec25f04a2428aaf8d5f11e39572611595c89df300e477c54078c42027ca0380ca80a3014c02890948dd71bac2ea56d5814a0b9ab2dd6d52cb55bee3d88eeea87f50fc9fa5663833654cab25c7350a59319e6338d431a9e35846b296632cd6592c9fb566984220d7cb79565bacd2596ab62c7af2d8a0f1aad6c6f92b595be6aed86031ddd5bde301869aadeb0864b1fc211130d34aeb1f8d2aac831e3c3ca9640ac3f284453c8a6d14562a3437d961eade71ecc1e356f19aae145c5ce4cf38df233cab77c5091b8d5a361a3835f16f558feb46835f2c7d5bb63d98698add757649b1d3630d2d5ba63d893c8adcf147428f8d32adcb1ecc34a56e3830e404ab70c7b30d2a5b7e9b7937eadbb07b40fd8122adb714745d256d9984a14745a056d787b60f6422456d5acd208441058b46ada75b4c1ca83a1180d5b4e692839318915b4606e84a0ad9f051427655f78e62066cafb56cd84de0b2c98656898e5e067429555f7abee1d72921d44724860deaa28d4510ac9134e0d584d29a575a244c84c0b9a560e541d08c0a9a57313c1c98d2aad97173ca7056c9890644f2ae5c5eb2b955b1e5818b188c671e743cd863304f659f40578202ad8b543439355bb8a3e56eab61cb1907462bbaaddc08103252c0e5668acf07362c0a1acc3590a3a56eab60c649295547fe8ff837a8dcb1b9418856bf872e0e6460f568b8f5e5a2ab5ec0ef01da31f2b5dc72b1b8d5ae601f80e4a7470e8c9d14acd872a0e8456656b785f2412ab5ac211040e2b3ab59d1430e32451ab58d14123c21c6c8ee56af8c52199a86bd01305d6435ab56c6292d5719842d856a991da1d5aae4d5c900514d1e3da9346acbb1e3cb2e865d03be19e242ac7ad0df2143c42a4351ad520d4458b835915690d461a8835315895aa657d8aef06be2abab53c2f52d4b46848de842b1ee556f6ade9224ad4700fc047550fad46543c1af834d15fd5a8e58b8ac5068a2c02b50d6a1073e0e8456556a195ae0e7457e569f8f5e1eac58a569d883201c2b4dc78f0f0e1dbab4cc5471c895a5e8cd91df09024722b4ac51119055a4e28e851719015a46009802101c953fe00694fea46f188491b41859eda06148a0568f82b2076a7b1c3a11ec55a36b1f834712d95a2e3d18d68ad1329441a28a16ad0f0e5c67d56858586550ab41c6e5058e0c2aae4c79d0f3604f4ae4568184ea02e2b3fc549173559f60599666ac5b0f6cb16567b9832340c1cd8d68abcb579461c9679872a3012af2d5e50726346268ec3931a3959de87282ed22ed59d652589bb072628b2adac76d09ba0c425ebc39518052f3eada9675179e2f5ab3ac51d0a2e37125e7c50f179d59ce2f5842289a7134c29e56718c924d3ab37c6c105ad58b61ee962d2cdb03fc25b566b8f5a1ebc6b255ad8f5e56b2b34c219041a084c59f56678c6609ea8dbcf6d233610ac8db44379eda466c21b91dc830b06148225665a876371ab31cd6504262e7ab30c5eb0835597e07e817700e134166b68c1b07363412affd12d20260bbc86b5479abfe2eea6e3d4791b8d597637292fe8e57584c39556018ade05b4b0051f38df2587a4f6c9ed23e62bec1af896a93db27b4528835912e930361c8839d073e3032b2bc7af2cad596e5ce82071831596600b827a8d971b04365561b8b92586ab2bc7a91ba5595667283a117f133ce37d8cf297c72f8c1d08c58ac5b1684b1656538c6211e2b28c0a9014e080ab27c00d001e042ab26c069083d36166c28dcb0a1a36526c2c5190a1e3612b25d43f0b05592615b92688d971b2c276564782f61b2c19b51ffa3fe52aa9d1c72f033a4e8a919c19d246559160f68332916322c443554b38df205b4a598728ac8701840be56418dca1b32b1fc975069a281ab1ec6ed0edd) (ReplayFast.packedGroup 6 0x481c2d884730a7912c60fa84b10a79489e1a69226af5b01040494021804216c29dac1b127691d0e31e84a08e7f1cfc3a185b0af5719f49095509aa1208c2bd4c0ff09755e9e2f287030b615e96148920caf470a9490657a18c5a16c2bcfc03511ed5e762b7856b014a189c232579b80ca1104049579980861104b9e564d89625932bcbc4dd0a095e562068448af0f15bc2b59786af270bfc0a842bd8d620bb415e579180ca111abc7c4dd1da15e36357856b0ada13129aac0ad00510fae2b5856d0d5e0fac9aa84c4af17029c0569212af13010c2228090af0f028422f57858ad615b409484c6af071ef4939540185ba507a15fc6b9057d13feaed940109fd5e063aa85bd0c95148e07c8522abbf0864aef577faa46484a9d9c6552765489e28f9226a853083c03f9428aabb02dcaae577b80de5dea801c2ff05da400abbecb6900fe2bc2bbdc5f3083d5de60428083155d5dde3838508aeeb16742ca8616a97f1714a5f46c38d8e1b0c3cf450b8e061e7c363850aaee717a41255771840e082455c576f974a01fc58d576d8d7a1aec3cf576b8e8a18e41c65391842a4e429aec0f926b95da633b8235123d5d9e3be8728aecb0f1c0f388670ffe512ab55c6572d555d8e3378698aeb70854bad57618df2145c394575f881a49bc0fd84baaebb085403f975ba93a0452aeec16d0a2e5772a25c20f2895200640096f2a92b1ec4a4a5759881a518ababc7ab292a2324465890d11ea1c84baac77d0d355d4e1af926c8043008423d575187720db473645018a0201b4210574f874254caba6c67101da502aba5c5ef0f3d5d1ea579746a7bb4f7419b406980d21072ba4c21507895d1e69c83911a195bde3d596f68a4719dc9fa8523051d535e2b783b30cee535c1475745a93a044aba1c6051ded5d0620d973f884201a4909573d80ca0242b62c35d2d89527e0f781f501b65654b47815f293d5cee31a8474ae6b18343078738adf31eacb7c55af82f650ec91a920d2b5d5b4e1b7923aad77005c23d56b59e0a4fd4291c89f1079055e2918ec682a3055c0028150ad17179c2218614acf717242ce86129dfb1ec477e44ab83ca12aa879c129024e43cab35c5d10932199ab17c3db2e69522605b9523291200a267fcc1319fe0e6c6a94c4d872a3132b16d6d32cf50a7e14f96f0984b364c69983a11849583e3038696a99f44c42199142805b00b4a67477b8b8a1deaaa7c5bf2a9d37b62de8decaab300ccaac52ed84ea4bb2b04c7ad2d15572610796b4ab871c0cb1755898f5659aaab6c7052c1d50ce1a6956ca82b1c0cb0454138062562290ac70b2b8548362f994129abf0f6c90a4c578ad6315a632c56f286505be094816e8bdb0ecca0a43fd9abe17b41fe821f18ca19743c3937d2e56569c3ca811b02420a94b78962d0dda0c4c18580412b924834032891d2d764502b7dc6ed062558f6b7d95daac371a7cb0d4c658f1e1e1c632963cae73097412790a8ae6b17ac2d84da79b4e36b2b56d6ad2e6a3512b56c35d06c22e52b41d14304a641ca83ad1451f62121c8984c658dda19742f683fd0cc25874314863d0112087c3c382a52e260c2c189962d0456139c9be84470bd6572cb569683123a319483a82532291369e6d3851d17795cde12790a2ae6b0d6c5df43fd85660ff2542c0110032024a4c7d735150a263ab9ad735130e145c53f57358a3a143c4c043fd87fa357ab99c2632e6320a443357299a8634541c98c34a8f7094c7f24d1f8dda0c421fec3fd28f61a2415785ed2de21a1433086650f2a18a4ad3836d2c8e347cb945647ac8e48d2a3dc78726fa51eab97d675230e10b48ce547bae5e0ff42f6947b055e59941b6572f8bda0ff4b0d82a52de256d2b66d6cd25b95cae009801b012551ee032947aaceb109c21991b887fb0abc1fe56419fc64724241919aab6b428412991dc8bc7178c34543fd8cc258741fe4d1f8a9211ea1fec33906da347c1fe51eb881a50ea68fc76d0f0e4df4314863d1a3e1a24342962d2b6a111c27384d9062247ac11596acab6b18f42068c649a3f1e1c9be8d1f287631966328bce8d9b145c6de43fd8bda0db43b686650cc2022c3c3937d0c7a0ce43a5879d0f3619a4366844728760f6427385630a920c44115831d058a0b1c18f82c325ba527c6ee8121040606641fe972c8d9b17b422085630d9947ae16396408d9b1e542f686290cc21db468f86892de2578c1ed878726fa10943c791eb1bba0b1cada86cca3d70b74b979675235647ac2e194f4aceb5cac3029674ae5f2a64ac18a4e9a3f17ac68f572da2f25cae1299080ae531a14a78966cae435c8483f5727a9861b82b90c25322e55bc60319714ac07559c0e08ff4ac0341ec1299156abb346c412990929feb3fd41299032ab6f422c129919caacf3e6c1298fce8bdb0acc2f6550186ba2f62954c221255147ce3d895672bb12e361c98d128bdb1e3c3c3963d171a586c8f995010f2a5b74152962d04c2089c2f68d212c1e5ab28f9c78f0f0e1bb41578b8d2c360db433286610c5254043ce879b054a58b48f9868b25d2336a8f9d729044e47ca9b2c213187947ce3c787950d0a56dcb944b8d971a357e3c787872c7934862f682469a3f0a943454d1bae425bca633d06f04a23cba5c6c6612c3a0a94b168b8d04c2089c2f696ad2d06091a632c6690ac6596ca8f8c3d188b))) (q (ReplayFast.packedGroup 6 0x3bc2a88a4930664e4c45087f1022a0824c1ac557134960ce013801d0046005422a855312f9154610b87b1022a1fbc47c869b0c0a29422a6c551134a15342a18a39149260c6063920aafcf0f641ed97e7088d60ae344982ab05f287c39793b5148960b6077934d842e4d32c15c3db07ba042425e5829929601fc4ba58278cfa12d29dfd497277e3c1290bc109242d60963248c3cb04711fc6c14ca787422faa606cbeb181a329ac0fc36106ba2e8a8c1d14705e245da813d02705fe460ac0ec2fb2021606e3b587650f3d6066c0c851f0a322dc2c0cccbd0a3a2da22bfc51906a615fabefc2c306dd5a060d69680af8f0e54a554fc7806a00f47e356478c5218ac3cf547f8a3a05ac1a6947e86b30e8c1ac5607882657be3859646aac30bd4178917caabf198c32c85b0a3ff0c1c1b74d29892a55ba682c7a723fd313690c8642981334146268c09074234a2626c393189954b62ca952caaab05641885553890244f2238c10308e104061dd8101016a080a684c3a31a11548626884eca5a305d428352cd8f765552960d7f51fc948c62b291218a6213b288dc4d30ac944661ed84132c0e16c288bcd410a1e34f2886c03b07cd03ee07f80fb08f144261b9952104d911c62389212a20f1254a7351058eda5eea881c67d2ce5440613782a0a1ff08342c050fd84b63d1221dd5db1192222421d4eb7842e57ca46fc757110f4b0434a481da59a0542408c70b2bdd1f6e20697a88f9309dc3a2838e8c875f7c97a404d890e013487845d98c6a14dc23d45918716548a1ebc59f0b2e18420d5c5372e7504ce0998810818313c42ec83d30e321abc0d580070816220c3e3887f11fe237c40c8eb70db1013602684e7200d013623f804d001e03041eb859107ee17348884591a22210fc87e43d787ae17dc06090fd08821636c0f8f2887af11fc026800f07ae00cc0a483f70ba64454887940f0e32100e35794be87af136488641ab8d5e17642de84f10e32132445288a30f9223f4ab040c1835613641e982ff120a206c41088a311fe443409486af01820f5c20184c887af16f435786432e2106ae2729114809b13640264087830e04a41eb803300a610bc27881ab0b1a102c44387fd0fb6002c0a780bd010d06ae0c381290066014c27884c9303a22aa026c04d03564432292c3d700a613c400588ab0991013602685950c3a11fc27284d91e52443c886911529ca538c22083d7025216f4357911121fa13c42ec8590809b121423f804d30350fd617f89050fb2208c06387fb02a10136094848508fe139402681ab084a3ca4881910f222a5394220847b08f2444487e85250946176427890ff2f8d06ae2728129029206aa026c4e5025201340a4847f07ee015c0d5d10f281e061c968404d8ba64454242847f30360f641fa859b035600a402680c182520f5c01982ff120a48c4060881a83570fbc2e685d30b66164c019848509b206ac88391052212442c357871905fe52fa0d5c019024a052423f847b08f214940d584a302ea108440e911b223e4484880842d0bb213c4aa950ffb032229240ec2ff120a206c410881d114623fc3e497c72232445c87f8719085a1764aaf582185fe4b42c0fc25f222160763fe87db029e031c043581ba206561c886581990fe1012aafd55f0dc1605e17682fb05fe4002808d01105d60be48765011a0520b9480841b781de15bc433886b0ffe1fbc0f4818d036e043a9bdd37b022139360b58e4d28654b6610480c725b11d7e1d186d70ebd60561c993809803066c1cd81c697d72fac60696bf18015356a6a82e5105a206c98d5813893253929fcc57527f160469f882daad9b165c33341df83be5b32ab7d58709d90a5e14b928c83c304a471b82f90b1655ba088c11103c2045abaac7ab10ce21a448688f52eaa1ca2c07c3b102d61fca36ac6d50c8a1d5ac06c1f30715602e3d4819d2a65602622a9804b00f1c1419a8337058e0dbac02c58127f614b212ac25504b21ca2b0bc7412c2d5b063d296c0a6c74d8c9a0580386ba49b2c00c23501da19c448f93bf02295ffe1b192148f371e3c3cd87872afe4a0abfec6711ddf1ec47779494afef5fdc7f457fb86aa0d8457d57f986020dba4beca39146e00a24bcc97d12f200a2665c60504c5064e0c9821119950afe09882beafef468424391e6afeb467424391e2afe71e54b788334afe318b423d55d5abaa080ab64cfb12d9244c287dc2290505400e80190fb05d640da064c0350462534406457ef8b925fa433355b386ba56cabf6cbdd06b635aabf5d1df239212147f157e98b3a165430957e78b42166430957e58b46166c30957e38b52166c33357e18b4e166433357dfa46a4802beed43b241a4852bedc2c5065d5f663c7838aafaf17342f3843f0c2d5f560d181daafa700cc0e080ceafa30e6c67e57cf876e0ee418082d2af9b084410a8ac0af975aac3b746518c4219423f0c7e102a55f262ba8577087e5ef2a10d421122d5f1e35784caaf8b1744a7357c389265f0602380e4835706ac0a357bf83da1612343c3bb0d0e1e7abdec5e7083550560d79414a6ab00fc9aa44b1896a12c490957bb8b9e199abdcc363258d5ede0d8874707155ed62e785cb0d555ecea868722af63125401057a187ba173cbd057af87425b82bafc7870f0a5d7aa0ac1ab005111ce266941528de14143c6870703e6) (q (ReplayFast.packedGroup 6 0xd4201460b916e15b427884f90c15210e0fc879e898304c4160c3730582210c96a445b834a0e1a02dc45b07b20f6c214845b084a016c00e85990b42005426049d585e254e24a0d2851a5513066f3809088b7250422d80db0981116e4f6845a9283275401383d9002a0f7c4a0816709d927b61ec83dd2c8127ae17d82f9209d250622d847f13aa008c00a894101ca0abc4f6836f228125062d583d907ba25044e8c76d289d271e158848a9337329c6064941a3aa27448ca84851f99116e4ea85ab0b320f6422d91552a8a21ec43a882511ca266c4a086f107ba45ac1ec91550e96549c332917a928345f42b0894093370f648aa954510f62094a9c887511ca21c43e383db22c2009c00e80230b4200544e3899b22fa0bd448282ed2252439caab8563210225e42ab8a7524b64ce4536499b8b5616644cd49c78b5616644a0917d13371bc41ee916b07b245543a595270eda45ea4a0c027002a24140b3902288b7275402d845b1282266c2af89ad073a122c15792f09337009c00a81670b32402ca709302928327c42af899b07b20f6c1ee83df14020e6c1d089eb0a9a122c9da89c713ee0ecc4a092b113f627cc6c1918b13de468a4f9c7a72465250607680f9128225d44f949ef87b60f7c0b484fb0a0a27d2260d2f100b5116e1ec83dd0982116c8ca954510f62094a9c82fb05f2475c274904289830f641ef91a32a8a21ec412953905f60be48f484e92099116e4ea845b0ac227c222dc5ab004e0f3c1ec83db07ba0f7c17882fb05ca0be42b089ef2062402c80b903d0b8e551416c82d710e221e49da9483063a1f1c5348a671ff213042f093d708b6204a4f7c5610b56009c00e8023002a0f6c1ef89790ac613a42ab8a75223e29b416b93392906299a4ead40113a9274624089d093ab0f648cd49d1890e3f824a6c61f0902193202dc3d907b646dc02d45af85860cc4197878d3019016e02d85af1eda11742cc96d70b4225347b6445d84be0944854405b9eda5b5c1ed83df2906295c02d83d904b611741b1848b12ee2984108816d0f5e1be41e388670ffe24344c196190e49117612d914080b75b5c1ec805b1eaa0f6412f89d52355016eb6b805b13de11744e882e504be27548bc445dadae016c22e825f04b609444ea9149063a42a24eac5990b4225366f3894d00fe25da4e8c5990b42097c128911d20d21854153931888bb16ac01382d708ba09442d7906888bb27bc17282eb204627bc17282ed22fa28244f782b9144216ac2cc86f10b56009c16b801528b6059a02dd6d713de16ac013805b05ae3b4a02dc9d11e6e171c01e96d713de3b4cb6b83db07be520c52b83dd1ece3dd47b085ab004e0f3c18e82d91e1e0dc402d983909860fa443887c70f8a11749eb49d1adae27bc17982f51e0213a47be49a58ce219bc4ea982b14c925f6338866f14f660ac4f2494b8b7e19349208916912b08441ad96f28aa31e343b7448b8aa2122c52a8027003a008c00a8975112a252a4bac3db07ba59b244ac48b14aa22542a48a44912b225451e8a49091629542a689d108aa4fdcafe889b1132287c45c88c50ee22694a0482652d691dc6483877121fd15462a682b50916295400e8015004e008c2a8894b8abe25f22a8c5511296225452482170a9a27444ba8a4527ee226446285810f5a29424bac48b29412256245855514a91546b608a3c8917122c31e8551134a0f641ee8561147222544a580db24f922562458551134a158451c8649149a152c5228a0714921e9c2a689d107b60f7410b8581118a22649fb98271479122e9b28a3912ea29342a689d128164e1c05d96c1147a4fdc22a889b112a122a9c3ca0714920f641ee9641270e2942afdc0ed2413085c9048580a81715444d2854b14894d962a8940a92eb281c524854d13a219c49b28974a96319c461e4a07b06a15462a88a070aa62922503d5fb14a21e8c503854d13a20ecc1ee83df0ad208349c38583118a233446c94b1305d57ee2a689d107b60f743348677096a28f29c3c51d12e915463a593872fc21544b608a3d0a7e57ea2a8c74b270e5f841ed83dd304e292410687a7147215344e883dd07be28f42c088c5118e226494788ed27ee4fd452293b5143e30042428550a70f28e42a689d107b60f741ef93870736287c9da95fb147a5b04526941d2cda252aafdca45147215344e884552bf649aa9c3ca39036a008c1ec801507ba4e1c526927d05660392b60c3db07ba609a9c3c54d13a20f6c1ee941d12964e1cb368a3ca70f15344e886710f4a0f741ef856f270e29149da8a1f2d82246ca588a0714a11536152854ca6b31eac9ac5841a69616029acc0ef0cde18149ac583f864a092ac1ec217187960ee2b7897eb0730f741ef8a21276a29627d0c25f1f4160dec1b8a9b0f622a8ac1bc7ab0f5a2a5ac19c21d07991536151854cb05314444b156f98f565036302942894834e4ca068906940f0f6c1ef86fb0df2281ca418a40a943152452a454d854e1532a05c561134928d628c96f88a9b60ac51e8a4d0cde252c07783d907b64bc42a68a550f4a60a4c168a49306660dc08a940b0fde28d447c94a10d3560de104855b134960ce5268a550f4a0f641ee97e1147219247ac8f692ec6120c47c87ef022115461cd94aa8a9b4bc4526894b0aa229142a680832dae28d22a8c94b30522934c158a3d0cde) (ReplayFast.packedGroup 6 0x14f454d89c1152229ec50088c5116e4ef41c58a308e9f1d3c28d851f15351d3e4c48519132112961ed83df2f7e1412231c557134d0c6618c835389162a1c2d585990b4e16844c0851d08c50c6618c89b3150e129454586d9074201641a98a7d0a7e4f2c54043538742082c3d782b70e9e470c19c871d06a657e44fa814906111d3e397819d0742082c4358865101623b44fb81c7288a1d6c09398208db30e8410587af0a3a0d7c54091c30aa614fc435886514ce29f4405886111da06740e3926b090a5112252ca870b5616642d385a10aaa1292265c3a128924f84a344463a5622a0218cc557150216ac2cc85a70b42118a02cc5ab0b32169c2d0831900b2132c4d985571502118e2318a8689eb009c00e8023002a13d42b086b394da14444bc44cb80b2132c312c4ad153614444c846238ac613d6c1489b8838b0f6c1ee83df0389132e2ab89630a2e27020e2d1d109e246ca02cc4f500b2071425384cb09f3145c27c44f5899601640e285130a2e13d409984f9018e15544ca893907424df43e0848a89f3009c00e8023002a13de2a9897889eb0e74279d2b10915132e02c81c5095b143c28b8988894f13d444184830959071602c83190b5616642d385a1038a129654084638a3a26020e2c1c50aaa2a2a0e2c3d907ba1d2c2a98a67038a254c65b845fafc249f20e2c1c51506507437e854d13ad07160e2941b0aa6299a0e2c3a1138d016618c8a87038a01642a9855508be15342458aa914e2279415882af154650744ae445f87422aa20e2c05909ea220c2568483025f154c538405986320f741ef8059025e2a0453e820d276a15245128a8b0e624e543d3839b10a6213c0a4891b26061b3c3ad412f80b20f6c1ef86b30a1a04bc4418133038a13c417d82f91fb613a47c541c585f60be47f684e91f1d04ce1ec83df026613c4a0f8fca82670f641ed941f1f8904be28683d907b60f741ef812f038204cc0e2941f0803464c2789184838b0f741ef81c509e2410417d84e923a507161ed83dd20720bec27491b48267070428685ab004e0f641ed83dd07be04cc278840109d227bc0e2902a880313c41ec83db07be13b4200918f05f627b2200c0a1036a009c00a803709060f94438887d08c61624a7a82dd02cd04ce28683d907b60f7c26584e9026647048c481b985f6507a099c1c103721434106856d09ee13e409987a70746507c05083d907be3a548d480350e9e23dca5f881b0b1e21f4252846482670f641ef813323520bec01a85c52e4e23da099c0a10ada0f3c1ef803709060f94438887710fa23fc231845f0b12163c20084a70db21f1476a8132899707042d5802707b20f741ef89ef205e0716a0f82dd05b24ed4548412f8a1a0f6c1ef84f5014212b401b848307ca21c443b887d114623fc23185890b1e188c312916f041a15b427884f3099639d4094812f038a407c40284e911aa45943d386d8895b0f641ed83df09591ace1ec83db07ba0f7c54693b50a8e15245158a6d153e0e6c27a8883090612b68a984f1229d016618c80590d662a0453c89890a2a12b452d46b386320164359488387b60f7c7dd84f11f7d2136a7e97488ee30eb462b884c8d671acc288850d0e0325fc25689768d6716ac2cc85a70b4229dc4c0851b14ae12b64ba84ac8bbf031c6ed44ad87b20f6c205d2f1089101660ce856b063216ac2cc85a70b421dc42af8a9b041a226c2a6848b0c162a2c4eb872f0f4e4f6c1d9867701f2260446288d1095a146c45b87d511aa603c29580590bbe1acc38088830815182e288820d033a0abc49c80ef132a25a43d386770c1612b244dc89b151625061d087b5041a067498785810292231c98188ed0d9e27c244dc51111364f2a305c60b286d226e1d08994909b21ac4944771863212a454d44f587b60f741ef915d09e245a2254c19d041a1dc42d58027003a166401185a70b4200544c0897908aa13d44b4854d0f6a1604c0288c50ef2226445b84a909e214a227ac45507664fdc33b80f91136319445c84f50a511dc62888a8686330f6c1ee83df2906584c28286f30f0a1e343ca816903e607b40fd853d097a25044a28319109a2124431896b13222a4453d8a071382081c0ce951113ca15348e18aa90abe15545388a9b08aa1dc2503c3db07be1414b0989910de605a44a28319109a23340f687851402489454d4a018426158c9ed8aa892d70f6c1ef94832c261e1428281ed128207ec1ee8795097a07cc3c6853d0b56009c00e8023002a281c28e898512fe28244b1856103b651b44bc84e905ae28044b54a098a3a0f6c1ef850503f60f74b098795097a25fc0f9878d0a7a26143798169128a0c644248863109a08340ce9511133e25a2503c9cb2c261bcc1ed83df29061e1428281ed128205a44a283191092218c42681fb07ba1e5425e81f30f1a14f44c48a8d14f2281c4dc8207033a267ca8889dc940f16ac01383dd0ac2076ca368a6d09d20b5c4fd8a0188aa442c17d90e2935b154c2ab89ac9397584c3c283db07be5524282499f814615324b6c45524d525161ed83df0a0a07b4b098785290625b450b851d142216149be85570aa6155450a8945133e282c50d86fd283a15344e54941867225023b8c8cd10c21dc24fbc3dd07be4c5c4f98a25276a29f24f9c20b033a07124f8c72f0f521d6a4f7c3db07be4024278900493db))))) (q (q (q (ReplayFast.packedGroup 6 0x168634182a08b33181427c41df8016077a068c7ad01a1064637d816b0ffe212c486819128661c942a6c149292114a6344965289f3086427bc66f080113d6bb088ad2bb913ce0ec84c1815a4eaa256ccbd125e32a2255c0430121122e3d48ddf0781118e8db848b08c6109c7ae44a9870e1d22253c39f1871129632e86aa89173d4c231c42f086a461a22fc39b19710e3e11582290e8e0e3a205c20b041225220f0c1c103c110063d98de087f7172433343df842220044c143dd8b860fa21edc3ad033a54d21ecc73d25fd0f3e3d58603244d0d4e10896f2833f067cc0443198c7a4f520e2c1fb097904be10b934a81ef377c49440f385860c2202dc89f10c21154255938a80470d7c8e1401d87364c5200ad6a9118d002e02d800b01e6189400e400b801603dc65b8023002a154c1e740f781e600741ed812f08fe5f9ca9f85552fc207142898aa31552192418c80f7084e47120e2c12f2fce155400583530176297c53184630c9207142794353afce0d4a1e7c55701c90d4e079801d0a7e2a442898a58838b082c3d98f62825f04bc07984f9003904ce1d0980a81e703cc2ab80f302660f6c00583d90892036c97840f387b60f7c28281ed2c261e1400583d901e64894099844901ba4bc2079c3db0016008c1ec801501ca272c07981338e9e14a44bb401d803a0d4a079c11d089100762d385a10b3216ac4c08a870a3a2a042aa8557003a2a2a02cc6b90981009e3029210803b16ac2cc85a70b4226044d986d9150d002e079801d001612b454d401d801614442868977001600740e2847f01e616642d380270cce188c00e800b038a16642d3847f004e199c253850d0a22143c27780590a920f3c49c80c705ca04ca1e7c97512fe12a44c2402787b20f6c223800b003a1a940e2401d804e00741ec83dd09421a941fd83cf00390fee013801d01e6002c2008a5b08165b0453c83fb07b20f6cb3a918688170f641ee84a48803009c27b801c804f0074079800b07b20f6c2008027079e111c52d851513110f3e005850d07b20f6c223855f0ac2151c53189a7079e2962200c0f300162a5c2af85610a8e2a9c4de8a8f079f143428889410a9a122c305870085731ecc34d402781e6009c1e789dd076617dc00e800b07b20f6c1ee84a1080259b453c80f9081623e415c440b931213d42af8547040e2a7c62b8a8c857318f415c86950f4a157c54f44018c7a0ecc2fb895701da1a5c2af85610a8e23e454f89b9151a082462b43cf81e6009c00e800b07b20f742a684a10c7a0ae42fb89890abe13d410897af153d0ae6337867114f260ac4ee40278bee007400583d907ba009c15c874326c50ae62888938804f17dc0058511003a03cc1ec83dd12ea128431e897f09ea083415c401d81e6002c013801d0046005435942ad81de085cc2040f381e6002a0e2c3d907b60f7c0e282ad079e12142008fca838b0f6c1ef8319038a120c7f584f11fb110062788fc4879f0f641ed83dd07be1002156c48709020ab218cc3d907b60f7c8d384f1231903de1ec83db0866571a079c0f701e50ab61ed83dd07be3f542788fde81ef009c00e802307b200541ee85170a2625dc2aa855312f2117c1ec83db01ed03ce1ec83db1322145453085550aa603cc07bccb7081503ce53883d907ba117a005c319001603dc4d68027003a008c00a82ad01e625e2156c2ad079e15844b143cf8a3a15844dc42ad8ac2270207bc3db2c261e541ee83df0a0a07ec25e81f30f1a14f44a283b10de606d407b82ad0e9e15941e7852909ee60dc33b8a9b15222aa4551897d0ad21cbc46c88cd21fd19de10383db07ba12f41d8851d069a2a3453c8a97153e15ac0ce866f0e5e4b8c46a80f910c6267c4ee452994b6147453044f787b60f641ee8447094b1a9425043cf87b20f6c1ee898912fe25dc1068447094217dc31e82b90d4a263215cc66f0d250ab6013801d0046005427b89450aa6081c1ed96130f2a0f741ef850503f612f40f9878d0a7a0ec40f6878514e229a45328a750ad606743d1872f0b0a4df45378951134a03bc97140f78aaa009c00e8023002a03dc2af897881ef157c079ca6d0a3a29c2005c3db0632584c3ca83dd07be14140fd84bd03e61e3429e8945076205a4a418059079e0f6407980f7306e0ae433b8207055a2a6c5488a7b21fe11544628fc7116e002a156c47f07ba0f7c29e82b70a3a29e454b866f0716587a07bc9cb063103ce1ed83192c260f7c28281ed0f0a489402c8319094a0f6cb09879507ba0f7c28281fb097a07cc3c6853d128a0ec40b483cf07b219dc10380f315362a4453d84551f8e002c45e88b7113a23149fa858113ca1ed42a640f382d20f641ee851d151a29e422a8fc7033a15ac10383b1079e002c45e88c1113a1fcc9fa80ef13ba0ab44ab400b833a241c29487790262531c63288ab01e603dc0054677879e0f641ee8989132226144bf983b0f5a08340ce845521fe3f1c46288b70faa14a407980f702621f34a6344a5894a0ae61ed96130f2a0f741ef850503f612f40f9878d0a7a25141d886f3057226244b18991130a25fcc1d87ad0ac611544ca872f294621ac46c867712d2153410c8347078d0ae61ed83df0a0a07ccb09878d128a0adc3e2851d1372214c4fd82b9071628aa429c1ed03e651b23e2c3db2c261e541ee83df0a0a07ec25e81f30f1a) (ReplayFast.packedGroup 6 0x168cbd849658502255e1c783710456089c114906b20ba203484d8627014a4b54173882d1ff6206c2739539212103c604b83a1074606441158229070e0694493863d0eaa0a0c4a880f108160acc06e8a4b0c9228da4a8c38f044e08a482f84e5101a415482b89438902360a406c00b0b5a166c2d485a3101903c60058621045218f414180bb071e0dc42d6822b0b3616a411385a30b8203c483684e520c654e440d882d25aa4194406c497004103c61c78097148615ac1158229070e06641c4872d06e203dc49b852b118220340e182e70072049c0788231301e3a9249bc6b91d5254f2493ca05074226721e0c09701ee249c11a83c0924f08ac1148387034a0e243968191071e2814506892713390f061138191012e0f0416e833d06ca41ba493c20b3016258c9ea43c1812e0dc41c7822b04520e243968387034a089c829819901ee24dc4d18999136a1ea41a183c110d6218c4328861252a23b49ae848b0eba4e2c367892709020c44273907a926f002c113822920a608ac1c381f507121e3c396838f06e2025c2d6859b0b52168c49b9085127e290c4a18a37004241f422a92131475250e24a849920fa41ec96a92b72a7124fe10593d4926f025c1c7822b04520e1c31e82830176066449b8a430f525d3a49bc097045608a41c483870c7a0a0c05d81f50f1e03dcc058937100a4a5445b935d24d628ec2299212926f02ec0cc81c7040e25c204bc2af012d0646115822704520e241c3878d2bc1025e07b822b044e255c4a882b1012e257c55282170f624f64a4a899300fe1444c008a891022286204bc6930562255c4a8809712b2085c2cd85a30c261e9c115822704522504130819113fa0e641d18a2d08b626ea0c8c33906c62a844c58a130a3a0644b1840978d26255c4a880f7044e25944b4894104c224fc1b1894312b624dc11a8605012d25a615897e4910f221ca22496581ee1e9c9fe49638c7a39224aec2270452094482949578562155c2a98952927f08ac114893f07320e8c4a3845b1275254e2cd85a90452199cb48828292a325544c3807f05622a7454c89550036004c54a87a5011a261c10797e5044e098419c80f7045618145bc8f1114fe08d44088a0e928b181434d4941844e5c3a49ec22b044e20442d6859b0b52168c4c749258f6219bc9ab949681ef03dc1538924927351ec7cf492581ee0a9444149199232089cb4182272e6d246611385f704ba5a0a46cc01b044e004c0468cda915b08ac113906704a6444244dc0ef2eb5220e00d822700260234bf28cda90030fb422347cd936e0e4c51447c59292251c1c9893a8eb35b949b78e008e9f08441ad84008e870854b79472586ba181420047018a8211f236cc35d137d1ace7d08edc8d27006c009808c8d0707ec1504677872a5d22312c0831edd188e31e828289970d6cbae411788aa290207bc117132e19dc4e7862313ce0e8407b801b044e004c15984cb21f61a9439244cb8c46279c33b89cf022e265c07b82b30742132c4ed80bb2d22602c2a089d88c4703dc26589db022e08a432e828305661564b4844cb822e265c07b8677139e08a43da84cb13ce16ac32e89cd0c460a0a265c677139e1ed408b8997041608ac11483a1099627341c7838913b21cb4c0593d5017618f487d44cb8cee273c08b89970416132c311c0bb2cc5169e071865f21f5045e34189cd01ee19dc4e782b3127a08542ab89db099602ec33b89cf042a1ed42c088cb0fda24bc12d8116899703dc33b89cf21f618f432e89e7072a1cc49ea40f7845603dc26585ab139a169c4cb86230d262712311c6230cee273c1c8855d2bbe276a311c22b0db1169e26585ab139a03dc33b89cf13be1ecc115820b0b4e0e4c188830b02920ce41e145a7938a189426585ab139a19dc4e789c5073a082c4ef87b30d660f0e1e1886b10164c5a265c0f713ce169c4cb8701138a1d0c43588631016213c26589d9071e27349ca874f02920bbc31144cb8cee273c0ce84cb12c91c064f38677139e169c4cb83a1041603dc1158701123221ac405831102921d3c4e6838f13e627623a7c677262e273a380c677139e25941af89e08b4f03dc11585a70db30ce436c86b38cee0d3c4e745a793ce277c2d389c50cee273c34189cd072a38043808683139a1cc433b89cf072a1ecc43288ed0eb21b5c4f045a78d6603de33b89cf0b4e279c07b83a1072a265c34189cc81ef277c2d3874f13ce1b3c33b89cf0f6603dc4cb8683139a1c043988759124a21b4700822b0672058c18440f78b4e279c3678677139e03dc4ec87c513e103de33b89cf13be169c4f386cf0f660e3c4e6873101ed1f16492886d12511d3e2d6859b0de11d0e33b89cf28d22592341c22b0452116a2d3c74313be19dc4e7822b04524c343a785a70d051d0e3a1874f8cee0ad23a1c22901b61a0e3b682828cef0abc33b86828e4b0234b874701845218f4324828301c6274a33bc96513c219dc4e6822b003608a400982af056224f404689df2fca01fc3028f2106e63cb236cc30b13890636107807f03191ace115869382c60c42341c01b0b36089c2d18013011a5c3c15886128cef08ac11483870712259411381f30f1a0cdc4e489e1055e24f4af692b113b518960a689648c4708ac808460ba10e09447a6438f83620e3a2d5c22b04524c322d3c7b301760a944cb96631399)) (q (ReplayFast.packedGroup 6 0x53948ba848122a116a604b80f7050a0ad4114859b0b52199c14180db2b1a20c20e4c6a511b1064611482b3050607240c88a9c839302ec3ad8191916a4f2a010c0f1012e06440e480210aae268a010c021012e155cac640218042155c4e1455b8b3616a411480db0566156a010c0210b5b166c2d48229056616b406d855b8506156c33345ad8566154c41840218f52025c07b8285056a1a4c010893b01da0854ba4886b0fba1fbc05d8545821e01fc4b0402180161a4c2d6859b0b52089c2d185a70a8a008483e82511e85072607881c9110e201454e8395145123065398395144520164438229100a0acc45a82830d4a24bc19c8918916b1ed410c80f7017622d41ca8ca5128d22d607b8ca512bd201604b80f7050a0ad404b958d0b3616a411480db100a0a0a443c0972b1a166c2d4822914a6291c3d3828f05060f0415988058ac2199a1e0c0f7050a089c4a482b501da085c35285812dfa4d2a0e4c19101e2025c0e489a3143a291c04b8a530f4e1cc4114828f050618f4a55892310c24e7c2a58a42851f03dc05d80db2bf625220e4c3c10f520a3c43288ed03911d6e07b888714511d4e0b1836e851f0f149bc963e83931ea40c880f101ee08a40e4875d0c7a0a0c05d93cb145226dc06d888683931cc49e58a28832303c404b80f7036a56340c888050ea607940cd8a1d145224a497c886b10c62194405929511da07243bc828f046a24f450141c98f5208ac114893f0eb618f43678283017607240a488c08ea7025c07881b52b1a0644402875310d6248c4948a47116a4a3c4639446916b08a450e8a470e621e9c45a89630eb91d4e466809701e206d4ac68191100a1d4ca238a468ea7202c115822912522194476852d145222d45d380bb02920a0c31e87530d9e2306188981713d1221e9d4895490135b843028a98900b06440788805012e06d4ac688090e6206d404b80f70b36089c11488310a82211431e9107127e41f485e8a4b14860a1c12987a5110d211607b828504523b0c14148318b36089c2d1822912a65f8c406c283023a184cb874809812e06d4ac680f7044e2874516820b0ce24e04435886124d6289c2a08a232fc6192484282532dc1201604b81b52b1a201450e892910d621849358a270a820acc297c22704521a4cb48852e900b025c2968809100a025c11480bb0506197c4bb4809812e0acc20548058336300440288b72716290c40487ed036a03dc113854105662524b4880ed021e09447cc47dd844e08a4297c2830d4a5c3a296c92910ca23b43d4819b04525f1c4b195328323025c07881b52b1a28cc04b8a5303220f069e58a9c832306d40c882b30336025c529859b0b5208a455287b3270254cc43580bb10c20a0c33385412c962a4a0c8c0f7012e0a1415a895f044e1a4cb878191071f01fc4c9419184523d0c3528283092e5a420b8c70108f103c604b822b04520e3c1c4838703221cb40cc81eb034a03c45298a191526270c1a1820b02e214b4460886d24da5bcc54e8585154905c607b80f10322286411a809714a60d0c1158229070e06944e1819902e20a0c05d83c1073a27fc4ab822b04520dc4113852f12a21b3c18884e712864152297c5c101ee0a1411392d50c4e20b440d88e30c9608c4346802f056a047478643c1841650941df42e79016071a0b8c37101e2064450c822b04520e1c0d289c308a603dc11a8097044e0a040b890531f324b543ee83c082e303c40c88a19045608a41c381a513860a0422980f7046a025c52981eb071e089c1ce81711f260f043f18965104654e482a417181e2025c529822b04520e1c0d289c3073a27fc1b8819114320a0422980f7046a0d0c11392d50c4e029441987e302e20f047ca8f971f460b9c1838f828783166c2d4803512d6199c53982b3018e257a0b8c37125aa20b440d8831108a03c40c88a19050203dc11a822b044e23dc47080351f2903c61158229070e06940c8809701ee0f04493823501e2268c1a1852f101a08ac11483890f1e0e1c0d2809713461ea42298969071e26d40c8892703e606643c1872d0f1a14ac25f8171125e26da0b8c975078e219c42581710a0e26c24bac21526fa24ea4b4c0f7117a230441d886d26ba49b41e389af136e085425c893a901b0e7c07b838f046a0a0440683710456089c114909b20ae41943aa85c10c42427449b84db213114be04b822b04520e1c0d283c10322249c07889a3068603dc1c7823503d606641c4872d06e20a0c4b489a3073e26641158227045214bc7ca8f931f3a25d47cb8627014a20c441682e7108a206c7c183071f46238447b452f93460e7c07b89b50456089c1148979006a25f482b9065013e3e442c486732a7a0324297891f107e23024bec035044e08a496a80a112ca4154a9c848329f125e64b2882d103620cc3f1859b0b52089c01a95392a2a25ac84786a50ccd25962d484992cd616142b240f181ee025c1158229070e06941e08191124e08d41c4872d071e0dc41d180f112ca0a0c4b483a30456089c11489791f2a3e4c7ce89750c4e029441682e710363e0ca9c84e71f3525e61d083a301ee00d44bb865f12d6292c3f186710f4a208ca8a88f711bd25de2cd85a9146e199c06382b3129125d611382291f264b547ce496b81ee0a14113822908fe197c15a810d2a52032c050905692d3002c2d6859b0b52) (q (ReplayFast.packedGroup 6 0x3dc08240558ad60152115c59f0d950726b8197a8832319bcae740f187225afa052c1a12d1d024607f9212804302442b18020812f0ac41b6409180421554115822900424c3407b83b3044e024404b80a503920abc0788a29136e25541bb8373041208d40768e33153239344c340f1851e03c42b481c9055e06440528097012208ac1148021261a03dc1d98a2d12b20ddc1b980ed154239344c5428f83920abc11480f70ce20a3c14180bb1bb624ec77e860512b50a3e07b867101e20a3a0e4c1c9012e08ac1148021261a291c0788191149603dc173828301760dd406e8ddb0f890dd611480f105ce0a0c07b86711346089cb488efd023a17dc66d42e781ee19c4147c63d18790726115822900424c3404b87cd014a0d0c4974191814a025c048822b0452008498680f70562197415982830f8a02ec0c887cd039226841b982350686233c433886310964a5418b877d123d072610a80f701da0e4c0e488ce83230acc11480210cba0a0cb48847f05621a340528097012208ac986874b01ee089c4d18a1d06e60e5c11a906b0c9e23ac41295390936418a052c22b0452008498680f70766089c0c880a5051e0ac41598a0513460dd44a4881101da28fc49e8971149e05b49e940a58322025c115822900424c3451489b7141e291c1cb80a513f10a3e0c88097045608a4010930d051e0b9c5168a1314960e5c4fe80a586c60292173c191051e025c048822b0452008498680f70ce20b9c50e83731dfa17dc45642e7855e220a147c22b044e268c4ce89bb055e20443d88961137e24eca0689b0832308ac1148021261a025c3e68191133a24f436c9582832308a4010809704564c341c98a03032224f4ac040f18432085c10689a3055e24ea04bc22b0452008498680f701e20a3c5238a29136e082c04b895505662a54338981510d60b9c05d82830c7a2022173c22b041608a4010930d1452066c1734097851e03c452389b7078229ac115822900424c34514809101ee089c08680c72d223e6414182870cba2a5404b9814878308ac105822900424c34514819b0cca0a0c05d80dd12aa0b9c43597490f5e2a621baca1d0336268a147c0f1004203dc1428229051e0ad432e82830abe5a4215dc6ed06dd0a3e07882b3051e18f49e580f71346292c10694b0851f0acc2cd82270b4608a440640f18036004c15782b1011a5f944a040a5804208ac052409181220abc00d82270452004c82c8251011a3c72048c0f7050a089c11480f10122268c523820d051e0ad452586711dfa30f42fb863d20b60a0c08e8f1c851f293c159822900421974141969108fe03dc4a480ed0d1a15a449a874b076608ac11387ad051e281411a86fb20a6414482e828906ea0aec32785c110761e0447186730cea205a147c7ad004203dc15989490452197414180bb277e28ec33e87b7094a17dc1158227102228fca148970812303c4115822900424c340488393136e08643da828f056619743e28283017603dc07682270452044c82c87ed049e21a41e3428f81e202441c980f7050a089c11482b513760a3c31e8283023a0e3e82c82511e390a3e07b8671136e1ed410c951f27920d0c49e899c812308a411390530b36168c04882530c264302048c22900421d2c34682b30cba0a0c861969108fe193c47488790452089c829801b002625741298f1721820244bc484252a8a42ea078c22b045200849868a29045608a4010930d134203c450e80f7050a0ad4115822900424c3407b894701da2684106865d050602ec0c881c990d61fbc087807f12dd0646c018a2e81e308ac1148021261a287407b82b3145a19c410692bd1dfa24bc462825716e90296376830a812f21a447a886b0fde03dc11496ed12c64f7a010c0a5032200840788097039206d4ac6828f056603dc422863d071e287452586710f4a0f0496194448783043423f8a430a82291c1068d052bee4e94a77803310a2224a1c7c8450c7a0e3c2968a2c871f082c07b86712dc218142968a2e851f025c07881c9036a5634052819101ee294c1598845154a18f49d341c9832207242b089c283930644078809703921584ac641c98322029407880970566211431e81c90a9e156c1478a1d144e28a4397821927a90a3e159828f2dea291c1098970851f1cc42a788450c7a0a3c523948114850a3e18c88448393025c15988450c7a03dc4d189bb0b5a19c44db821926fd02960c880f1012e03dc1428229056a169c32f958d050602ec05289a3138624ec3d480ed042a0f1443587ef0a89029607b80a512be03b4078809714a6102c14282b50322169c114865f050602ecac681c9021e1fb4434936b13250726052838f12bd029604b80f1032202944a481c901ee25240768a1d08160a1411482b50cbe0a0c05d810f0fd24a3c60041c980fe25c2052c097081603c407b8285056a06442d382290cbe0a0c05d958d08fe0084494980b10d61fbc296894701da043c4ae8627014a53bc3e9826c832303c404b80f7050a0f0415a819114a60724ac6852e839308a42ab828e832303c41e080f7050a025c15a85a92b1a155c0e481908b5303c41e080f7050a025c15a85a90d2600822d4c09701ee29cc5118a371182253c3d48677275a21ac05d87ef0fba01cc45f43c181e20acc2d4428f948e1e9c1e0828f05051a4e113907f04a609448b98f450d4a) (ReplayFast.packedGroup 6 0x16d23cbce6b130e04944e381f90a2e1e5c454c15712de136c128941f13091e5e26e83071dae13c445441f9930e271c0ab85710aea07e45e681870f2e26de18389c28f2f055c3c8ce3109ca27120fcc51d03f2139476741f9930e271c4e081570f2215d40fc896f09b61bb418189b717a60e2c5c5825113920e543cb8b989393055c7398e7f1c42171c999496f82ae3a7c71884ed0b8e4bcc78f896e9383055c18389c0938f055c2b885750c4d270e27389c0824b055c2b88575024a189a4c2ce9909e23a9a4bcc2a3048d25a62f3844883ff11242f38612824b39ac4c289b7024a139c180898702ae09440ff879786c61e5ca0f8e3a8f2f0a8c90741ff8aea07fc3cb857706da270c19b47f585220a0a092c9cb0d9e13b41f7812504be094476389c71c81049609289cb0d9e13b4a48815704be094476389c92f9225e409489330fea228c26484f112d20c7471e49799c3a0c744bc49cb8d9e137478f8310938b507c71149c3a5ea11224aec5970c2504964c381570aea15cc2c586ad0d621abc4e189c5030e09444e484d709b20494979895c9393270c3678e591c8613b418e83ef136e271e2f48613241e0aac1b649c58aea15cc9c749c389ba0c0472c49c1a83e3a7a4dfcd310a222e4a4dec49b2af5261e2128439085e3b1c4c38ea29377055ca0f49b784be3b1a4dac425283d268e2e189a293674c2419b49ad96122b34590499fa732263e153930893070ac430c497d82ae37cc9498e0892c315d42b98de9165637fa454ce090b6b0944aba43ff884a0ffc76389871bee10d474643ff884a10cc4c141578b6a26b44be83ff0b6a263c272857702ae566c4b0803905f239fc73b8e73084e25d42e38e0487ff267c0ab898f298a0ffc454498f8b6a1394274857702ae566c4cf8961131e38bc7128e2d1c3a388c213803d0b8e0fa443887c712ea0ffc70d41578b6a055c6f782f912ff13a46f1415792fe3b1c2da825902ad25fe2da85cb133e0b74274897f13660dba4bec5b509d23a0c17c8e2e8b6b25f474485b505f23b64718898f1cbe26d44cf857709ce3a7c01e89b71c12566c7568427291e21c43e3897507fe391a4dbc97d1d1216d417c8e31131e397c4cf82dd0f2207e412889b71c8d16d617c898f1cbe38c416e85b5135e38624bec2fb1d060bec4dd898f1ca20bfc71089b5133e0b742bb897d0082566c3c48e7703b2139c7078e73006a109ca4788710f8e25d471c83ff80c60ffa4bec2fb131e39444cf89bd063a25f24dec2fb05fe38844c78e510272267c16e82d706ca167c151824712f926ee4c78e5105fe388409c82dd0b6a383c4dcc1d92c4d26de18e920f245e50f24dac9611dae0bec73f4961897e136c26e8960933f267c735498f85ca263a4d9c2b12611263e15b94c5131d26c65608abd0a1e2b124c7c2b7131d269e0069434931f263c2748e20933f0ce44cf84e9134d26be02281d90f1126b60ab82531d8d269e17a8ece934b15c42ba8dc71c05224e3fe889293470bbc99149a185ea360a4cfc99f1c3e0bc4710499f85e60be4731499d8bce108a4cdc4f112ea5464a6349998c32265e1598094932b1a9430c499386aa0d3c5c949918082059a4c7ce8f1cbe0b94744498d8bd2185249bc373126d262e9c6847c93131a9497249878aea15dcbde49858ae215d46e34983a6e215d42bb8e9b1d1a10e43e88df2903b00ec40e498185420ad24bfc97905f225f671c82511bdd25e670d82511bc525de1f6844892eb13c492d4965806a52fa4b0c5730aea258459589651c5925c636f858f24a125664ac8c2a92df049c72f496b846655aa4b4ce5909e23952013c6f90f56009a4b2c2ff1dad25864b08e3105da38724b0c2ff05d6397a4afc1872569257635786b11d323c7c729431986321aaa4adc0ef27dd25665eb8c0e8a4f149c59e8395167d255e00792ac92ab00fc66f4953a41a50ea366c6cd1187230c5e4850f1785230e28888c28d9b36d43668bc692a31ac42de87550c421b7c47e882d108244224a7c5c72649252630d82da8e071c0c0ba8504928f172ca70448b8e5e122a4a1c517277525063d8869a927f436c1759014927b07bc912493b899a141249ac671080101b60369476924f031c940491983621d1cb1148e191a221b4ba948d9820e00a2467c0df01aa1a4a460c19d26a646b48e148bfa41a4864bbd48b5833a0834c0247038a0650ec38182d6915b0a9ca914885910a102202dc66f00b517ae2f5974a8017002ca4448878016557a441c00b2d5521460059354908b002cbe5473f80161cfa239c00b08e5210e00597a6906b002ca0a483180165f520d1c00b03452036005949e9013002c9dc480580165cd23f4c00b27651f76005965c8fa7002c6ee47cd801651f23e2c00b29151e6e00592dc859f002c167475b8016339a39cc00b276119e600586788db3002c8f746cb80161ce2363c00b24091a4e00592068053002c01445b1801616c233bc66f0c921e94397805b12461d5a313ccd315f516b624a88348b531b1c29984d68b4f027c06445a3890a121c844459b84a6478a2ccc2532031156e1f685648a9f00dc1f2454583ee210a115c597045514be1ae8598857319c415c452d877a266a252c79d0f3511c6077939088170864be643c1815a5f0a1bbc1732fb50dd624897c485cf1a04238428f82725f3a082c00b050a)))) (q (q (ReplayFast.packedGroup 6 0x5992652c0170845142e28597770b61324ebfd8c93069e0d5c5d04c9399262bea540c0432f3505d60ba8a80949b1c1c5264c99a0e2094c89b4c9386c20d745b34c658ba2538a62bc3b7040530363db86ab0f1e3c1a5ebc7852ad12f360148bc78aea04fc2764bc3866a5f7c19b4ba789264a2a5c5c32306d92df6363836c96eb14e423e45258d5e04a42924b3d87da51c2566c36106b63072554c415005122ee28e88ba954f422c2409096954b0d841ad8d36954700840144aa1aa022e7254fc25b1ee12a7657d8b6b0a3a331a54dc0b300512a666e396652ef6204254bc5a909d92a562938b4c95271edc3b74a9192c222ac1884a8f8d920c2a546cb9d2dce359a545cafb16d651ac6634345aa3a0d14b468b94868b0d14a8b4a898a322e82543c2f305ea412a522c9b1066529065228a40950718ec2d84a8189a2141253fc901250529f65ae969319151ca63d5872894f71eb43d18dd094f3172c4b086f094ef258436184ec94eb179cbbb4a51876e15cc2dbc5b714a107f63cc81fd0a1129ce31d884294e305740144a6fa3be3dc421a919e94db3ccc21a913094d71e3431d89b094d3261c3a44a678bea16c2532c961289d298e0a693a294c311ac9094a5f80aa10822b3c56715f5296e4e2824494b326c42b94a47877615cc3858a4694af446c0144a55844a0db419182028e0749843814a538c5629463a085b0949f4fe438385b0949b104c2fa4a4b8e9215ca524c2131569291e1dd85eb253d29166498edb03123ba2521c531263d29066498ede947f3ecc38c8fb4868b0d141a68cea93631c2438285b080bb01744d84a3d8df62df231ac6350ae528ee1768faa94734b242b9456796e633542b38cdc946f22ac19f49bf937e34ca518ca31146e460438e9178946f1c6c38f917c94673d148b9843122bd28c6896912b0e3244a2517d22124f928b60108a2b8f6e20143b74a298be260fa513cf2f2dc644a2195c233049a22ac19589870b6128960eb81d10405288eb8c836e94430b24014417d82fa080a50fc1391401280e5019176943b457c7a2842b22a1286e18e95048f9b58e43e64a19823e04641014a1780be57aa50ac1f503f6051a4fec73f13f9284ec0c8afa942302e40144a0f84ee18ea019c0330ff61f8c9a84a0d8c2e0dbc1b685e51e75282e349850494134784176910e940f0acc30c47f98252070401987f9019928161bf828294070bfc8104a0191560b5a4ffc09f02ad27ee22289fb0c31032605080c893f70acc4fd49fd8c6a11f24fdc445012927e68ec910f219e45c402c91c893ef5ccc1e349d3868608d44e949f5870a09ea4f8c73b036527be05081568fc300cc3f0955a93db20d423680b885bf24fc17982df200d27a682282eb221d279e7cf824f1f6127960d689e1835200a24efc50d195d277605a847a868b0d141af8cf093b744c40c4902c88535cbc21449d9a87e511a4ebc173028d238647095a28877084c042843a93a7098cb98926c939f210c39549cda5ee18bc25049cb8b8e575a4e4c79b138f041415049c580d6019c10149c383ea4a5c8fc868109751ad62e386b48baf0bbc2eb49c1808215da4ddc7c126f9244e28e87ad2ba2244ca3f49b78166080a4d2c21d265501b617f941e80ab015403649a380aa337a4aac05512a917ae02a85ea82030154080498780aa591a4c2c055303525fe02a95d492fb0154c08468780aa1a1a285c0550a1525be02a8f2a92d70154b2846c380aa1b0a4b0c0552ed9253e02a942e92030154abf48fd80aa4b3a0dfc055037d22ae02a93f0915301546af479f80aa519a09fc055027d1d6e02a875a8f2f0154671479180aa3d2a36ec05526691b6602a92e88bb7015436c45b780aa49922bbc055244515d602a921c8ae701543cf420380aa080a1e1c20b07260f0a2b8c03f2651156e02a81cd244503062dc83e880ab3b0406080551d8e094c480405580aa15dcacd8ea2824b0f8422340c18182109c09244f185664c22264c7c710e2553a1ffc063273104964dd80c180aa15d42b98577024a3a4c9e280c10b5a1264c0984d91d8e3b3c7518eb11d823aec38c84f11b4a370c22a8db681833a4c06081251d9e3b2c76085bd07fe136475d43ff824a3a4c76786af0936384c02a93c51d4613c42738e29025200cc2ad84c881833a4c02a93c5024a15d4a728ec71d823b3c7518ecb07fe3aec21687190b6e13c40608da487ff136474941f9838203220abd31b006a5372092c4e51d2501560fc80550ae237ca02ac1f91c0604941f081571c121c741ff84dd00a9055e01e81f9024a380c36e815709b637fca47887b0ffa176c4bf457189ca07e470185711c110ffe0fc8e090dba37fc35783fe8dbb10940fc89a48b6b1abc4a741f984b60496760812503f10ffe6f9803d12f907e60ab81f907fe15c4a0f8df280ab1b3c1ff85711be600f4a47887711fe21c4420887b1bae378c27684bf12c21ac44d1897d00aa37022b8c5c509ce13646f18dff00721abc094855b099213c46fb8de52f9225ac763455b82521abc0ab85710ae622ac45187fd11fa054c91c86dd2e2206d464c874b0ab50ffe2b88575084a371a0fcce0909ca37cc4dd842707fd04964c38e6b024a271c0ab81f9136e261c0ab85750b6a2f440c387908b6b261c2da81571152061c4e241f99cd604940fc87970b6b13642728ed709e2) (q (ReplayFast.packedGroup 6 0x406607189c2a02f0be4a9c4c4d989a4832808c3b91c925102806c79514d5402e2c9932e96cb2d9457d500989464f5a802c2d92c7225ba7fdd2cb0ae5392609e8e4899f30d2467c4a4d949a1b2a2eac3030ba9068600f81a096cb0d845b24ff989da55bc298938c83430ee43638bad040606842b24fedacde1b0462bc141027a315c16a4feb95f618243028cbe9e1b5bfc7864dad8a6a135a19ec33d1705368e5de8da30a2e36b27f0d1050eda54b27efc555164e3b627edc7b311353f6611f88869e773cecaa2415f8f76057a31ad63912c118c631886349fab54b4bdd4fc784364caa7ccd19d1f32472a5b4c99316d232a23e8c7d129e21a140484fbf86be58da7ddc1392d9d18ce25b84b528c607bc0fd8632831b1ffc0c64b6586962d9234ec5932a61142e34e850a9f6712dc1ba85492fe11dee8ec91e11e821dec8224f4b807a3d2a2d1d0910b463e6a7aecf5d07f53e8e30486071ad53e860fe8a4e94b30ee452c4a578cce15943158a56942302940d18a109f3b507c89b871922713e662418fe494af20d405c8a569f2b0ff4b574f9393623e3a7c8d08b1f3e120c84b4f8f87fa26127c5d20d088d3e263d592d8853f28a414f85729f07255c3954f67ab665fb27b1cbd91ec30d2467a4f5d8b3a165430a47738ee65a62234c7090e1626c423484229eab5e440464f4d9f5227bc8774f4b806a00e47c44e25834a389279bcf372a453d0eaae97b72a453d068228fe3038245c2019c1c100653cee92993d688fb5fa423e4f37af6e4c7a4a1c7a31285290e52184a092bb167c4ae4f2f8436076c0fb8985034d3cae276969909ae15241fd4cfb874233ea78fd3c322a9317e646839b18bd3c5e303860918953c469e1919a9e1f1f4c25d4f0d9af618146bc4f09808657d2783cc350c0a30da780c2c307161e345e14eeda5961b62772c20926b13b764d888089b6336c46a283a1186d2c9e2d296cc96472ae4593851716453b6e00892ee9db313b429f84d69daf345c30297289dab0c44162969896df2dbc57d4ed39da60be4172900c9da743a417590249d9f4c1c7234e93863a22ac7494a8b951633140b68b6a9d97507c8d54ec789da0c440a2894909ad3b0e16183889d830bec9e14e4792ae010404688092ff256924a8c1ed03b507e617c81f892870d7c4a1494b85d225421edc20b07b520c6243894a8f9b0084418443b8a3610ea34fc69f0f9916ae360894883bf16ac0ef422b8b4a08aa0b8c63902e11d063a08e4694f71eac53d46bf8d821afa4a3c303128d13ce24b84f29abf1b246af4ebb804216c236cc2330db106de10781b6909b082442648df8f4a237a758c03128410f6e2b583da9d5b1eaca464d298c5a34a24a5c621129539361d88e4c9d4f1eac9b34ea5ac0e50ea36ac7ab0da9078601c81e08ebf1e8c3af4ea3876a5d4274fc70b2b5d1f16b1087c49d3748649064e999b3e14745da4e9583ae07444aa4e938cb600843f486790be93a3e6238c430a2e2d1a63dcc7b17ca0e6c62e4e8d86c22c5a517c47f145d3a2694d91de9d07554c8a2400b8c7227740054e7fa1264f5c8c74e778c362caa380c70109412a0e0108a829ceb53a42764e73a22e35120b8c0b702e139ae276854b09ad398e72f9470950f2a1ca544b7596ea128272fc4a10a8e11f26baccbb1afa35ec6108ba51aea298e1038a62989356946824c19989230641cf83a117ed2da61ad8b68948b58243d38d6e865f2914113832e9cb7396c70183571a89396e7018caa88ef11d423b859d002e4a3272cc35d06b62d8272ac35d06b62f22550caa106b60d846b34c1999660e8c60c4c49989235a41ce8ce09ca7159429a84ec90135884404453d89b214f2728c6c30a0d39260a082029c47388cb164e4785960e22721cbbb17122f049218b429c8344c4213913a9c4757947114c07980e390465983971a05390672d839d1941301e60c8e5b180d38f68bc825f1e8d38ee3d186d70e4538e65ce85151aad342671f8a9088bf117c64d40f181e23422719c6930a0d38c61c98d0c950719e454149ef890a27ba544d5d315122e4a717c213172938b62a481b29c5338a477284811dd938a624384831ed13896059827a9c4733f4608839b1a8d38865f78ca90742330270fc53309d900563d380150b01293e52785729c3b41fc1288f449c3727149464e198c1e16c2709c7551ee529a66c19154834f069c5344e0f84160f1a704d20d0895380e1a7835d15f5380690682609bff1cf4549415f8e7615ca0acc15902be00a222ec45d2e4929a60fb8545034a29a26fbd3c31e7d37ce12d824f1e1137be8ba8fbd090e45426f5cdeb04ba096c7a44deba256097c7974db79b6e37a612e824f210529ce3c68a729bcf14fc23a4de59e9210b47a04de39e8a45c4217915e9bc309341278de091d323a443c95449bc309341288dea9bbf4a9c7984ddda292097c79b4dd7a9be08c26e8c25b049e3c3a36cc24d0db1370e2438d8292a7254c4084dc18f061e3c3554aa5954a2e4c1ae8bb093fb4a3400b89fc844308840914db7a0de094c8954db593622f0a6d2c1f301721b1a0d7c1f3035e1b2419b4d5f8706050416d4d2b871a06a45008388835f06bc0d687489a0b0ee436380290406050419b49dd906a2772673c0f929ad338e188932b05b5337e5ae823516fd05f636e817c996f1ebcb314ca7889e) (ReplayFast.packedGroup 6 0x2240108469005202cc101800b05ba12241b685a902f60c44152811d023602dcb40939d096e026408688530aaa139c517947123be055c7f1485389ce0acc08e939d023612dc132810d084a28bc6208a691812295c61688531a7531066d187f914ae3ef49e1815722b1295e6d88c7b1e0a291e94a88ef1d4d28e62448965823a0a0a3e6c1630f991b962ce92eb0b41122613f808b01120084090811b023a12243e685750052139c0d1800b0172111c24a862d0566158c1fd448984fe002c1b6943b0116008408d812106de11a41b6811d056612244c484452fd225742e4961d0bca17a47958301066e369424a898507f5122604580890042046c090836f08d200a416e836d0c7a0acc005844707c217441f68f9509761b94912853f0aaa1e8427384d92e365a1424497208ff3367c6cd851717691226ada82b31812047408689650cde1a6447c88970ff212242468455142207042c88a950a2e3102508cff704a6411a3fcced723b63f943fc904692cb33fc6058853152a145c61d485387423472372c00b05660dbc22383ed0ba23e54045808906da1b94273831106422612375d1d9219e472402c910e8dcb046c1598021023a539c52b41a7834e32ac5f883a11999175604584e90f9912e639788b4894f094c84844698aea3924188429b85f60b9488a42498d6225920d3c1a71a8e0e8c60841a7873a129a0d0d0f52346465402c90c6801706842a981a105364df43dc87870f061e14152920d0aae022c090811b023a2a0422182492e2e069c1b782dd06da0c54032842500420a0c68285a90016007cb428953097249f4aa3859f0a7e135c23483070ba911a621282dd2e2e1b9214dc2490342069c03282b5011a00fc14182731502110c1b6836f056a0a4414d8065011a00fc9828edb004211a418186ea857f438415f91528dd75c5c16e84252b9a1b9c2d8840f145e136c372d3c32c023fd4ab390f31c6d11a618882c71db109262218a81084a0924152920d08d11756a0f96011812559c01a82311036208442088ff0baa43dc15f91a48bab094c30290632982424a124c0210342069c1b7836d08862a0403282b5260a092432b8661039626c43cd89848493154c124459198163072124c36f05ba0db42128249084511a61b782dd0847507cadb42498d3a0084b8d86e72f42136c62641af9e9608c20d0c1a706de0db42218a8100ca09240d781a10dd60084211811d0236048404582a5050616a44a985910942548c23495e28b2300842c88d1e88470dbc540844306da019415a8957011a4c1401f828304e60a6c21181cb858e1b920d0c1af0886069c124836d150201942ea811d0236048404582a500420a0c2d481a109423cdca9180b70d8e072c01441a186da008414185a912a60dbc19c81a10b2315d401480b724fa16420d0c7cd050600840d085650052246442945d5834e1f0c5408443035e09241b7836d00ca0ad44ab808d260a00fc1418273052a2a4414d8422895f57342d84423804257342d8840f145e398cada429b9022175475241af834e09241b7836d00ca0a0413f80210536046c090808b095e198c332865913623a943e18d052d0a06bc0f98da5270611b421189dda59617aa0d7c36d1362601c19b962f035d12be14d802106de0db425786298cae19847c94591a8e256d2294c7670ec22962257c29b054a022c090811b004209fc1408443034e09241b7836d150201943e1869d0a521e543148d050d1612bc6d28a1112561592294c69d011600840d789532a8e024431694e72f7627741888203070e15d43ad832708de28e20d7c31f1c920c841018029130e06bc2b9429b84fe069c124836d00ca0ad414d86630cb23a942c8802106da26c403293051db60dbc54081fb066e0c0c3b9429b80ca4c140d382b5004209fc124836f06da109429486570cc226c4752829b0b230a84344967285370ad414d89848a530ad4142895704fe0a0416e8a81148e0a842d085292f761642523c69d0f860ad40fa81ef03f60a6c523929f03b61e34a28424986de0db403293d11452483418e97a50be6092415293050506089cb8d901f0f86390c5488886a03f1b944414e43af761f0c4c34853816e214a54dd55d243116a618f8e491536080a0d3c1a700ca0acc046803f06de0db42218a81054e197c90684a117ae370414188ad058660345e141a780ca0acc046803f12ae0dbc1b68443034e16143de81eb03da0a9c90685a91e020a0cb3386aa8b23507c8d09191218a4acc81641a780ca0acc046803f260a3b6c4ab836f06da110c5408339054e48340d3901f17ae37041418e430606254c19b910303e61aac1c585910f6e214e93e88529c8709946e08a9306220b0ca91927d1c8656d4b908d170a3a58b280fc2a7241a008435086a70cba195432d8a911d4a16c420795630aca24644298f919f32094c7c841a7854e0dbc16e836d084a069c6e082832c4a548c93e8e23a78656da0d3c36f06da1a84353865d0caa196c5488ea51cd60c0c0d345a98b0a07b43de806505664c1476d802106de0db454086a1054e195432d920d1d4a26c452c83370b520c0c2764b259732143c5d0495183e62542429d4711c45069e42980210d4e19543f489b12932069c80f495b878e560c4319295164a31d44ad8d9c90a72f5c4298336a03f07b4a364e239c465cb26d6cdad09d9))) (q (ReplayFast.packedGroup 6 0x2a14ad3972b2aee48349cd802b28763c3c2ce8f37145e09ec786837112321c0429a84d71b063d34a9e91a4939b35f469683a118410a7e005809506de03240b886ed06060b741b682b30c320a7c40885530d3a53c4adb84898852507a14fc6ed05660a949cd85530d3905c61b780c90dda0c0c16e836d001602541598619054a048408d811d2b4e0ce43e1848905060a7c4088dc71d1229a40b88f0d0ac227347d18f170742560c5ed8dd30d6e37224e6c619184a3b2cac1895b9a6e181469a429f80c62e2c9cd829f040616744fa448986de0324181836d00160254159895b102212224adc36f01921bb4005809505660b741b68619054a0c949068e432cca11fc2148f1081930dbc1b6800b012a048408d95a72e56032402083012af23124408878526fa025415984898c32371cada40c986de032418841719b0646aa064c36f06da579c0058095054a048408d811d05662a14ad38321019205c4141966704f6165431b94e30ae6157c2b087c30a8212220b8c49918c9032619c800b06da0dbc190831f063a025408d812104060b1caf382dd05661864152811d150a569c06482832a46599c13d96d124fa187431b8f0d0ae605c42ab853f09111f7668c8d47072630e229acd83235d05c63e191e31fca1d2c9c240c9abce025408e8a852b4e03242ab81b3285605c2064cf8f0c7a0b741598619021a1f0c2768d290a6a06cc0da8f2f0ac219a47ca85b301925c8430c895b084656dc2198f988193186478687dd22da03247e047dd9e1a1f7468a94791512086468d495b8c323e443eecf0d1a2a5bac67f45d5873e0e74615452993ba1082244c31f040628140d943999a060e646b442ada95e5d1c6604171862208ac6d6400b82e20acc156800b06720db41b78303091209fca1d852913f6010c5eb95a5011914a613f827d04ca0b7415382b300421094223860d0c1e1aa435189610b624bdc4e68277096a366c93e87f90b5251c42aa85571e3631ea244c2ad001605c41b7830306da0acc0108489050600fc04695a50f0a1e54bda895b14d5122615980210b9e1a9432a89b12b4a0234021844682e30ab40b8836d06de0084294827f04ca046c08e81210112175418182dd0116002c15287dd1022295c54b937d0aaa1e143c184891a0a0e2c04c84e516f93106604860518152df6b3682a5023a043421296d124fa31046cd47018e0245fa54bc0211e6e02dcbd487951891295e40882a504fe0b7408d811d09ca0084212844712ba172c7878f37145e5b4454b47dd8242046c1928b8b0912080a294c171023a0a0c0058171023a046c045836d06de0ab401085cf06060a943ee8a572fd22624b0e852929325fbc24a8da494af139422347dd8b9e0224b8983ff2736111c2ce852907da199a380d16d13de3f02139d0e505d640820b8c2ad001600844ab8edb056a518c1b6836f06061f746d5827f04e60a4c148817113f6010c2e98a5716fa601a0b8c36d28760dbc16e84250672111c51785f71b5e1c040b88d9e9b5f50ec2128e5f1a3936ae01089571db60ad41b783030fba0db414185cf1b56111c021808d16fa041403193dc9b572624984961d0d0652623eec36d007e4f4413e8b7d0fb9345668a8d43072a36ba533d3c3035e5344ab38ff52fa602848cb825321110ab6156836e8b37166c8524a3985f65ada4f5d305039e269a429c9eb22e10ab600582ad28760db2234c03f27a2271a156c4691db60db442982ad088a1a9430786a314ce09f451c93d10042391c2798a6a94cf214c15686a90d4a11141b682dd0042002c212833914ce0ffc5158dab244a155c10281eb03da07bc95782831e02154c1328a2f02e2366c3fc85a918f731ec9e1915098f736c463d87af28b23c126d5c46910a60ab43528a6707fe183c306844506da3b6c51c8425260a36ac9ff8e63945e0a0a6d5c36d05ba008472382830e0a26c431c89cd152f51c46cd4a39952e23f41908310855b214c1b6846912ae00840058a3914ce0ab401f93d10d8e601c13e895b27a237045eb80212b9a19e42fa8a8299ff350468983951b55256e01f89571d2a53aa156c36d17ae3b3c4ab8021067201cc2238043011a1b1c03193ff17860a0c67f96670d561e843de895b2fd601747318c45055a230a731c92f2d7a5d6a4adcbd700860234031895700421b1c5e182832cce1aac3de827b0b2a3b3c67f8073167a4e744ad4cff85060c4416188ac92b70084141831104ca0b1c16186792a461aac25a87a112b62c2c6a0957d1a75256e205895a94cf0a9c4294a3990a611a400586a70d420db401086550cb626c47678e930621214e1b682dd08d23b6c4ab800b084a0ce415a8a390bee1114bf4895d14ce33fc01f827d10a63b5473580e499ff0ad4a31895719fe11e493e8d9f9b362c8c3fc8da31dee16a26cdd27d1e213476a388f1099ff255c72f4a6794722574bf4844508d20ad41b68edb04fe214c7954a39801611a415a836d1db6255c0108a3900860234363810500c6601c53395cd14ad299e13f85d10f360a8252bc79b054209cc4d88a669473002c22348539db6255c0108041260e0c0436387dd820a4f720eac65d0fba1aaa0e7c04103aa073c4d145a99a7a2e5428b8d4488d311a41b7448983e60cdc1489259273511a651c802101160224090811b023a11a401480b328da048408d8a390116) (q (ReplayFast.packedGroup 6 0xb9c6524dab858e36aa79bc0190216392271cc381203d05e60bc8e389e6b45448b3848122e92a3e54785249e63188423b4f25945e5ab277ac1d9275538e6083969c9c435a84b618ace853f0a7c7104da5a4820f9a0eac0210f6e07525e9c1fb1b492d96bfd8b6b06ae2efa528c5f514a129de1048ac0937f085c1068aaa867b0cf45b24087810e1a94130450d937e38e428d850d173129b65e98bdb0a1e2f82510cd451a8214745ca4457a5da28841c4408788ae021c53b82a7241a0ac453684291549115e043845718911c0689b825f1e61115e0438a77054e4834afa8b8b056229b46e387bd0aae154c159855524e614fc22b87009d1b0a9c9064e839d6a589a728c6e30dd216c26bac2db29d24b4253cc0df01aa202253bc08704c129b60438450945725ac072449d94ea16c44218e5088ef170424e823088af41d494c8b90810f115c2ab82a708ee021c4d38775a7325c02043c4570aaa1ef491281f10d4611dc53c82b1192614fc2a981ef03da08142ab82a705661dd4beb84d909761414b8085e9251a53fc043477588ae15543de922503e21a8c23b8a790562324c29f855303de07b42ab82a7056629dc2768a2b0eea40bc6ba4775a0ea2e4475a94f32532135c3ba9774945729b48a0447788ae1ef429f85530aaa48940f785570d460ac415382b32e0217a45c5920d251a12eca7f84771456139c224846324fa1c02515c4570f7a14fc91281ed054e5c04907956d171617a4946801909ae154c35181ef241a12ec2ab82b329fe08cc2aa820505623a0c27280872d5a0ac415382b31bc228ac8128acc945728ac51380ed26ba20f43f7825b0229021e04391409d073b6422493729bc337841ad8e8c9bc32ad41ae8ac4981706240c58efe944f39545cb4a1f95562ad455f8133158d021e04385a916461fe40778a1f2036289c520807f1e7a3bd4aac8f34943f2f045db8b430ee22ee2380d76f0e0123a613b85b08a4b0c2ca97831288af0acc15382b108ae23a450f85cd0a49287e7419141123a2a9464996ad2fba118c74485e70c2e10842e594ff03b20c4a474cf9108ae23a42e684e12fae185c33d85e50a06371c79248e988fe115c35186a905620a9c159868d0a4a172c6f08c0b08c62a948a08dc72cca2e2c79b88e905ba287c97d86d71dd5302e1538c0a9f233e4422b903ca083371c8a0503d8b9a185c2f2867b2fae3c946e384d90a054066b9f97bc9f23115c15882a724aa3e4448e8aa52fba118c2f384210c2e00642e596989f23115c15391411d07148c6e345258cf65c0222bc4572072139c2728524945739645a9452585620c4c649445788ae4502291cb8b2e01021e799913b227e40540438fb088af40e451584e50d521a8c307860d207a115c292845309ce10fc15382b31d065c04119928d27fe1b3454385231f213a0e6f083c12032075c6209700945740e426c84e507e240f4273843f0c1e00842398505141607b451593010ac9149697b88ad2aba549445597b688af40e4273860d0c1e1a8c3548e830d4610fc25a860f0566008427284d920822cf4366805d1e6644ec89e913f202a451c03e84570a49410653985029d07139c6f0843f00420fc427284d906263a0c54386269d073a0c13c8a0aa07b0fb481c4e838b62210c361850297233a0c89848e99e26377c474864e952b58b4293851d0b21149e2938a9517460e4c5c85039854e40be2248c0ba41a5c022c8cc0b0b2136b600c8daca0573ccc0c39014a04b031c520502386962dea80fc6370e91106ebbd841a952f558454b4edfa03e3b7a785c24f1e15407e12f8fb49f834f0c89b4fb7a78644d27cad3fb24d53e4e25d810727313e468a28f4da16a4ae47d84f37a83e377a797c9010b613c966e8970a9dab17349844ddd93620cd220dd215083652ec2f7833482131a240844c499bba0974624410982120a82767d3e50b613a6e1a48cf09d2b08fc1954e93adb635da735c6a524f9391e1e681eb25c136be2b985eb0e1936b600b81b31389249649288c29b5726c41984d9fac66483a5d8cbaf0c0a2ec2626cc4d089d366e0fa82a09ae7392416d4d698366015268cd20d0891345603f820f26b134165ec8d0386962dfa370cdd30a2e372236dc6e10b161b6a67fce9b25e933862358a7182ca29c251fca3f1f6d33068a18ca184be3cca63dc2fb224d312612d8f78943f3cf417682ff1e4a287c77a4c41938a4e62615c7ed2405302691a92010a0614142f895b097175f74122920d048e05e4bbb4b7d8ce25ba23dfc7bf17552a5e89482fb22952a3672482d895132a24546433daff60d5c19e4a6b896a12dc3ca944c94d30c94b78939b0ae61674805873d0ec2500a52bd72105f22842502d6032c011f4e3e984b493bb5804ab38ff52c062176019885d0749250e6048c410c0a16423e8d6f3078e56246e745d599420e5467045918b22341c1cd8d6e8a6b5a144f08386853f175469c83a3181d002e00583b906d905c68468253235503262b089c080170324272836f01921bb437786e706060db4005809505661864152811d2b4e5cac03981710aae0a7c14185530a6a20444a195230fa249f430c84290e01250e408891904ee11ec2d889b10fa252642fa81f32fb11c066be8d7b174a34b46b989cd128514d604a82b30c325c5c08e828306de1bbc373830305ba0db4152811b021a) (ReplayFast.packedGroup 6 0xd8c14082dd1412186423f803304fe04047a795f1293638c41188d8310461f8c40682b504b20084b8d823d2ef6338445f410196fe18d4140856114121864210803304fe040415281bb19b60d8c16e831d241a0e1cb328e3d12863b2a080ca090c3200cc66d863516fe15841b18225056a10843e183b905ba11fc504802104fe0c74191823f2e360a6411e888702ba059436180290202486454c81a08c6b282430c863506d509668ce908b04b23d4a31ac3b916fe198c504842104fe329c805944f29c24b5c82683c907960a8c31a8547092a15844a98721096e4cec5354e43a21e45c41728f10994f0dbc1518033194d2dfe21080330d3a4b948278e4305460d8c5bf4e4386da108434e92e500660ee48288e43064a336a828d04f08422824019827f05ba1a74972905102c65c6c66d50518aca186ca158dc7086e3b2c4a18e22a09f108434e92e5164e00cca27836f05462dfc653cca7086e47848b881b92335329e6538ce3a41a336a5bfc24719b523669468cda8f270db474285f30bd60cdcb6e879291872f3c02e88c30d2e5af447988f911de212c3f79295199e2dfa461c8c3179e2ea402e40a5814a338a081c10311b14136373836ea087530c36d502f995630441cb8cfc9e7f41ec1288f3e9ca33dcc65ec251214d108621087670ec2008432b8e510db21bb4019836b07723b9466d4c038722300a504c0331fc110862aa84208d17280cab9901e884300cc7f0902f07920f2c151842106c6158c30c8a08884340bc15183cb079200cc7f0861905023a1432b86610842158c3458a0993b2336a345c76507963f8430c80210c7a26c43458a08884340bc15180331fc2186432b86610c7a1d94210836b14133d3c1e5802114b2329c3348cbd14121172210c28100663a1481787650ac6152415183cb07923f8432b8661004209fc90685ef11060dac52c95ef2c5612cc5e38420a07b3a7c1b5502f804240bc46990378c520db2817c0331fc2186432b866100420ad43b2876b19b60a6452c836c9cef1c6436d47938f260db272ece77247d1a1e696839d1841068678f93c3034117be2f785eb0d0e397231ac3b5054618d2814c6d9110540968008506997b32fc8f98cbca03f0a6cb3b468b8eca26142f5868aa0370be417d90369e4f3c9c12890629fc3114498984489eb717944c24f2ba11609447a9480d821a0a9490695292acd0806b6e82010376086c40682028c530ee4314469381721a4a78cc2511e313bb6119824d1f1e261414c82b49dcb24049724a8d8d9251921c1c20307062a32763c6c7066d38c62e385c50b7646c2711d41f22a129363c78a4c9b373bb49464969a5ca25a430c47938f260ad215fc2312a6e0afa458c8b12bb9349612f8f44936738c469c49ad936226ca2eac527010a01fc4d643998baa0e641cf83911a4920ce41996f28bab17546594d718c0a1a5a6b4c60524f5357e1808d709a5300843a083870f36366a66fc6051d592726a958a6685930b244e44b7f96ba36946768b7e95173d6c12890929413483418e844d2cca2822534c6052ff9299e1238a5b1abe1b624eec0c70221211e5798cc919863b945f84833a6de1a5a019c03304574ac4005410ba83e05c2019c4a9106608ac0858ec307720a04005895707960a8c53484e91fc202542e7827f050211fc332865929c24cc48838ea514ae189c019972c84573b6c0858ec3077208ac0e789908457042c00582a31db6025411583ff0b922574bf48ea51e5508ae27689571a52042c00582a31db60254761807305020ce4223920d108e08ac4a9940f1516189cb20422b87960ee413f8281064208ac91f8987134a186c26b85650cc23a92423c44709da008433186590a8e4464595940f2035042e0858833884a16269b0800a8217042c254c2af001500ce9e18ff514ce559c01985890b1616ec419884721ee4424864410b86d60b7403980210c7a0ce4005809512ae0ed41e582a302160104982806500be111c2fb85c9131259ec4ae8901139e3c3c254847f0eca5fba254cf11179e017434b88f311f24d8c41487ef2d7a098c6678cde8217002c15194b507923b6c04a836b05ba042c23f84a90dda5fbc211410b80160a8ca5a83c91db602541b582dd021612a437697ef1c4512a6010827f05020c44276822b29d23b1c67189490aca220c97081f325f9042e00582a307960f241de83b5012a0dac16e802104fe0a0433286630ac219646b483030dce221c08584130e0e4bf4223946f03e612a4480410ba96a3b6cb2193c312ae3b6c04a901f2d160194207810b0406151c0d9837113b9407e223890122a2151c3a48371203d35a616e831109da53a41b88d692786407e7e4902d10bb070442e501b88fe388a800c78d0f2a1e645274c5798ae0b5a7c8d46324020422761c36300153ace0849201242d39562f585b09b4b33d46458eb324f1280e51c8a0299472fe4672839b194535a68a88a03283d311e59980c7188d31461ae8b4a971b35045c68c32944f1d1476149f19caa35441b08a268c9b369432649d9848e1b6439e8233049a091c1228a5b0db2005c00c89f08e4314a400b80191ad10bde6598cb917da32b44ec8c5085c71eb4acc87ad0e410b8617082f705c64002170d02905c243b2767c79111d23b3a4dbc0af136d3b3e3c88ece94bf04e44b744218842297c00b81b2994b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d40d682a107e20b3a56bd013215e44b49599124944f293464985552fde27641248b270d3a289c4ab8edb25d65ae416b827f056a0424a078afb146228fc3bd8e20944f293464985552fde2764124842504fe289c527d40f05c22becb358f9d2281289e13f97ef164e0b5c16a814127ca199c2e88a26949b2764124831285c3487c0788a3115f60b84aff4a27889a480413049d989ce1554bf7802113b2255c76d80412f2200a250dd41f19312766273855512075fbc2284847a1be550c423485fa1be211e0788a3115f51dee3bd80c7108e2daa3bdcbed17f25d0c5f946b3a02a451c03691308bdf142c52695cb149d159e35985ef0cae25a401985d10c7a0ce43bd885f140613ee57d862714d61eb45bf8eb71192337c457856719aa2dccaee84fb00fe4f1a42fcea52876286c4a9477b85460922359c36b0bdf155401984d904921eec1518363079227643b283b51dca09fc1408a2712d20c4432b83bd004200cc2e8863d0bde2b5c09e8edb204a11742878bcf00ba2cf43598671018e60f474745ef85ba195c3a5837125c2361c3bd97211c460e9c42b885b10be20b441089030bde4b5486a8e7721a12b5e1b183b5004218f44be82db0f2a58e44fc810315ae11044ab8fb295af19a422e8bcf00ba2cf435980c7307a310c5a38517188d289e1f8803293f3572c281496989ce00ca345c68b13f2189c91a836a8827104c2814249833e155c0198499049125263018f6e8dd75b1c5818b0707262b5a124c24906dd117e0fa93e4849300cc2e8819f0492498c2aa866729c609fc22f44e19eea015c774445fae3218641b68a272e1e117c2ea424984920dba248ccd70a2e2dda20fc41f2089092601983ed0491107e8ec81290921092620f831100660fc412485d12d5e09fcb8c896889233f8c64e91dc883f00cc1f885d104925abc1ba827f09c205741b68ec32fde0ad462689c6831b1ecc1e384cb10ce079c0c642498aaa067e019819f049209fc1b785d102c615842b1831107ee199c59380110c56519416d87c31c850926019819f0492280c248827f0ba20ce424c84d9095a538c1fb800d0dd60dd4b3585652d5e1a74315861b096203c420f8de28dd700cc26c8a0305021d2c509877a89a70dd424c966b0aca2c9c31584d2892300cc2488249062209fc3e18375093259ac2b28b270c56390c269c4d312911246019819f0ba21994a7182490c325c6466d4249806617440cf92630cb20a0413f804909c2124433286eb00421e2480f82488dd700cc2e8819f24c61964332849109c2012413f828100420b7418082498c321f0c37590e51f7a45dc71e82488dd71bac6e38c3d2002550c7194c9b881e1a1425a4969856a0db416289c68733390c16a41cb8c560edc90f8e431a55067e0e5803309321a74972966b0c562c9c2e896af09ce0dd413f828106723b2c4b486c328ca152c501921315f6562471e8399125e32e46558aef193632c465682170e62067a4b4c7c30aca25a4bdb940f01e238f457d4ecb839600ccb3584e70f860c441b68e4387720c844c349698aca25a429e83210a8925a688d896883970ad41b7803309ce1dac1dd87651dca00840e545ef91ee473a0e5c28100160db422781cb0bde220a255c063095538f68b891730e3245da083d219241a041a71bc4d91c63140c28287852a91388e01c80351f190a7614e8244987b30f42ea47739f761dca6d6c0112b8133ee57d8cc50a2e2daa670c1030975329e80e82ff22b5328e1db82d28a3751e428c851b177d2986014810314c132762dd8e3690a3008475a8850992f0bec2da4c4f9b5a4a3261ec5270a3e164253ec38114bd143e53e8c3d0a1e2d8261eca7d2d265a525f7cafb15ee147455740d195f629ac3d6858311923ab448680d1192d09ce13982f905ca401a423c07f108d2fae3bc8c3c96ff2be466f8acb2b1e2bda267c17b099e48d254cc6051945143e287851d16b529ae57d8c5517ee33746638f8915ed299ea0f915494131a2452c49b39f1e1dac8004969929215924acc0d501be00a209bc0452c4e1e2409b8386896f3274654839317dd041e25b84b5020e5c5245fc07f16b92036aa18ec6899f4bf426788868d8707d40f781da8a5b4b5ca2740fd96962b546258c4f17d2083c3d2974c806700cc4b480fd086f10dc296843308723d4a296d19d086a3dba22fc5270b22250c28f80851ef10e0e18f83210706151410144218a5a1b0a080c7a3285103f622f8101084200cc13f92b108a2155c14f85d501fa0c0c90f8553220903f6080855301f917564ac89b3101a33ea07ec42108be0404958803308a2155c34e829f04fe0a041b685d5056a088407e88d88bab008415285d52bce0b0c0b28535047a336a2eac9430baa3dba406c371073625623c9cd351b2e0e8461346c385f63e0412890ac8a5b0bec12f82531e29117e080845f25620dba12cd41f22ad03c612c8beb0a5a03c231ad41f1ea5117e16e8e2284b314b422f8bea8487480488c92f48203282430c8033048604047a7920119b5090e14080331d0a04045bf8a090c32090c1e483cb0546336c23f9201048e299c12285f100d65bbc721424386da04065bf82810c6a158416e8a090c321964331847f084200cc010827f06c626c43e1810106060c1c373804b110e1e4cb328f4f08ba3c7c76582430a6a250a080cb7f0c6a) (ReplayFast.packedGroup 6 0x117c15386a501e20b742128447241a108a341c45f0d4a03c418984e70ef5117e16484e501e209fc16486ed2fde173c33394e70d3a1b9c15a81ff2432276476d95470612065c372845f05b517be2d093c30acf09748ce452d9982096c12e8f6e89f75b2412e8f98833f198c32c8683058e3f62078c19f07da03c4151865f0cca11fc13f842505924cc4b65900b289e14b41ba8247067a36dc2b091f115f62a647e040f1833e197c332827f084a0b2464996cb07da13ec2b080f12246435ca0f44fb85920fb499889d887770a8450a89c6833f067c2e7827f0c7a00842b38fd50776195c3b08767079a60cc1da82a3258e3b940f685ef14961b8c6ee833d01a247c427d45678d4e197435086a51d4629921ddc19f056a0eec7ea87610ece3b94649802114965a0a0cfc19f0d4a29342b3440f881e3c3a526c4e713b102c60588f0e94971b8c3b08767205103c629680f0947f2a1cab990de8ab707dc2ad4a27a8c22a1a428d4ff10a128363d8935e853b019c14e44138e0e104a0afc3b502bd27f606d8fc6937f1ec49ec49378b962832013c56d004d22161e9888491871e54539453d8e7e14f2422c22713f9156e0f5855a8ee30b9449b46b384161dc22edc0211089127e59e8dc6865749fc98e42c9814a158416492b1093e126424a847f084a18f401086590cc609fc151803306560b74189816513b213740ae85f70c264c24b0e85e512d2104c38e84d391863c42195c32b084a2a1c26986272fba0cf435944d395f63edcbfd84d28593029424a82b5093200cc33186590cca127c01085530ac2151c3e189bf06260c2c16485db13b2257429249bf884a324c19586b292d31c145304943950e1e2486f485f950e21bc86f471d97a63772341c2c713620cd43cd86828bb70eec16385db136216bc3cd8a4a8e0b10446704693859e57ca165c1f303f61a4a164c021056a09fc09c8165020a198c16582c92d02221c1208a7085930b2c164468b87da00ca317cee704be3f922edc2991d2916869e1913089a72dcc5578b7114d22d3a1fdc0e100950e6654d8108859f084c4df40d185ae0b540a092e0814b0a04167896901a2067c124821d06c602942b18b2686eb167c3829632859f0b3c0cf816301a10b3e189819f81a2155c068819f059e00cc2e886670c5e18aca3296af049208741ba8969164e0a041e581db245a1364345432f846609342ed42cf833e5fbc42f80d1033e2c9c16790df2ae6069434e802104fe51949f28a5307f617444ec42cf833e5fbc2b341cb8f0a40020cfc56301a1042e2d0871c81a3134c13f819f059e03442e8810b164e199cb57832f12d20f2c0e58399281e0a8c31e833906d63a7c27d432f82165fbc34e84d3033e0a8c1978567950e217a085c0d10ba2134c13f819f05460ed4167863d0f76195c2b383cd040a07ac0f692e109ce008451385ef14062bec535862709f60d844a140d182160344bf7869d0066134c0cf82a3065d217e0ef8afa865f269c99f832e82170344bf7869d0066134c13f819f05460b3c2128a1b1db64e6c42f8b2705b2503c57d85652462394c70f810b275e334a197d28d04c1034601984d304fe067c15183b5059e18f43dd86570cc20f340f581ed25c20344197494396e62df45a7432f8042289c2f78a1b1db6250c19797f312dd250e19e82d3128517be5c585ee944f184c984895d0bca29d419a833d05aa250ea0784fa81a318f4167819f076a0a8c26980330f7619841e6820503da09fc0f592e113b217dc30993092c3a179452f833521be0cf457d80d125fa334a269c2cf1286159c0cf8363006625a4188827f09a5250e18984e71285286e700844c9287250cbf7877a93b3111c22880652609250e18984e7033e0f340f6827f1c8e198418982a312861e34547833526124c1c7044943833e1eec1da8ee50ef70c4c0b28f5508a1115ea0f91a083bf5ac422b96b2833f0b3c0cf81df150e1dec167819f03be0c4c57d97ef033e28c413f80f110bf186c2b2477b856a0b3c0cf81df06260a0442f8a87192610948a08afb19262fbc35989fb2f3228fca31877a90bf1984167819f03be0c4c6498cc10e3f4c24b80471d98f6460a0efc4e703bd168617a918288af1c7438f91e483bf0ad40ef82cf033e168459397ef08ae55cc42f45a183be168239bc26f2ae51686330832ba67e07fe0ff845083bf0b3c0cf8021061604e40ef82c70b421744024832b0569168615a8425059e077c2d0819f06160b0c16e873722822a54481d41f22451cde16781df033e0c2c16381390042059439b45a192060ad2195c79b020a1cdc34e87c30cce09fc19585a0920737841678aa11ece596c0cf830b03be0b0c16381390c7a00840b287372fde60f49b1877912864d3c51893491add1cde33088830f3608fc13f89c683bf0ad4273891d059e067c21281df164e149422bd5650ac9077e0b2819f061604e4010873704fe240c3a081df08ae220c12089c692070c2c16e852512ba1b147768a1a906f294c1c642e18a1e2f3c41b805c859f4ac45138a4d19261554bf789d90492240c4ab8edb2d7209fc15a82cf24760b84b358fde859f0a1459382d92aca5fc456b81a72d92174402196af059e271a481ca4d19261554bf789d90492109413f8a4f0aaa276452682b5050a09fc5138c930492240c2e883750cce5abc56b80f127ca)) (q (ReplayFast.packedGroup 6 0xb2c28184bb2cda19a41fe80b70d2a137454e845f1e96318c91b9002876f155415997e52fd225742fb86131e1e17948a082cb98f60acca388da71442152428496f308ea218c165929504ca2a3c27c8e98876b07dc06489fb05661724bf789892c3a00cc2f28e67130907de06481f70b920ce4159895d2fd25fbc4c4961d055e179462f41f7819207dc15796ac83ef03244fd811b023a49f40fb85cb05662574bf28f0f24420a0a0fbc2a513f6047493e83390242046c15983ff12ba07dc1da82af12390ed6bee9011224239120fbcdf113f60474064927d05665fa46c397e50242046c2ba875b016e0a0a0d6c5e10da64f32064c0c908fe27ec090811b023a0acc0fb83b50942008430c97e924fe2624212808b0112179401982af035a24741db8a870b410ede2e4961d130a257499883091c920b6c4ce8028876b12942a3931f092a25920fbc0c9024204741da81f70f16002c9be81db076d032606483b50f16002c9be8561076f3af41db83b9076a157c48e8a951cc1032615780c88cb3360c89a90d920e244bc8998e41133516b67d689ff216111b67e987551f7105f601b93f327d1032606484a502fa0084090811d054a0ffc005811b0aea01044fd82b30b5e1864bf480890aa600a40d6952308da0a0c2e486650d3e26244d887c31ff506b6b6885c904fe1c720bec5ad0242046c2ba817d0042002c0648041056618644ae8089005206b427485248b5b008408e8041094a27ec08d879d0506172432c89cf1086005c4f685090b5a0b2a3cec27f1486128405b8a0a8193048408d80c9076a0ee4a5c833b1ccd129608d82b30976561450384a5023612ec045812101121e744fd82b32fca2f3215cd6df057131ee63d8d4104222eea63dc2191c5d318e85c8fff2b7242c262fc2b3220a26141dc8e8b067531366a48c631a0257f46aa4c478f521d72177c2ef2b212df632e8032939b2df44e64c4380ca510a0a3c1f5028d30a6192824698472c241d08b208387082406381c2938b271451443f1adb230a2025c3f10095300e3248be097df181c6ea4b7f80922cf25becdb10a3e2e545a183a117811d661598da30b521fe43378d1b0eb208442934b418efa567259ec5cd07ed2c1ea6c8032960713642834a6994d23f9256bc5d1006529a653491e288633dcc8f2843123792a6e69a8c271b1604cc6cb4a9988623f5a547cd9d1e0a31d253bcc291846145c5a04a73915638e42b94a7183823f42535c1f52cfa5dfa50ac73d0f721dba25bc29f25ce12dc50a839d1805134671484d093eb4c2c394454584ba096c7ab40b38166151431b89f48d0f1a1c65d4a6993de472a532cf17185218146134a618c061c9a529c22700de00a2527cf7104be478a41bc021106d29369668e2c94931064a1d4a3d9a4a45ca513c2f9283d2856b438c0e8e83487c3a0442b885640ea500cded1ed5278621b94c908c5277e7b982ed1e512676883968093170a0c13a8a268f9f093c84745c384720a8408496608a77170c3e74143828602d429d898a8ee318843b84987925e277c654495b8c065d523a0c7410b61221e7d1895a901b0084b0b92e126421a742d8442d80ae20342178f811eee3c0a02bc42d08723d7c02b8ee2901b471c8df92d3207d20166f28439085e458a347cd8f1b8a144c6e741238e72048a211c68f2b89102e20584228dd7102c375820f1625051e0fd814702051fde1038a768f470a9c4a9477b87fe3462345c68b0e051d5e4028dc08e070ac41b746318d5218c2375c40b08462e72372c6f914791a2e15882dd084a002c2248e8d0c691a0e43f87f68c6b507c933863489a7058c9d544d19eb23d442428ee0899f007c2688e3288bf50ec3814423842e292220fcca314010eee4c38e5486633c6c59f432f8f461d5a195d2352c190c1610a949d021d0b861c3954313c10b261b680868577317c5f3424183be042c57d423f82b60cba078c99d0891029607880a50cbe1a2a0aec52700fe1baa052c15d01e20ac401984e502ba0ac4052419f80fe2dc20aec0f102ba067c352800b09ca11420cfc15d01e20aec0ae80f1006613ac00582b509be0fc42e7827f2fde5abca738fd5060631341dd415d81e20924353865b0cba195435086a502ba0084153800b06da114422789b114b20fc4906819f0b0a07ac0f6853f1e02601c3a4419faa260db4005823f2bce2a443a4854b033d08fe1b6800b00420c040b1880d033f5c3c54a845c82bb0dbc07840f3883e45c2078c0f105ba09fc2128021065611fc32f866307da0b24373888702ba0c2407982a3033e24742d040f381e20cac32f82c900421b9c44382dd056a4b1c07983ed08fe18f4212849509b6326c20985a104ba134a079c32b0cc6197c15a92c7076a09fc078866505920084373888702ba0b7426780f307da11fc31e84250a8e4b2c11f8ee51e221e842d0824f05c108fe21285ee82bb1b9c1f682dd004205940ae830509c60cc43cd89c7260e08fc12092288663104c23f863d084a008415a92c703fe27641ff968b0bee58742f2833119c2134a195c42305620b242728423056203c416486ed2f7618acbf785cf2d5e539c34e86e7258e0a8c140827f0656117c18481ff1db6136c2b285ab096250acaa3445f8dda5fbc4ec432b876a058c3618951134a2eac10e83091c921e1416d833506564a32211c68309ca) (q (ReplayFast.packedGroup 6 0x2140c98149062514ceb5681f10fba345c1cb8b0b2e5201fcb7c83bb1a7a48541198ccb105623349a085551a8114a60f887dd085a0ee4bf496ad01920b7418984e70a520a0c152827b002e4e649e18dde8a535ab401080d901a6137471985551ce645020eacd171a1614a40ea8749160a07c43ee8a2d0a651d260f887dd145a5ca467e835f0e8621ac466875683ab345c3a48b0519fa0d7c3d784d5040e10b40f887dd078e21ac466875703aa5ca23abd6f91a2a4d046888d0f02ae344a3a4c2b30a670a9476b97291a2e33f41af87af09aa081c62e83c710ce218c425890d252a33b4bb08ce92fba3442294cd1719fa0d7c68584d5040e07c43ee863d0cba5ca42948c5d0ce23b5c68d4529854a02921a3c7b3075a0d1c37d94ad0e85135660884d5063230ca285cc3302ae308227ac08504221ecc3039733076d135668b843b91c22d0a216d02f085a30141c88bf0885b0e4c1ce8c9e883b1f6c0d38d3a872f0acc58581f10fba197460882071a2e33f41cb8cab00421bb42aa8a93171a28843ab95f3054e34b44658c61010a30aa1ddc1f10fba15546748d170d1a1bec1a28b8d1dae22ea0c8c3bb18222e541038d1703e21f7432e97290f56195c3308cfd072e32ac0108ed72d5a064403980c916f239b44d98d3c83235ab40c881f10fba197476b8c11172a081c68b97290f5618f467e819b054a0a0463092a90ce234ec34a856f01f223cc47788fb121a4a54c07976126ba33a469e823324290eee6088cfd072e32ac0f887dd004240da0c8c1f10fba197476b8b95182233f41cb8cab07fa345cb9487ab0c7a2e3451081911a765ea41fc843b09ea34b43ed8d3c863307c42aa87dc859303b43d6851901064f0212cc5491a7d07c60f89679182107c61d097d080af1ef491281f103da4ac4159802100ae196c32e8655204a072c28584d904b2570c3f483bb0be602543a48bc30591096626a85330775015e29f85550f7a48940f781eb0aae4ac435282b30cb6195415382590d4209fc14080950f220e1c1c6878d00ae29dc18c8deb06da0c74b874319954a02544e6829f1846031c161836d1dbd015e59582b3012a1a94010843724c60fdc272800d001e004423d97ab083a29444028057085a0914b8d95511c4202046498f3884b31a943de8555244a07c41028557256230f42948c3d054e195432d82b3004202543508deb2e1e0db41b78d9b14b20b74006872d0e920fdc4b0917704b21c646cc83191a6d14a632d86a50566025421b83f7001a14a46f149ff9afa34b41cf93c293830acc019499d863a483c154836c93173b0c97546158bce10fc30a49898192110cb9e498180c6399249ec0a52e1920be3518ce0903b061c21a881c8fbf269c02f800d0ab6074c36e40cf813e20bc3ef88e529a6033c1cd8650919f188430f90cc90874dec3a1479d8042233c4a8478b854e09ea3c3ceff1dce3dccaac8f708d3f331c34f8cc88eb31cac2678aa88e3b09f44c046d385ba4f0a34fcba915e519663b4876312c23cba2f0c7af0e45043e10a810e8b5b406c6534551856619ec28ac095010d13e63db86aa835b19bc0d644c9a10e0bb483044a58cde19c463f43838706315a0fec5970b2638d20abc15703f911ce4ad874288ab11549bb43e388a64e721e9c8cb03ce4dd21dbc35b078d0ed610885170df20d7ca83430f82da1454b8f42cb8f4a1924bb141fd881a5d7c49e84ba83ef083c040851f0f5e0d7cbb2975a835b03bc107835f2cd2547c43587ef113e567c08941a78f624da47534157881a03c63c387952b79032e0788450819303242218a0681930ed40fb89fb023a03242549074819307dc157800b22820acc4ae811b2fca032c787961d05960abc30c808b2fd2032408e81570f8651c47d089cf08e61d24b9d968082af0acc06586130bca257408d97e51e1e0b2c090811d054a0ffc157800b0c32022404584252fd207dc06489fb0bee4df42ab878b1bce069c26d93310a060b740ab80291c9219620abc2af021a0264b4081570eb1069e08e811b02420324159861912ba5fa4bf2808b01120abc00582cb0196184c2ab937d0f1617947878de7084a0ed40fb89fb0bee04345e3802901325a040d68425034d032e16582af0016048408e82a505661864044808b084a5f940fb80c913f6046c2fb80730b66172c8a083e301964df43c58bcd01920accbf482af001607dc8a080730bee04744fd83b50c3210940458121054a16cc2e583e302360b2c065937d0f0e5ea46f3878b0aae25740868099003e5a040d381ad9db21d644e082dd02af4f0c0ab8fac834f50ec7188d7509ba0c3c4c581a71205032e8a085cb0b660acc30c84252fca5fa42fb810d18f61f0ca388da723f628840fe872b28de5bcc3d9809910ce21a441488f504c6129425d966d0cd202dc34a84c90c420edc7d6912f227216b401a940701960f4c0d644c9a1663e9485884c924b512962f184750ae65a0496443e385661e143ca937d2f5231ec6d391fb14425bcc3d9886710c621a4414929511ea098c1f18a8f09f249ec63943e3821a44c41dbc03d07c621c443d87c70fca496ca948fae85970abc005811d054a0acc30c808901161094bf297e9076a07dc06489fb023617dc2aa83b70b964504a38817500520b2c1dcc7850aa10b2e2aa8a2118f60acc6d396f310d223d43d994710e96) (ReplayFast.packedGroup 6 0x319a20fcdc701e5105e906970e82fb05f407c80a482fb107c237842d082e34b432e828104fe127c6bd861906ba42dc7e08fb5226e027c1ce822f02f9127e32e8f0c883f197478684171a5a0ce432e8d790f6600cc2b18c21083e32ecb1d886911ea18f434b446f882e34b432e8d790f66158c610820b078a21a447a863d1e1a1a5a216c4170ac61a1c20fc4171a5a19746bc87b30cc218f493185630dda3084189820b04922e941db886911ea0a9463586711e1a5b9220bc2b11af20abc31e82a318d619c49588d79163660f46bb43fd822a4afc4a043af805e00e477f409187fa1a1490981ef096a105c2f385f30122326c90c845d075e371a20ec5bb0b8e46721fec6850122326c04a43bb8382412a1d7c58525620ad2044d079111a02221cbd5e711a50e0e31897e886ef290c91043199dce2a647f242c78b92586c3088f5b0d3909e6b51923d00be0184512424d84660934a7f806700d6289211ccee71ea6120c7b240698472042403485c28397133c3c687950c76072a121c24319f22f82121c36106962e120f4c879084a532a0d4d609056229ea0d1c0370bf9066625984468243097464c411b8d5e2212083cf1920a903e608385c909e203e2083c0f900421dac3b280270cae19842278243241a282490040f98ed603e43b28281004e0acc7428ee5089d03e607c802704c20acc98940f98eca1dac46995130bd62704273802101f2220a013c4a9004d03e61fe8a90816f29c481a408b91560e0a044c0352a51009e044802701925a0a044c11d054a4e6c2f88089296e022cb8982b305060c644c2869c81170484152920d273652d4a5b811b0112022c064925904060ca405b830925460c2a05bc2a5241a032422381990242047415294b5044e022c08d94b701124e6c92c82030d8e02dc13a817b065209fc1578027019248940d185630aee041c07c41a39b36402c2a588468333048415294b5044e022c08d94b701124e6c92c82030d8e0ca415780c903321ee48058557108d0666090811d054a52d4113808b023652dc044939b24b2080c36380b704ea05ec194827f2e26483425d82af004e0acc3e185630aee041c07c8a2f085a449a07cc0f9224e5fac603893f16dd041e090811d054a52d4113808b023652dc044939b24b2080c36380b704fe4e7207cc49f032244a205cc9e525c102d612e92c0804f0abc08e812102360224045891d192600840138233035202d40838361017227c41528c69241a4d7441e943b1ab605b40cc80f9183906661039634820f0acc7b380b51742046c01382330042324c48e8339054a0b1c5a9939b0b26103c4f88a4726b902d60458089024204740108c9306ba0d6c05a8b4b01f3068ca3640b98236022401397132f4612ea05ac35d06b6022c044811b02420ce46f8891d05663d9c6498021004e06a40cc8bd10ada1ecc1d7981510d6218c43080b500521b1c3e28bad0de61c245ea939b0e6a23543378bc9020e486205ac2b31ece022c044811b0242047401381a9302a21a447a886b10c2218c1c9820b03360d741ad83391be22474649802103322f442b687b306e20ebc05a8bd5125605a40f480b905225e9405b863316c203e44f840b9906a0d6c1598f670f660d744f680b92d5a11bc9e589f1154219bc34c8543180502d6427856d075e247439a926927420adc13280b517a6041e2298906816b24746f8833904060ccc05a86f3020e235433789f083331c2c91d817b0f8a0adc101892b0332068c5ea8b4b0e6a0e4cc0a945f06f106a60108c93123a37c412c82c304f200a42ba813f0352275a13ccc932d0a2472013c0211926247419c808901160ddc0149685004e096612c835b06c2341a12ccb8f06ba2e1a013c08b067224746498377011200840148259242a0acc7b383af04f20d841ae981f17321cc4013835d06c219a4337867113e22d4c90c896908de0e6213cc91d1926022c19c837701120084014968504b2047409082790f9a164213cc0c91bd109660108c93123a0ce412c85a50b2e36aa12ccc93123a18a44b2808b067224746498377011200a41fe811d019202dc048827f04f2096454083970bea12ba1cbd54b13610b1e163837486330a9490680c9100109662508f2483e31e343c286d9185107563c28321083d064626a81d5072606445ca41d5971206460c8836d03e21f7468b81d504b215545c6425983220ce428e958283ab064400583971dae07546968619010a3dba0eac1f10fba10b40ea83fd03220e5c76b97291a2e0ce426a820706322e345108855083a34f20eac3972e52345c58596f91a2a34f469d870b02f649bc0c88d17072e2c2c03f8ed7001634b430c81938a3e3de20c8c1f10fba345c0c9865d2e5207540c880a5161634b404086032d5a186404a8f3883ab07c43ee81930cba5ca468b842d0dda0d7c0ea83ba832710b40f887dd0dda345c26a8207085a07c43ee80210772064c15997290f565ab476b83bb03aa096490a833506ee34f40bb8b790e7201ccb6e425983260acc76b96ad2e520eec0ea84d5040e345c3d585330a5239bc67e83af04b20a946308b8b0ce234f437c88d72ec114ceb5682b3084a021430c8b791e7234f490a82a5241a3c24abb41d59a2e13541c981d509ea1adc11992151a21096667e81f10fba1cd412c41939a2e135421696ad0a660e4c3d781d50a3e)))) (q (q (ReplayFast.packedGroup 6 0x9c7088e4b1bf6027c2e28eb1064e3a42044c27f021a0a04766856f01f6384472583271d5e3a44241808881f73b3414080fb064f09fc0868e111c9639ec04f85c503f2139c71340fb8c5a03ec14082af056600cc19384b4865b266419644b5940e0cb6734825d1d890c9e2b480271cd20884550421b806e16fcaa64201865a0c9c04341cf8f9e422a06dc9c501b6080405a833904361efc10e92852fd225743c28783096a0a0c0e789fe896b3b6c19c827d14f22514a32833d05b60734184421b867202d42ab809508863b6c03980210bea0ad46f0891d0c1e183425a89f124be1f9c44c8e6304fa29e4806845327ea39645a9836118d108064e280b512ae0ce4b568b6504021efc10e92850b5e5fa43c2827b14f20a0a100c20106c2408a100ce9b177d036ea7289c4816b0abc06d80272b4e2a1408e80c90042086c19c8561016a3194b5684fb0c5a47e436e9594816b02d406d80c9138902d62b080db004e0474064821b021a06d419c883d2aee010c05a8e5b05ba4cac12e8a6904020a44a914201883a3f942d390d081b70abc64980db00420802504cbb306b634e24ffc27d1c4a076a4f6c78f0bb2484a4f5c6a5058d279610a9744832b020410788c911961ffc3f6819503ce11ba4ebc77d0e511e463d797b30f210de60cd8378939b2714b414121824232623e7cf9f090e4292090c1210f9d2716127825d214502d605a9074938343dc12990628d0b38fc34247499c7e1d22402ce3f100926fe71f8d72870738fc1c142799c7e09e2163ce3f058d26de71f89b68cb338fc32c408b9c7e022a4d9ce3f14e5268e71f89ea930b38fc70d497f9c7e28aa4bece3f189d25de71f89b292e338fc53f496f9c7e297a24ece3f09391c8671f872092d738fc51249699c7e36ba0e7ce3f039d259671f8e4892c338fc52a49559c7e296a4a7ce3f1431015671f8054929b38fc4d149459c7e25522f5ce3f0bd515de71f8576927f38fc4bf492b9c7e25f2480ce3f12dd23f671f896a915738fc4b048a99c7e253a3f4ce3f12011e5e71f88fc8eb738fc45547379c7e22a209fce3f027d1b7671f875a8d4f38fc3cb46a19c7e1b722bace3f0ae915ce71f8572840738fc101465b814a0a0a2dbc2a30b6d19560328e648bc70834a239291180116de71f9005003e3cda23ace3f136e09ea237c20f279d116e90697152f51107e60581848473155c35386a10d4a0a0415980a50562025420f845b0d8608e421b8e3f08ea09cc2968cdb063a11bc04542399c7e0a0422d86c3083e0acc05280950d4e1a84352865f00420ac454887e919b63a3436c84bb035608e43e885b684733e6412f823888b7107c15982b1014a1a9413f865d02c60acc04a843719b628f4156845b1abe14b220fc6a70d4a0a0415980a50cb6195432f802124c6254426c9025083d16de352865d0566029432f8cdb147a3d4c746932713fd12ce3c685b686cf01fc5ca433f92ae5ae2147c75516ed08a671f8301027207541148907051e0c7c4db836709661cdc30c895d2fd255cc1c0837f0ae61d6c101833f0bc51cde71f86a314fa23f21b3c30111a61aa41e5895d0e6e0ad2147c301051e0f2c1b3490787920dba259ce3f04de0a5452f433f8966040c0248448851f0cfc14786a312b9239e109820718651d9e51a86031681082e1058b948a37146c74947618b9e089c36096cb0b621d843b386d891af0294a6c488d995633246618fdb15e5216617c803910b11f86172924e896b1aa435186a5004220bcc1384bb007e07d414184b5115919f633e94631f2501be03780f48c2b173430a452b8a560d6c29582110566595415296f317c621a433888f50f971c2457d452b96ee0e8459d44ad8cfa12b4c1341298e5e0674105886b10ca202c43088ed13e6071c9c5852b188e4b7c09487e085c3008413e80e105c111be10e836487e30fc4a42953b168d0f561ea80a10f950cc623795c906612216a818c40909317a46cf45998b323fca423c7b31c1d20f60319579004e4c1241ac45f1cb920ae59d807f1595201600583c913451f46bb78083010a2ae2242c4850fa1200621a91e08fef14c4aae47dfad3613e23eec8e50ee11f4630f80a124a25014be947cd9e8e3df43aa8f7a8f8b239c36d4799889218623c8c20b01451dc63aa85bd12e114ee013808c87bb1ac429d83dc885710ac77f46518eaa16f4310865111c61d5e41688410d6244223a4c32314b5112e906939908950956ad188c9121a14743d693eb0df60954a3a4735a52a212467647098f562512382d263062510be47f893087eb10bc1fa46bf863a1afa375c5c12a111ade2e087708d5f472c240919d23ba13948f285c109ce1364823864d23b51a660c381508d0f1704326468583e607b40fd8e49063e4b8416942c185fa049c35882c087eb061c1fa464d920a18ce41088ff104600e417f86af02de39e2147c28f146d02e601080b88c6338fc3ef46118b7e25321dbc211076d133e3cc89c4895f0044267401b803612ba2fec2271495156e0138976852f07d42ad417d8cca05f20eac79503a9019e03382968beb1bac205c579081517c610687f68b87196c56b4533842e26fa294d26d0fa113c62df864c896b008476744af801a1c12256c5e72031127e229926a88eb2da425643d387a651aa058c47b016211d2237c2070412082c55a442d9be6) (q (ReplayFast.packedGroup 6 0x1c2c0bd8619010a13d411992151786002c26a8f4881e315ac61b85690002308461b92b11866085c3b382c9186902860008b43186e1bec610851f069a028461a8603079e1ca4568891510da0d4c6088531184230dc1a680a1186a147c37d86030e521cd448440a1986e02843d78500814330dc1598ad10c12489a000cc37000230cc050843b182102861588b43186a0004619839715a230dc78381e280034ac41cb8c371352304478d87af16860d7c1e3886710d6212c43080010f7a16140f581ed014250ec0788e3117fe12fca1982b70a7e38dc61884472c16183c24e87c9180902861db844102ae566c20a839715a230b40778c11186e2d0c1af87af01420c140008f1b078e219c4258863075a10944d5800b011a276401584ef17fe48040b58f87286608dc090859901f6049c1f2809d26d913be15397dc876f0e5c6088c3716860d7c3d780a1000216140f68f1b078e219c4148425076e17dcbeb82630466021c1b7836d05ba1c2c5e184d51bed0ede1cb80010b0a07b422880a517ae2c0a050c397168601fc568400198220e5c78d8c370f5e2d0c1af83c710d223d4435889f15a2055c61680ef09de26ac61a850b0cde5d8c9c98ef71bb2279430f85f90bfe0fe4a6680a12876220443f8bff111e20643998000872f30dc1598c350f562d0c2b783971866568c46488d1121a21b41db8708872f2d0c1598c3526fa15543e08c39072e30422b7cb43056630d461b88f911f6233443695a318664df43e09669182115b61578c108a630aa45f2450b95a230d43d9889b185914061588c10872f084461b835f2de60e5c610851f12b50e5e1088c3706be5bcc435886110ce243443183ad0f4a1a344d489ab1e0e1404bb086450c7e30bc0ab8c2d0cde3454568802726fa1e1429f84af18621cbc00386f50dee1bec40a8bff0fca50ec91a80cd082a137425f84db0e72582c52083971809140661b83610d1a3c1c3d28501182208441a98d1b10ce1df4337890d0e5230b4bb0851d0a3e142c6174501986e140429888f9119a15b461988e72b4115b64dd856d15a10ede3be83b68a6330dc1b0868d1e0e1a543be92b10e52147461945018d1a3c1c48888f50d2a19c429843b78d1a3c1c61b8361076e1ca4608851d0a0115b60868c370d1a3c1cb7c8d1500fe30bc61681571842186404a81928ad70abc568456986c22d0a164c21705560b245f2453185462f92290c5f7089d142613787208a034ac461944e380e614b2263c7550f8a5e02262c3631d3d12d67468cda895b2e2c13041038042484c25684af0205125625d81fb0a111196b0a850703f65eaa211c1b30405101e0178ef8880b1af435d879683c7085c3d6807f0a3a0d84b1e946b266e1dfc0f381e328a50fae18188d287a31b6494640f7850a03dc3cd4347988a2c94288851d1ab500060008346865b000421142fd8002393214bc001242104c600087d681ff000440740fb80021f52060c0010fe5023e00087808113000446e40378002236a003c00111a900162e588ab0b61000675f80011bf600140988435030e001a000c00100ca15c401b400180023a82002ce2701fe022400284e31c4d001671380c1086a532c43888a310fa022400285cb011e062c01b8045000215bc2b5856d00423ae47508e69098e131407d85e7060e00242c786ad1cae0a5c23285b12a165dac7574005800a3b12060c0051d8a37ec00282fd00023a8422180c085fb37ec0648ec4818337ec000944300ca3a82047c005006e01140008007084a10d47628ea11bf60194064808e800f15b42b485212995001600282dd29ed001600280370c620474982400584be37ea000c0011d72136c0444001826215bc2b5856d1d7e109c00084c7098a001400340018ade15b445288a710fe21dc20284070b0e0002003c0070b1638142034037811200dc2748e26806f022401b84db1d7100de7088131006e0224bc288a710ee0f4476485cf0eda272c2418eaf220e1a9476280c11d7d07863f4861682633a44272808881ff02242758e9081f71ae40988df8818310cc060408981123b2476680fb1d2203fc0f08eb881ff03ec26c8e9081f73b340448ec90b7a03ec708803d01fe492443d8825268639ea07fc3eb1d7211fc26e8e2700da2414212882310f203fc19682fd04f237ea196c32d1bf610d475f40ff89023abca79859d08fe14c494c81c901fe140475f896b28260cb46fd43eb807a5e3437582fb1cf50bf62de81b503b2389c73d82fd103a3afa196c47f09023abc08e885081f73b340448ec9065a3a4401b85bd090e492443d882501f63ae448284dd1c4d0cb607d84d91d7103ee07d8e9103c33afc27386871c4d03ee01b848707d502261408e111cf63b34044828101f60294196827f092a3afcbcf882310f2206c43e856b1c963a44713979d282607847578dfb1d7218b49389586892b5e7c40d88a3092a5e34bc74495af3e208c43c881b11460bec052978d092a507ca098433084e27ac7038c431d55125626e8e96865b1744a7183f724c61364015832d0b8a12548108e810c9a39f224ac2fb2f3e206c41188a30ff65e347158ed11bfa070434c432d9c1a382c70b8e1511ee0c9e2e2863281f711fc7088e7b2f3e206c43e9787092a3aba044c2811d9a0c9c15980331d9a0a0404480fb065a37ec12d8e6881f711fc13f810d084a) (ReplayFast.packedGroup 6 0x2947ae85d107ee0034a7182a311b10f462e8817d014a0fdc00694e30c32105c15187bb0eca0f4466d441782fa029430c85d129c6336c2fe82490e0a3c3472d84e31e7105f6140827f0ba20abc152856929c6498c0dd95950ad64b8430c817d0322105c519456b8ba20fdc00694e31eba1a7441b928d03225c3a2b4c42502fa1744013869d0c26338c227453d8b8a17048f3433f823a0cfa29dc2f305e24082298c2650c45142e141865b26211406aae828289eb183470c44ef8ede48c213bc27707111356351800489a700f401a8fc8898f4e64b8a86aa893758143248eac888b126c2548445012912ce761870c893b0c441b7449b93f6107a222c043004e111404680632e41107e8b9825d224d100e0fe930887e314ec0494185830a107c81542cd807a100a10fc2a304f6196a0f0c697257e27720efc1df01f215548a081df0ac6087c0f082cd0042198432b876d1512371c1f8897714260e7451893471b21077e2b180a503c205f4166876d050215548a083f103be3ec40638b1e859b1a943b587650fd2008416641e18ed61d94212849b0b92078224dc4250eda198433291410936139c3828555150e284a24dd4cf22810ca61cc82911f210c363c2878d0f2a519448042278e725b7209ac135044e17a4035824b02e605ec9cc82a71daa257476c865300d6126c2f4824b02f60ca409a8227061a189c8a042278b9601ac4cf41358bd201ac9cc82a7250601ac07a85e927320a94153893d044e07b40fd8653026a092c1948283008a25641858576893701ac24d85cb133d126e2f4806b04960ca432991f4891760741888afa889b13940ff4441972a2f042458bb888772e545e088c117710ff696587e882a306240a843cf8f5e1ea46ea43c1823a25121dbcf7304be47921cbc2d3151a0b5a18dc3130622259418f82da858345d488990d32092479c16091cc859b257444141a98fd217ac2264071937a011c0388445087e034c15784e70042046408f8311062626744b280292cbe0db2038c07109ce0c4a038c3cf056226f41f685cd00e2267c511801709a501c64de83ed079e0ac41b683c1087e50ec19c82a70d4a28b4306868d072e008416684450176173416e83b7002e53fc0bb84d30aae01c4c03831b1c3a01741a380e70b625c8c4f2861d0352131a1e0ceb5058a55521dbc021008e02ec0148959015a02a4b4283310a7a0f041db80ef02261fb44348e1d0a4e16440c88517014631321e7c3cf11ae26f41f6804704fa158cb4d8ed512ba3ad4a7f84e7138e0c4c05c8311056a0d8c16d43cf89ce26f405283cf072e0b3422280bb0b9a17dc18d8ed50c2638741fe84d908250ff65e7805d2e461d5449283e597b63724b7c8dd2879f26f41f680470b9a4ac42ab80e5014e3b54b0e871c814302845df43c187820f3c28b8a1e879f2b4c5978b0f02662ca21e0cb37162e2b540998b30876f0f041db8b4517962e5c0998bc4878336e46a48c3b026636ca1dbc5171b7e3544a1c8c3f0d6636ea1cbc9bd088a0b748b88f6d23c20e5c34686a523be1d542de827d219e00bc118862129bd0e5e4de84451daa5c1a1bcd7e9174d0d4e461872a859b26f421f85cd059a326cc138612859b173402389bd087e0d4c1bc84930782058c18882c5059a05d42a592770b3a1c341c1437980423384417961c86a726f421f85cd05665874bd4434d8b9a19ea18dc28123ce412c16e8311062626f42e089fb1ee6109421f91bd23c2014c0c382510fb2429c086849b0bd20934aab431796e619245bb43058dca2e0c37f8bd08593085c1fe4299894249f4000428985325bc2133c235123e1df418d41f7854a0f020b4c0210dce1bbc33c40db83ee1a9415381690ac2036a0b4c16906721aa45d5891d03ee16bc1538557154248541598de10ac6099c1a3850f0f6a03b41ae825909962f841ca93ca84cf37440fbc6a906722eac2f482a71d1a0ffc0fb8aa50c2e08de2e6846283ef05a415383ff02c60ce41898e8d0337139422441698562324a095c7630ed215ca093cda123d6146a050c0a101e3155c00040a1854e2d5c05082b3054e2d5c55c8215077a5ab40518863252a21ac4308867121a212c41487af024e03c45c4819b036a0ef40c885f705662ae410a96ad0146218c427929510ce243441487af075a25ec07680fb02d204ac11a8b7b03ee1bcc3bb8337056e0de20fbc5f705662ae410a80a310c6213c433890d0f5e1c8c65b83c301864ad49ca8555178104ae0768263123e0a2403e80770efa1de4339867504ce1c8c1bc85c50d6204ac996412796ae08cc906867d26ba2ed2078c5f705662ae407696ad014a1a340788b7b06da1bec11a90770e460c5c131828905da01f479840f18f7a0acc010860d0c1e12cc05297bf17861e544d882770c76155429f8453178249ac5dc40a185662ae40da8215077a5ab40518863252a02943de86ab17ae49cc3348bb5123e5da41198b7b2f7e2f0c19a819100165c3a000cc37000230bc05080f105662b445a1851700fe083c9cb87ff10ce028c28040f1800230bc61b80f10a2e2d0a078cc37186a000461780f115a25be45a140f1986a028461b8001185e1be47838729122a21b42b680a106a62d0a050cb4306c230da000cc3701e230440008c211686028415981f715a1028661b8001184230d430180f118222d0c1af80a117fe))) (q (ReplayFast.packedGroup 6 0x2c18882db034a4b34729458786260d5610f8989019201cc2fb83550b0e162ca3182b5079216645018cc719922bcc62982c98ce20b222ccd305134e1a9c4e18a168b1703244d18a031985161e06485f71346280c34f43558192042c6638cc906aa2bca164c0ed05911386077866f05910d5605081e315f5087e10f80c9012a1094050804129ca13842c389db06aa4f0a2c3c0c90b0a025210fc03f0082003c4cc84430a6a162c0008f41043e25c4a38878d2b51087ea728041133200fc2c3800f0b1600047a0800b019213b4bf49471099a087c96685648b17002c4d280c92fd2087a270c4e12029161e06480a489c344c42708d828b0b10944fd80a106aa3c422b7c24f21410f8e05d83e28adb084445880a28ad7003400b823d101115a62b48b21055e15ac6c945699b2615a42b5c8e11a7115a66c982b103c6365a297c1150fda03fa292d20d0cf90b462d282d104f50fbe01580a487bb14b44c6970085ab149416a416785ba28fa024c24704c100ae013802b009203e6bd18cda809300ac013844e805703e401382b300560fb47f0402b85665fba012c7bb06de158c64991410f6e1ee457d8a13084a00ac0248025120611141f78deb2612319a024cb3b0a3a2fda015cb670a3a32ca012c7bb06de324c8a087b90f0a189c0128a1315f6158cb2d87b70e961e842b4901502ce26440158049081e219c425890d0a5e10948a0851d19ba18141ee84dd18110f7690a8ddf192a50cc1ee94868ad30e4c8a087b90c4e284c57d87b70e961e8429781870a3a3374b79860510ce27dc425890d0466485464a9433290e171490d452f95f61edc3dc8b7116e614bcbaf8b6c8aa317a415a82910a15077e0ef876e8a873b6c4ab804300c600a229ac3cb001511f625d847d088d14ce5f78d988a5316746524523afd226b228dc36b15f650ec669970686d35b4c1b44405a67a101499844c38eaa0eaa10cc219042e2c5a174c2e90ca111ae23584a0895f1ed45224081810211bc445843c831b0d6c0c644738e8a283a0f1c60503c511c63d58d6888c307cc3a4417d8b2605f213bc74504ed0f3e3d983ce880f00f42034025804a12ba00dc0190035072e00881ca8883154430c432d8d220cb221dc79513f10636108818c881f0ef429443c3858614d21cec5cb0cb10e660108740857310944f0420b9b0a1a3a0bec59f081d054e16e885e826709748234127937e0c42087d71d176102d6bbc977c8143049c5dd810f014204cc5ca8bc1276e0002050c10f178204cc5ca817d02a60e545c4826f16ae049c63d8bbb01422ef449792bd0a6602d455c417d82662e5409393cb177505be35083f082a7054c0998b95024e2eec05a892e82a7043c5e08133172a049c5dd8153073e0e545b58b89125e06941c382c30689054e0938ab902662e549a48bba82670abc5df812717762ae410b80a1177a0a8c5ab86050ce222ca093d2b12d5a2efc0938ba50aae0004958817d02de2ed40ab8bb71572043c5e08b95125221ac430880b0742082c29f8bb908761104099819d271611644f984c30dae030c230889302a505f62ab8001021e2f049588b95074224a408681290a7e2ee20b7c20b172a02845de866f0e4905260d282c31259049e0a496ad024d01e603c80eb2eb5049e0938ab901422ef40a48b950e8621a447a886b1016219c486810f17821e944bd8bbf0c0611ccb7b86970efa19b433586450a7e1c8c71d8bb90da21d5440980f1087604cc4f980c302dd0526078812715725dc40508bbd021e2f043d282a32e9a2d5a093c0a1177a2efc30182af172a049c2ab800104160ae41528b56824f043c5e0839f072a0e845b58b890002058c4fe410f87322e540508bbd177e5ab4302810f0d9e15542b18bbb18f6000429796c50f222ed437d812716f5043e1cc96ad172a043c4978bba821f043c0be83992d5a02845de8b950f6615742a18a1500022ee45c48191108e0f0c4318149109e5924188417d82fa11c2087c0a1177a2efc30283992d5a2e545b585630002082c1ce810f174a15545dd852f176a146c2918bb728e256b2291c0270fb65d6420687950d0227e426c84488a3715545dd8399172a158c0008b6b073a4d2455c410f873202845de96ad0ac600041058bbf0ece043a238c3992d5a077a0bec17d16f90e660508bbd073218145df4399855e02845de82a316ae19c455c85551de22eea087c5551775028615896ad01422eec5ca926d10d623343da82b3157208542c040a1821e146c0508b94821f043c5ca8bbb2d5a24ba087cb9501422e54b56853f05662ae410a8bbf014621ac3f785f70f7a2e943e8839908e22d5c5da80ed021e02ec352922503de1404bd5439990d61fbc433882905662ae45d287d108e2098c5da82330731146e5d282b3012a1f445df86091edd023628d89fb011a1ef40be86ab0cfe5bc44e6451b811a4ac429685cd2e0219ecb56851b2281023604694e505620a9cb5691410a4651c2046c2b3139a14b403180430119146e273901529ca146c71b85a91e66061c050451bafae0acc1588e8d2f325ab4b8240f781ee5c52270c2f9224d105ea72818482fb05f415980a50ba248ac931817d047200047a0851b0ba248ac1fb94e30566015c27284d90fa213821e8c04307e105f62e8817d014a538c1e88f5d082e14b4271c4e50491105e1e8869d02fa) (q (ReplayFast.packedGroup 6 0x251c04b947125624a0c1b782b30f7a05a416e8b23000a01fc6fb81fd84ee064204bc5cb02be179c30981c9128e025c2e5815f0bce1e8c30941c98dda1554a38819706d5057e09a84e50892022c0a3c2b1001505061158448826b172c33d8983026a18643de9549126d04d64c185cb0c2e179c33d836d2cca2664b83405580aa158c20240558b96015430b867b133217942f384db0aae140c6e3970680ab158402a813505620db42ab842506060b740098283054e3d0c4a984e51cd6347209ac5cb026901562b085cb00aa04d6045844c80ab015418182b10f460db202ac1d700a9040e88790cf23b2477c35b9170811b0acc02e86cd068e03bc4f284af2cad0156306802108f616942b08307060613940e884db0782112429480550196023406f8146811b1a8c35489ed12d61e5c1008968804b19bc012406b83924a62012c7ab0d35007e00f855f0205007e00f808d00d5007e2cb80250ac604d400f82d8826b00942cb8a3f0b925a6c1dc81410b9a158c42482a7054a0a4430c8283084a04d4bb9833b29fe11fc2d0408d85220a9415381fd0b920a0c2e685b30ac61d2c046855f01163a0ca0783af297a115c36f86b1283e43c200fc55f003d01ae2cb80250b925a6c1dc81412732483c00c806b05b20dbc19941418bd2158c151815f2732483c4be801900d60f24a18410382060c2c0a082a3046f0d8c907414182060c2c32983110ac617240128595046e05041488283008a25fc2aa8354828308e400b824d280504d61998c930269040e2e6810305620a8c0a04103804a55042cb8563003e0b5416c971b020608de2e682b3054a05063bd8618820700942e485950206154414182a72cb203d2081c5c92d3617342b193ab29fe5e2c9cc82a70c32022c22484dd0c85007e2e48011003e00649cc80f5054a0394141402587b2172496685e90b2e040c39e823704fa4b841c481410c3247dc2e685630ef60a9401280e10172294c0318448804b5ae4a7f93ab2452555cb8d8a87004908de30c85cd0aa20a943bd41bf979e143c49a834682071cf42ed408d884a186402bc42500ae17a4153920d273608dc33d40578d46117415c808d0d4a10944de846314de0ee43db89bd010e4954bba82b30e9606fc2b9873b0ac60ac413e836d06de015c0f783550ab253fc93b97ab2ae1015e16e85e70d4a26f495280870d1a040c0fd964d066e015c20382311042207c47f88e50c9e192c79a858f1262233a081c5e705660b1402284dd09e6015c081832a858b0c4418d82c511fa108a093c363024d1176212977500420e7215cc425132d023615c808d084a172c22089fb2e0102362af84250d4a0ae415992550a2a5dd42a48021011a2dfc2e687052fae155454380b114265faa15cc4250d4a5dd42af84ab1bfe0ae459e800f0f160a0a15cc2b3084a02543528425004249542af84ab0a920ee415c97750d1a1d2c2318a6f0bce16c42d98f4b0a0239ac32788eb05622094a76836e8573109435197751332137423185e708ba5d04b5d82b888bb118c2f3842508ba1192255c6ed0e05117615983d9115a142a124d2bf112108e615a93992e2a13e2052c01307de0f7202bc30112dd00ce51d8fe88027004c02b84e50065004e02b80a500264ac4124405785621a9432f80a508ba002c02b8498843f36d41b640a587de08e4009803309c6004c0528239006612ac10f83c90546483424c858583e213be23096ee814b13bc00980a50b1113be10f8cda89ab097c8e54499ae1247721aac3c9044908e632f865d0026029410f827f047202542b2861b09320d5451e44998cbe087c00985c3014a0254158926309ca288c66d435585620d5210fc6a50026087a22ec0a500270acc00984990065004e01585c3056600cc1fb8013001a1354157800b0c320dbc1b682a509b218a491a869d1b8e4a3422e44d580560abc00582b3160e0a9401985c304fe126430c83f706de15542ab800d0d3a4a340dd880d2e1e30f422e447b8d52135223cc26f02110d562ea84b5085107d63048624839f07d49f64105823a00fc7c140f198a22cfa045c0f1007e022c95880c91db6255c1f882b5020a0394030896a81e303244ab83550116539423c927d039e03c223cc9990886022c95880c9056a518cbf48478839f06d40e7808b2562032415a835529ca49f423d912725625ab223dd4270321073e115808b86aa073c045833f043a07441e0408b88f616540e7803f01165394064827d056a2624a31833f25163b6c9e8800b08d22e443ca8a79123911ee06481cf056a09f476d961d08d1073e064835508f63b6c0e7447b8192110c04a43558192087e0528618839f032404a94e501160d549ad81cf0116539493e80c900425fa46c389570bb211ec23c9463056a152c127821f07960f244b886dd09dd0d56a72808b24fa0324a1d835507fe518cbf4895708f10d5604594e524fa03241aa8ec312ae14d44d185d912e23fe21aad4e50116073c064824f043f029483a408b843e0d542e583f100c2018c02f858500425fa4b0e85231bba3b0c00585350792022a2c2c21f01920254212895706aa172c4c4802129ca5fa44e7947123361614369836a8b0b16148a0456f8ade45021aac58706aa087c4c494e501924c144cc8061084a0b74788979728e1161e1aa821f29ca03242c38ec312ba18641f78edb100a) (ReplayFast.packedGroup 6 0x468409a8371205a24140b4881b1082032c7958ec3233648fc193919882d3241441088ff29d246646f6915082bf04d41b8804b0d820504898830329b656da0a0c04b0acd04d6878837322a1048e38887170e360a5a082c3272335036e132896281970c5418e85d721e102de203823081470c5c05040918f0e3daa02ad07f1f3e42947fb909f2ab2429a025c02100aa012c2e5961d2fd20e72044c64926c5015602597e901964ac404880890176008402580050b9617dc05b82a3055e184c98480a30bca179c03981050ade01745e7850f022219c402a40b78122022401080b7009600142e59309014600fc76e40cb81220224065827d0111032e02585cb2c3a028c0648edb08d20ad2048c9fb000a012c2e5871e8113012c044808b0b96113430c4089816e012c00285cb0bee11fc06583bd25621864b0e86132fd225749849331055e10941f7939d0bca179c15183ed0a8e0b7423e81ff1cbe039c0f781fb09d256a40398edb09464a1419a830905b60a0c3d0837104ca036c1218123204202445e7850f00ba0ecc338828d05924a5441f88ef0d2a1d4404487131ec20c12091c1231e3e2f3c287805d03120b246824123812221745e7805d0312482c68240db9206405442e8faf1f5a3cec7cb40cb8196172c02586192c3a184c1f785530bca0a0c2a387c31365032e00284e90612101205bc4e50162028e051804b0f3102c600b800f07e1028e02585e72505023606b846a80971aa415980210d4622ac05184f50b961a9430684e5000a40e40258553011a18e432d86a90d4622ac051804b0aa61394002802109ea172c352860d2072125c046c2b31db6255c01086a3094215c4030805f12d609f415884731506089439f81b30781012e051800509ca40e422182b300e6008435486a3115613d435285cb0bee023405887d31cd6028415382b108e61decb5691410096155c05b83310532064459187f90b520efc27483ad036e060480a404ba2820acc03986cf28e217d402586f32b5102de26d8e3081630acc01086a90d4622ac05184f50c720234306850a809751c45109215009636a467889d318f10236051800509ca40e422182b31db6255c01086a50b9602ecb5c803f0ae2036c2ab82b10ac609f441780612282023449d929906a5028e00285cb09ca1102047d213019501be7d881c1224d016605b915880ab1f9c3f7929511f21c244a08da480971784a8680a2800b04d4002804b2556023a025c005026a172c27286130bce0502002c0210b96001415980c907d64c2430985e7055e0db4291965f03da07ec0b98122800b17dc19c801300aa04d400280590606012c306802108f602c423f861d0d1a0b741588277001601bc8bd8f47005e11da037c6cf0dda1644037962c8163012c3548055000a004c058833f29fe0a9c26397068163004c02a8005009604d4306802108f6016418182dd084a13947448f1f056207f2037c72726161a4a025c059060e0c0c09a80210b964c24309961d0bca01bc005836d056a148c0fd871d054209c40258ec680df1394037808b0b96057a037c5cb0c2601bc1e58971077a0164183830305ba01541aa8005026a0fb426d854707fa0dc423f842514ce024424b81ff03420e141e04091a78640c442e8fcc80df1bb402cc36f07961c0c998876312e1001603782b10b964c24002847f011601bc02c87bb026a155437186ed00420f241b5861312e25fa40ff8ea50bce1cf439d84eb0162024415786270f7616dc1394059880a01bc158805882bf07fc09a405980de4a0c2e59309000a11fc045815f128e04d4212805509b613942b2841300b214dc1e587e880b32f3c16e801302d202ec157827d0546017402c850f0c92376c1f2415fa56201ba02ccbfb283e057c0838f2700b2469a0b4c4d1283e09442d1415f9ed2094484d40978b82375a037c13500de023e04784e5054e1dea047c36f026a0b74005842509ca18d2037c06f07d6172c010836d0a460db4005817302ee0084113406f8b964c24005813500420dbc15a91ff06da4a0cb0e8303293207ec150871d04e2012c3634005812e0724bf4800506c6057a002c13503924a0c2f38005012e5fa41b692b10ab61bb41f685e50b9658740b4806f0606008400983390bee07fc03989570a6a1fa41e4872d03960e1c1e082651cbe518c24a817d00ba2f3c28780e7258a0ecc338934d107220ec1f288290f4a098c047823519e633d20e5c1ff00e6004c0f9838525fa34a4141805d179e143c05d920b0ce2044412483e48393025c181806f026a1834010827708f505a603780970606172c2f4820105220e62037c097000a04d401080550026172c0b485e913164c2415981c906da0c941f686e70aa6112427a806f00ce1e5c1c189610e7e33fc9ce81cb2bd1080609a800507da1dea0e4c3630556483a0b4c1c90402025c0e480050042172c37386ed0b620f2c0b441c98392025c002813500aa0fb4376822b0aa62a52115c00b012e0c1c16e8135084a40840c38df68393025c0e4822b00160c1c16e805500261bb4293902117f600e430e82390d1a11da11cc59d250508ae0e4820185625fa20e4c15f0796025c00280210b961b9c37685b102d3151c1fe415f812e001409a80210b96002c1f686e709ea07fa04bc0050abe1012002c13502be10fc2f384430142109401080550392))))) (q (q (q (ReplayFast.packedGroup 6 0x9447fb40178042000c065810302aa005c02a8cdb0096173421f970701220f241e582b10c2625743f492b1140602ac9f383810622146a055c0af04ea049c81e86268123173402580910d461aa430680ab0c6e1e5c24e832106d902ae2d8875b0939024613e85f706725fa430982b52dba087c53a834108ea088410281be80ab005cbd2819b02aa5e9400b8055089e0f2c1e481f10b9a221498486a3016501565118154802f0554009802100aa336c51e97a50122164c2ca85d300ce4a34123827d14065c6c006801700320c74055827b02be0ad46e087df071606942458e2103ea0a7a0afc10d13fa06ec1108a4f096e0e2c97383190f1e14ac4f78ce105ed02460aa805519b602440068e7104e6139418880ab1ce21272055c2af05623fac05a8f6e812309f427283f7091e0fdc2b081550026157c055805519b607c4bd28a3d0042126439584d90aa6024426a817d02be0f242c2415f82be30920bec43108720c64adf8485208d057e19c892f0a1902ae0aa805519b65e9451e8339001e005c1fb8e71048a157c2b0827328760c8c24c84e50aa626dc18883c9130e306202ac1550026012c1a68e1d02be02ac26c805504a202420afc1550b9a012c30b97750c3209ec158849d0bca0e043cb4155875e0084b80852d01ea012c05280170032280c189814102d2483c18a85cd0bd206140aa884902be0ee4147415585a223a416c41038196000c0818155009614b20aad7010a5a4834052816902aa05ce87e912682d32a7c8a240a58b9a1a94052415582820c4c50183af0b7a05a477f8f1d0c4223dc0aa88211e5223fc41a8a0082d305041898a03075e16f4118825b1042405485a88ff0c4205546f690db106a44fa0a0cf7304b6451a081c0cb0042000c00981410096040cb918e1d02d205cc3aa8e5082e7004c0a0804b140605cc038828282e7012c009970702fa064451681728323185422f85550c4d05f6009833918b20a0c05d817d0c2a117c2488afa82fb0acc1588afd197203b44f287af15f505ce4de828282d3387400997230096280c72885bd02d2094482c90670c4205520b4cf1d12963ca2081c0030096280c2e683af002608cc2f49399241e48340f8800d00320c5418e971b261219ec57d8797105e28b439688450582057c08181732095040e0b484d9020505ce88a90d5119e5b548e741698e2a1c3c3aa8c5919ce33420afd1771e8a4394810895f22e1050666d8141063a0db40a2c31d07920f2c4e4414199b6483451e80130932113c0a08dc107120ac40098c0d06da59942ab8c3c8283336c906844f0932004c0a082b505060374a528a228283483422781f107924ac427740cb800627ec02180cb026a004c1e8801700be0184141858907da1624013896b2f8104d60b489cc8197000c4fd80cb00522712065c003088a27ec06582f904e64054508831d2969032e4fd802101960acc2a181471399032e22289fb150200a450880390196273485191b90026478cada85c10462206c41087c710b61624212802712ea0ad48ed827d077a137c7f291e50382130a065c0390b76094c83982311042216c2c48013214a111401382b504fa0ef47cf81c107561d5427290a68053010c0b4400380064314014919d0196097c12e95b71ea644c414894b52f4a20f4761831d088e09cc7f5410580820fc2065c029233a04d4014919d056209740059130805300a48cf804b2342171400190c504fa45447e482fb0eaa5e7c410881f11fe2394065868d248a11fc73587f72e224662065c003218a454402591a104fa3f24bcf881f11ca208447f8029233e0bec065808b08fe1dc2065cf530052467c02591a1000643148a892bb1036210412d8f2b22620a4407a920f03e2005c18a831d21e20af41b8827b27ce1e5cbf44029800609fc86240038006467c00983ef005244c430c85668053000c8cf801322621a942b34003819600a40828f5322a214c408e814522620bc400181412341000e31085c10eaa057c416826d000602641188821103e216c47283a924a206d423f93aa82bf1d5442b88e3075249440da847f067d05563588ea90eae4f8a0a2c1051ea614c408e91510052076499f8301060e43c44a591a0820b051401780290c4217048a8810505ba0c04183823121e246843ab881a820b04148d0804b04be4672082c029020a3f248a881d9008a00bc31088f705f6206c3ab878921e1041601780cb29a620b440d825f233a012c8d088f722a100a60148f53020a051612d9130820b40b4082919d005204d612f8f52820b0ce406586210b8217dc02591a105fe241440d8821103e20b442d88e504d245443aa978110b20e9c33881bd080100a68168039019618842e080290672454417c82311036208c410881f105a1fec42d88e504da09a40048285020a17dc02583ff2342422c3aa97812b16055414383a7040e1002082c0cb007217048a882f90462206c41694d31f92188413482852b6e036e7c58980805340b401c80cb0c42170489882f30462206c41694d304da3f2404c8141004200fc816803922620bcc118881b1082468408282ef233243c40a2802900c6093c84540cb86e204d40af80cb01b604148cc8313247d04168d0902d020a241206dc0db1f920114065913104b6093c7a9908b02d3018c1f840cb826a036c7e480cb02720c044dc40cb82be) (q (ReplayFast.packedGroup 6 0xacc74e8099004e03e400b83e12fea097483a40f9854e005c04c93c3139a0b740858289273613e480540f18c42483421484f08193026434691e71ee620c486a4033959a03c2013cfbd004e3fa400b819100663f8c7738fe5127210cc41e81428067057c013c02701323f9c346801707c2134c7de82fb00634d0c03588210b1e10ba013c0331dce096c06480311fd2009c00b83e109a63ec40098fe71f7a4d0c3aa8821103e216c47295271fba00a400982b5077a0e9c1b895230505032601881191fd100ce0188fe9023200c47f48033012a024e4da80168067032408e80331fc900c67de80170126360c01882f11f62001407c85888127024c018847f011603e60148031002e0f847f1844700ca04fa049c031012616247d84093806211fc045818a806709747d840278126009c018c1911dcd009e00b802700623e347f180331fae109c35a8fab01261b041f080f91f6200141818447127255442548dac81f3024c12e80f88127005c7f180331fae109c0188f8d00da3fa2018c0330312005c1f0803103223b9c02080630126012c223419180e6096c31780051f6100c67f1801700663f5c2138fe9299621ec41281a11dce00c40c841a1907a06267cf825113ce24e47738005023a3fa2019c033031206467d8825b1dcd06260198fb10312062e12e8fe4831300cc7d880170bce022c221847f26e626847f440338066002c01980651fc60aa409fc017260a3ef47c682f9283e109421986191fc900ce7f180171dce10d41288f9f0be64a7431792830066507a08fc51f2995009e7f1811f1fd204fc7d880050c5e005c0028fe508660f842c48fbd004e27640a1ca271f1904fe0c58ee703123e3408f8fe9009620f47f282571f3d047e08f8fb10312062c7c68ee7107a279a08fc017023a3b9ca09887b104a00c600b803100263f9c9a18fbc823b005c2c48fbd084a06e208cc2fb1f7903e60258fe481bb1ee40ef40d9818e4a82037c53f00de032e2aa8d9680df362c0378557184d01be6ca82af163a082406580d9197e5ee45d782a319de31bc1d8816b046a3e1c076806e81b3298c5d740d388c202cc10140cb833a14fc6c540a584120854607409fa64e005a04cc09900261a94296409987de265a037c84b026101ae3aa80968057093c78a4029856600ac30c802904be01bc0c2841d000600a4039806b055e3f9496096fd0a5a5e8c7a78917278621ec16e882522e60d943f080ca80df00a403980130a5901ae06e802900e600ac00b825f07c20a94157811f050201bcbd18099268a14b48f180a508c21abc4a7853900d50266159802b0c3101be128801700e6387466d804b214e5c1c17d94fa8053005c014806f07c200acad38589054a047423f80c909f62734031928d08b6546a037c02901920f84015811d0b120abc4e6841d107a5e8c04c842900de264c9e1406fa21a21ec3f2810d1f6201bc06640518852289a014c02900963d147b784e91dfe0be4a7b8f6c80533dcc01482fb1e8900a601483e100a249d46c1405180523b9c7b985c7007a00ac159810d002609fc799810b1e3a3d144ea809f104607e43f18eff2a5211fc028811880530a04014405180260b34163805080530374069802b1ee23dcc7a280290b8e0bec01e9343104223fcb888f6b103e2394a938f65283e24c436d858f2b0e025cbba89488057009c01580f9089d00ae0258185004e03647a28f7305f600ac0148425000601b42da8eff023313747b540d98322034c06c8185054a046408f8021036e04fc39c80210056000c0138425089211443bd83f90e6e104420a804b028609440d0907f214e2a9c76041b7830a000c1528027089211443bd83f9009600ac21282510342427c83f90a70eaa325a0d0d1bb241a42920c8c185004e0a940c88003084a0684906805519b601b40258e508343009c2244191884a061400194010321066e16e8185000610949e14191804e061415282af2dba06ec0c8844b06de5c020c8c8a9134d06161f0801682fb0f8495285bf0b72012c8f1415f80963fa20aacbeb002904ce18f8fec824f004c189410394da373437040ab8142053400040a5856602846358d2d1af219c43a740519ede1c6c7994017802e139c00140299ee2384c7a24017800601440148003002e01444fd89cd0546002a051c5c104610266099901480a3005c1428003075e0144b80852d01560a44052804b02d22a1c04c80a3216a096c78e40a3809601c42de82850c4208c440d8823105a1fec487826b0012040c12d8f65054e07dc2498563082e028a081d0151e6624cc8a0409982d2506412d8f4c80a30ebc00b800300a2026405740cb863a444204cccdb05220a141528098815f3bfc12f9046813302440098a4f0c42170466d8099015e3dcc0658231103620b451e826906e60dc4794831d1be9032e17c8f44815f097c27291e48133241440f88e510461fec40d882d05fe188495c826b0c5e002404c8047147a494423f924d01c901460098017050a000c025853d015e0154b9182a70c2a5c1ca318051071e032c1288f7305fe4acca0c83791ec9032e85382ff25664ae484b83791f3d014602a83af04fa387450182311042207c47f88e50196094402890a7212a3e7c1fa877081973dcc7738771090a11fc9108f64815f17344c740ab8a5a012c0a04091a1a2097c78e40559dfe) (ReplayFast.packedGroup 6 0xa4580413f80522cd209ac02915d104b60148ab4823b00a4587411980522c4a086c029162d042e0148b0a81f300a458c40f180522bd206dc029157d03560148b1081a709f41c440d187e60fea065c25f2299030e37481fe803f012c00f402b84c2012c775802b1e7903062ba89b8817b00b430c4037917200da02ac3c900a902be14881f1056a0d8c1e483cb053a348406940a580fe027e1e995a2812b36642b48bb280eb085c05285571a6501be0638026809f00a40578d8b00ea365c397806f1b1e1e9c58e8217009e35e404a9809300a35fc229921918de03b4a2a8483002d02560378d8f042e4f6c46587ed03ca025408a404f80de363c03a8561009e34d43c993ca809f01d46cb8b1d08fe158461380af1b1606740378d8f042e29749ed88c51196234445b87ed05465a246378017076603b40608113022a013c09680bd01864db42a74075813e02bc6c58563184e06742af8d790e9601bc6c7810d018e009c140827d00ea025c16e80cb1d06280a065c2dd09d21b8c26d820b04e648d40684097a83e005a03ac20d22e215f48ef90cf118e188494781c300720be404b406f819601bc69a8557015e362c03a8bae812b01fc5d74075812a01d46bf40af8a7e02bc2a48d96819309fc1c640af815e34d404f8d8f0a96309c1518c6f01da515c2a38d78815f363c6ca88e1175d027e0148b1c812b309c103819d0f520e84494802910d62c743f780ef109a497c0bf83da80eb00a458e82110f521d2c1de8793078a21ac3f78c2710c22334a238d8f124e35e404f811500ea0254061880b094615046c5926b08b227cc0a583d4813f03bc0768d7f18de150490c849f1b15025661382110f521d2c1de8793078a21ac0148b1d124e35e43a583bd0a8e2a6a043c01304c101ae1f68e5e80ab0d8c4aa4051916a2e6a01ec029012900c680b9126805b00b407c8051010e005c0a3810b30460cfa016c01700aa09f402880170d1a00f406a802d21aa394405786211d1a120408c84f0805b035400b803d006209f404f82b1010e00b4159868d01b6015c06482fb1c4201ac04186211e39032600b83e10192387206dc017007a0f8404c82b30d1a036c85f84f30c423cd427840db802e00f404382b30d1a1d5417d8ec1012e11fc24086210982432a06ac2a700a2005c1f0809922ea479c09f81b880630a9c028801707c20264018904923ce04fc0364031802e01445019539103e239401e83e10d1a184405780312042387403680c99d1a2872057c2a700a200b40a091cf1ca207c405684970bb21e5a04fc0c904fa027c70e80992e460b7402880170d1a00f41c78e510c4201aa04fc01700aa00b415393990566021ca7f809188fe0b746c18016810f00b40258099010e032406f80d501c6005c159868d140654e440f88e50122479c0e881d70c22473c2ec894d005a050472884cf0f2d024600b80870192280ca9c88230ff6038c0da82b3013e0244810979300da109404282791e89027e00b8099010e0324501953910461fec07181b505664124bc9806d084a021413c8f708123005c0438a03007a00c63468030810f005c0ec805480a3012c016c09900a204741419173005a0b7417c82e5208e26bc888402d823a0264141805123c64344159868d002e00f4a9c8f31104611fc3578879015a3bd4823808703a2075c1e080510132478c00b811d21a21a3401e8f31050611fca9c882310f21abc05682b31dea411c2e0802c810f026402891e30b820cfc016d1dd005a3dba028c2a7019217dc02880db015e036c04f847f0bee0474043868d002e024466d84e7007a03c206dc09f01c217dc158800b0269027e02885f7013e0cfc0a1801707c2036c508414383a607341e0409f80a2047404385f701320acc346809f002e097c057809107c200f431081d909e21304943409f8bee12d404f40518bee005c12983e100a2057c17c90170286208c0f4865482bf036c83f4143802e0f842fb848880a3005c1f085f719b628f49068050823b09f4064c055002d021e00b85f70132166c02a83e10bee021c15380da810f02649c44055804e03e4153809907c2047402a8cdb149e02bc906848708524f0c17c8a3c80ab015404380c880ab032408e83e101f20a9c04c8027027e121cadc842b241a015209fcf23241a5c8a064c04b07c203e41538099004e3dccbfb80c92d4a483465e411d87c203e404c8027027e050c0258f732fee2004064c0c9278604740a0414381f214b409f83e101f2009c21b85c701320edc66d8a4f23fa086c43d8825147a1f842c6413f87c204fc07c8027086e026452784871d8228f209fc3e101f202640138087027e121c537413f9b060f84043813f05f603e470e413f81f20a9c9068462810f021c36785c7004e00d407c82a701321a3409f83e727863b0443a82ed11ca050c907831d21c9050eb919247023a0e3a09fc08701f20264013848725125c8c23f82a70a4a07c40d58796810f03e404c8027010e04fc2438168827f3b040b94087854e0f8407c8087241a1b3c04c8027285a3c8cb538dc28233478421391bc81f30acc74e80f88007507c00140f981f227ec08c868b133104765018229203d046607c89fb0006012c04c8119228e41d47609126823303e44fd8003054e0ffc04c811905ea4f0c12787ce823303e415383ff0096093c85340f9828e))) (q (ReplayFast.packedGroup 6 0x20c0b4410b96ee01fc11240ad815a039207fc03d1e6503ee44288088133186400b83e1010e371c8ee91df1e1a4a6c139969681035ffc1b182a31715015e050810b00ae34f40168d432df2351202bc0a100ae350c6a296ad01fd015e04c80fb007a02840858d2d01060b5c6a296ad0a3e020469d826d00ae0a043e68d4681031824050851f2d5a03bc23782d901021fac48a87ff0e4e56e4add40fb81f60b5c91a84bf28760fe40ab8d3b02620004085853f0aaa34fc6a39689117a22746ec8d43054e136434597dc81ff0b5c07f810a8263155c16b40ff9a2a0b9c69681571a7503ee67582d7021614fc69f80a1068a083c0b5831b01fe318409887e70aae213c6a38d3f000203ec132826f06f633f2098c0a1068a042c675816b05ae14fc0bb820f1a7e03fc630810b0652497c69d40ff876203b42ab8001033a03fc098883b1096099a190c7eb0fce212c94a826681f7067467583b1021622dc07d926b01de114c7598d3a8637155416b42f787f2148216bc10b1a8202840168d4303c63512110c22106362fb417b84a3005a32d4077832119560b5c063853f19661ec4904432184420c6c5f6820905ee00b465a80ef0aa632cc3d8858111961fb46678b6686370bdc251802d0ac2152c16b418f8a22063c18ccefb09f90bde64982f6862f181418242f795f600b465a822116ce0bdc0f18cb285ef32b457d82f716ce00b465a822102ae5be465743059dde576c3be89f485ef2bec0168cb5044232a45b382e78c061eac28f82d911f62454bb396f685b31fc4401846f03ce512a16bccab044232d46588cad08aa226447782d7059632e216bc221196232d46558cad08aa22644629341196622843f8855d01b22fb208bc0ef022d0b4e1058b7316e2028415185df169d0b3645f81ee81b3082406c42ad86be15b203ac21500e908ae016822a85030014799427f83b20a62136c0992f05092e16e8018825f04bc0434129874204a2120c517296507ae16e894282ef0d9c08541598c922e7a09ec13d02ae2e4c2ab82c1167e154c05081590aaa2e8a0acc12d0c92031ca08413d8aae2cfc2aa8ba3025a2e5c29f8b9b01de1cbc08b80f38aa60282068c16501a1021e1f78087007a0264009866307b90376185801881931eac34a401987de265400c824080933f147cd8fa913363f2a00cc0c9025e021c332801301920fbc01e804b0b9e0064378900b05460dd402440c981e602641f785cf0de20f5c35e8019007a09fc1c48185002610dc0ac40198132032400c82d7027a03742a98b2681bb037409ec1770192006416b81eb07de04f20f5c59f12f104f60648013027a05dc064801905ae1b142cb859f05a6498422f85072a0a07cc148883682ef032400c82d70b3e004c1f7803d2622098206ec0c900320b5cb3786c9025e0cec2af809900260374593413d8676410200cc3ef027a0064064824b0b260ab2097c223025d04f600983ef007a09841f7899481930fbc4ca80c904821b04a2787610b3a09b2097c0130f824a12064c281025e004c4ca8099242a0b341738b2701920bdc3c2833502ee04f413097ad18ca3b62064c28101320b9c5938013132a07ac0f683350f1a098454280c905b10bde912812e85cf155409742cd8d822742140c553025f2654097824180260902097c0870b9e1994a704127825e5252043c09905ce0a041f7827f0d3a021c00982cd0482049c296957913990b9e1f78661055b0264009803d07b9021e04380f38096004c2fe89cc810f02641f785cf04fe012c00982810d3a5abc33394e71faa18ac26d84e901e60c24156808712a214146e342ad8aca446c25885ab083659920acc2ad083d021eba081592b265dec0434159a4260b9c20c81590d850bd68f681e524110bbe18d820285db117c3b942d59aba355c60a8d551f2a160a0cbcbb300fe0722069c3570c0a1c243be8e3a815f1bb405780d30ac6091c360819705ad034e39e80d2815f02bc2b1824724ae254c1b540af8ac6091c92b82a306d100a601480ae804300843ac42d180525f0205ac02901690b3e0148354843300a410c42cd8052142a163c02112b10b16014865a858300a419841598042056215ec02911190ae60148804856b00a441542b380521c72158c02913450abe01485f4855700a420542a9805217c20aec02902b90a9601489d8854300a44bf429f8042338214ec0292d7103f601480fc853300a4741429780520b3a147c0291c410a360148de0850f00841e1427980523b6a13bc02120190176014805c84e700a4279427180524eaa136c021110509ae014969e84d300a41a842638052543a12bc0292c9d093601494fe84930084395424780523ad2121c0290d4d08e601086ca81cb00a4072422b80520ad2113c029158508960148afc844300a4577421f80522bc2106c02915ed082e0148aae840b00a4559420180522b920fec029159107e60148ada83ef00a456c41f580522bb20f8c02915bd07be0148ae683d300a457041df80522aea0ebc0291619074e0148ac6839b00a459941cb80522c220e4c029164106fe0148ab6837b00a456e41bb80522cb20dcc029162906de0148af8835700a457141a180522ab20c8c02915d5062e0148aca831300a4560417f80522af20b9c029156105a60148ac482bf00a459b414b80522bfa0a3c029159d050e0148aaa8283) (q (ReplayFast.packedGroup 6 0x62415780252ce2234400a839510da1b3c10283110586098c9364025844e062415792bc8047036495f8ea6800300040788220800300c401185530001008e023889500f50006023807b02fa008c57d8025000206b4029402590d61fbc04c807b1f7e2bec43488f5113e008c02380b5077a1bf407b8cc3057a3764012807305ed03de01880b500f6011c011886b0fde026437e8fbf15f6219c486886300321ecc1d68157198a33ec1da86f92ec20cb48ef4099806215540be802317fa333408589dc80a701ec7df8afb008e1ecc011817d016a1094018805301fd011e0be80230062155407b82d90742060c435816d10160264a53819d0a7e011a0c1c0310aaa03dc0be82d907421ea4ba4802282db02d4018817d05b2155407b8023042a05b42a0804682db2194476886b10c2202c1d087a9033a511493581c70c7a0f8a07fcbf502ae2fca03dc0310aaa2ddc14c803102fa008c59d86fd01e5014e10a83c710ce243445787ff0a2e05b4acb9761055a524c1ef805300f617e42048683247102d670183bd06de02d407f4023804603c69588030804705f411080310aaa0a3c0c58afb041609a41b78023043e147c8a0402380621554112802310d6202c0a79141030e27cc29f80f082fb155c018cafb030600c4105818d05462bec0c1817d006207dc10595a3119623d4238418d91c208820c1c183006205f40c68afb03c62d3a0c6c17d0ce2063447c87ca831b05f401888cd2681060e0be80312682234443682a30442324c3a1407780ee099a0bec03115f606dc0be82988303031c904417d842e5fec052403196e25fec126820d0062021c00b818102fa08840c1820d0062021c0cf8f7083072dc43d9807f031a132c4218f4501d2070424381a2830309341068b7105460602018c24d041a2dc4018818198aa03b466787ef11f211c457d40318546002c0188f33033e0832018c031142645020a7c0311e6504ce79980310079033605e8f4e813b004c141409b83f604ca037c09b0a8e043429f854b183a01bc16b409b8a9235bc08682810a7e359c2a58c1d0176178c6ed8d072aca31a2049c557183900ee958822a8063005c21294cb10f6209404980312029002601d84250b7e0fa443d87e50ffa01cc0d180cd0012027404d814f03060604297409381260b74158434583a205cc1648b5086830d841a581d102e64f645a8433b86c2340a0e4c0b906920a9a0a0c169069205020cbc4470079025604a8609067502565d98197141202546c9819706724b1a0cbc1c9009e0d1469c874310c6213c43587ef10ce20a41a0820f032e497c6c08d9906da5be46658d89046650ac1158479021220446c68d0d04ca0adc1be4345812a4ac46c94341807a065c799433d8fea08aa04ac579012900b687c953d234d00a60168028809f00b4027408b805a022a19dc02d0a650cd601683ce857b00b415e42b3805a0aca199c02d14c90cc6016888683ff00b40ff432b805a10ea07ec02d01f9043e016810e865300b47b34327805a2572192c02d2b650c8e01697e884d700b4135431f805a562218dc02d2b550bbe0169308844f00b411342d9805a2fe2169c02d1a4d0b3e0168b5e856b00b46a742a7805a2f720dcc02d037106de01681b6854300b460d4299805a2dca140c02d1ad509360168cdc847300b46b241d1805a2e020d4c02d169105de0168d60827f00b46474135805a04fa095c02d026903de0168ce481cb00b46e540df805a3222061c02d1b9d02e60168cf6815f00b45cf40ad805a3562054c02d1895029e0168c76813300b4664408f805a2f7a02ac02d1ad901260168dd4808f00b466c404580923f32008c02d0805003e01f833f03a20ae2006c08f01be0384022803f0022003c2aa80470a920032023c02d010e18640238cdb0932371c0578a231406293415180551425011e01686190a5900360478045008e00fc00685550132029c15187751435029e01696fb19263ccc80a9141030e029c0618a86814f08844978b70813310940478045008e004404c85970dd213b426b80a706de0b7400140a78aaa021cb4d808f008a00443dd92cd054605dc2628d1f06d50266016808f008e00fc0ff408f815209f42b1855f049a02e412380ad0502155404784e90dda1ba437184e50096495c04c80f704c102663b48763010e04ac11c870703520a9a047c02d0152158c2af827d049a02e412382810aaa021c05d969b077207ac047829901323ccc80a82ef22820ad40c382d281330cf464987bb079a2404b22408f805a1554043969b0152158c2af80e5014e09f412680b9048e02b414083130616137427382a1011e0262150c02d181248d415987bb125502a601685630abe039405480a7049a0a042aa808705b213a413f84dd2d360b3c16e82a1063624fc60480930c32336a18dc02d06c60c8c15942d98ac6157c140827d0aaa0b6468f82cf06d60a840bd8323063613940258451054d0c6e68f82810aaa503c313970685df00b4b2d8221081e24bc4358c0717ee4a0410642d981ca02a4053824d0172021c16782a10d0a0c7c37682ef06da5a6c3dd8d08854f00b46e389e9016a3fac7bc42818abe158c12683f0847308e431d8eba82b300b40ac8ba284e7020c7bc426d810a04b20cac1951d6d099e075811482ef24ac1b189008203072c69c8d371a6204045c94131810a) (ReplayFast.packedGroup 6 0x9e18d82a68047008c0138607084a02f401e81311ef1009e061813f026a03b40418217022a1fb4465857c8047008c06182a3003a0ca4ac14023884a01a414280bd00ba016c19c82a3139a00741ad834f010e2a843038425017a576c46587ed11ea008cb0780070106009c95c8f2080bb1094034805d052202f4b9c40698546007410c82150399017605e82a305220a541498607003a01543d983c72b0610044198d2322e6219c43581cd0cd60e541c888890fde020c21e8027090e4e1202dc60700b60a8c00e405b8f660f1cac184f710ce07346de88290106508c08440578a8a1c02028d611002d009e0418110803b01a400e80270c0a014402b805b000e2ea45cb405b803a01a4013805100ae0abc28e81e3034e075a02bc119173a34546a64051804e01a402e801d00a204645508b9d00fe5be40a78d5723d60db2028c027003a0abc034805d00a218141b081e304aa21540a591eb0239014600e8027063e01a430282af000e4af49b193d916a6001c02e805100ae0074013831f00d21814157815900b6103490b856308a62cfc0c08efd03ca1de4c02967e80b7056403486410c8e25cc003801d004e0c7c30282af068e2e64a4a963d00b65d5c37c88c9119619b42b18033115e1fb40c09831018e01dc0f380e900fa0c6417a4051803a009c18f80690c0a0abc02e80870a8e157c115856124325d64229834700e2477c16a86f910aa0b8c1b080330e9a0142013c01d00d2359c0868ba100fe01bc6a88027045501bec16810c804f007403482af021a2e8403f802700ae01bc6b18d670f62157c90c85611ade114c25c8c1c804f01bc6b18d670f6204349a09831118a4f649a68c1d116e31a40f280ef1aa24864229938b28ba35bca0b8d06801b0034013401f803e0bba013c017090e009a03dc26f045501a600e8281047206e410b8325014a02ba02ec01d151201740dc8239009e0a041928195015d017600e803d15120cc405e805d021a09cc69b405d803a017408c8aa11a660b9c5ce405d803a0c7c157803d15120cc405e85832c7a23243be890d0e522a9402e8f788047260419e401d8046007402e81cb00fe2e4a02ec08304d900e628480688047008c00e8555066200e46b7810d0aa6015c02e809280eb00f47b7405d8c92078201cc01d007a007405e833100463de403a801d017a0cc47bc8039004615541b0851f1e660174080836d06de0c04524875302ca50ec385817b1e8a0cdc61e97a5050d00e600e8331017a3c0c03d83611e66004c1b78f7f05ba170401c8231104621e47bc811f002d01ee00e8331017a008c7bc80759726144c09e8b9880bb072c03a8d3726b234ba02ad1010455008e05781b9003a00f40278083050202f41988192803b00742a98056803b155c29f84250aaa020402a801d004635bc6b1810d00ba3542011c60500f619246b888f911e2202c3f78861112e23b43af8099018e008c10481e1022612346a5807f03ca1cbcb4481c30daa4cca04cc1d712da035202ac1b90542015415a817712da22f43f680d8810314fc2aa83ef02ae02041608099015a0a340a3810d01f2047413580d5000e1814324851704821cbcbb08fef0382242c3ae40ad804e031c60a8c1d2df22cfa04cc1b9015e0a840568329050201fc06385172282002c774408188fe0204bc5868904550206123815704e20b4414e845103fe0c9c2e58ed8803b0a8460f8c13003a305a03dc0f90046354a038cba301f25be46ae405d8e5e045a00ec01d0595016e15583171741014e1048207000d011e18590df000100c618482df0001009654383130001007602d88f8802b2f842aa8bd8800f001c0a180150552089c0c492bd119623d400e812d02d211c4029401d802a06241de801c802b15540e992b100290076096828d125d00560b4812d000e005406d8143025224a200ac2270a92074c00a81a1000e050c00e8189256204b41d093a70c92009200ec2270a92074c0038143288e2324465890d11ea007400080d302d1007600a854903a6089c0038143052e0074102874703620e341329447118a4a5448c8173044e0684338823505150076a2388c711da4a3c462884f0e620e6c4039395003a4b6c2a68000802b00542a481d2802b005429f8188804b15040504015800e050c9db82a30259001e01282270aae06243d88007000205a42b181d30dae158405086490a96036c3978677002a0cbc0ef81dd1246233443094a30af64d4c229805d097e1034b1485050f2a0712012c0250062155c0df8189000e000411388f3121a05a436b851906ae2982018c031037e155c0c48227054628340d04031825a158c0e98557037e06240038001073e15fc0b440078ac2001c012c56303a5001e01281690142089c3248071000e0a8c0d08605076619c409188de800f00940388169014200c40c482270c92011c367832f000e24840b9890d06c621cc15197dd02fd01c6397854b01b5001e37d83b1044e19243d8832f1236001c338805385460682023c163004a05a410e80a1044e192401881890f62021c1888605093601743ce80812b8605cc02382db29d25484a398279181201c48554047843a089c151879f0342039c2f640318142089c2aa81d30c92009411397b9054605a40b981a10c0a19c439a88ef0191009611380a10c921e940b18557004a492c1138649025a)))) (q (q (ReplayFast.packedGroup 6 0xb744da803c8013005c000822d045e00f413c800700e60f8400482f105f20b94099800b0a6a0f240108a390096009c01b81d50136495c162803d07020dfc2b9820303320a5412b816e806f01e476940278a6a00f41f7842504f202c4144806314521afc2b98f85201e086c0268875019e3ff414880b327ce4e6c973900a804300f413c899100420a92004c2b1001100862b0808a801300241f0803d07de001c6f7400987c2000400380730036408417982ff05d604cc0058009015600848b98253032e5e9483f4021807a000413c804b08860c9ca07845f2d3100260da89a5000200f41f7827900423f0c42990271d0e0022010c00107de495c7d389e91c9e0024875401b807a0b14003c007002d003e2229600800f00f42b88065000e012c0924007800e01cc01e814f001e15c4032805f000e01cc01e814f00160f2401f80e3003600042bb8a39281e1114176401b807a11fc0cd400d894e46ba003c03d04ba0ce4039857127a2017c00d92c7001a009c151800700863d8c1648140801b0ce42b8805f27a2003412e917305e2000400d83ef0162109401f88090f0a09f4ae6941f175609dc0908493067d006e19c801d04560acc1ae835b06861e542b58b82801b00f4212808b007e012c00b847f0672038c0f593c2800f001c115800d2562322a006c0070036324401b800700363244006813f16c201fcc18856317d1006e0068007027e2d84107807f13c6006c0449825257a60c4324801500ee17ec300877d0cd219ac25288c9118a482c9a68be902aa1ffc45788b7018a02fc07381e503ce03ac0c78c83081a12f4229938b0a96321a00dc579010e0034003813f16c201fc02d934124164d3446280bb03ca50e445b805108a6119c9c58c86801b0644003c01b000e0b34006855300b5001e00d800700fe259c03a803b00e201742bc8069001a1eac3028ef126c64d043be866b0cda1914464890d002e245c43888170da21c8c171833906825f742874007803600ec038805d0af2013c034822b001a04bc02d80750c0a01cc00383610a3a069c0f483ed0ac2023403780531176000437986f901a200840d5403b801a00de2af805a801b006c03a8605006e00ec166808900e200349b140378456006c03a8605000e0d8401b92b1059900de03495a30a3a2324b1e890d13ad006e01d801b002a013a00dc08100fa1eac01d801b01062d740f783612df232048f5840d029e00145ae83230456483c62d836b07621bec0ba8037010a059414f408598b607bc107818509da021418884cd17ce023c0ce8c84811f103415b82fd01ce12ea042c40d02ea08742b081cf03b6022c0bc82c6806f00143ca832b24de12fc0f981ed010a1e74206879528de3214334818517ce5e54045855f191a1cbc01b9688810b1e3c04381630602090c7a2969b07160aea041c08100fa181401d8083010a143c049808f0cd23bc2049c0e72699023e20684ba810b01f404181e300d2109404084a30c0a00eca4a97571dde049c18288c911961df4335866d03ce03ac02188af11ea1a5c2de91eb16b613fc08d84fc810701a4040807d0f561814003836112262de40fc91eb0355020603e86050076020403480830a3a078c0d381e88107001c2708b5881032d740f78d1518f9010e19d836106960d1200dc07d0c0a02042068f6f088e02c4206804307a209243ca801a810301f4302803b0a1e477203ec03b02560b3c06f821706c2027a027cb5518e206f402781e318d901ee54b800080f3094c7f8407798e21814027405380a601fc0a6819127460d641008541059901d6095807f059d01c60fa807f16c501be0fe807f167101a610b8213000d016e01d8c75014e07c405081e318f101260b1803987de012c01c804b02b60004193815321be0a0c186823f14f100e60b08047064e55cc437807b034a2eac10e878504de09d407d402783920d841a581d0804709f41638397061a15aa00ac05d084a00f402d8039004e005421280230c0e043c15192c7027e04d4bdc833901da02e40b5832108dd00e60138015084a00f401185550456007401c835b1e660db40248607012a3d141d08395015205241694049884a00f4013801d004600e41ad8f3306da0c5400a80130422155419a822b050a0b7405e89f71efe08cc038806f009201a40af407186b608441e388670ffe0c3c0dd806901c901be0098f7f10220c0c7a287551f0101a6108835b13ee1d3c03c88430bba4c6c413823a8073109401e80bd021e3dba013c425017a18242128074802b109401e80bd00ba005401386090325009e00a805d084a00f40138f3306de3d1401185550032000405e8039009202540af82a3192203b466787e7252a4b1417d82f905ca09947c08f031e5a0a0ca8581d9026d00e6212803d1e8a00041d180390aae0cca01cc00107460dbc3e0822306d610942aa8019007a02f47bf87551f02136c27285570a7e033491a803901f9005602e8425007a3d1401180010af201a400a83a30aae2d2a034c42500ba00f47a2800100461554034808f0746155c0d44069884a02f4011803d00ba009c799836f021e155400c8f7f000e1eac03482a316c65d341048557169901a632480f2804f008c19c92c71925008e0118609084a009c02ec083010a001a02dc0bd1edd009e05e80748047008c21280bd007a04c401386071edd) (q (ReplayFast.packedGroup 5 0xa8c00780170272006400d950b04de0a0c01196268037000400e8007069e3ccc6f582fb0195003600d800d002600b409c8033045226e4141403380360034016822b028a0004b9084e9000e1082016c00d0456051400d8001000e00b40258a390b5a0054810806d0c1500b6006822b028a006c52b80008037003400982dd06060c0400a822b077a0d8c0a28007254a02dc410885b283e2a2c01080270eaa006c1d34027800e3d6412890908043001c79f401b86e239d2006c01b001a001c1158021258e00b40138c48805b00e405e4027800e12b450d8dc68043009402580168037001c00d822b258e0034013804b00423122013c01b001a08ac963812f000e01ec013832710de55ccbee92cd134e040c9cc8f1300561d54216402780f64b1c010c007134e098450d920d2cca0912006c2dd001e02f4212941f0ef6003200dc0250096003c00bc007000214ec80a82f91bd5003e00582dd001100360038ddf254e3c2a005c00700ad002600a941e800f061400482dd007a1094a0f8017020a0194020883d00120b7401e83ef084a02c400380730036002c83d9159001e453c127931b011604cc40d832305721f1c8048b748017006c01a8017020a0194020883d001200f41f780b1000e01cc005800d2122022c025824f254a04cc19184dd06020ae45ba802d28c602741b88a6a8037005c0828065107a002401e8425000e01cc7cd824f0266137418080448017001c00b810500ca0184020883d00120b7413c80b12636206c410881f0f8e23fc42d88e50036002c11583bd0042048429a8307057257643aa83a707560dc40da827b27ce599c0d9859d0b4a15cc49d84b280430414032883d007a0fbc21280b10116012c191847f00d61dc42518e7e8017006c00b810500be20f401e8073052a0a8c00e800b00aa04cc090804904b20e4c0194017801200f40038027062600840048027002e0b7401e83ef084a001c01b907b22b2003c8108fb922aa456c98d808b08861a1c40d84a1229e454c3e393d70506128c1bb4037800e00f41f7800905ba005c01380370626002c1de8ec3254a0c4413c81af1042207c47f885b11ca00ec045832708fe0b6c1b883a7074a01643b883bb08d900ee95281af1042216c8d88a050986003201bc5f72bb258040b88ff5001a1c643aa90431209009e00b80071e96002416e803d07de012c0138121140a3fd400683031382012cab3931b10461fec92e4027807a0fbc0259717002e001c00482dd00e606bc41187fb004e45cc81991af23563f3c0e0803702a204ca01bc04b060600a487b94d52191009e004803d000e01cc12e8133004300a416240178012) (ReplayFast.packedGroup 4 0x109423f8003006a009416e93c3006e17dc0028311254a0084119801f004e0a8c00e833506da0b0418a823d13ee0b84551802f02ba04ec15f4027846e08aa010c003000e041c0138f2700420ba454540258052000c0038001004a001400489df281e094448384c90bd2019c06040298032109423f80030052011c0258035005a0b742f7402988fe0064212803b05ba4f0c0038283005200d4a4d80272b6e008405180051042207c54588ff0fb900ee0008003000e0a0c0128005064600244ef940f0073094448384c90bd21fd407a89851c4a269a012c035000200641528024806f006401a800708a100d61f68018805b000c0038001005a005a00cc091000202f400c84e9004900ce00180070002011c00b804b005b37ac015801184b60042015c00704ba3282012c0031da6097c006402384be3b4a00cc0090035005e0038f4505e23cca008c2e521b9003600180071e8a0be41728ef280130a6c001c18500060004004804b001a02f4193801705220044012804902ce04dc162401780060034000801705460dba00bc007085a0bec015400385ba005400140098012005c00682a30031006e0038a3c80330004009800d000e0d9418e970f05f2108450881392a1626e4a1340098012005c00682a306d9002600b82dd063a0024adb4017801a))) (q (ReplayFast.packedGroup 2 0x40038009000a13ac0074009800a000c0184007800a000c0234005800a005404b40058016000c00382dd001a09fc1418019000a0c8c004803913bd0066006801b09d20022006c003281e00340028022801711fc0018019084a0074023804b00660b749e183ed0015007619c802901c2038c06b827d0032) (q (ReplayFast.packedGroup 1 0x372003c24b000900060008005002606140074005800e001400180090096437a004c007000a000c0158017002245ca003c007000a000c0258046800f) (ReplayFast.packedGroup 0 0x50026000c00380010096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36927 : (runProg 6 (evenMask 217) (s36927,get4 s36927 0) p36927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s36927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R Z7096 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4420,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,Z5127,Z1783,Z1783⟩,⟨(R u20 Z2660 20),(R Z6009 u108 108),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨Z159,Z3645,(R (R Z7348 u94 94) u108 108),Z159⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4680,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1930,Z5495,Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R (R Z6515 u94 94) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,Z7604,(R u79 Z340 79)⟩,⟨Z1317,(R Z4836 u124 124),Z1317,Z1317⟩,⟨Z2230,Z5657,Z2230,Z2230⟩,⟨Z3042,(R Z6743 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z569,(R Z4098 u76 76),(R Z7731 u94 94),Z569⟩,⟨Z1491,(R Z4988 u76 76),Z1491,Z1491⟩,⟨(R (R Z2478 u40 40) u46 46),Z5767,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3247 63),Z6882,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4476,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1815,Z5148,Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R Z6128 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3688,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u1 Z201 1)⟩,⟨Z1181,(R Z4722 u124 124),Z1181,Z1181⟩,⟨(R Z1973 u104 104),Z5528,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2889 88),(R (R Z6575 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z396 88),Z3876,Z7631,(R u88 Z396 88)⟩,⟨Z1371,Z4867,Z1371,Z1371⟩,⟨(R Z2264 u42 42),Z5698,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3092,Z6790,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z645 79),Z4142,(R (R Z7753 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5010 u76 76) u124 124),Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z5803,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z6929,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,Z7146,(R u65 Z63 65)⟩,⟨Z962,Z4532,Z962,Z962⟩,⟨Z1848,Z5178,Z1848,Z1848⟩,⟨Z2756,(R (R Z6268 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨Z256,Z3741,(R Z7441 u94 94),Z256⟩,⟨(R Z1260 u17 17),(R Z4747 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2095,Z5550,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3996,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u65 Z449 65)⟩,⟨Z1398,(R Z4911 u76 76),Z1398,Z1398⟩,⟨(R u110 Z2376 110),Z5721,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3163 127),(R Z6830 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z688,(R Z4184 u124 124),Z7786,Z688⟩,⟨(R Z1628 u24 24),(R Z5028 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5853,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3300 127),(R Z6989 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7321 u94 94),(R u65 Z116 65)⟩,⟨(R u20 Z990 20),(R Z4584 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1894,Z5455,Z1894,Z1894⟩,⟨(R u86 Z2797 86),(R Z6450 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u86 Z292 86),Z3794,(R Z7578 u94 94),(R u86 Z292 86)⟩,⟨Z1291,Z4805,Z1291,Z1291⟩,⟨(R u106 Z2171 106),Z5583,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2991 u42 42),Z6721,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4050 u76 76),(R (R Z7700 u94 94) u108 108),(R u106 Z503 106)⟩,⟨(R u20 Z1414 20),(R (R Z4964 u76 76) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5744,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3208,(R Z6851 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R Z4362 u124 124),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5056 u76 76) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z5959,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,(R Z7011 u108 108),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7101,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4432,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5135,Z1788,Z1788⟩,⟨(R u20 Z2667 20),Z6028,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z174,Z3654,Z7354,Z174⟩,⟨(R Z1150 u24 24),Z4690,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5503,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u127 Z2852 127),(R Z6532 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3858,Z7609,(R u79 Z346 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4849,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2240 u108 108),Z5662,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6768 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,(R Z4108 u76 76),Z7735,Z581⟩,⟨(R Z1495 u94 94),(R Z4993 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2510 49),Z5778,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),Z6891,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R Z7127 u94 94),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4498,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,(R Z5155 u124 124),Z1821,Z1821⟩,⟨(R u113 Z2727 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R Z7389 u108 108),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),(R Z4732 u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1998 u40 40),Z5532,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2903 88),Z6590,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3881,(R (R Z7638 u94 94) u108 108),(R u1 Z415 1)⟩,⟨Z1381,Z4889,Z1381,Z1381⟩,⟨(R Z2317 u46 46),Z5706,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3096,(R (R Z6811 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z656 79),Z4154,Z7758,(R u79 Z656 79)⟩,⟨(R Z1525 u22 22),(R Z5015 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2536 113),(R Z5812 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),Z6961,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R Z7156 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4540,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5189,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2767,Z6312,Z2767,Z2767⟩⟩,⟨⟨(R Z268 u22 22),Z3760,Z7450,(R Z268 u22 22)⟩,⟨Z1267,Z4753,Z1267,Z1267⟩,⟨(R Z2107 u42 42),Z5556,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4006,(R Z7679 u108 108),Z459⟩,⟨(R u20 Z1402 20),(R Z4918 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5726,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3175,(R Z6836 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R Z696 u46 46),Z4318,(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z696 u46 46)⟩,⟨(R u88 Z1649 88),(R (R Z5034 u76 76) u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2568 113),Z5859,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R (R Z6994 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7327 u108 108),(R u65 Z127 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4604,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1900,(R Z5462 u124 124),Z1900,Z1900⟩,⟨Z2806,(R (R Z6467 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),Z3816,(R Z7585 u94 94),(R u15 Z302 15)⟩,⟨Z1295,Z4810,Z1295,Z1295⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5589,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u106 Z3008 106),(R Z6726 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z512,(R Z4064 u76 76),(R Z7706 u94 94),Z512⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z4969 u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5749,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3215 110),Z6861,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4374,(R Z7836 u108 108),(R u15 Z741 15)⟩,⟨(R Z1736 u42 42),(R Z5100 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),Z5980,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,(R (R Z7021 u40 40) u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7106,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4456,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1798,Z5139,Z1798,Z1798⟩,⟨(R Z2694 u124 124),(R (R Z6075 u40 40) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3668,Z7360,(R Z190 u84 84)⟩,⟨(R u88 Z1156 88),(R Z4704 u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1956,(R Z5508 u124 124),Z1956,Z1956⟩,⟨Z2870,(R (R Z6543 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3862,(R (R Z7615 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4854,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2249,Z5674,Z2249,Z2249⟩,⟨Z3075,Z6776,Z3075,Z3075⟩⟩,⟨⟨Z588,(R (R Z4116 u76 76) u124 124),(R (R Z7741 u40 40) u104 104),Z588⟩,⟨Z1501,(R Z5001 u76 76),Z1501,Z1501⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5784 u124 124),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3255 127),(R Z6896 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3522,(R Z7132 u108 108),(R u1 Z39 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4508 u124 124),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1828,Z5160,Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z6168,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7424,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4738 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2016,Z5537,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R (R Z7645 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1389,(R Z4896 u124 124),Z1389,Z1389⟩,⟨(R u110 Z2326 110),Z5711,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3128 63),Z6819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4166,Z7767,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5019 u76 76) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R Z5816 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R (R Z6975 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7294,(R u1 Z91 1)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4548 u124 124),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5420,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2778 u22 22),(R Z6408 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3764,(R (R Z7471 u40 40) u104 104),(R Z273 u22 22)⟩,⟨Z1274,Z4759,Z1274,Z1274⟩,⟨(R u106 Z2113 106),Z5565,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,(R Z6655 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R Z482 u42 42),Z4016,(R (R (R Z7690 u40 40) u94 94) u104 104),(R Z482 u42 42)⟩,⟨Z1406,(R Z4953 u76 76),Z1406,Z1406⟩,⟨(R u110 Z2384 110),(R Z5730 u124 124),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3186,Z6840,Z3186,Z3186⟩⟩,⟨⟨(R u110 Z706 110),Z4328,Z7806,(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5045 u76 76) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z5870,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3325,Z6999,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7333,Z139⟩,⟨(R u86 Z1052 86),(R Z4616 u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1913,(R Z5471 u124 124),Z1913,Z1913⟩,⟨(R u63 Z2815 63),Z6492,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3827,(R (R Z7590 u40 40) u104 104),(R u15 Z314 15)⟩,⟨(R u18 Z1299 18),Z4816,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2191,(R Z5623 u124 124),Z2191,Z2191⟩,⟨(R Z3013 u124 124),Z6733,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4078 u76 76),(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u15 Z531 15)⟩,⟨Z1447,(R Z4975 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5753,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z6867 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4388,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1753 106),Z5106,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2635 113),Z5990,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,Z7055,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7115,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),Z4466,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,Z5144,Z1809,Z1809⟩,⟨(R (R Z2698 u84 84) u124 124),Z6100,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨Z194,Z3680,Z7371,Z194⟩,⟨(R u88 Z1162 88),(R Z4714 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u110 Z1967 110),(R Z5519 u124 124),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6548,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3868,Z7620,(R u88 Z382 88)⟩,⟨Z1364,Z4858,Z1364,Z1364⟩,⟨Z2259,Z5679,Z2259,Z2259⟩,⟨Z3085,Z6783,Z3085,Z3085⟩⟩,⟨⟨Z618,Z4134,(R (R Z7748 u40 40) u104 104),Z618⟩,⟨Z1507,(R Z5006 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2528 113),(R Z5788 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6921 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3539,Z7137,(R u18 (R u1 Z43 1) 18)⟩,⟨Z936,Z4520,Z936,Z936⟩,⟨Z1838,Z5164,Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R Z6252 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,Z3735,Z7433,Z244⟩,⟨Z1236,(R Z4742 u76 76),Z1236,Z1236⟩,⟨(R Z2027 u104 104),Z5541,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u76 76),Z7651,(R u65 Z440 65)⟩,⟨Z1394,(R Z4906 u76 76),Z1394,Z1394⟩,⟨(R u110 Z2330 110),Z5716,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3152 127),Z6826,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z679,Z4176,(R (R Z7779 u40 40) u104 104),Z679⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5024 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z5827,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z6982 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3601,(R (R Z7300 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R u20 Z980 20),Z4572,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1879,Z5430,Z1879,Z1879⟩,⟨(R u86 Z2789 86),Z6428,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3771,Z7568,(R u86 Z285 86)⟩,⟨Z1286,Z4799,Z1286,Z1286⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5578,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z2986 u42 42),(R Z6688 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z491,Z4038,(R Z7695 u94 94),Z491⟩,⟨Z1410,(R Z4958 u76 76),Z1410,Z1410⟩,⟨(R u110 Z2388 110),Z5740,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3199,Z6846,Z3199,Z3199⟩⟩,⟨⟨(R u110 Z715 110),Z4350,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u110 Z715 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5052 u76 76) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z5930,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z7007,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z148,Z3639,Z7342,Z148⟩,⟨(R u86 Z1059 86),Z4636,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1920,(R Z5479 u124 124),Z1920,Z1920⟩,⟨(R u127 Z2834 127),(R Z6504 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,Z7595,(R u15 Z320 15)⟩,⟨(R u18 Z1305 18),Z4823,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2198,(R Z5652 u124 124),Z2198,Z2198⟩,⟨(R u63 Z3024 63),Z6738,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4086 u76 76),(R (R Z7724 u94 94) u108 108),(R u79 Z556 79)⟩,⟨Z1470,(R Z4980 u76 76),Z1470,Z1470⟩,⟨Z2454,Z5758,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z6875 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4406,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨Z2652,(R (R Z6002 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3417,(R Z7063 u108 108),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,Z7097,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4422,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1785,Z5128,Z1785,Z1785⟩,⟨Z2664,(R Z6012 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u20 Z160 20),Z3647,(R Z7350 u94 94),(R u20 Z160 20)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4684,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1931,(R Z5497 u124 124),Z1931,Z1931⟩,⟨(R u127 Z2847 127),(R (R Z6516 u94 94) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3849,(R (R Z7605 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1318,Z4838,Z1318,Z1318⟩,⟨(R Z2236 u108 108),Z5659,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z6745,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z578,(R Z4100 u76 76),(R Z7732 u94 94),Z578⟩,⟨Z1492,(R (R Z4989 u76 76) u124 124),Z1492,Z1492⟩,⟨(R Z2479 u40 40),Z5775,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),Z6885,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R (R Z7123 u94 94) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),Z4478,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,Z5151,Z1817,Z1817⟩,⟨(R u49 Z2712 49),Z6132,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3697,(R (R Z7380 u40 40) u104 104),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4724 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1977,Z5529,Z1977,Z1977⟩,⟨(R u88 Z2892 88),(R (R Z6576 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z401 u104 104),Z3878,(R Z7633 u94 94),(R Z401 u104 104)⟩,⟨Z1375,Z4870,Z1375,Z1375⟩,⟨(R Z2266 u42 42),(R Z5703 u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3093,Z6791,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z646 79),Z4146,(R Z7754 u108 108),(R u79 Z646 79)⟩,⟨Z1519,(R Z5011 u76 76),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z5804,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z6931,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3557,(R Z7147 u108 108),(R u65 Z65 65)⟩,⟨Z963,Z4534,Z963,Z963⟩,⟨Z1854,Z5179,Z1854,Z1854⟩,⟨Z2761,Z6272,Z2761,Z2761⟩⟩,⟨⟨Z258,Z3756,(R Z7442 u94 94),Z258⟩,⟨Z1262,(R Z4748 u76 76),Z1262,Z1262⟩,⟨Z2096,Z5551,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R (R Z7670 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),(R Z4912 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u110 Z2377 110),Z5722,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3164 127),(R Z6831 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4186,(R Z7789 u108 108),(R Z693 u46 46)⟩,⟨Z1629,(R Z5030 u76 76),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R Z5855 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u124 124),(R Z6991 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7322,(R u65 Z117 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4588,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1896,Z5458,Z1896,Z1896⟩,⟨(R u86 Z2798 86),(R Z6452 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z293 86),Z3810,(R Z7580 u94 94),(R u86 Z293 86)⟩,⟨Z1292,Z4807,Z1292,Z1292⟩,⟨(R u106 Z2172 106),(R Z5584 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2997 106),Z6722,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4052 u76 76),(R Z7702 u94 94),(R u106 Z504 106)⟩,⟨Z1421,(R Z4965 u76 76),Z1421,Z1421⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5745 u124 124),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u110 Z3209 110),Z6854,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4363 u124 124),(R (R Z7830 u40 40) u104 104),(R u15 Z731 15)⟩,⟨(R Z1733 u42 42),Z5088,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2621 113),Z5960,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3456,(R Z7102 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z761 15),Z4436,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,(R Z5136 u124 124),Z1789,Z1789⟩,⟨Z2668,Z6031,Z2668,Z2668⟩⟩,⟨⟨Z180,Z3660,(R (R Z7355 u40 40) u104 104),Z180⟩,⟨(R Z1151 u24 24),Z4692,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5504 u124 124),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2855,Z6534,Z2855,Z2855⟩⟩,⟨⟨Z349,Z3859,Z7611,Z349⟩,⟨(R (R Z1336 u82 82) u94 94),Z4850,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,Z5663,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6769,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z585,(R Z4110 u76 76),(R Z7736 u108 108),Z585⟩,⟨(R Z1496 u94 94),(R Z4996 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2511 49),Z5780,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6892,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3514,Z7128,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4500,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,Z5156,Z1822,Z1822⟩,⟨(R u113 Z2731 113),Z6147,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3706,Z7395,(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),(R Z4733 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2001 u40 40),Z5533,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2906 u104 104),Z6591,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z3882,(R Z7640 u94 94),(R u1 Z420 1)⟩,⟨Z1382,Z4890,Z1382,Z1382⟩,⟨(R Z2318 u46 46),(R Z5707 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3097,(R Z6813 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z657 79),Z4155,(R Z7760 u108 108),(R u79 Z657 79)⟩,⟨(R Z1526 u22 22),(R Z5016 u76 76),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2537 113),Z5813,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3575,(R (R Z7157 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R Z967 u84 84),Z4542,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1867 u104 104),(R Z5190 u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2775 u22 22),(R (R Z6323 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3761,(R (R Z7461 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1268,Z4754,Z1268,Z1268⟩,⟨(R Z2108 u42 42),(R Z5557 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,Z4008,(R Z7681 u108 108),Z460⟩,⟨(R u20 Z1403 20),(R (R Z4919 u76 76) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5727,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3177,(R Z6837 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z697 u46 46),Z4320,(R (R Z7800 u40 40) u104 104),(R Z697 u46 46)⟩,⟨(R u88 Z1650 88),(R Z5035 u76 76),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),(R Z5860 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z6995,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7330,(R u65 Z128 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4606,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1901,Z5464,Z1901,Z1901⟩,⟨(R u63 Z2808 63),(R (R Z6468 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3817,(R Z7586 u94 94),(R u15 Z305 15)⟩,⟨(R u18 Z1296 18),(R Z4811 u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2182 106),Z5599,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3009,Z6728,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z518 15),(R Z4068 u76 76),(R (R Z7707 u94 94) u108 108),(R u15 Z518 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z4970 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5750 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3217 110),(R (R Z6863 u40 40) u104 104),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z742 79),Z4376,(R Z7847 u108 108),(R u79 Z742 79)⟩,⟨(R Z1737 u42 42),Z5103,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),Z5982,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,Z7025,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7107 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z4458,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1799,Z5140,Z1799,Z1799⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6076 u40 40) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3670,Z7361,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),Z4706,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,Z5510,Z1957,Z1957⟩,⟨(R Z2880 u40 40),(R (R Z6544 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3863,(R (R Z7616 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4855,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2250,Z5676,Z2250,Z2250⟩,⟨Z3081,Z6777,Z3081,Z3081⟩⟩,⟨⟨Z589,(R Z4118 u76 76),Z7742,Z589⟩,⟨Z1503,(R Z5002 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z5785,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z6917,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,Z7134,(R u1 Z40 1)⟩,⟨Z917,Z4510,Z917,Z917⟩,⟨Z1832,Z5161,Z1832,Z1832⟩,⟨(R u113 Z2739 113),Z6243,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3726,Z7425,(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4739 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2022,Z5538,Z2022,Z2022⟩,⟨(R u49 Z2926 49),Z6608,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z429,Z3886,Z7646,Z429⟩,⟨Z1390,(R Z4899 u124 124),Z1390,Z1390⟩,⟨(R u110 Z2327 110),Z5713,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3136 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,Z4168,Z7774,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5020 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z5823,Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R Z6977 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R Z7296 u94 94),(R u1 Z92 1)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4550,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1871,Z5422,Z1871,Z1871⟩,⟨(R Z2779 u22 22),Z6412,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u86 Z276 86),Z3765,(R (R Z7472 u40 40) u104 104),(R u86 Z276 86)⟩,⟨Z1282,Z4762,Z1282,Z1282⟩,⟨(R u106 Z2116 106),Z5573,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2972,(R Z6656 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R Z483 u42 42),Z4028,(R Z7691 u94 94),(R Z483 u42 42)⟩,⟨Z1407,(R Z4955 u76 76),Z1407,Z1407⟩,⟨(R u110 (R u106 Z2385 106) 110),Z5731,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3190,(R (R Z6841 u40 40) u104 104),Z3190,Z3190⟩⟩,⟨⟨Z708,Z4334,Z7807,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5046 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z5871 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3326,Z7000,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R (R Z7336 u40 40) u104 104),Z141⟩,⟨(R u86 Z1053 86),Z4618,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1917,Z5473,Z1917,Z1917⟩,⟨(R u63 Z2821 63),(R Z6496 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3828,Z7591,(R u15 Z315 15)⟩,⟨(R u18 Z1302 18),Z4817,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2192,Z5639,Z2192,Z2192⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R Z4079 u76 76),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u79 Z550 79)⟩,⟨Z1452,(R Z4976 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5755,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z6868 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4392,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z1756 106),Z5107,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2636 113),Z5992,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3403,Z7056,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,Z7116,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4468,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,Z5145,Z1812,Z1812⟩,⟨(R (R Z2699 u84 84) u124 124),Z6108,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,Z7375,(R u1 Z195 1)⟩,⟨(R u88 Z1165 88),(R Z4716 u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u110 Z1968 110),Z5521,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6552 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z385 88),Z3873,Z7622,(R u88 Z385 88)⟩,⟨Z1366,Z4859,Z1366,Z1366⟩,⟨Z2260,Z5683,Z2260,Z2260⟩,⟨Z3086,Z6784,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),Z4136,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u15 Z621 15)⟩,⟨Z1510,(R Z5007 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z5790,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z6922,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7138 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z943 u17 17),Z4522,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z1843 u40 40),Z5166,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2750,Z6256,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3737,(R Z7434 u94 94),Z247⟩,⟨Z1248,(R Z4743 u76 76),Z1248,Z1248⟩,⟨(R Z2028 u104 104),Z5542,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R (R Z7653 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1395,(R Z4907 u76 76),Z1395,Z1395⟩,⟨Z2339,Z5717,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6827,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,Z4178,(R (R Z7780 u40 40) u104 104),Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5025 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5830 u124 124),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3294 127),(R Z6983 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,Z7304,(R u1 Z104 1)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4576,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1885,Z5439,Z1885,Z1885⟩,⟨(R u86 Z2792 86),(R Z6432 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3773,(R (R Z7571 u40 40) u104 104),(R u86 Z287 86)⟩,⟨Z1287,Z4800,Z1287,Z1287⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5579 u124 124),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z2988 u42 42),Z6713,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4042 u124 124),(R Z7696 u94 94),(R u106 Z492 106)⟩,⟨(R u20 Z1411 20),(R Z4960 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u110 Z2389 110),(R Z5741 u124 124),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R Z3200 u46 46),Z6847,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z718 u94 94),Z4354,(R (R Z7820 u40 40) u104 104),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5053 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5934 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7008,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3641,(R Z7343 u94 94),Z152⟩,⟨Z1075,(R Z4644 u124 124),Z1075,Z1075⟩,⟨Z1922,Z5480,Z1922,Z1922⟩,⟨(R u127 Z2837 127),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,Z7596,(R u79 Z328 79)⟩,⟨(R u18 Z1306 18),(R Z4824 u124 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2204,Z5653,Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6739,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4087 u76 76),(R (R Z7725 u94 94) u108 108),(R u79 Z557 79)⟩,⟨Z1471,(R Z4982 u76 76),Z1471,Z1471⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z5759 u124 124),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u63 Z3240 63),(R Z6876 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4408,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R Z5113 u124 124),Z1770,Z1770⟩,⟨(R u20 Z2654 20),(R (R Z6003 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3418,Z7066,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7098,(R u1 Z5 1)⟩,⟨Z758,Z4426,Z758,Z758⟩,⟨Z1786,Z5129,Z1786,Z1786⟩,⟨(R u20 Z2665 20),Z6018,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u20 Z161 20),Z3649,(R Z7351 u94 94),(R u20 Z161 20)⟩,⟨Z1129,(R Z4686 u124 124),Z1129,Z1129⟩,⟨Z1934,Z5499,Z1934,Z1934⟩,⟨(R u127 Z2849 127),(R Z6522 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3854,Z7606,(R u79 Z343 79)⟩,⟨Z1324,Z4840,Z1324,Z1324⟩,⟨(R Z2237 u108 108),Z5660,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),Z6746,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,(R Z4104 u76 76),Z7733,Z579⟩,⟨Z1493,(R Z4990 u76 76),Z1493,Z1493⟩,⟨(R (R Z2505 u104 104) u108 108),Z5776,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),Z6888,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7125 u94 94),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),Z4492,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1818,Z5153,Z1818,Z1818⟩,⟨(R u49 Z2717 49),Z6136,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R (R Z7381 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4726,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z1989,(R Z5530 u124 124),Z1989,Z1989⟩,⟨(R u88 Z2898 88),Z6580,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z406,Z3879,(R Z7635 u94 94),Z406⟩,⟨Z1376,Z4872,Z1376,Z1376⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨Z3094,Z6806,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z647 79),Z4148,Z7756,(R u79 Z647 79)⟩,⟨(R Z1521 u22 22),(R Z5012 u76 76),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2534 113),(R Z5805 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z6934,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),Z4536,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1860,Z5183,Z1860,Z1860⟩,⟨Z2764,(R Z6276 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z260,Z3758,(R (R Z7446 u40 40) u104 104),Z260⟩,⟨Z1264,(R (R Z4749 u76 76) u124 124),Z1264,Z1264⟩,⟨(R Z2104 u42 42),Z5553,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2953 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4000,(R (R Z7671 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1400,(R Z4913 u76 76),Z1400,Z1400⟩,⟨(R u110 Z2378 110),(R Z5723 u124 124),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4314,Z7794,(R Z694 u46 46)⟩,⟨(R Z1630 u24 24),(R Z5031 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5857,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7324,(R u65 Z118 65)⟩,⟨Z1023,Z4592,Z1023,Z1023⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨(R u86 Z2799 86),Z6460,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z295,Z3813,(R (R (R Z7581 u40 40) u94 94) u104 104),Z295⟩,⟨(R u18 Z1293 18),Z4808,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5585,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z2998,Z6723,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z505 106),(R Z4062 u76 76),(R Z7704 u94 94),(R u106 Z505 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4966 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u110 Z2398 110),Z5747,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u110 Z3211 110),(R (R Z6856 u40 40) u104 104),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4364 u124 124),(R (R Z7831 u40 40) u104 104),(R u15 Z732 15)⟩,⟨(R Z1734 u42 42),Z5093,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2622 113),Z5968,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R (R Z7019 u40 40) u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7104,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4450,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1796,Z5137,Z1796,Z1796⟩,⟨Z2679,(R Z6059 u94 94),Z2679,Z2679⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3661,(R Z7357 u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z4696,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5505,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2859,Z6536,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3860,(R (R Z7612 u40 40) u104 104),Z353⟩,⟨(R Z1337 u94 94),Z4851,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2247,Z5671,Z2247,Z2247⟩,⟨(R Z3068 u124 124),(R (R Z6772 u40 40) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z586,(R Z4112 u76 76),Z7739,Z586⟩,⟨(R Z1497 u94 94),(R Z4998 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),Z5782,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7130 u40 40) u104 104),(R u1 Z37 1)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4502,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨Z1826,Z5157,Z1826,Z1826⟩,⟨(R u113 Z2732 113),Z6148,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7396,(R u65 Z227 65)⟩,⟨(R u88 Z1218 88),(R Z4736 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2002 u40 40),Z5534,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6600,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R Z7642 u94 94),(R u1 Z421 1)⟩,⟨Z1387,(R Z4892 u124 124),Z1387,Z1387⟩,⟨(R Z2319 u46 46),Z5708,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3124,Z6815,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4156,(R Z7761 u108 108),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5017 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5814 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),Z6972,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R Z7158 u108 108),Z88⟩,⟨Z969,Z4544,Z969,Z969⟩,⟨(R Z1868 u108 108),Z5191,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2776 u22 22),Z6338,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),Z3762,Z7467,(R Z271 u22 22)⟩,⟨Z1271,Z4756,Z1271,Z1271⟩,⟨(R u106 Z2110 106),Z5558,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,(R (R Z6651 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨Z471,Z4012,Z7686,Z471⟩,⟨Z1404,(R Z4920 u76 76),Z1404,Z1404⟩,⟨(R u110 Z2382 110),Z5728,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3182,(R Z6838 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z702,Z4322,(R (R Z7801 u40 40) u104 104),Z702⟩,⟨(R Z1655 u94 94),(R Z5043 u76 76),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2570 113),(R Z5862 u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,(R Z6996 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7331,(R u65 Z129 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4608,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1906,Z5469,Z1906,Z1906⟩,⟨(R u63 Z2811 63),Z6482,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R Z7587 u94 94),(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),Z4812,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5606 u124 124),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z3010 106),Z6729,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4072 u76 76),(R Z7709 u94 94),(R u15 Z519 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4971 u76 76),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5751,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3220 110),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z743 79),Z4380,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1749 106),Z5104,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2633 113),(R Z5986 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,Z7026,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R Z7111 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4460,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1800,Z5142,Z1800,Z1800⟩,⟨(R Z2696 u84 84),Z6079,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3672,(R (R Z7363 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),Z4710,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u110 Z1958 110),Z5517,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z2881 u24 24),Z6545,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3864,(R (R Z7617 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,Z4856,Z1341,Z1341⟩,⟨Z2251,Z5677,Z2251,Z2251⟩,⟨Z3083,Z6778,Z3083,Z3083⟩⟩,⟨⟨Z590,(R Z4120 u76 76),(R Z7743 u108 108),Z590⟩,⟨Z1504,(R Z5003 u76 76),Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z5786 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6919,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3525,Z7135,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 Z922 20),Z4516,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1833,Z5162,Z1833,Z1833⟩,⟨(R u113 Z2743 113),Z6244,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3729,(R (R Z7427 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4740 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2024 u104 104),Z5539,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2929 49),Z6618,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3931,(R Z7647 u108 108),(R u65 Z434 65)⟩,⟨Z1392,(R Z4901 u124 124),Z1392,Z1392⟩,⟨(R u110 Z2328 110),Z5714,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3140 63),Z6823,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4170,Z7775,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5021 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),Z5824,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z6979,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,Z7297,(R u1 Z100 1)⟩,⟨(R u20 Z978 20),Z4552,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1873,Z5427,Z1873,Z1873⟩,⟨(R u86 Z2783 86),Z6416,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3767,(R (R Z7473 u40 40) u104 104),(R u86 Z281 86)⟩,⟨Z1283,(R Z4766 u124 124),Z1283,Z1283⟩,⟨Z2121,Z5574,Z2121,Z2121⟩,⟨Z2976,Z6669,Z2976,Z2976⟩⟩,⟨⟨(R Z484 u42 42),Z4034,(R (R Z7692 u94 94) u108 108),(R Z484 u42 42)⟩,⟨(R u20 Z1408 20),(R Z4956 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z5738,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3195,(R Z6843 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u110 Z710 110),Z4336,(R Z7810 u108 108),(R u110 Z710 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5049 u76 76) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R Z5872 u124 124),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3327,Z7001,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z7338 u108 108),Z146⟩,⟨(R u86 Z1057 86),Z4620,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1918,Z5477,Z1918,Z1918⟩,⟨(R u63 Z2824 63),(R Z6497 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3829,(R Z7592 u108 108),(R u15 Z317 15)⟩,⟨(R u18 Z1303 18),Z4821,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2193,(R Z5648 u124 124),Z2193,Z2193⟩,⟨(R u63 Z3019 63),Z6736,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4080 u76 76),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z551 79)⟩,⟨Z1454,(R (R Z4977 u76 76) u124 124),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5756,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6869 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4400,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1758 106),Z5109,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2645,Z5994,Z2645,Z2645⟩,⟨Z3412,Z7058,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R Z7118 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4470,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1813,(R Z5146 u124 124),Z1813,Z1813⟩,⟨Z2700,Z6120,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z199 1),Z3684,Z7376,(R u1 Z199 1)⟩,⟨Z1167,Z4718,Z1167,Z1167⟩,⟨Z1969,Z5522,Z1969,Z1969⟩,⟨(R (R Z2885 u24 24) u40 40),Z6558,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z391 88),Z3874,(R Z7624 u108 108),(R u88 Z391 88)⟩,⟨Z1369,Z4865,Z1369,Z1369⟩,⟨Z2261,Z5686,Z2261,Z2261⟩,⟨Z3087,(R (R Z6786 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z622 15),Z4138,(R (R Z7751 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1512,(R Z5008 u76 76),Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z5792,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z6924,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3542,(R Z7140 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z960,Z4524,Z960,Z960⟩,⟨(R Z1844 u40 40),Z5168,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2753,Z6260,Z2753,Z2753⟩⟩,⟨⟨Z249,Z3738,(R Z7436 u94 94),Z249⟩,⟨(R Z1257 u17 17),(R Z4745 u76 76),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2029,Z5547,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,(R (R Z7660 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),(R Z4909 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2347,Z5719,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6828,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z683,Z4180,(R (R Z7781 u40 40) u104 104),Z683⟩,⟨Z1606,(R Z5026 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2546 49),(R Z5833 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z113,Z3603,Z7305,Z113⟩,⟨(R u20 (R u18 Z985 18) 20),Z4579,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1886,Z5445,Z1886,Z1886⟩,⟨(R u86 Z2794 86),Z6438,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z289 86),Z3774,Z7575,(R u86 Z289 86)⟩,⟨Z1288,Z4803,Z1288,Z1288⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5581,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z2989 u42 42),Z6715,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4044 u124 124),(R Z7697 u94 94),(R u106 Z495 106)⟩,⟨(R u20 Z1412 20),(R Z4962 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u110 Z2390 110),Z5742,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3201 u46 46),(R (R Z6849 u40 40) u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z726 15),Z4356,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5054 u76 76) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z5957,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3372,(R (R Z7009 u40 40) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3642,(R Z7345 u94 94),(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4676,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1923,Z5484,Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R Z6511 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R (R Z7598 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1307,Z4825,Z1307,Z1307⟩,⟨Z2212,Z5654,Z2212,Z2212⟩,⟨(R u63 Z3035 63),Z6740,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4088 u76 76),(R (R Z7726 u94 94) u108 108),(R Z562 u76 76)⟩,⟨Z1473,(R Z4985 u76 76),Z1473,Z1473⟩,⟨(R (R Z2476 u40 40) u46 46),Z5760,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u63 Z3241 63),(R Z6877 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4410,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1773,Z5114,Z1773,Z1773⟩,⟨(R u20 Z2656 20),Z6007,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3420,Z7069,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R Z7100 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4428,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,Z5134,Z1787,Z1787⟩,⟨(R u20 Z2666 20),Z6019,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z163,Z3651,(R Z7352 u94 94),Z163⟩,⟨Z1142,(R Z4688 u124 124),Z1142,Z1142⟩,⟨Z1943,(R Z5501 u124 124),Z1943,Z1943⟩,⟨(R u127 Z2850 127),(R Z6529 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3855,(R Z7607 u108 108),(R u79 Z344 79)⟩,⟨Z1330,Z4848,Z1330,Z1330⟩,⟨(R Z2238 u108 108),(R Z5661 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),Z6767,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,(R Z4106 u76 76),(R (R Z7734 u40 40) u104 104),Z580⟩,⟨(R Z1494 u94 94),(R Z4991 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2509 49),(R Z5777 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6889,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R Z7126 u94 94),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4494,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1820,Z5154,Z1820,Z1820⟩,⟨(R u49 Z2719 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3703,(R (R Z7382 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4728,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z1990,Z5531,Z1990,Z1990⟩,⟨(R u88 Z2900 88),(R Z6584 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u1 Z414 1)⟩,⟨Z1377,(R Z4874 u124 124),Z1377,Z1377⟩,⟨Z2313,(R Z5705 u124 124),Z2313,Z2313⟩,⟨Z3095,Z6808,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z648 79),Z4152,Z7757,(R u79 Z648 79)⟩,⟨(R Z1522 u22 22),(R Z5013 u76 76),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2535 113),Z5811,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R Z6960 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R (R Z7155 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z965 u84 84),Z4538,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5188 u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2765,Z6292,Z2765,Z2765⟩⟩,⟨⟨Z262,Z3759,(R Z7448 u108 108),Z262⟩,⟨Z1265,(R Z4750 u76 76),Z1265,Z1265⟩,⟨(R Z2105 u42 42),Z5555,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4002,(R (R Z7672 u40 40) u104 104),Z455⟩,⟨Z1401,(R Z4917 u76 76),Z1401,Z1401⟩,⟨(R u110 (R u106 Z2379 106) 110),Z5724,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3166 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4316,Z7795,(R Z695 u46 46)⟩,⟨(R Z1631 u24 24),(R Z5032 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5858 u124 124),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3318,Z6993,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R Z7325 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1037,Z4600,Z1037,Z1037⟩,⟨Z1899,Z5461,Z1899,Z1899⟩,⟨Z2800,(R (R Z6466 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z300,Z3814,(R (R Z7583 u94 94) u108 108),Z300⟩,⟨Z1294,Z4809,Z1294,Z1294⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z5586 u124 124),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u106 Z3001 106),(R (R Z6724 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4063 u76 76),(R (R (R Z7705 u40 40) u94 94) u104 104),(R Z506 u76 76)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z4968 u76 76),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2401,(R Z5748 u124 124),Z2401,Z2401⟩,⟨Z3214,(R Z6858 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),Z4366,(R (R Z7832 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1735,Z5098,Z1735,Z1735⟩,⟨(R u113 Z2623 113),Z5978,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R (R Z7020 u40 40) u104 104),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7105,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4454,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1797,Z5138,Z1797,Z1797⟩,⟨Z2685,(R Z6060 u94 94),Z2685,Z2685⟩⟩,⟨⟨(R Z189 u76 76),Z3665,Z7359,(R Z189 u76 76)⟩,⟨(R Z1154 u24 24),Z4700,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z1955 110),(R Z5506 u124 124),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2860,Z6540,Z2860,Z2860⟩⟩,⟨⟨(R Z374 u24 24),Z3861,(R (R (R Z7613 u40 40) u104 104) u108 108),(R Z374 u24 24)⟩,⟨(R Z1338 u82 82),Z4853,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2248,Z5672,Z2248,Z2248⟩,⟨Z3074,(R Z6774 u108 108),Z3074,Z3074⟩⟩,⟨⟨Z587,(R (R Z4114 u76 76) u124 124),Z7740,Z587⟩,⟨Z1499,(R (R Z5000 u76 76) u124 124),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z5783,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z6895,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3521,Z7131,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 (R u18 Z879 18) 20),(R Z4506 u124 124),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1827,Z5159,Z1827,Z1827⟩,⟨(R u113 Z2733 113),(R Z6152 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7423 u94 94),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4737 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2015,Z5536,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3884,Z7643,(R u1 Z424 1)⟩,⟨Z1388,Z4893,Z1388,Z1388⟩,⟨Z2321,Z5709,Z2321,Z2321⟩,⟨(R u63 Z3127 63),(R Z6818 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4158,Z7766,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5018 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),Z5815,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3271 63),Z6973,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R Z7166 u108 108),(R u1 Z90 1)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4546 u124 124),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5192 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2777 u22 22),(R Z6405 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3763,(R (R (R Z7469 u40 40) u104 104) u108 108),(R Z272 u22 22)⟩,⟨Z1273,Z4757,Z1273,Z1273⟩,⟨(R u106 Z2112 106),(R Z5564 u124 124),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,(R (R Z6652 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),Z4014,(R Z7688 u94 94),(R Z481 u42 42)⟩,⟨(R u20 Z1405 20),(R Z4952 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u110 Z2383 110),Z5729,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3184,Z6839,Z3184,Z3184⟩⟩,⟨⟨(R u110 Z704 110),Z4326,(R (R Z7802 u40 40) u104 104),(R u110 Z704 110)⟩,⟨Z1659,(R Z5044 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z5869 u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3324,Z6998,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7332 u94 94),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),Z4612,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1912,Z5470,Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6483,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7589,(R u15 Z309 15)⟩,⟨Z1298,Z4815,Z1298,Z1298⟩,⟨Z2189,Z5614,Z2189,Z2189⟩,⟨(R u106 Z3011 106),Z6732,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4074 u76 76),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u15 Z530 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z4973 u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5752 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u94 94),(R (R Z6866 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),Z4384,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1752 106),Z5105,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2634 113),(R Z5988 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z7029 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7113 u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4464 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,Z5143,Z1808,Z1808⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6083 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3677,(R (R Z7370 u40 40) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1161 88),Z4712,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 Z1959 110),Z5518,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6547,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3866,(R Z7618 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1363,(R Z4857 u124 124),Z1363,Z1363⟩,⟨Z2252,(R Z5678 u124 124),Z2252,Z2252⟩,⟨Z3084,(R Z6782 u94 94),Z3084,Z3084⟩⟩,⟨⟨Z591,Z4130,Z7745,Z591⟩,⟨Z1506,(R Z5004 u76 76),Z1506,Z1506⟩,⟨(R u113 Z2527 113),Z5787,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z6920,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,Z7136,(R u1 Z42 1)⟩,⟨(R u20 Z925 20),Z4518,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1834,(R Z5163 u124 124),Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7431,(R u65 Z239 65)⟩,⟨Z1235,(R Z4741 u76 76),Z1235,Z1235⟩,⟨(R Z2025 u104 104),(R Z5540 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2930 49),Z6628,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u76 76),Z7649,(R u65 Z437 65)⟩,⟨Z1393,(R Z4903 u124 124),Z1393,Z1393⟩,⟨(R u110 Z2329 110),(R Z5715 u124 124),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3151 127),(R Z6824 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,Z4174,(R (R (R Z7777 u40 40) u104 104) u108 108),Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5023 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5826 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z6981,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,Z7299,(R u1 Z101 1)⟩,⟨(R u20 Z979 20),Z4568,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1875,(R Z5429 u124 124),Z1875,Z1875⟩,⟨(R u86 Z2788 86),(R (R Z6423 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z283 86),Z3769,(R Z7567 u94 94),(R u86 Z283 86)⟩,⟨Z1285,Z4767,Z1285,Z1285⟩,⟨Z2135,Z5576,Z2135,Z2135⟩,⟨Z2978,Z6672,Z2978,Z2978⟩⟩,⟨⟨(R Z485 u42 42),Z4036,(R Z7694 u94 94),(R Z485 u42 42)⟩,⟨(R u20 Z1409 20),(R Z4957 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5739,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3198 u46 46),Z6845,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z712 110),Z4348,(R Z7811 u108 108),(R u110 Z712 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5051 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z5874,Z2594,Z2594⟩,⟨Z3345,(R (R Z7002 u40 40) u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3637,Z7341,(R u20 Z147 20)⟩,⟨(R u86 Z1058 86),Z4628,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1919,Z5478,Z1919,Z1919⟩,⟨(R u63 Z2826 63),(R Z6500 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,Z7594,(R u15 Z318 15)⟩,⟨Z1304,Z4822,Z1304,Z1304⟩,⟨Z2197,(R Z5650 u124 124),Z2197,Z2197⟩,⟨(R u63 Z3023 63),(R Z6737 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4084 u76 76),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z555 79)⟩,⟨Z1455,(R Z4978 u76 76),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5757,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z6871,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4404,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1761,Z5111,Z1761,Z1761⟩,⟨Z2647,Z5996,Z2647,Z2647⟩,⟨Z3413,(R (R Z7061 u40 40) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7119 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4472,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1814,Z5147,Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6124,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R (R Z7377 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1168,Z4720,Z1168,Z1168⟩,⟨(R u110 Z1970 110),Z5523,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2886,Z6568,Z2886,Z2886⟩⟩,⟨⟨(R u88 Z393 88),Z3875,(R Z7626 u108 108),(R u88 Z393 88)⟩,⟨Z1370,(R Z4866 u124 124),Z1370,Z1370⟩,⟨Z2262,Z5694,Z2262,Z2262⟩,⟨Z3091,(R Z6788 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z634 15),Z4140,(R (R Z7752 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1513,(R Z5009 u76 76),Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R Z5794 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3543,Z7142,(R u65 Z62 65)⟩,⟨Z961,Z4530,Z961,Z961⟩,⟨Z1847,(R Z5170 u124 124),Z1847,Z1847⟩,⟨Z2755,(R (R Z6266 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z251,Z3739,(R (R (R Z7437 u40 40) u94 94) u104 104),Z251⟩,⟨(R Z1259 u17 17),(R Z4746 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2083,Z5548,Z2083,Z2083⟩,⟨(R u113 Z2946 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3994,(R (R Z7667 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1397,(R Z4910 u76 76),Z1397,Z1397⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5720,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3162 127),(R Z6829 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z685,(R Z4182 u124 124),Z7784,Z685⟩,⟨(R Z1627 u24 24),(R (R Z5027 u76 76) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),(R Z5837 u124 124),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z6986 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3604,Z7306,(R u65 Z115 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4580,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1893,Z5450,Z1893,Z1893⟩,⟨(R u86 Z2795 86),Z6448,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u86 Z290 86),Z3793,Z7577,(R u86 Z290 86)⟩,⟨(R u18 Z1290 18),Z4804,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2170 106),(R Z5582 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2990 u42 42),Z6719,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z502,Z4046,(R (R (R Z7698 u40 40) u94 94) u104 104),Z502⟩,⟨Z1413,(R Z4963 u76 76),Z1413,Z1413⟩,⟨(R u110 (R u106 Z2391 106) 110),Z5743,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R Z3203 u46 46),Z6850,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z727 15),Z4358,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5055 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z5958,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3644,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u20 Z158 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4678,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1924,(R Z5486 u124 124),Z1924,Z1924⟩,⟨(R u127 Z2841 127),(R Z6512 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,Z7599,(R u79 Z335 79)⟩,⟨(R u18 Z1308 18),Z4827,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2214,Z5655,Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R Z6741 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z567,(R Z4092 u76 76),(R Z7730 u94 94),Z567⟩,⟨Z1490,(R Z4987 u76 76),Z1490,Z1490⟩,⟨(R Z2477 u46 46),Z5765,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3245 63),Z6881,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4418,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1782,Z5118,Z1782,Z1782⟩,⟨Z2658,Z6008,Z2658,Z2658⟩,⟨Z3434,Z7070,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36927 ok36927)
