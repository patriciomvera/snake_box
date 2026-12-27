import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21000 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 954870335869190202) (lf 155655) (lf 155655)) (node (lf 1044936279962468516) (lf 819750794793762862) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8929206032956583854226) (lf 936846584397053960) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2105535)) (node (node (lf 3154255887) (lf 756690501989793808) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 131956428636212) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718556701) (lf 8560199054298754662412) (lf 68725718556701) (lf 68725718556701)) (lf 3227955)) (node (node (lf 12349259924) (lf 1117009263874179088) (lf 12349259924) (lf 12349259924)) (node (lf 67623924949035) (lf 1117024657037197388) (lf 67623924949035) (lf 67623924949035)) (node (lf 136905372803303) (lf 7674674287159932289060) (lf 136905372803303) (lf 136905372803303)) (lf 3359103)) (node (node (lf 15100813469) (lf 783718699239850024) (lf 15100813469) (lf 15100813469)) (node (lf 729159) (lf 936853738202202168) (lf 729159) (lf 729159)) (node (lf 112434528969722038816768052) (lf 936846584934170674) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 864783498371137576))) (node (node (node (lf 7158066364012550996100) (lf 123158390112320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 981880382318805038) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206611) (lf 909835981346619400) (lf 134705007206611) (lf 134705007206611)) (lf 17249018049)) (node (node (lf 5435957257) (lf 1080956277062172688) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299797) (lf 864793388137316410) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827023) (lf 9002749779680795328532) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 7822176177757792567324) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 105014769303560) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250187) (lf 8117504231320823922724) (lf 16846250187) (lf 16846250187)) (lf 107214866432016)) (node (node (lf 10773348927598900822020) (lf 819747496258879528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 114362027802704) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880247) (lf 9002947957855609290808) (lf 16577880247) (lf 16577880247)) (lf 819750800632234030))) (node (node (node (lf 2617434119) (lf 13087244364) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 1080959576402952238) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 1099005860212703240) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293461)) (node (node (lf 14161436819) (lf 5100699664) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 981890277923455040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 7453376399873705295892) (lf 1990887) (lf 1990887)) (lf 3162451)) (node (node (lf 121508719763613) (lf 85767007666204) (lf 121508719763613) (lf 121508719763613)) (node (lf 516155) (lf 891789696731439116) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 891803991590617126) (lf 16040943791) (lf 16040943791)) (lf 136350381572112)) (node (node (lf 127005875364007) (lf 927833887450169384) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 1098955282677071880) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303956283625) (lf 1098981670956761148) (lf 141303956283625) (lf 141303956283625)) (lf 95668451377198))) (node (node (node (lf 11476770955) (lf 123159665205334) (lf 11476770955) (lf 11476770955)) (node (lf 1369155862459121680) (lf 1080969471201902644) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510733373595) (lf 7453331359479384997900) (lf 121510733373595) (lf 121510733373595)) (lf 3309861)) (node (node (lf 1237015) (lf 954868679756480528) (lf 1237015) (lf 1237015)) (node (lf 94300641436780481776877608) (lf 1080987068757049408) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6912794663) (lf 6936723459416915230756) (lf 6912794663) (lf 6912794663)) (lf 3277173)) (node (node (lf 1319055) (lf 8855301932278463594524) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 945860936114782244) (lf 1630403) (lf 1630403)) (node (lf 7718199347) (lf 9003056036550084984874) (lf 7718199347) (lf 7718199347)) (lf 927848736091652124)) (node (node (lf 57727112241161) (lf 981877086065737768) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353743) (lf 1098968476816801800) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846250203) (lf 990902974870650954) (lf 16846250203) (lf 16846250203)) (lf 10939760692)))) (node (node (node (node (lf 1204357) (lf 1080966176089964602) (lf 1204357) (lf 1204357)) (node (lf 127555698237604) (lf 837765193303277614) (lf 127555698237604) (lf 127555698237604)) (node (lf 48933972369429) (lf 1098976173398310920) (lf 48933972369429) (lf 48933972369429)) (lf 2023663)) (node (node (lf 5301985295) (lf 85767007469584) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 864791189114060854) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733455517) (lf 9002956940865608237068) (lf 121510733455517) (lf 121510733455517)) (lf 3408183)) (node (node (lf 3959660571) (lf 117656066375696) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 1117015867118256212) (lf 103916399648939) (lf 103916399648939)) (node (lf 136355549880550) (lf 7674692301558441803812) (lf 136355549880550) (lf 136355549880550)) (lf 3506559)) (node (node (lf 303139) (lf 9150368779262130241576) (lf 303139) (lf 303139)) (node (lf 7047012361) (lf 936853738470637628) (lf 7047012361) (lf 7047012361)) (node (lf 136355885498580) (lf 9003056040948131495986) (lf 136355885498580) (lf 136355885498580)) (lf 927848736896958504))) (node (node (node (lf 1409392645) (lf 105564056027200) (lf 1409392645) (lf 1409392645)) (node (lf 1548459) (lf 95665833738286) (lf 1548459) (lf 1548459)) (node (lf 134155184283858) (lf 1098987168514752520) (lf 134155184283858) (lf 134155184283858)) (lf 3162371)) (node (node (lf 5570207763) (lf 819750793317302288) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8855301948771138011194) (lf 1499191) (lf 1499191)) (node (lf 1013431976714698912) (lf 6936777493816350752788) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 9150341751067296202780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 122608834625544) (lf 68723570860061) (lf 68723570860061)) (node (lf 1966314) (lf 1044925280483475492) (lf 1966314) (lf 1966314)) (lf 13086851088)) (node (node (lf 30239724216359) (lf 837761894768394280) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 1098993770618060882) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150697582724241866934) (lf 9003056044246666379320) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95668450983982))) (node (node (node (lf 11208417415) (lf 123159128334414) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1116992771199516724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 7674584201973245181964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693)) (node (node (lf 10182836931262867980292) (lf 136347495333904) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 105561438388288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 936830092259754004) (lf 1925315) (lf 1925315)) (lf 3539287)) (node (node (lf 121508719730829) (lf 85770228891676) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 1098983321835044876) (lf 1564859) (lf 1564859)) (node (lf 1974385) (lf 8560280133385698639910) (lf 1974385) (lf 1974385)) (lf 756694358065217564)) (node (node (lf 8486322021408760414342) (lf 123156577222696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 891794094777597960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315284712) (lf 8560199086184591867974) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 105564055535668))) (node (node (node (lf 11476885643) (lf 123159933640794) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 15033008180) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 8117414146134136815628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 1499287) (lf 1116998268757737488) (lf 1499287) (lf 1499287)) (node (lf 12416639145) (lf 1080969472007602240) (lf 12416639145) (lf 12416639145)) (node (lf 15638257831) (lf 8560036937906308562980) (lf 15638257831) (lf 15638257831)) (lf 3424633)) (node (node (lf 1269903) (lf 85770229088284) (lf 1269903) (lf 1269903)) (node (lf 1459221260487196676) (lf 1098983323445657636) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16443662515) (lf 7748461271151486107698) (lf 16443662515) (lf 16443662515)) (lf 981891931620196380)) (node (node (lf 31338833158153) (lf 9150666016837537234984) (lf 31338833158153) (lf 31338833158153)) (node (lf 16107962577) (lf 846767993437601800) (lf 16107962577) (lf 16107962577)) (node (lf 14020102025499227619388) (lf 990906273405534288) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 878307492667850806)))) (node (node (node (node (lf 1204359) (lf 107215269232704) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 837765196524503086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158293) (lf 101160975794184) (lf 64327135158293) (lf 64327135158293)) (lf 9445859000902036996286)) (node (node (lf 13892706439) (lf 92362466721808) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286629) (lf 8855301946572114755638) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510666338460) (lf 9003056020057410568204) (lf 121510666338460) (lf 121510666338460)) (lf 3277113)) (node (node (lf 10537361547) (lf 1117024657037197328) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 123159933059162) (lf 138001260109979) (lf 138001260109979)) (node (lf 136355549880488) (lf 7453376408669798318116) (lf 136355549880488) (lf 136355549880488)) (lf 92369915805712)) (node (node (lf 1351843) (lf 864783491727261736) (lf 1351843) (lf 1351843)) (node (lf 860249) (lf 945864786217418822) (lf 860249) (lf 860249)) (node (lf 8121147479) (lf 7453376419664914595896) (lf 8121147479) (lf 8121147479)) (lf 123158389915688))) (node (node (node (lf 172037) (lf 116561319460940) (lf 172037) (lf 172037)) (node (lf 1351821) (lf 8855392014166615818286) (lf 1351821) (lf 1351821)) (node (lf 1761367) (lf 114355115524104) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 10134659219) (lf 954858784151683088) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1080966172667117626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 801722103438393364) (lf 843877) (lf 843877)) (lf 3162443)) (node (node (lf 86322065875085) (lf 783712102170083356) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 127558314950664) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449960527) (lf 9002812839971183280166) (lf 7449960527) (lf 7449960527)) (lf 116561319460880)) (node (node (lf 88859811084653856798556166) (lf 837761897989619752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996941) (lf 134153237332056) (lf 5167996941) (lf 5167996941)) (node (lf 66528305946681) (lf 909830484728037436) (lf 66528305946681) (lf 66528305946681)) (lf 981880387217866798))) (node (node (node (lf 2751602697) (lf 113262784905294) (lf 2751602697) (lf 2751602697)) (node (lf 4362461201) (lf 954865381221548084) (lf 4362461201) (lf 4362461201)) (node (lf 8120901717) (lf 6936777489418304241676) (lf 8120901717) (lf 8120901717)) (lf 3408159)) (node (node (lf 10182981059645553156100) (lf 123157516566544) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524279136309) (lf 8855392024062220468288) (lf 66524279136309) (lf 66524279136309)) (node (lf 1089999768120737954) (lf 8117513229723985657876) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3490139)) (node (node (lf 8117414157133615939724) (lf 837755297698627612) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 945860935041040404) (lf 4362575929) (lf 4362575929)) (node (lf 17248952553) (lf 828755795830571050) (lf 17248952553) (lf 17248952553)) (lf 107212853116956)) (node (node (lf 31338833174565) (lf 8855364989270316662824) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 747687700647411720) (lf 1712209) (lf 1712209)) (node (lf 1153058410315186360) (lf 8560226107782356140102) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 116561319460916))) (node (node (node (lf 1155085) (lf 131956429054064) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 954876376337989684) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 7748524300655548481548) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179)) (node (node (lf 12282159239) (lf 15033008144) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184553) (lf 123159530078284) (lf 136902151184553) (lf 136902151184553)) (node (lf 16577781927) (lf 6936777502612443775012) (lf 16577781927) (lf 16577781927)) (lf 3187075)) (node (node (lf 1564823) (lf 1008926173768138780) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 990896932791222314) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315699) (lf 7674692309255023198258) (lf 16846315699) (lf 16846315699)) (lf 89620667662364)) (node (node (lf 7046897705) (lf 864786790262145070) (lf 7046897705) (lf 7046897705)) (node (lf 120410953392339) (lf 91265370996744) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020102025498824769596) (lf 9003002014245277368400) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 123158390030390)))) (node (node (node (node (lf 1335435) (lf 963877535526600768) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 1008911881324724270) (lf 15772016811) (lf 15772016811)) (node (lf 5973385237) (lf 103359999082504) (lf 5973385237) (lf 5973385237)) (lf 8658067521)) (node (node (lf 1140973577) (lf 92364077334544) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864357) (lf 1080963973643862070) (lf 64325255864357) (lf 64325255864357)) (node (lf 778319) (lf 7305649324896429572116) (lf 778319) (lf 778319)) (lf 3506491)) (node (node (lf 14698111123) (lf 6715371533333206204444) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 105013292728328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056427) (lf 9002902910864219226148) (lf 2056427) (lf 2056427)) (lf 13086654480)) (node (node (lf 1351717) (lf 1080956277062271016) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 990902981514461258) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 909828285704781880) (lf 16712130791) (lf 16712130791)) (lf 92369916493864))) (node (node (node (lf 90169886736517) (lf 119859854393420) (lf 90169886736517) (lf 90169886736517)) (node (lf 3154468903) (lf 1080987067549089838) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215052822) (lf 115454627168264) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3375377)) (node (node (lf 12013723795) (lf 1116988373152940048) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 123157785575482) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 9002839851673342902292) (lf 942183) (lf 942183)) (lf 3440975)) (node (node (lf 88521223348365) (lf 783712105391308828) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559197) (lf 860280996711710732) (lf 12953559197) (lf 12953559197)) (node (lf 16175194343) (lf 7453331373773036159014) (lf 16175194343) (lf 16175194343)) (lf 15033720848)) (node (node (lf 127005338443943) (lf 1008911880922071080) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 828739301008310280) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 8560226102284798001212) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080959579020197934))) (node (node (node (lf 5033271307) (lf 1117009268907638868) (lf 5033271307) (lf 5033271307)) (node (lf 7583834153) (lf 105558217064500) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357895706) (lf 7674674273965792755724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178789)) (node (node (lf 10537312389) (lf 102259682131984) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 8855401031261475225664) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564517) (lf 1098959680724205588) (lf 7852564517) (lf 7852564517)) (lf 3162467)) (node (node (lf 221207) (lf 864776895462899740) (lf 221207) (lf 221207)) (node (lf 1153027620231151800) (lf 860280998322323492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153054011731804368) (lf 891806190613872682) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 878307490923020316)) (node (node (lf 2751782921) (lf 8855401018067335692328) (lf 2751782921) (lf 2751782921)) (node (lf 5436465169) (lf 891802890870751240) (lf 5436465169) (lf 5436465169)) (node (lf 8389615675) (lf 9003056051943247773766) (lf 8389615675) (lf 8389615675)) (lf 131952334995508))) (node (node (node (lf 10537246859) (lf 1117024659922944112) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376418857106) (lf 123159530078260) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398229021) (lf 7674755338759085572108) (lf 51133398229021) (lf 51133398229021)) (lf 3211569)) (node (node (lf 12416458901) (lf 123159127375888) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 123159932780620) (lf 1531963) (lf 1531963)) (node (lf 8121032805) (lf 801730899531415588) (lf 8121032805) (lf 8121032805)) (lf 3416479)) (node (node (lf 4362346525) (lf 783718697629237288) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 105015306551346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867093) (lf 7748524321546269409330) (lf 68727597867093) (lf 68727597867093)) (lf 107213658423336)) (node (node (lf 128104447402149) (lf 1080959575597154350) (lf 128104447402149) (lf 128104447402149)) (node (lf 133605092909203) (lf 936842186350477320) (lf 133605092909203) (lf 133605092909203)) (node (lf 115457138689183988937637950) (lf 9003002015344788996178) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 864793393975787578))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 963877535123947578) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 127554691580068) (lf 1008906383766503470) (lf 127554691580068) (lf 127554691580068)) (node (lf 8929206034056095482002) (lf 945853783786012680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056439)) (node (node (lf 5301739535) (lf 85765396856848) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 136354475212852) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718491165) (lf 936825694213242892) (lf 68725718491165) (lf 68725718491165)) (lf 3326259)) (node (node (lf 12349341846) (lf 116556554731536) (lf 12349341846) (lf 12349341846)) (node (lf 94905178124558541550665770) (lf 131949717749836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 132506789404841) (lf 828752497295687716) (lf 132506789404841) (lf 132506789404841)) (lf 3383707)) (node (node (lf 1581217) (lf 7822203205952626606120) (lf 1581217) (lf 1581217)) (node (lf 860231) (lf 105015709204536) (lf 860231) (lf 860231)) (node (lf 136905641320661) (lf 9002947954557074407474) (lf 136905641320661) (lf 136905641320661)) (lf 878307491728326696))) (node (node (node (lf 872488965) (lf 1080969474624847936) (lf 872488965) (lf 872488965)) (node (lf 12684976293) (lf 123156979875886) (lf 12684976293) (lf 12684976293)) (node (lf 121510330785941) (lf 936857579513495560) (lf 121510330785941) (lf 121510330785941)) (lf 17248952545)) (node (node (lf 82209907356971112272592904) (lf 1116985074618007568) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 7822284280641524072506) (lf 64324987297813) (lf 64324987297813)) (node (lf 141302345474257) (lf 8560036929110215540756) (lf 141302345474257) (lf 141302345474257)) (lf 3440961)) (node (node (lf 1286173) (lf 8043537106642709839900) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 105015708942344) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250155) (lf 8560226089090658467876) (lf 16846250155) (lf 16846250155)) (lf 105564055535632)) (node (node (lf 11342749829) (lf 8855256902879259574312) (lf 11342749829) (lf 11342749829)) (node (lf 129206509461643) (lf 122609505861712) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781975) (lf 990893079266000952) (lf 16577781975) (lf 16577781975)) (lf 837765199141748782))) (node (node (node (lf 4765048839) (lf 954876383787122766) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 864791188308672564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 7305577262904345001996) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 116553870114832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 123158187835456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 891794095985967124) (lf 1892547) (lf 1892547)) (lf 3359063)) (node (node (lf 103914386137229) (lf 954848888547082268) (lf 103914386137229) (lf 103914386137229)) (node (lf 516151) (lf 945860934504169484) (lf 516151) (lf 516151)) (node (lf 16040911055) (lf 8560199068592405823526) (lf 16040911055) (lf 16040911055)) (lf 136352529055760)) (node (node (lf 6715398561535624495238) (lf 954855485617045544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300559) (lf 738671705165299720) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303956283577) (lf 8560280145480326545468) (lf 141303956283577) (lf 141303956283577)) (lf 107214597963828))) (node (node (node (lf 13624254603) (lf 1080981571400237142) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667130384) (lf 1116998268757737524) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 138003542139035) (lf 7674692288364302270476) (lf 138003542139035) (lf 138003542139035)) (lf 3326245)) (node (node (lf 5838921751) (lf 963875879145439248) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719529) (lf 1117015865776078912) (lf 106115288719529) (lf 106115288719529)) (node (lf 16040927463) (lf 7453232293481722200100) (lf 16040927463) (lf 16040927463)) (lf 3309941)) (node (node (lf 1564833) (lf 9150449837458353291292) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 105014367027236) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 6936804531906789441586) (lf 16577896691) (lf 16577896691)) (lf 954870333855924252)) (node (node (lf 3825541157) (lf 1080987067146436648) (lf 3825541157) (lf 3825541157)) (node (lf 15034097870) (lf 765703198936973320) (lf 15034097870) (lf 15034097870)) (node (lf 16846250171) (lf 8560280153176907939914) (lf 16846250171) (lf 16846250171)) (lf 13087244340)))) (node (node (node (node (lf 1335429) (lf 1116999922454822970) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7822257252446690033710) (lf 1400875) (lf 1400875)) (node (lf 6241820755) (lf 846777889042399240) (lf 6241820755) (lf 6241820755)) (lf 2023615)) (node (node (lf 11745222795) (lf 954848888546885648) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 7822284278442500816950) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709890928797) (lf 990868890010189836) (lf 123709890928797) (lf 123709890928797)) (lf 3424567)) (node (node (lf 6107144219) (lf 131956428636176) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 123159530405972) (lf 138001394393267) (lf 138001394393267)) (node (lf 1117024664621465768) (lf 846766895805202468) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539327)) (node (node (lf 319523) (lf 783718702461075496) (lf 319523) (lf 319523)) (node (lf 729169) (lf 105015977639996) (lf 729169) (lf 729169)) (node (lf 16443654356) (lf 7453331383668640809016) (lf 16443654356) (lf 16443654356)) (lf 963877533915988008))) (node (node (node (lf 2483134469) (lf 107215269625920) (lf 2483134469) (lf 2483134469)) (node (lf 1400973) (lf 1008919577906233390) (lf 1400973) (lf 1400973)) (node (lf 120960574963860) (lf 936859778536783880) (lf 120960574963860) (lf 120960574963860)) (lf 3285391)) (node (node (lf 3422773267) (lf 837765192095219728) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 9150449853951027707962) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 7305712375291212873748) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178821)) (node (node (lf 85837127663781805736280076) (lf 756690507627036700) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 114362027737096) (lf 35738221977629) (lf 35738221977629)) (node (lf 1957999) (lf 1098968476817227812) (lf 1957999) (lf 1957999)) (lf 113260637044752)) (node (node (lf 56628540203047) (lf 1008908582387138600) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 120959097602136) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2039929) (lf 7453376421863937851452) (lf 2039929) (lf 2039929)) (lf 107214061273134))) (node (node (node (lf 13355901063) (lf 1117005968225271886) (lf 13355901063) (lf 13355901063)) (node (lf 4362461225) (lf 100063880069172) (lf 4362461225) (lf 4362461225)) (node (lf 5973401685) (lf 747674509863337996) (lf 5973401685) (lf 5973401685)) (lf 3490077)) (node (node (lf 10182981046450943836164) (lf 8321925136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1008919579114192960) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 8117504222524730900500) (lf 1925283) (lf 1925283)) (lf 3359067)) (node (node (lf 6936696433977169445004) (lf 7084369465202851627036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 860277698713649172) (lf 1564855) (lf 1564855)) (node (lf 16175194345) (lf 9003056034351061729318) (lf 16175194345) (lf 16175194345)) (lf 878294296783290396)) (node (node (lf 8486322024707295297670) (lf 1080956277062467624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 81369766199304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445854497302812360888) (lf 9002920943954426413126) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 10939367476))) (node (node (node (lf 13624369291) (lf 1080983770423492698) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 131948912148532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 9002857861673805905932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260711)) (node (node (lf 1761431) (lf 105561438289936) (lf 1761431) (lf 1761431)) (node (lf 136901614297257) (lf 1116998269026631744) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040911047) (lf 6936741473815424745508) (lf 16040911047) (lf 16040911047)) (lf 3449251)) (node (node (lf 1564827) (lf 1008922875233206300) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 105014501244966) (lf 1630279) (lf 1630279)) (node (lf 16577880275) (lf 828760193877082162) (lf 16577880275) (lf 16577880275)) (lf 123158389817372)) (node (node (lf 57728185999397) (lf 1080956277868068904) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 891803990382395400) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 1044949469739286608) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214598144054)))) (node (node (node (node (lf 1335431) (lf 927847087293972544) (lf 1335431) (lf 1335431)) (node (lf 10994736881380117200906) (lf 864786791067549742) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241853525) (lf 1044936275599491080) (lf 6241853525) (lf 6241853525)) (lf 2105473)) (node (node (lf 13892968591) (lf 819747494782369808) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 9150449851752004452406) (lf 33538930286613) (lf 33538930286613)) (node (lf 123160135106716) (lf 6567779561946705330196) (lf 123160135106716) (lf 123160135106716)) (lf 3359035)) (node (node (lf 12550643867) (lf 131949717749776) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 105013293342740) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449960491) (lf 7674737337554715590692) (lf 7449960491) (lf 7449960491)) (lf 95668450738192)) (node (node (lf 1368227) (lf 92364077432872) (lf 1368227) (lf 1368227)) (node (lf 729097) (lf 108864469663814) (lf 729097) (lf 729097)) (node (lf 8121147447) (lf 7674737348549831868472) (lf 8121147447) (lf 8121147447)) (lf 1080956280485314600))) (node (node (node (lf 303109) (lf 117658683621452) (lf 303109) (lf 303109)) (node (lf 1548429) (lf 9150539919346505515054) (lf 1548429) (lf 1548429)) (node (lf 48934106587207) (lf 990906273405468680) (lf 48934106587207) (lf 48934106587207)) (lf 3244301)) (node (node (lf 10403094675) (lf 963865983540641808) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 102262903504954) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 8560090972305744085012) (lf 876645) (lf 876645)) (lf 3293515)) (node (node (lf 103914386186389) (lf 7822203199355556839452) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559227) (lf 134153237331976) (lf 12953559227) (lf 12953559227)) (node (lf 7449927759) (lf 6936804525309719674918) (lf 7449927759) (lf 7449927759)) (lf 117660831105040)) (node (node (lf 88859811120682653817520134) (lf 864783492532666408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787981) (lf 1044956072647655516) (lf 6241787981) (lf 6241787981)) (node (lf 66527500640313) (lf 9002920938456868274236) (lf 66527500640313) (lf 66527500640313)) (lf 981891932828155950))) (node (node (node (lf 9740061023700435124228) (lf 963886881576763476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583834159) (lf 1080966172666970164) (lf 7583834159) (lf 7583834159)) (node (lf 1794139) (lf 7305712370893166362636) (lf 1794139) (lf 1794139)) (lf 3440927)) (node (node (lf 10537312403) (lf 1080963973643681808) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558569) (lf 9150539929242110165056) (lf 35737953558569) (lf 35737953558569)) (node (lf 860261) (lf 9002956945263654748180) (lf 860261) (lf 860261)) (lf 3539291)) (node (node (lf 8117414155484147122316) (lf 8855274910680699322396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 105013293285396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145169) (lf 8560118005998136262698) (lf 16175145169) (lf 16175145169)) (lf 878301993364799516)) (node (node (lf 22542605918217) (lf 8855392010868080934952) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465229) (lf 801730896981164040) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410180968632) (lf 945864779305205830) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 117660831105076))) (node (node (node (lf 42333143965709) (lf 131956429316208) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598262853778) (lf 1117005965339246644) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 891789697939456012) (lf 1810525) (lf 1810525)) (lf 3244331)) (node (node (lf 14429642887) (lf 131948912148496) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 1117009263874179148) (lf 16711688377) (lf 16711688377)) (node (lf 15503777959) (lf 7305712384087305895972) (lf 15503777959) (lf 15503777959)) (lf 3219847)) (node (node (lf 1564815) (lf 123155772309532) (lf 1564815) (lf 1564815)) (node (lf 127007486173319) (lf 1044940128319766570) (lf 127007486173319) (lf 127007486173319)) (node (lf 16309182643) (lf 846774592386596914) (lf 16309182643) (lf 16309182643)) (lf 107212853706780)) (node (node (lf 7046766601) (lf 95662612316206) (lf 7046766601) (lf 7046766601)) (node (lf 133605092925651) (lf 990883183660941320) (lf 133605092925651) (lf 133605092925651)) (node (lf 1056891) (lf 9003056057440805912656) (lf 1056891) (lf 1056891)) (lf 1080963977066709046)))) (node (node (node (node (lf 1597579) (lf 981890282822516800) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 8855301942174068244526) (lf 12550758539) (lf 12550758539)) (node (lf 7852499029) (lf 990895278289027080) (lf 7852499029) (lf 7852499029)) (lf 8658034753)) (node (node (lf 1140957193) (lf 954855485616750608) (lf 1140957193) (lf 1140957193)) (node (lf 64325255864341) (lf 1116992771199696950) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843423) (lf 7674584206371291693076) (lf 1843423) (lf 1843423)) (lf 3522875)) (node (node (lf 12550627467) (lf 6862945485923151052828) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 105014366601224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925323) (lf 7748542328248197529636) (lf 1925323) (lf 1925323)) (lf 100066497314832)) (node (node (lf 10773132748219717271556) (lf 1116985074618105896) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 50033081294923) (lf 1044946177043005514) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712130775) (lf 8560199078488010473528) (lf 16712130775) (lf 16712130775)) (lf 107213659013160))) (node (node (node (lf 2617319431) (lf 15033983052) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1117015864568119342) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 127550328864776) (lf 135804116164807) (lf 135804116164807)) (lf 3408145)) (node (node (lf 14161207443) (lf 95665833492496) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1116994970491748410) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 7748479269057321205780) (lf 942187) (lf 942187)) (lf 3457359)) (node (node (lf 103914654638229) (lf 819740897712701468) (lf 103914654638229) (lf 103914654638229)) (node (lf 105565801365660) (lf 860285394758287372) (lf 105565801365660) (lf 105565801365660)) (node (lf 16175194319) (lf 8117414160427787976742) (lf 16175194319) (lf 16175194319)) (lf 15033982992)) (node (node (lf 100616656707719) (lf 8855301938875533361192) (lf 100616656707719) (lf 100616656707719)) (node (lf 100948774286038799349235726) (lf 846753699786227720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905775554793) (lf 9002947960054632546364) (lf 136905775554793) (lf 136905775554793)) (lf 1080971124630487086))) (node (node (node (lf 5033517067) (lf 116561319788628) (lf 5033517067) (lf 5033517067)) (node (lf 7583637521) (lf 954868679756480564) (lf 7583637521) (lf 7583637521)) (node (lf 121510733439179) (lf 828739303156154380) (lf 121510733439179) (lf 121510733439179)) (lf 3195173)) (node (node (lf 14295474325) (lf 954865381221548048) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023605) (lf 9150548936441364922432) (lf 66524816023605) (lf 66524816023605)) (node (lf 827429) (lf 9003001981259928535060) (lf 827429) (lf 827429)) (lf 3342691)) (node (node (lf 86441664369572614215221262) (lf 7822284264148849655836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 860285396368900132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990771) (lf 9002902914162754109482) (lf 1990771) (lf 1990771)) (lf 89620667269148)) (node (node (lf 7046766631) (lf 1008926174573445160) (lf 7046766631) (lf 7046766631)) (node (lf 7583965261) (lf 936838887815544840) (lf 7583965261) (lf 7583965261)) (node (lf 8255135803) (lf 936859779073704010) (lf 8255135803) (lf 8255135803)) (lf 131954482479156))) (node (node (node (lf 10537246853) (lf 1117024662070427760) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 1117009263874179124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 7748542315054057996300) (lf 68725718605853) (lf 68725718605853)) (lf 3244337)) (node (node (lf 101165808402580) (lf 113258019799056) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064487979) (lf 131956428636236) (lf 33539064487979) (lf 33539064487979)) (node (lf 8121098345) (lf 8560090981101837107236) (lf 8121098345) (lf 8121098345)) (lf 3441021)) (node (node (lf 4362346513) (lf 6715398561528040243240) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 990896933328093234) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867061) (lf 891810588660383794) (lf 68727597867061) (lf 68727597867061)) (lf 819747502097350696)) (node (node (lf 128105521160359) (lf 1116988373152989230) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 93464394285064) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2105595) (lf 1098999263142838360) (lf 2105595) (lf 2105595)) (lf 878307492936286266))))) (node (node (node (node (node (lf 1106053) (lf 981891933633462330) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 8855256906177794457646) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1744981) (lf 97862440861704) (lf 1744981) (lf 1744981)) (lf 2056431)) (node (node (lf 5301723147) (lf 837755296490422288) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834789) (lf 1117024657037197364) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709890978005) (lf 8117504218126684389388) (lf 123709890978005) (lf 123709890978005)) (lf 3424565)) (node (node (lf 12349341844) (lf 123159664312336) (lf 12349341844) (lf 12349341844)) (node (lf 94905178124558541550665754) (lf 136347764326476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904835915945) (lf 8560118002699601379364) (lf 136904835915945) (lf 136904835915945)) (lf 3408255)) (node (node (lf 1843361) (lf 1008901985317273640) (lf 1843361) (lf 1843361)) (node (lf 581641) (lf 1044940129259290680) (lf 581641) (lf 581641)) (node (lf 136355885498580) (lf 9002956961756329164850) (lf 136355885498580) (lf 136355885498580)) (lf 92369916100648))) (node (node (node (lf 2483101701) (lf 1080971125838446656) (lf 2483101701) (lf 2483101701)) (node (lf 1400997) (lf 1080959575597350958) (lf 1400997) (lf 1400997)) (node (lf 134704470319253) (lf 108857557303304) (lf 134704470319253) (lf 134704470319253)) (lf 17248952513)) (node (node (lf 1204243) (lf 92367298560016) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 7896071256936496496698) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709890896033) (lf 7305676346494193844244) (lf 123709890896033) (lf 123709890896033)) (lf 3506497)) (node (node (lf 33537050976269) (lf 1008898685977034780) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504349) (lf 105015977410568) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772246187) (lf 9002947946860493013028) (lf 15772246187) (lf 15772246187)) (lf 107215269134352)) (node (node (lf 92370051022980) (lf 9150404808059149271080) (lf 92370051022980) (lf 92370051022980)) (node (lf 1053962173398212802) (lf 115461539430482) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781943) (lf 1044936275599753272) (lf 16577781943) (lf 16577781943)) (lf 864786796906020910))) (node (node (node (lf 11208351879) (lf 963883583041880142) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 954863182198259764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 6936714439023520940044) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773)) (node (node (lf 1220629) (lf 15032811536) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1080969471202000960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 8560181044298291658772) (lf 1892515) (lf 1892515)) (lf 3424599)) (node (node (lf 121506572181645) (lf 1080949679992504348) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 105012756414476) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 936839987864404006) (lf 16040911023) (lf 16040911023)) (lf 10939760656)) (node (node (lf 8486322024707362447522) (lf 963862685006004264) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912858267791) (lf 747678904554258440) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641238713) (lf 7674755370644922777670) (lf 136905641238713) (lf 136905641238713)) (lf 102265520603188))) (node (node (node (lf 11476787339) (lf 1117010368419266646) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 105561438289972) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 7748479264659274694668) (lf 120410684874907) (lf 120410684874907)) (lf 3162407)) (node (node (lf 1237139) (lf 123158187737104) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 123158188228672) (lf 12953526455) (lf 12953526455)) (node (lf 16577798375) (lf 7674593222366639472676) (lf 16577798375) (lf 16577798375)) (lf 3252619)) (node (node (lf 1826977) (lf 864776898684125212) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 990896932388569124) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 7305739413381651562546) (lf 16846332147) (lf 16846332147)) (lf 963877533110681628)) (node (node (lf 2751766537) (lf 1117015864165466152) (lf 2751766537) (lf 2751766537)) (node (lf 16107839694) (lf 801731996492808200) (lf 16107839694) (lf 16107839694)) (node (lf 16846119099) (lf 9003056054142271029322) (lf 16846119099) (lf 16846119099)) (lf 878304194132918326)))) (node (node (node (node (lf 1597573) (lf 107214866972730) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 1008908582789791790) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852433491) (lf 891813885987192840) (lf 7852433491) (lf 7852433491)) (lf 1958111)) (node (node (lf 13892706443) (lf 85770228695056) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 7896071254737473241142) (lf 64324987412517) (lf 64324987412517)) (node (lf 123160135155924) (lf 1044912086343942156) (lf 123160135155924) (lf 123160135155924)) (lf 3506487)) (node (node (lf 6107389979) (lf 136354475212816) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 1117009264142909524) (lf 138001394393243) (lf 138001394393243)) (node (lf 131957033582760) (lf 8560136017098110894116) (lf 131957033582760) (lf 131957033582760)) (lf 89620666875920)) (node (node (lf 352291) (lf 819747494782468136) (lf 352291) (lf 352291)) (node (lf 860241) (lf 1044940129527726140) (lf 860241) (lf 860241)) (node (lf 16645005524) (lf 7674692312553558081592) (lf 16645005524) (lf 16645005524)) (lf 981877088682983464))) (node (node (node (lf 106501) (lf 113260637044812) (lf 106501) (lf 106501)) (node (lf 12684927117) (lf 8043735274921919152174) (lf 12684927117) (lf 12684927117)) (node (lf 134154714497172) (lf 111056580591624) (lf 134154714497172) (lf 134154714497172)) (lf 3293443)) (node (node (lf 5570256915) (lf 864786790262095888) (lf 5570256915) (lf 5570256915)) (node (lf 31339772796951) (lf 864793391358541882) (lf 31339772796951) (lf 31339772796951)) (node (lf 9445746397716005126304) (lf 7674647256766074994708) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293509)) (node (node (lf 85837127663780156267462668) (lf 783712100559470620) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 115461539381256) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584211023) (lf 9003056033251550101540) (lf 7584211023) (lf 7584211023)) (lf 113262784528400)) (node (node (lf 88858040197222780681601030) (lf 8855274917277769089064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448843) (lf 127556167467096) (lf 5436448843) (lf 5436448843)) (node (lf 66528306077785) (lf 891816086218522684) (lf 66528306077785) (lf 66528306077785)) (lf 963865988708352046))) (node (node (node (lf 13356032135) (lf 1117005970372755534) (lf 13356032135) (lf 13356032135)) (node (lf 3154452497) (lf 864793387331960884) (lf 3154452497) (lf 3154452497)) (node (lf 66526426882133) (lf 8560036924712169029644) (lf 66526426882133) (lf 66526426882133)) (lf 3522845)) (node (node (lf 10182981059645083369476) (lf 864791188308672528) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 7896161332227578953792) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 9002947938064399990804) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 8117288054694580748428) (lf 819740902410338332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 860280997248581652) (lf 1564847) (lf 1564847)) (node (lf 16175194321) (lf 6936777505910978658346) (lf 16175194321) (lf 16175194321)) (lf 783715955829489692)) (node (node (lf 1384489) (lf 1116985074618302504) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 1044916484389896200) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410315284664) (lf 936857580050448454) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 13086851124))) (node (node (node (lf 13624500363) (lf 1117012567442522202) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 136347495530548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 7453376395475658784780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309863)) (node (node (lf 12282159251) (lf 117653516156944) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 123159127375948) (lf 16711622839) (lf 16711622839)) (node (lf 16040911015) (lf 7305676355290286866468) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 1826971) (lf 9150539909450900865052) (lf 1826971) (lf 1826971)) (node (lf 5839118407) (lf 122606687289382) (lf 5839118407) (lf 5839118407)) (node (lf 16577880243) (lf 8560118010396182773810) (lf 16577880243) (lf 16577880243)) (lf 1116982328255512604)) (node (node (lf 57727112224777) (lf 1116985074887098408) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668972429395) (lf 909818389160312840) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 14020102025499227422780) (lf 1098992666073038928) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 963877534855512118)))) (node (node (node (node (lf 1597575) (lf 927848738507571264) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 7822284274044454305838) (lf 12550791339) (lf 12550791339)) (node (lf 51133264076821) (lf 891816085010481160) (lf 51133264076821) (lf 51133264076821)) (lf 8658067577)) (node (node (lf 927837190347636870) (lf 837761893560287248) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325524332597) (lf 864791192335286326) (lf 64325524332597) (lf 64325524332597)) (node (lf 778331) (lf 6789140490831622602772) (lf 778331) (lf 778331)) (lf 3391803)) (node (node (lf 14698127515) (lf 6420223628153316507676) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 12818571352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181262891) (lf 891802892078989348) (lf 7181262891) (lf 7181262891)) (lf 107214061027344)) (node (node (lf 1400995) (lf 954855485616848936) (lf 1400995) (lf 1400995)) (node (lf 860169) (lf 122608834773062) (lf 860169) (lf 860169)) (node (lf 7986667575) (lf 891813887195267128) (lf 7986667575) (lf 7986667575)) (lf 1116985077504344104))) (node (node (node (lf 10000375941) (lf 117660831105100) (lf 10000375941) (lf 10000375941)) (node (lf 103365502861452) (lf 954858786836348974) (lf 103365502861452) (lf 103365502861452)) (node (lf 65426915254355) (lf 1044949469739221000) (lf 65426915254355) (lf 65426915254355)) (lf 3293453)) (node (node (lf 12013707411) (lf 123156979630096) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 9150539925943575281722) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 9002812830075578630164) (lf 942181) (lf 942181)) (lf 3359055)) (node (node (lf 121506572230805) (lf 7895990175650529263644) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557187741) (lf 860268902083624972) (lf 106115557187741) (lf 106115557187741)) (node (lf 7449731119) (lf 828753596807315494) (lf 7449731119) (lf 7449731119)) (lf 119857706909712)) (node (node (lf 100617059377319) (lf 7822284270745919422504) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448781) (lf 1099005865245966440) (lf 5436448781) (lf 5436448781)) (node (lf 113643749955258445950943288) (lf 936852082492309564) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123156980588590))) (node (node (node (lf 1138699) (lf 981901280086278228) (lf 1138699) (lf 1138699)) (node (lf 7583686673) (lf 1116994970222805044) (lf 7583686673) (lf 7583686673)) (node (lf 51133398278219) (lf 7748434228663000907788) (lf 51133398278219) (lf 51133398278219)) (lf 3490079)) (node (node (lf 14295408787) (lf 1116992771199516688) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023607) (lf 954868682440998976) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 990873288056700948) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 8117414157133615890572) (lf 9150422815860589019164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171361) (lf 1044940126843371540) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248952529) (lf 9002857878166480322602) (lf 17248952529) (lf 17248952529)) (lf 837759151358033948)) (node (node (lf 57727112241189) (lf 9150539916047970631720) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523155985) (lf 828752495148040200) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056315) (lf 1044943972181147718) (lf 2056315) (lf 2056315)) (lf 119857706909748))) (node (node (node (lf 9887797105876965343236) (lf 136354475827320) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089973376620322978) (lf 113258019799092) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398294557) (lf 8560181039900245147660) (lf 51133398294557) (lf 51133398294557)) (lf 3309867)) (node (node (lf 14429905047) (lf 136347495530512) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 116556554731596) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266164902) (lf 7674647265562168016932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375485)) (node (node (lf 8191210140627507527822) (lf 1080949680798302236) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 1098983323848310826) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224480056519836713138) (lf 9002857882564526833714) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783718705078321192)) (node (node (lf 57728185999369) (lf 954858784151732270) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361361107) (lf 1044926379994693640) (lf 133605361361107) (lf 133605361361107)) (node (lf 1056879) (lf 990907372917162066) (lf 1056879) (lf 1056879)) (lf 1116999922186387510)))) (node (node (node (node (lf 1335443) (lf 981891934036115520) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 9150449847353957941294) (lf 15772115115) (lf 15772115115)) (node (lf 6241820693) (lf 1044938474622779400) (lf 6241820693) (lf 6241820693)) (lf 17249018097)) (node (node (lf 2214731789) (lf 963862685005709328) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 9150539923744552026166) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827035) (lf 738671708655091732) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 14698111115) (lf 7084306414808068325404) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 105014500835336) (lf 1548349) (lf 1548349)) (node (lf 1925291) (lf 8560199067492894195748) (lf 1925291) (lf 1925291)) (lf 107214597963792)) (node (node (lf 10773348921001831055364) (lf 92367298658344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328513094859710474) (lf 1098989372571549770) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16712130743) (lf 936849883469054008) (lf 16712130743) (lf 16712130743)) (lf 95668450787374))) (node (node (node (lf 4764803079) (lf 131954482479180) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 123156980269102) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 134148203937800) (lf 118211661586583) (lf 118211661586583)) (lf 3457297)) (node (node (lf 12013756563) (lf 100059182432272) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 927847081589702720) (lf 135802102669479) (lf 135802102669479)) (node (lf 13060808272824844976162) (lf 846758099712180244) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3490127)) (node (node (lf 121506840682645) (lf 837755296490618908) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 860288693293219852) (lf 1564735) (lf 1564735)) (node (lf 16175194287) (lf 8560136018197622521894) (lf 16175194287) (lf 16175194287)) (lf 131952334995472)) (node (node (lf 127005875314855) (lf 9150449844055423057960) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 76971719622664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905775554745) (lf 9002956967253887303740) (lf 136905775554745) (lf 136905775554745)) (lf 1116988376039227438))) (node (node (node (lf 9597722763) (lf 981902377450422358) (lf 9597722763) (lf 9597722763)) (node (lf 7583834129) (lf 963875879145439284) (lf 7583834129) (lf 7583834129)) (node (lf 138003542139091) (lf 9002839847275296391180) (lf 138003542139091) (lf 138003542139091)) (lf 3227941)) (node (node (lf 14295408773) (lf 1080966172666970128) (lf 14295408773) (lf 14295408773)) (node (lf 66524279119913) (lf 963875881695756352) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892455) (lf 9003056024455457079316) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 1319067) (lf 7896071240443822080028) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 860288694903832612) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852679251) (lf 936842186887659562) (lf 7852679251) (lf 7852679251)) (lf 107212853313564)) (node (node (lf 31338833174537) (lf 8855419032465845207080) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436448785) (lf 90165859352584) (lf 5436448785) (lf 5436448785)) (node (lf 16846315739) (lf 8117504252211544850506) (lf 16846315739) (lf 16846315739)) (lf 136350381572148))) (node (node (node (lf 85771370446980) (lf 131952335093872) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538930286643) (lf 116556554731572) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718556749) (lf 909804096448970764) (lf 68725718556749) (lf 68725718556749)) (lf 3162419)) (node (node (lf 10738647188) (lf 123159530078224) (lf 10738647188) (lf 10738647188)) (node (lf 33539064487963) (lf 136354475212876) (lf 33539064487963) (lf 33539064487963)) (node (lf 7584161833) (lf 9002812838871671652388) (lf 7584161833) (lf 7584161833)) (lf 3506557)) (node (node (lf 1319069) (lf 6862972514117985091624) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 1044940128856637490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528305913909) (lf 9002902918560800620594) (lf 66528305913909) (lf 66528305913909)) (lf 878301994170105896)) (node (node (lf 128105521160357) (lf 95665833541678) (lf 128105521160357) (lf 128105521160357)) (node (lf 8043744303020015894674) (lf 1044928579017981960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105591) (lf 1099005860212703320) (lf 2105591) (lf 2105591)) (lf 102265520750650))))) (node (node (node (node (node (lf 1138821) (lf 123158390063162) (lf 1138821) (lf 1138821)) (node (lf 127555698237606) (lf 7084387489496965791790) (lf 127555698237606) (lf 127555698237606)) (node (lf 5973385299) (lf 1044932977064558600) (lf 5973385299) (lf 5973385299)) (lf 2056383)) (node (node (lf 5301723143) (lf 864776894657298448) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834773) (lf 136347764326452) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709890977949) (lf 9002947933666353479692) (lf 123709890977949) (lf 123709890977949)) (lf 3359031)) (node (node (lf 1269787) (lf 1080981565829988368) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 1008923978502946900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136905372803241) (lf 9002839860469435924516) (lf 136905372803241) (lf 136905372803241)) (lf 3473791)) (node (node (lf 15101075617) (lf 8855220874082240544808) (lf 15101075617) (lf 15101075617)) (node (lf 7047159879) (lf 1098983324787834936) (lf 7047159879) (lf 7047159879)) (node (lf 16645005554) (lf 1098976173398622258) (lf 16645005554) (lf 16645005554)) (lf 927833893154439208))) (node (node (node (lf 73733) (lf 1116998271643877440) (lf 73733) (lf 73733)) (node (lf 12684976269) (lf 1116988373153185838) (lf 12684976269) (lf 12684976269)) (node (lf 134705007206549) (lf 1044943972181000200) (lf 134705007206549) (lf 134705007206549)) (lf 17248821441)) (node (node (lf 3422724115) (lf 95661001654288) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 1008911882130030650) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1153045214564942032) (lf 6789203541226405904404) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522881)) (node (node (lf 51131384569869) (lf 8855193845887406506012) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860085) (lf 108864469516296) (lf 68723570860085) (lf 68723570860085)) (node (lf 1974507) (lf 9002956954059747770404) (lf 1974507) (lf 1974507)) (lf 10939367440)) (node (node (lf 1368103) (lf 7084387486198430908456) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1044950575089516626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577650871) (lf 1098979471933505592) (lf 16577650871) (lf 16577650871)) (lf 878307492130979886))) (node (node (node (lf 13355835527) (lf 981897979403911246) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 963870381587218484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 7305649320498383061004) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440925)) (node (node (lf 46732801187861) (lf 131948911951888) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1116998268757835840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 9002902902068126203924) (lf 1990891) (lf 1990891)) (lf 3490135)) (node (node (lf 121508719730837) (lf 1116978477548339228) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581247) (lf 1044940126306500620) (lf 1581247) (lf 1581247)) (node (lf 16040714415) (lf 1044926379995103270) (lf 16040714415) (lf 16040714415)) (lf 13087244304)) (node (node (lf 8486285992611741450374) (lf 981877083783921704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 801722100888010760) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956185273) (lf 909835982286176326) (lf 141303956185273) (lf 141303956185273)) (lf 107214866432052))) (node (node (node (lf 13624270987) (lf 117660831416406) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 116553870311476) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 846753701665669132) (lf 138003407790235) (lf 138003407790235)) (lf 3211559)) (node (node (lf 1237127) (lf 1080969471201902608) (lf 1237127) (lf 1237127)) (node (lf 136902151184567) (lf 9150666030031676768320) (lf 136902151184567) (lf 136902151184567)) (node (lf 15638257863) (lf 747687704002871332) (lf 15638257863) (lf 15638257863)) (lf 3375481)) (node (node (lf 1269911) (lf 123155771916316) (lf 1269911) (lf 1269911)) (node (lf 696397) (lf 1044940127917113380) (lf 696397) (lf 696397)) (node (lf 16443662547) (lf 7674674294856513683506) (lf 16443662547) (lf 16443662547)) (lf 981874339434151964)) (node (node (lf 7046766629) (lf 123156577615912) (lf 7046766629) (lf 7046766629)) (node (lf 131956429430990) (lf 828753594659684360) (lf 131956429430990) (lf 131956429430990)) (node (lf 1130536563082215610) (lf 945870276863344720) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 864791194952532022)))) (node (node (node (node (lf 1138823) (lf 105564055633984) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 8855274920576303972398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704933397) (lf 936849882931986440) (lf 5704933397) (lf 5704933397)) (lf 1958079)) (node (node (lf 11745222791) (lf 783718697226534928) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 1008911881861595190) (lf 64324987412501) (lf 64324987412501)) (node (lf 123160135155868) (lf 8560280119092047478796) (lf 123160135155868) (lf 123160135155868)) (lf 3522871)) (node (node (lf 10537361555) (lf 15033401360) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 1117015867252473942) (lf 138001260109995) (lf 138001260109995)) (node (lf 136355080093864) (lf 9002857874867945439268) (lf 136355080093864) (lf 136355080093864)) (lf 107212852920336)) (node (node (lf 417827) (lf 837761893560385576) (lf 417827) (lf 417827)) (node (lf 663561) (lf 1098983325056270396) (lf 663561) (lf 663561)) (node (lf 2023543) (lf 9002857885863061717048) (lf 2023543) (lf 2023543)) (lf 123156577935400))) (node (node (node (lf 2483200005) (lf 113262784528460) (lf 2483200005) (lf 2483200005)) (node (lf 1548453) (lf 1008922876441165870) (lf 1548453) (lf 1548453)) (node (lf 134155184283796) (lf 1044946171204288520) (lf 134155184283796) (lf 134155184283796)) (lf 3318163)) (node (node (lf 5570453523) (lf 95662612267024) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 123157785182266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1153045214564843680) (lf 7748434233061047418900) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 7084333436405832597532) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 127556167467016) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584210991) (lf 6936777503711955402790) (lf 7584210991) (lf 7584210991)) (lf 116559171977232)) (node (node (lf 88859811120685952419553314) (lf 9150422822457658785832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241755211) (lf 127558314950744) (lf 6241755211) (lf 6241755211)) (node (lf 66528306077753) (lf 7748542341442337062972) (lf 66528306077753) (lf 66528306077753)) (lf 963877534318641198))) (node (node (node (lf 891803995751956615) (lf 113260637421646) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7583686697) (lf 102259682132020) (lf 7583686697) (lf 7583686697)) (node (lf 8120901719) (lf 765688908372852748) (lf 8120901719) (lf 8120901719)) (lf 3359007)) (node (node (lf 83418980840616371454885892) (lf 100060658843664) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813353) (lf 8043735284817523802176) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 945837291514511380) (lf 1990819) (lf 1990819)) (lf 3473755)) (node (node (lf 8117414157133615939732) (lf 7084387479601361141788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 909832138022010900) (lf 1581121) (lf 1581121)) (node (lf 132507192074449) (lf 7305739408983605051434) (lf 132507192074449) (lf 132507192074449)) (lf 89620667072540)) (node (node (lf 2751782949) (lf 92367298854952) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092016033906830) (lf 1098959680723648520) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1121531563521933496) (lf 8117504250012521594950) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 113262784528436))) (node (node (node (lf 7453250302387237781643) (lf 119859854671962) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 8322121780) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 7674737324360576057356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162411)) (node (node (lf 14429642899) (lf 119852807847952) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 981901273039798348) (lf 12953526441) (lf 12953526441)) (node (lf 16577781959) (lf 6789203550022498926628) (lf 16577781959) (lf 16577781959)) (lf 3539321)) (node (node (lf 1237135) (lf 954848891231698972) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 105014769680426) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 9002839868166017318962) (lf 16846315731) (lf 16846315731)) (lf 1116999920441557020)) (node (node (lf 3825541129) (lf 837765192095268910) (lf 3825541129) (lf 3825541129)) (node (lf 12470512453668838203410) (lf 936839987327189000) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 14020088513050675216444) (lf 8560280156475442823248) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 981891933365026870)))) (node (node (node (node (lf 1204363) (lf 954870336271843392) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 7896071250339426730030) (lf 11745452171) (lf 11745452171)) (node (lf 7852466261) (lf 936852081955274760) (lf 7852466261) (lf 7852466261)) (lf 8658067569)) (node (node (lf 1140973581) (lf 864783491727163408) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 123157516746806) (lf 31339638464533) (lf 31339638464533)) (node (lf 778327) (lf 6936714443421567451156) (lf 778327) (lf 778327)) (lf 3440955)) (node (node (lf 12550627475) (lf 756690502795198492) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 105012755791880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1958123) (lf 8560181053094384680996) (lf 1958123) (lf 1958123)) (lf 10939170832)) (node (node (lf 1466531) (lf 123156577026088) (lf 1466531) (lf 1466531)) (node (lf 7047159817) (lf 111063492919370) (lf 7047159817) (lf 7047159817)) (node (lf 16712130803) (lf 8560181064089500958776) (lf 16712130803) (lf 16712130803)) (lf 1116999921246863400))) (node (node (node (lf 11074183301) (lf 119857706909772) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8855401021365870575662) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 1098992666072973320) (lf 48934106587159) (lf 48934106587159)) (lf 3326221)) (node (node (lf 14161191059) (lf 1080959575597105168) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 954865383906115642) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 6936804515414115024916) (lf 876647) (lf 876647)) (lf 3408207)) (node (node (lf 121506572230797) (lf 1008901984511967260) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107357) (lf 860277698176778252) (lf 12685107357) (lf 12685107357)) (node (lf 16175194347) (lf 8560118003799113007142) (lf 16175194347) (lf 16175194347)) (lf 119859854393360)) (node (node (lf 96218610196615) (lf 7896071247040891846696) (lf 96218610196615) (lf 96218610196615)) (node (lf 6241755149) (lf 747674506507681800) (lf 6241755149) (lf 6241755149)) (node (lf 113643749955258445950812216) (lf 8117504244514963456060) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 123158389964846))) (node (node (node (lf 2885787659) (lf 123159530987604) (lf 2885787659) (lf 2885787659)) (node (lf 4362412049) (lf 102262903357492) (lf 4362412049) (lf 4362412049)) (node (lf 104576584825608357357961242) (lf 7305739392490930634764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522847)) (node (node (lf 117108525670547) (lf 864793387331960848) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136297) (lf 8043744292016778559552) (lf 66524279136297) (lf 66524279136297)) (node (lf 958565) (lf 1044916484390453268) (lf 958565) (lf 958565)) (lf 3514795)) (node (node (lf 270363) (lf 837755300919853084) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 1098983322371915796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 141303419314385) (lf 7674737340853250474026) (lf 141303419314385) (lf 141303419314385)) (lf 864780749122306076)) (node (node (lf 3825541159) (lf 954855488301465640) (lf 3825541159) (lf 3825541159)) (node (lf 7583965263) (lf 846766893925957640) (lf 7583965263) (lf 7583965263)) (node (lf 8389615707) (lf 1098987168514900038) (lf 8389615707) (lf 8389615707)) (lf 15033983028))) (node (node (node (lf 9887797112474035109892) (lf 15033983100) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089971177395601554) (lf 963886874261880884) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725718605901) (lf 9002902897670079692812) (lf 68725718605901) (lf 68725718605901)) (lf 3326251)) (node (node (lf 12416376981) (lf 8322121744) (lf 12416376981) (lf 12416376981)) (node (lf 1116998273120780456) (lf 981902372551442508) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1908841) (lf 7748434241857140441124) (lf 1908841) (lf 1908841)) (lf 3391869)) (node (node (lf 2214830097) (lf 1116978477817331740) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 860290894866645042) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 7453376416366379712562) (lf 2007157) (lf 2007157)) (lf 92369915904040)) (node (node (lf 101716168335525) (lf 123156979679278) (lf 101716168335525) (lf 101716168335525)) (node (lf 133605361377491) (lf 1098969576328445960) (lf 133605361377491) (lf 133605361377491)) (node (lf 1007735) (lf 1098993765584666706) (lf 1007735) (lf 1007735)) (lf 107214598537270)))) (node (node (node (node (lf 1597587) (lf 123158188548160) (lf 1597587) (lf 1597587)) (node (lf 102816082649227) (lf 864786794288775214) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852433429) (lf 1098981670956531720) (lf 7852433429) (lf 7852433429)) (lf 17249018081)) (node (node (lf 5435957261) (lf 123156576927760) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299813) (lf 9150548930943806783542) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827031) (lf 8560027921910960783380) (lf 1827031) (lf 1827031)) (lf 3375425)) (node (node (lf 14698373275) (lf 756690504405811228) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026805) (lf 122606686879752) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040943819) (lf 936838888352776228) (lf 16040943819) (lf 16040943819)) (lf 102265520603152)) (node (node (lf 88255274414891845003001860) (lf 7084369471799921393704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175328519691929477130) (lf 945870283775557712) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16577880279) (lf 8560226100085774745656) (lf 16577880279) (lf 16577880279)) (lf 107214061076526))) (node (node (node (lf 2617368583) (lf 136352529055820) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 9150666020136072118318) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 1044956066809085960) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 14161240211) (lf 105557411659792) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 963875879145537600) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 9002857866071852417044) (lf 1925351) (lf 1925351)) (lf 3539279)) (node (node (lf 121506840682637) (lf 864776894657495068) (lf 121506840682637) (lf 121506840682637)) (node (lf 532543) (lf 860290892316508172) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 9002857875967457067046) (lf 16040943823) (lf 16040943823)) (lf 131954482479120)) (node (node (lf 100617059360903) (lf 864783495753891880) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 1044912086343319560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775456441) (lf 1044938474623008828) (lf 136905775456441) (lf 136905775456441)) (lf 1116999921649516590))) (node (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 1369155863667130408) (lf 123158187737140) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 138003542139083) (lf 7305757406889440149516) (lf 138003542139083) (lf 138003542139083)) (lf 3260709)) (node (node (lf 954848892909928580) (lf 105558217064464) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023593) (lf 1008926176184057920) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047274535) (lf 6789149506826970382372) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 1319063) (lf 1008911880116764700) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119008) (lf 860290893927120932) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852679219) (lf 9002956957358282653738) (lf 7852679219) (lf 7852679219)) (lf 927831143905607708)) (node (node (lf 57728185999399) (lf 9150566937645734903848) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965201) (lf 1044925280483049480) (lf 7583965201) (lf 7583965201)) (node (lf 16846315707) (lf 9002956974950468698186) (lf 16846315707) (lf 16846315707)) (lf 136352529055796))) (node (node (node (lf 1171471) (lf 136352529088632) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 123159664312372) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995575837) (lf 8117477196528920117260) (lf 51132995575837) (lf 51132995575837)) (lf 3195187)) (node (node (lf 101165808402580) (lf 1080980466318344208) (lf 101165808402580) (lf 101165808402580)) (node (lf 32439015923739) (lf 15033401420) (lf 32439015923739) (lf 32439015923739)) (node (lf 8121032745) (lf 6936804524210208047140) (lf 8121032745) (lf 8121032745)) (lf 3539325)) (node (node (lf 12953329821) (lf 7084333443002902364200) (lf 12953329821) (lf 12953329821)) (node (lf 663623) (lf 860290895269298232) (lf 663623) (lf 663623)) (node (lf 68727329169461) (lf 7748542335944778924082) (lf 68727329169461) (lf 68727329169461)) (lf 878304193193394216)) (node (node (lf 101166412513444) (lf 7084369475098456277038) (lf 101166412513444) (lf 101166412513444)) (node (lf 8929188018558074372242) (lf 891810587452260360) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105583) (lf 927848738104918074))))))
set_option maxRecDepth 524288 in
private def p21000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4636e86908cf71b9433d46338dca18ca33cc6f30cf112f637884bc8c531bc431446c18de21b022fcc7070bf11c0638585f88db71c142fc46d98e1217e232bc7010bf112f636c84bc8cab1b6c25e415b8caa056a329c65702b5193e329815a8c5b193c0ad40038c5a000a314c62900050c161a08304860f0d041834457892a115a21cc49708710eee24c83ba877f12641df4cd1883233421afc18706bd39fe24d8e829ccf127c7334e6186ca39fa720c5151cc138f61b18e409c73060471c4e23832e388a70cc3411c7912761a68e18848b0d3412243cf89420f3a234c49d08d10e9e1b183a6874b0d8c1d24a93832e2a4a1e4c4a107910f3625083cc85870d2c16142c786960b1a164c34b05910fee1b283fa86370d2418d431586920c52189c349062507260c981c8838b064c0e241cb8326072a139c19704e509de0cb827688070d9420143fd86ca0ff20e1c19303850dee1b0837a8893127c2244447893e111a222c49f08890b061a582c0858b0d2c16242dd81160b7213dc19704f509d60cb827484f3065c13c4221832a08821bcc36106f10dd61b0837486ef0d841bb43a986c60ea21d5c363075510061b284008883127c2204443893e110a1acc34706b10d6e1a3835a86af0d1c1ab44ab893612aa238c49d08e111b624e846c88d71274235446f893a11ba6b3c3631acd12a624d84a8894f126c25344ad893612b21bec36106f93a661768e989c3f127c70f4155832e0552712c34b1c490aee0c982ba9d7714f42ac4eb9808a071a123c1c3039213b412346518ca2056a75bc0eb01f91b1e36b86c68d171bac3454ea99d52298a75ac04502e91b8e37185809d6708541894eaf9d5e298a758c0e905ee0402757cea913353ab60be80fc9d57044c0a541a5838600140d246e38d5a1b8a754c25711913a9e0c1835c9d4b011474e81c69d4713c427485ca9d4306140814e9f8c2209040ba437d809a13cc1be4e9d811e022c0104e9b898600540e34e998696167407482c4999f105c206841f199d3a5e0bc83211d2b0424094464d8d521932749c4e90a1d14de29c853709a13a461a580e905811ba637586e89d1f30745df812517993a36274850a9d170d942164e89822201e40a54e87830a03fa18bc349062d3a160b380fa9d07061425546778d3a19da740cbe9178a04945db4e7f816e100273ec4f109da184273dc215062909ae0c7826a943b095450e43ff86ca02dc1ff4e7981d20b1a73bc19309d2071218cc349063139d608981509ce718542bd85ea84930d341244e71868e05fc1ab4e6f831a015c1074e6d848a15062a2854109a137561ca83851ba90d7e313835e9773027c0508bb89cd7180c2fd85d0989b07cc0ec8c4c9cd3185c2f54e6781d61112732c3490aca15a418d4e6382ba059c07e4e61831a016c10946ad8daa1ab272fc15d02ce040a710c0a9005e0a8c2088e1b1c41190636a86409cbb12fc26085e69c1713cc7054e5b818e04a272cc627030e0d7272bc61906a5395603c8139008a0082729c66f0cb1041631381049ca316fc2e386109c9f016c1084e4d842e08641d5467d8de219f2456c191006e0692257c24f04b222b2082c49b030e12ba080c10102be0412158c343056109c601080ed04e20b12725c49f01de008408781748c8b1be43224e4981d6040a0e3c193038d382e0c98e0a9c8f0d1c31082e706bd39161a3835e9c87042c22c43cb8942024c1e54e4180c60eaa71fc0e903060b940814e3d8bb604341824e3b8692178c29b86109c73126c24584aa9c6f12741a485e50c2138d60c3835e82ab15cc060827682a7054c0ae81549c6713540cf46318cb61bcc3184e31806a01f22e9c00f00f9173e2e985fd0b9d38be09180ce9c5b062414f81a09c5705f407f4e2983ce0672713c395182138962d380f50589033605480cc9c4715c42f282789c43136415181a09c3f169c07a84449c3b157405483ee8c7f197c36e863e9c37197c315c62b0c7e03322ddc5bb0b82184270cc53d0491385e24d84ae81670d8c05942bb89d207ec15d80490391385607c8e1381ee05d2059c52500da0ea2058c0b3016205d21e5c547079538461a682469c0712842a383ce827304c409c807902ea02c40c9807d004204c409c8e029c13065c70446b389420f2a358c6f10d6119fe0c881a48cdf1bc4337467581d605d2333c6670de619fa317c62f0ce9090e1a682428c5f18bc3594e0f8cce1bcc33846658de21992340c6810ce71b94339463d8dbe18f2077c0ef01e60082076c0f101da0082706c0e701ca00821aec34706b9382e02681c8952702d413b42dd8c0217fc10b824685b30b7416d82cd05b2269216ec2dd15260b3c4de42dd85a20b744cf4e09816a15a413b4d7182fa03a40814d67822204541d54cef87060e541c88c24833b06240ce4c6b8326130413781ca904b33bc4128e0898a3359c628827d052233d2628cd7104fe3422622cc51188a0a346354825904a343c13f8d7499df33bc14a827d052233f2412c283053233c23ddc715104a1c9412a87a68e2b1c543dd82510e7d38267048cef9c160a2414f8cee9c17341c1428d6e9c1333fc6b1828d1b1d0f5e70483db07ae2bb2704cafb1c0f0f741e988f89acf359c68082851b191c56129825d0e2938160228e03809205d2700c25304ba22e26ffc03501bd3346203841319a1) (ReplayFast.packedGroup 6 0x3d967b282f69edb051c19d4f6b82e2058c0814f698ace39827b3c17102c603f27b2c6010c1617227b1c0db06752a1e1f08a869ec30cb43794f5f8682176432b4f5d8cc606727adc19503260912539c57114e53d6616d857b1b413bb60108e9d1dd93d5e039817702553d567088249043206e42684f53830a03ac25585fd088d3d4628e8528955b0cc45564f4f83060d5a7a6c61f0b993d2e2458f498c3e39b27a3c1090bb20c127a2c61f07ca385a1aec33906b90ace2ca80e305653cfe1788f3e9e871a2c34b4f4189063af279fc6211c893af61948ebc9e7b3cf40f981e51a093cf660981e717a93cee07784469e7303d422440bf8b2216da05dc0bf017605d2773c9ad13d63b9c4934f378692044c0ba4f3582260c62799c5df0bc61342798c54701260f32784c0e31e113cbe78788249e5b0b3446a4f2b8a8e1abc04982490dca06dc0dc837b079d3ca6071859502b61a3415841bf811e06fc1244f2781aa03740104f2587e21112791c3e51e17151c7854f218c4e12aa78fc3391cb13c762eb85ec9e373c040944f198666396278bc2791c4615cc2364f158c06388c1624f13866e39d2788c2671c313c3e05a82729e1b3a74124446b86ca0d8c2354f0b81260922784c59505611ae6081810101ba383221cc4390d713c1e32986be9e0b3abc0954f018c961a6275ec1090bb23af40954eed842e3842771c10b08ad39560da8245048618240b782c694db0fc470f48c986663c02357c0931ca918de31b86ae855b232415683dd14d92a160c08ee2843b178c10e831895070d247764a7b89de0dea531c69d0216175c0ad843708ad1f7608a848702a118ee7068102895b04ac32586a4855b1f7453188c9055a18ec12e8a85150606043118a7b09593c0e631809b182d2a1e3118e1693f705f40a54947844a082231dc7dd14c62324156894704ba094454289fb0a7a18ec5418623045638440b08e168c770ab4543863b065e29b40398c628fbb18ec3ee4f019dd608541ae815d02c23ba277fc6051d913b960848ee49dfb043c08880209df703ac2234ee586523b9277cc6cd0d6d3bde0be80db1cc6052a156c2ad119218ec54181811cb2298c12e8a850c4629ec2554ef58bb20c8c2f64ef38b3e1842778c39b0a6a0ef2776c5df062e29ce2b6861094ab18941ae4a4982fa053a4cdcd67079d1f7e2ff82488fbb396454147098bc60c62183c17d02050ab65368947150e120c464894714da2a0c7768a850c76396453183e114e609444fd853d04ae266c04184990c46126c03981770fbe1f74156870914a90ab6197833f0212176477886430c8a1a4c31686a1060a0c1c37982ad041629240da82449de30424190812a9ddb18ec72c8eec9ddf18947534eed84ba298a775c2150bf617fc18c81691d913ba6764860506313b9e0848ee58bb20c1a771c623095929ee53d8a6c8ceb127c33a4ee18c4a156231dc63b15053b7e2f68ed78dc21a8231dc63b1dae060431184ab14da18ec53dc48b06ce29ea76ec0d901a6008276dc1b5058e05bc24e4ed79dae232276cc6bd0db110e636284389daf2a1431d825d0672298a76ac6271d85198e33186ae9da7176c1cd84589da303b416340fb859603ea767c089077d3b363128ec29d9717942384ec383063b0a763c36d1d8b165407184388c7718ec54146d781d20b1231dcec50c46126c31d87df0fba1b5c531833b119209444fd853d0e133b240b0853d1d9205bc0b48215048a06e429384d10bbe1c242b6831a8daf18ec1a382ef0dad3b165428ec50c4e3b1a764c2151c213b165428ec51d8f298c12e88c89d4b185c241810b0bae0e6c2f68ea508b13b1631d81871d870bbc7224ec18c8a194275ec5ed1d5f193437f4ea982c205bc07e463b950618ec7574e3589d2071a31dca87020a266c754899b1d7a38d453688c907c229cc041863b0672251a31dc051063a120c0bb8073014618ec322812b021229541998ea89d7b3af45364ebf8302385a75ec3dd11913ace279837a9d4b1a7437e4e9f82fa036c0a64e838c12111a73dc3070416384271aca851c6a266a73cc0e901fd39b60c084aa8c731ad431c4e578a7a384272ac5471c21393e2ec85ec9c9b18f43244e4381b603f21afc34706bd38d612d88c88cef19dc32a46df8bae1b7a719c53d048938b6060857304f138a6002801101bd388637085f08e1700d472a4709869a3a7a138c34b04e1091e0c982468e0f0d2c73c4705869a39b2381c1931d491be61a48eb28def0d3473d44af84b612ba379c33f1cad1bc60c48e208dd7145472746e586c6393236fc4951c851b5e3118e348dab136471646d1831238ca354c4d51c51066e0c4819a842706341094211831a0842159c343056506ce0c581b2835f062c0d741b1831606c20d6c18b03590abe1a182ae86070d04181419f8312067a107c18d041d06860c481a084db063c1364353867e0d4a22cc49508b10ef624c83bc8ca71aa432946a78d521a9a34dc6a90d351a3e354868e82b71b5c0ad464b8dae192a35ec6d70d791a7636b86d08cc71a7433146378d3a18da341c69d0d05000e36a80028c6b1b5431a46bb8dbe1aea342c6eb0d091b1637586c48dc31be437b46cd8df21b3234ac6f90d29195e38186568c5b1c0c31646cb8e061b2a361c7030d851ad638186b48d271c0c34946878e061a1a36ec6dd0dc1)) (q (ReplayFast.packedGroup 6 0xa8c6594b9d851a0a2c66e4b91872a0e146e84b85970a30d41c18c22970b0e341bf8c268c632c740ea81d11709014e0e9863100a52e3e73e8e0503912dd6539827896db2f74602828518312da613382a696c3332c69082a31be12d7e0c38f20969701ac23083aa896b00cc25a4b178c422c5a1cbc10702d239ea1bec38306fa0e5c5a54b5b9ca6390258fc40f0cc50df624f84a116520df458f4b598cb606725abc18d04721baa22ac40b075e11525a8c2b504e91aa601586a88c6f0da431b8076969f3c1c1de4b4d893612841f14b4b893e12845b6837d17292d262b48b43816a09e2093c12700ed1b16091848e8c9f1b143274b3985da161a331c3b106d112d61b486630969021e2b48278810b02140438628966f3b5c2f44b3580663d741b44b3196620e4c5d74b338ad2161a596c0b707f92c8628d83a49633179408f8318962f060c1798e448403064c0c88200962701347594aef8c3a174255cc2e9058d282e02181b091b7236c146828f1785236e5e382a317a51bbe2a98529097e146428b8e511f551a0e273837888ab115457746678a360ea2292c525075519562468493022a11c22adc0eb0885137e2d38f388973003c1d444b5806606820d7c0af050a09b40d781a08823136c019819c87df2d141c98b1684d70d241a38f6c84d30aac59e40ad8c360d4c05685b6835f19f432c4099813219640cf84b5096209ac33381ae8133199433e8098835b02bc2b083ee83572c740c5834906960d345228a5113ea09a40d540ad8d4e1bba030c06116b62cdc0d680ad16962d7c1438b1d06920d347c48b5907db0bec1f640ad80c22cdc0d68b5f16b6104405682fb1f122d62056cb5f05122da45b180ad069218040b184b9084e12ac06d8ab906920d1c1968331129d12e61a4834d068e282c551825111b502b601a8405080e104c5b08b65016e02b2208c349035a2d7c0308b5b166e3e245ac82fb163a0d341f6c23913dd09ee13686830ca906b61198b36815b051406f4099835e12e4135406180c2026459b8349069609cc7878275002e15a41198349098e0d341108b5916d22d2c58e8b5f054208e41a4834d068e27bc4f8832313f902667c580610132083411880ad167a3dbc0fe8b17072a2d1a068c665036102b61178b350536089459c8b1d069a0d1c59f823906a227c204ccb6904622d22030c4db00c2083404c8b75041a018404c8b351efe2d0c01984bd082102667bf8b1d013202b45d380d1039e00cc20840d19f162ed2056cb1d015a16ac068827b039e06b213dc29d1f1608cc5c741ad9efe386c5ce8f7481a300cc1a4834b083e0a8c25e819f0cc2197c32086dd0b02156c13d80a51c5e03ea065c1cf033902b67bf80ad081e107c7c58ba8815b00cc05684bd01960a8c0cf86610c8206b409180d0835b0d241a580fb04e5032e25e8033173a032c7b840fb8012005c03e40cb86920d2c14b8b20815b0d2c1a380ad05ee2e747c58033163a0734599803b033a2c740c583490696196433086290c820154065812304e6002403e40ad86960d1c17b80331efe07342088b2d071e0e145cf8b9109ce3eaa04cc34906962d5413a8f7f16a203ec7c58b570aba10341328b1d069a0d1c26384df169a026421681cf0472260c50a88b10a0e09745184099898e137c5a684c1162600cc58e818b067a073c11c819d0cb2197433786650d8219ec3758b4f1c7a1424229854907de0fb4368826116320004056817b01323ca40d64e1b8832103c5d24b9d814a3eba5bacf8b16912c867bc8b8688230a8c208819e897b073c58e4411882202a470d420d86920d2c78741ab8356083425e46d18472097a26fc349069a3e62066cb1d034e07fa030c34906963c3c030839116a501860198b1d03aa3dfc5ba86d10cc21904030841f072203345d2406186920d2c0308f791691018626f8b2106920d2c1a680610442131c13a4b21872a2c8226fc033163a07543688f7f06920d2c26f8f791751137e58e84df06920d2c054840f04ea156c2b48b9c96eb00cc58e84df1efe0d241a5834d054609cc13a80a5002e156c263856904422d245ba8ba9081e1aa45cecb1d0316196436084bd07de14542298f8517393e261a4834d0a3a3e6258ecb1d1f1a3e227d7c0a906920d2c7bf827b0ad22ea27d6c2350a3a08827d5c5530a1119de28a86771c813ea633782129f4f134c26d8b669f133e2458e4fa58d16193a7d1c4bf0a513e8626385289f3f097412a8a149f133e7c7c48b2f07062c9a7cfcf89072637527b2c34b068e3d927cec34906960d347cdc27504e6130400881ca9f330184110407580ae01d27cbc349069a3e56292806d04413e360b8816306960d347c68e76873b14541ce4f9384ba09545094f9183ee22b27c7c8df115e094c4794f8d83f6040a7c5c34906963de2318c63103393e261a5834d175b13cc02681ca97072e0c7c48bb10b5e2eb27c4c5b30b622ed25c1cb83170a16b45c34f87801e072a7c2c51b1c793e0e02c86610c6a01da7c0c05b0a2a0e7a7bfc349069603042b9827a9efb146c29440fb82e2058c07d4f7b94c209444fc4f798ad209d252bc32114ad3dde02b807696d70514031807c8c6718cc32e4b1d963a0e4c5b54dff828a37fa4a4c5670b1524fe49f893d064625227bac02f1ee13dce273837a9ee3386c0cf4f6f86920d2c13980090cfd) (q (ReplayFast.packedGroup 6 0x2b1c1288a269c0339340514ae98a2e14a2385c5870e152a460748ea093ff27fc54849618a963f8a45ec8bd1f4a23a245ec96105b60b5445e49619e5a0ab2497c96104aa24ba50fcae904aa287a466c8cd1c02234a4ffc25513fd40862bd857d12052236446832d065e220a446c88d0656232a7f8c73d04a61c8a7bdc2511409380612988a895b32b644534ae39ef6097412a89f095b3231c12988be947728941288ac4946f22ec1298912942f051407e4907870a375a459ca17120e22ca50bca1704aa094456c4a17942e097451b490791c6094c483490591fa3fc4482490d921a28ec1288ae295c338048108ae104a228e2810c25d20493806811890a943b408450e8ae704a228fa50ece01143940868108910a04b095450c5023916a094c47250219c0223a2627c00b003201f2625cc4b01362fec11c8bf09897312c11c8c4ea03f304404d8c5aa03b39140af82c68ba700142e94f1b84ce3c6a80dc61515c940666ca83831b49405e1d783b719013ede307860d01723eda6d8c61b06a5319e63383b11b6140562b48276955301247ff403d807a00ec6a04945928a2aa2809c39107263072808c33115d536fe6df8395183137366418dcd186137ae61883951bd5403e27583749ac70a1c6b74aa995d225841948aa8978f363c65b828f1ac509c60268bc6837706ec1384f3b9fb23cea4abc31f06560cb44ab500395f221d222acddb1bce11546f45001a002113c8014af9889e2182529c48308f62be2523c591148d1c2e196870a92eb0cac196897692a71aec32444ad82f20cac2568fee928b254c4a2832114a5254e195831f12a524e64ba825306560cb449c497586560cb44ba500b8c1e181430685ff20153ffe30786050c1a17fc7ff500d8a3e0ea2805c20904060ba47ff500980be01740ba5007808e0de2802c2671e11400e2258ad2a0032b6c2288acc9fff39f40e54ffd8a760f8a7fdc27905913fe6215842f0ace161a7fbc39517793fd62bd857912853fa62eb847b02163fa27efc4891fbd3fce30481bb1c4a03d45e38573089133965f781e519c9138e271850c9fe314e429d86091b1203ac7ec84470a6e004c1bc4fef82f20cac1a94fed832606440ff43f787ee15d27f5c1e517e13fa60948eaf9d5e39ca078c2c5058603c40e34fc789023f1a7f3c193032e0b0a7f2ce2d1c3d3c6e70d832902123c6a7f1c4e30a1116de30a85790b6d3f860c38f3e9fbf0fd46634fdd9fb213427edc445088203cc1bc4fd986ca0d842204573832e0d942b984d097c32f840974fd7854234aa7eac28f19f1345e1c28d169b130fcc7334baf975e3622639c44f06da01cc6394fd385ea2bba35ec54d1c2d0e1e37d86fd0dd21af42db85b5070e3b3a7e8c57d0af6275a582cb050afa29ba7e7c10d1f9b3be471e4fcb811210e607184389f93175c0858fc78bd63f1675781289f873efc5198fc18afe0ab27dfc57b0af227d22fbc6e90dc215ec2fb443986da165421c4fb983ce073c5fa4f0783e607640f28ce899f72e14783820299eb18542bc8fb88c7318e40514c9b802e004404a4c99828e2e9a5f0c1f303ca2f825cecb9d17c3326467d8d2c974f2e9c6928c9b051e33d2097c12f17c117de2f485f70b6d33ee14782a319f53ef61468c069f770574236443988720efa66bccc30706335a64fc167059132665ce8c9e973f2e7c64c4f47978e2e126eacdd51e8d348e5ed83951a453ee623e85f09f6f02f40ba4e219c421a826e6c3851b993ed607a82c681a3034432c4a0b89c2282a5acc67916b13c760bc832f0de5236e01580750c6606720abc10b1e0a3c72097c19911b62f3c1458c08825b04b40ab812e9f630a8c7d84fb38dea17a27d8c41f09693ebe2118dfe9f4b233416888be9f1b01240e44f899f12304c0ed8be69f1307cc0ec8d369ef3268c16689989ee307bc0eb8bd09933346464c828f19e53dbe2428b5e9a3f347c1c5839317b5347e5ee838f1a3d3da608f831a9ebb01340e34f5597a2076c5ef4ce797ba07646734be191b62f82689cd1317b53d1e6778c3a9e7b30a41c18c409e73099c6664f298bfe18242e84f218c2a15ec2db4e0f857605d2624cc4901362f6a159c2b301c63e92376c6bd0dd906c670781b09ddb3bb41c9838117b13c1e02683789de3061470b4eed97ba0e1468a4d13870a344a769cc9101363102759c391187939ee2c985b89a97352c0ec8c408e1715ec16d8d8e8187043c061405383261c2a012c02500a506be2b081ae9ca73d6c7764b1f8a823d52138c4cd04e1049e02b8126806300c458f4bd389c62f4a25ac4db0969390e015819c8cc700b43314e3d81123bc2086c10d1da506960c881a4929310844a44e2f8c4a39120ddc0f103752ae60748ab89c370ca47a347dd83021f72703c1851c911bae0c686ea9be310947b44dd189b6107425a4d899e7a078c0f88bde9b0700dc690c14701bd337605880de86bb05fc1ae4ccd8b260ac2665c2151631331e08a846c996705f47214cad89861422641c38f06fe30925e9c51709a12f1e27583789787011c0ba4aed9c0e23c41ec8aec87b72f0c48583db11e12f0e1ef83dd15f506ee0dd82c6975f07bc79e4b919722028404f8bbc972330c404d8c82970b2e141c78b90974f2e9c14582a31b052e9e666828d19592e7e5cf828d0516331a5cfccab054635f25cecb9d1b12) (ReplayFast.packedGroup 6 0x1342292c06d0a492e3e0268de496a306142544a718a021342533ce050395097e3128ec304bd098e6ec83951a2d097e29e862519a615641f0835f1cb208bc131825f030e126c1a388c906ba08cc11482451c2205a40478de516a20bcc1728b8f0392180c72e8efb1ede383c6f082ad14ce11446ea4a6794ce29c453e4de19bc207947764e0f9572264c448899d131e245c1568073142f120c0bb8a1696a329cc5a84de589e60de26f0cdd903ce3ef26eccbdf07062f626dcc5a3088d367e25f850e9b2729cc13a4d6183920af43084c73918640844804a7782123b947808f5694e315ec7fa8a77118631cc5384c91980a0e045ff4b599c1e127257ac5791f812bce0858f568ad715bc2b586108ce3167c308856f0891135657a8a670af62bca131c3470c4a126c29e8ce906be161c2c585bd16be184424285191192179a12fce59046e15241a78cd3045e08cc354825f1922079c26a803316b1097e312823719a614f42ac83e11cb208bc6c486a9046615241a7825f1bca152411b825f0452358437586710cf23b4c13146a98d5234b26c4c667016634de0458e108d530e44695425f8d52079c32e867b04bd343634184e7200e013424e4b5996b2097a67dc4e9039133a62b285630c21334e2a98104999b08a41224c8b8b32165c2684c879562096c46c4c1785da1c1a5ebc59b0b912f461f0853b0c4615621d0c3a1079d2e0600c83aa967b2e041da8b3c887b10f4025837a9783166c223488f911e261c450825113752ee67d28f7a969f0dd48078ae389de1842553caa70a212ae67e88ab895bf0b444664ad99cc60532483c907187925fe5718ad8911f25fc12e8253111d25fe4bf8255112d2b2e58982490a8e403a55dc61f09552ae615689d50afe27b231fc9bd114609744f44633864e0cb4551458f8c663dda064c58f157100be017819f0c7e0322553c1ff09d2142254dc4c10a112a3e225885894c713048034a3d86f6011c35943a58a420e92515cfe51c4928362fd86030b910b2607482c886fb0df45984a03830a27de30f8e1692ef18742ac495f923a26fc19489a692ab14d476749378bba3f7a487c59f1b11169e2d38fb4921b13cc7ae4909892a298a169c499169d09ee0c7827a83eb07d41698909158d0b4e16982df1535242616b8a8889c7152c271490599160ec46f048fb8a3e0e9247ccccf0832101c66944ed875e31e220ac24b04b228c21cec4ed038907d64e689b305aa26820f6c395070a37620f5c05b073907a620484151bf107867838fb91ea907764c189b504a6274a0eac4d71a5907460ee81d117be2f440ef8bd483a307540f581d117e907560ea8c1283bb07840fa81dd03d233a20f0c1ed19be078468241ed83da074c69b41d583aa2f9a46bc8d7183a2f5c0ea8be891af235c68681e119c1235e0e981ed1a792346227845110a5009601d80248ddb303c1ca8d9e8d7b1af460e838d182d1af61ca838f1b710ff605d83fc8c1b164c1574575977e0e1463a4539818210b21ccc21502260cdc18c43059f8a17b2138c0b70ae906ee0dd8323065e25520ddc97706422aea09cc139030a17fc35e8ae88273145c2ff8ec30272182467d85390a76152c2a68271060a0ba436b8fe704ca15cc486852b2036402c46b8a8f0a6e15a413781bb13ee15ec1cc809f01422f021ccc57b1eb22b2c55385d9064e0e647d9452b83460822182c27119f617fc7618139121a0c144fb82d114050c1629d85ff1d8614ac80d90232016235c4fb8a030a6e15ec2c986ed159612643068305154d183629d85ff1d862b2c56183d50a9a18344af81771d6a0cc40398a3d02ae321c1148adf023e3992376c5ff1d8627dc46b853b0a5609440bd8f611456288c34f8499070e3d7c49b860d14190e1e1968bb91fdd09c667d854d0a7614e428b85ff1d861824576890d070e0ba455c86d71fe609c459988e5118a0b6c7ac8d9312120db447d4387921a33ec29d8aed0bfe3b0c29588bd2016243c47c88e5116a231447888d10af60cb42c986ed070e33d4482460d82fa152c302833702263cd4112860d041124362ff8ec312190ef672688f48733181429586930d6a38641de839915bd24e63428b6887330e6408e8470925f36247ee4305864e1764182470182ce05bc0378e0c8d37287c49c8331125d0c161a0859305a2099c380868f0d36056666681590609287e796825d143d33ee2ff8ec315c1318e2438e6c98b30c9c5504bb989063882376c36d089e1bb405f4ae59772316404d8c0e947b01cc1ea8c6293ff06540c8823492c323ac19888be8db7099c36d86951c351bb63768ece8367010c0d948d795ca094451e4885910a221c19488d6919b27fc4664139827214ec29c89610a9a08c467d5025864a0c9c4b250238e72207c12887b4a0371cec3db8251104127de52f825113ed402e30d901a951f020c0408a2a94072a3c1288a029fd30cc47f44dbfa02636fa75acac309062b9250bc6151d792216191832f110904e64b085ff1d861eec5708eb500f201ec2ff8a17027206447064a17830a285c73f4fa59f3e2b441288a309ef7238447f825311612aa653282d11529183617485391552080a09cc17d00f6183c306900b040600540738045027203f2796ca1f04a2290251bca3711d53ad64b082310ba6402a4ffc9ff04ba3dea554c60f0c1a2aa475a81ca9c9b)))) (q (q (ReplayFast.packedGroup 6 0x2e2e478825715852de6240896696df368469282911b751bc637889ca96c738647168e9896a72d4c14f81ae96a72d4c650828919252d4e14382a119f92d1672c83e8962b0f0433345138a26284c12688de880315ac2004a07940e2262568c6231cd92b1619b8eaa9437286c4f1491b85ca3a4248cc91b12563f9448c4a759bda107c6644a6188ba179a51dc3b707622e6250dc89f04aa2612508c5170a321842503c9b304a226024f7c7810e2209443ba494f9322224412889788de315242c7825d1131096612c8a610de2231a49fccd9193a0a34658425984b222fc12d899084b3096412e8890927b17f472248ff84b22382475c54109a2147470848e79e16403447348e984b2095c479458f91be163c4d940c18182387a473c0b304890e9604683a4916f0ce473845af9a5216bc69546f184ae266231fc63f0de2096c12c88e88de3244412b8ae68dab23fc4e9825715a11b4612d825d13691ac64c4825511451ab651d88f2882b105450a824f15a116b630e8536897712ec126824b11c112ee50a8257116112d625a81e7039e350a25acd1d03b6338a19ec4c7067912be25784bb0969163e12d8ac48a27095c12588ae8977093412588e6896b22dc12b8a1a88eb34d411c8d5088b734142d68d06884314f409c43c38bfa18242ac43a587461aca16bc2d714850e7e0c18e78867b08643824301864e099c7888f431e110bfe1748bac85a7148422f83aa850b149435783a68477019c1e183a68427117c1d24211839239dc0228e10841f0f041bc41eb851a0a7c1518ca8835f06bc145829d1ae906be65f8285196906ae0b7816101ba03f20d0c59d182d055e1778f4e824f0cc42bd85f0824b0424194812a813311ec0ab40778c423b9203ad0131ba9010602088a504ba26fa020c25904b623aa01fc93f12ae40944a7403186522932014c03f16a600c4038802902c605ac1178b8b029601040928b791f163dfc5d8842d199e0a844a14041805208bc5c5822516de0bec01f8b53006201c41a4816302d62e2c0a5893c807f00a41128b6f163a0d241a68347045e08345c58b7905f608e44f78a07065a2842018c02904622d12014c029006208cc5a24031805208a45b78b630de22de40198b1d06920d1c018828b06762d4c09181471756032c1db858e806300a41148b6f16c600cc26d81a10cc218d40188bab076e3ddc091901a80632d8c014822916de136c01981a10cba19ec33086ad0c6a1964358866f00ae1bc45bc8b1d031609ac5a980a70c52010c020803f172601dc28a86630762390437581eb00620e7c03a8f77060208ec1ec83bf1df211d203bc26b16a6029c1148b6f00ae0c7458a8b1d067a2e5c28d85290a92073c11c86d104c2084404c820f02f6027c28982ab05fe18b45d082d30d3e0f043798a74805306ac5b186f116f200cc26d8349069a2e2c14284b5024e068433086350d5a06bc5b78f950a3a08845cb800700aa005c33183b1080a00a403b8b530246037a0d7c2850342196433e866f00ae0bec10981af1c8212ec5d28b9704da159c210845b014a100225acb630de22de45c581ab0066136c5a28f6704562dbc17d81af174a159c212858a824f2eac5b186f116f20a140d5803309b6181c0b583b7034237946e88661174a2d4c31a8df1024e11bc7cb8b6e835706ac5d843ed8aa614a20d5cb630de22de41468b1d06920d347b381ab168a08ac5b7823307da2e2a0d5c349068e06ac20d8bab096a3db45c544b5835610345d280b7080a1bc45bc803306920d3436a86590cc219bc31a84b516de3e5428e8221172e001c02a83b101be048c03b44b59c0a2c720d5c6f116f20a3401984db20462e2c36a84b50cb20ec41db8b9717563e5c5b782fb035606bc2118ba4a0470d241a384b5076e3db45d546f19efe2e947c58bb106920d2c78786f116a5406e1a483470675403e2638400a0171304287437d86fa33a2779c49f1de53d760bf8f5ca00f2c740ec8b1a9feb18941ac4ff38982162a7f2c32702b12c162ce85d089ab135457a8b049fbf14142684fdd8c0611220eac4d303a93f4620384171911142e29484bf0a153f2e261850a9f8b13142854fc1899614a27dec4c90a513ee625f85089f6b0d34311853d0c210a9e16d832d0af60a9a7d9c59d05893e9677e814a927b0a1c092893c805300a409280769ef714d47e545f78c4a144225bc61905b61bcc35185f70d4112ce6eb840d1ba512c61f1825f07c906c602b80d181a212cc25881b1042103460ce80d10cb212dc337821081a303440ce415985a2099c2ec86150af605647d9414f8672053a0acc6870d260562771c2671c36031c49cc9390d2d11d623a8ee29eeb057c72245838b0613427b7c34d0a8a184229bc5370ab13d7e27383748233047408c4f5d867229527acc4c70b153d560758eac829b04540be814c9e0b3c142f54f2d8bd63c1e76b8db08b6f1bec37485b69e03047c2f283169dcb0bcc1ac4edf8b7a1842769c185150d046608c80209d9f3b7c1a94b8197021342765c3cd00ce3ad628d83aa8bc3047c76545dd8bba17842684e6f80d60eaa732c4e50b3e1342726c0a51ee92f5e30e8bd69c43108c73044a78c46129a70cc59b1ccd2dae01a8b6a9c1f0c9c45d4e0585f608e47374de5881612d2065c4db0195378630f8e7e9bb33e842c34d17869616743084cd38a4e) (q (ReplayFast.packedGroup 6 0xf241b08eed09b610d41b18dc70552063c0ff8d95033a1de2154c3611baa37342618faa831f0d84776819f172a0d946e983c9086a37546e684cd003e130c2e285c71bae15740c7828d053e35ec6d6827704f20bac185850d0a9e345a0cfc3611baa3734261819f03f6094e2a9850c833f0d8477684db086a02146ea8dcd06c6094c1c281e51b8e36540cf819d852e0a6413f82911986375c6bd8dad16920c2417c819d1ab1094e1b08eed09b610d41b18c2d1822078c1298297053209fc1488bcb187a324460c8b4906120be45fd819d96b60672129c3611dda078c26d8435010a37546e6819f89861de43e1819f036a197c3cf86911f5606263bc85ab0a0e0b8412987da810b0d846ea801509860d9415485811dda021461281890392072c0fd8dbb01c2304416682d50f9e0ab41b68e190fa506261b084cd0552007c13b85811dda021464884db086a37546e684c30c5a062414684b31879160626682a9003e09dc1b08dd5001a19fc27081fd0c5902161b28361070a374c26682a9003e09dc6bd8561004e37546e68c8309860794042862d031e0a346eb84b38b8a3eaa0c7c4db06c237546e683650aa6067c656865f0b56171436e84b2810b079426d836506c20e146e984cd0552007c13b8d7b015e063c0138015098607240e581fb1b7603846ca82cd05aa0ab43e78553033e1f6c32c8e190a5a021421c87d2896712cc2c08dd683130d9461c80af0ac20d8c6168361184a062426483c917e2067c02186590c52199433e805b00b2282c1368bfb177a08dc17c8f988c5b0d8431683851af636541558d408c5b0d846488c1105562fc2270c015098611ae0fc81c8886b009c0198bdc881f003433f43c999ce073c7f5439984aa1d0a1cbc6030bf617321a0c0e905da3a820d9c4e1036507ae66c840f1bed0226044882a821b051c21640a3886a115a044c82101121d64051848b021a205a051c0890eb22b447de40898e4a0d941b188211f7a059440a81eb0bc21fec07087a701122044241817700e60f5409286430c921ad431e8955070a028a0f5c81d1022120c07087a707361b7c36786bb1c7a0f54392416586c20d8c29d83e1079105661a08876821b0d9c40840e1821a03840ac8165072e07ac78f87d683d707ac78f88c906720d74310839902ae1e6a1ccc8751fca055c3bf41eb802a0aa426181cd0392003433f835d0c420e620d7c1eb035d0e5e0b282a9002a130c1cb81c90e96003433f8b1707333f2c0f0439785de0d7c3b541659eba097c3b5415981c204340ac88b71e3e0b943f84159899a007c3a988c904f20e62070c10d02ca23241cb8dbb01c2020c42887ff162e05643e78fe510990386464839708e603840acc17708e6133400f8b1704f205641cc87f50fee1f0c3f286150af617641948f0500e61faa1ccc18305ca03a449e82c482b3007c1b18365020e042c08488050fca11c417280e91e2903866dd815911920054261836306ca0aa407081070216042440284710bf618147618ea7039233320acc36106ca125c24c855b10890386464817707322c5c31680e101c61a643878b1708d60ca443a81590fad1a661b083650886200a316c4cd0b0e0d0c316815b0c861a3434c8719101a1f1c1988e5b025220040628e8a8e331c643f1887f05a23ce238cc6ff1c36099c15686151ba10e661a188c902ee194c07080e30e1e2c5c1cc87d310063f94432470f99c6219a235cb1701c6038472c831d07321f4c401815910c90e661b0836508850e5e39d8e59063a0d7c165825f0e7e189c6dd872d06ba232438787210e321d1c1cb87310afe3b8c172871c872f12143948ea50e6d0596086816516be1cea0b2c10d02ca3d747de4165821a006c006807d07321e0c7de88c90a7a097c0b2831d072e1daa0b2c6250a7a23241a684cd002a13242618a551fea05740b0816508d612742f38d60872f201c6dd884900e605dc1b18877090604942ec8c7f0c860e6c3498869072e11aa3c1cfbd04be20ea1cccecd1f790d063b5847b10d10436086853d1f7904366dd88150e4a133400f800d06c60d947de8811104204343fd85e1103a0e6c1a0878300e61d640c08399066e044c10a8ac50c060c4c12282351f2219fc76d8276868336ec40a8fbd104204343fd83411022006c0068de500f91e0e1b0836318da0e0463e434190220d941b185e1103a0e6c39283d50f061fa41a08c788fd3006c0068ad100f91e0e03880730eb20604789410d821a20aa1a0c36106c631b42a983831901043608688210e4a36ec40a88111f7a006c00683630bb22b443ac807d02ee01cc2418329024a31fc321839b0d260e5c235881c821b20843928811105604340bb8de50eb1043623983411b7620541ea808309320d841b183650bb237943ac807302120ca453b81250416190c32486930d9618b431e810d01c2028c40e8397048a11c430184491032038c3f481b500a21e0a6f2c48b06ce205a092c0730249031e063857f1f8d305e2438c169ba30ca47274dbb8a8e0d841b18093079d350e266858a9a53166c7ec4d259bea10346fd4ce386c20d942ad4cb586ca114422588751c322182649c53b0791305e08a846a9763024c7014bab876220c25d2c2e706b12e86173859d058a057c7234b9985da39e25cbc17d1e6d295e197803e92af00fc4ab8a569727060c31282e51c89) (ReplayFast.packedGroup 6 0x1614152840715ea0e62270c369054e112c25ac07701120cb43e843af889621521b4c48b0ee61d741538369089e1dba1b4c07701120cb43a840ff81fe113c1b4435386a6114c247436999c600544338733075e20d40c4c07306c20e0462f40ff99c600541b1818901fe21941b48853090a20d4433885f075e103c422839b18c201cc399440f9b7605943d7873304aa218a1d7c3310fa50da60918369045a0cac3e9439986c60d941d88dde854b0d947e8418b881e0a7421a40ff81fe062400a818b01c202240c380770f7e29541cc887a81ff0624671801501fe0a941d883af090a20fc4208839096a15dc21387cd00ee06140448b9909871fac259c2cd096512d62428365085a03141168839021621042eb847302f2186418243af82460da45d580fe86d3007c0068365080a106420380df197506266718861031200541a9435986c20d8c1b28d110866346a1a9c36306ca21a42f08807107621dc19482a781fe0ec4152c36106ca317c2198c6483170cbc19587e282b712540ad86510db21b34051418988a61b1207fc36106c60d946d584331b5d01661cd86de802b338c1d78359099a007c00a818910a6016442c858b031609dc17680fe8317103c21a82a30c5105062f0880080b3234400ac4cd00b216ac00a812b8b0e3a2a00ac059028e00542278764802b0ebc00f842700b2133400a84c302560d3c0708e3f039609dc0a082ef031618a467e8d31039e1e2a0c5c3af00b215ec22788668283133400f827706c205042d8855c8283133400f82771ade18a416887ec8257031418e847301120b6c30d817906a61a8c35286850c960a9c26b818b10dd01661d7831d08e60d8c1b28059059604ac06281470282022415282ed0ede0da4352864b1d2e135c40585e110d90da678e887e854b051c0a08089018a0b2c18e8473099a00542618a93096a0bd40e483690f161d9428a86470d0a1384152451586c60d9474b84d71006178442f4369802a130c0e4843506d23c24270877c86d3005426181c901120c74239868d0c960da426b874b09c307940e78be489af05e40858128896b21943b787f502f23c24343869f1ec221fa0a0c4cd002a130c1a782ef05ca0bcc070879703922a4c3fa88650f7e10d40d481e517c904ae02c82cb099a3a2c2c381411d3204ac17983698112062c42f886f0fde3c24343869f1e3a21a42458768825701647458577099a161c0a08e990b8a0b2c18e801509860bcc17a808903920da4259886702563c22259c47306121bec37f868b0d4e3c2478e886109161d921b4c4730fee0c243f886ff09161a9c78e8752825711cc1b1868d0d12192c370830910ee122c4208773021605e409583b1096a1e6a184c5d70c3217aa0c5c36306ca1784244833a82833a2c2668587003e062a02cc3af06b2133400f836306ca0504259827704f2178402c88650b3a0c245cc8185091d0c262138f4d091d0166266801f04f20c2417c836106d209b41c084d709c2145402c8c57052e310a28ac36106c6330414b8d9089c3353c14b8ca489af0d847764369899a007c13c830905f20d8c1b284d706d210cc6ef8c891a4e01646af436986c20d8c6e58c771a32356c02cc059076200ac26d85150b020da226bc36106c60e0426b84d90532364462b84e11a9d16067d486aa89af0d841b18d1119da311c26b84e18cc61aac3378e4089670ebc1b083650b02138421a84270c520a64259462986c20d946c284331af916061d788651d321fb41b08b1701120b342aec3811ac905061d784cd028e05042458e8b0b0e157427088608abb133400f8b9904ed13861b08365081e10d414b84b39aca10cc6b4443586c20d9467b843319e5103e1b08365195e10cc65543af86b20ebc2078ce30fa5103e266801f081e09dc22782ad0fae0bb42ce8f4c881f0d841b18365089e0e046bb8cf31af2314c6be84db0aba1b8c33140ff81d203fc0c28856875f133400f826d0b0e0ebc13b82ed02010ebe266836306ca161c69487d3081e10cc62a83af1afd103e1b083631aee314c1d7c3b10f990d66202801f001a0d941ac8d2111f10d662028d4282db05b4308426d884e0622057c0af05f609b43408e4085c3044c189412d825a05dc70042a989b62cd213ec0db0855094e14f829d19b108b603b80888447295c4ab41b3962e0222021c043120906c66f08586833f13340cec5871e96162a0c7cd6b051a369a0c5c2ed04ed062600f800d1a41021601581b080b7006c006807c80870ebc1db8c7c80070d846e68dd50aa6000c1c283611baa32b40c784c30a1a07f46ca8043045e36b2021c31d06a2022431083588007063c04283611baa3094001802d177a103c0e681fd03f230445f881b30cd619a43488673008632b40ce822d0312324413e8c1880870d846ea85531b99000e1b08dd51b9a130c00181cd04a5000e1b08c25031e37541b2800303f2138474d84df1b761e2c1b6878880070d840c780851baa37342a98361184a2fc40d986690ce619ac348866d0086062c1b18c2d06ca30e46ea84c30a1a32b40fe8c110312067464880af04fa000c60c805b04462fea0cec363185a133400f827704f2167417c82c71c82057c5fd8e47042a1eea0c4c4cd003e1f0c0c4859d05861e7c13c82151ca9063e04283611dda10d40cf83c9031e0e145f881b30cca1964065418f833e))) (q (ReplayFast.packedGroup 6 0x5a437c405b81c6193a00fc5b719e9006e3048448802b0cd4170400d86523a52001c00319c600541b2801b01fe37843b5800d085210ac2bb80c50fae21dc198801f02b221a402d864b0dfa0c240d9405b821604a40bb873a803f005407f8de100b621cc006887700361dac3eb833106ca10ac06284290aee133400f83630bc211a440382791d321fc41338e1b0d2e1a145b482cb059e39ac283879080b7005407f8de110ee1f5c070801b0ed6022424b84cd003e0d8c1b283b90c2e016c2f08469100e09e42ea8e990fe2165436d405b802a03fc6f0800d10ee185c1dc801b0ed61f5c1988365085215dc0708089092e0564434810b0bae39a437e86f50d3a028c32b400d801a006c00f801501fe378402d885681ff0054266836501fe062c04440ff8b0e10a2044c08910a621841b28015085213340d8408980361d9400a84cd06c60d94202886116be061425580891576184c2fd817910ca11a4433858510be0cbc240857903d23f2202dc0df002a0d94668401b80b600547a488610896006c00a8f4910ad016e00d84350316006e00a836504f90056671801b15f2005402d8149045a03fa0b2c2f502b7141c102401b802a006c0b2815a8037006c006818882b7338c270815a82cb338c0ad844b1f7a188c0b2801500e2006c006807d0246052409f848b182e3afc52a83af07aa1cc41e880890736020c1b6817b07760e4c31c418b889e2a3a0c4c48b00f9016e02d801482b7218400a836500b60514245819f11f2214a057c561015d04960be8e85029503fe1b08140802b03fc0928015107505061c083931829005607f812519c621842028015045e0a9c0a0876b0a2a08b20a0c0ff024a338c4308015045e048c1a94125802a122c092815b19c605043b28867106a022419781890e65056e0928015001a338c0c5867f10ca280c17a840f02020f9413685070b9d049600a822f090a00541b48125054e050404481791082121441c85d7030a10c4239800d0cfe1f341528359060a15dc2138b9902b6130a182c4731082121441c85d702f218640858365085a031418243598f9a2104266870b107d0a9630c82cb05ea20fc2bd8f2c82830614006862706b60bbc33f412586d2049442083310f9904961b48185099214a40b2835914aa12d4044832f10a103fe092839901fe0a9421b8831054e048c1b1836510b612441948140886f08bc00a42a587320054117836881ff0e6400a843706d20e6422684cd01fe1d0c41f80730b0a0a9207fc123002a007c006867f01be03fa21bc4cd003e0d946c184d68733338c1cc4125996a215a07fc2f50201005607f812508620054132836306ca400c65a88571d321fc43eb8267100e1784247817d01b62b1219fc1cf17d5038619f834501c21eda219c36d12a90ee6296852f109236ec3db412581fe0054092815b84ca113c23984e1091612143ae883f1072210474c8a030fd60f4439480e30686175c0858177077220bc6dd81650f5620f429780810c2e056a1dcc17701c60d0c2eb810b092e020c1b689090ca61bf435f8955077e1eac2fa80e1065e17b2092c0ff024a3ef41acc18509920d841b181650c46385c396844b06da1cc4242873707360e441f68dc8824b03fc092835908960ee41eac84309161d821dcc1651f790d6607f84c906c201cc1ee8359086631bc1c883ed18e90d661b08365070231c2092c0ff08e60d8c1b283590bc2121460b83b900e605dc041849706c20d94225836d1002216c6388b410212049421b8ec08773112c3b1435987aa03fc0c28015096a0da41d7839b06b20ee425944d78b1623e2259c36106c6112c1b68763028e330414587d087730ee41b08363080a113c1b684b31b8a3d141c885531b910ebe3b4848b075d12d61ea836100e6135c1cd836d096a31bc1c8855318e9135e1b0836306ca31b42198c7a896b12d443540ff99c603fa25ac25504ba03843d944b390b2122c3b740ff81fe0e6642983671069062e4338615063a11cc24584850eca20d442f85d702161ccc0bb80731e0a15ec3e940ff81fe219c18e847310c2122c2428765106a217c207810b108a0e6c36f86d30c9a3d5c39940ff90ce062c07f8765002a099441a8865099a0d8c3e98587066215ec62283b11b65062e07f8765002a11cc03b808910ce09943e9818b1d321fb20c5c619065e0d8c1b28267059a200c78e85e10d4a1a8442f864b0dc2175c26b828f0bd504ae2f0848e81ff122c4304015899a005467180ff03161d941cc812b07320d9425980db085912ce43384270aee1f4c244885f02fa01dc5cc80890fda0cb42594399873210d4433807701120cb43e9443591a221921ccc85310ce13341b2839910ca16142bc84071b790e6603b8089106a214c1cc8861182e217c1cd88451b76059438a439986c60d942038dae8317005407f83691076005407f836906c60d94153818b080a1134246887510ee178403b8399100d062e00a80ff06d20a9c3b585150316216c25a88588317005407f83690ed61334095801501fe0da4153876b03161f8c06d817d00ee052c044811306461f1a0c5c4cd003e062c13b80db02fa2e620c5c43503160a7c2138628845b21d443b87d7065a08b228ac4cd0b56215c095c0db02550e66191808886d30da41cc844b10b50e66227836907321386225883087330da426684e110b2) (q (ReplayFast.packedGroup 6 0x4c262800b018a037c0c28c4f06f212ac239848508460674040855b003220cc416875b106e0db429a810b02ee0efc4a98128803300540408013098a0de40628019046e025403b831d0322064c1cd884f0ebe211c1a98177025a3fa4028884b02ca1e1a1cdc077063a00543098e3d1f9e1adc32286cd0dc20e6c579877087370e6c03b831d032e06542eb805908b239cc3aa81070eda0d2418d8e13072d184e0cb81910ece2174039836d18a6311c1468c76833b0054393870d0e561d1439a8fcd00b10626309862303121c9c1b38e390e5d062603b819d06720644265819303121f24314862d07da080a316c077032e064464c8a848c53005412687808c2701dc19c82008beb10ac07e45f380962f0a2f8c25d113917be49c8f108bdb343c1478cf08bd70244010423d863605d411e8eb8818f1764063458983fa22b22b3c4250ace17142c445e9898a143a2eecd45071e2fc2186c30d067516de30485ff0b9516b621183fe8b2b1214255815f1e49163e27481930b8216ec6748523081d13ae2758ae28007000c2d64583800623aa2c0c0031e190cf6001833c8ac3000c7ef455d8006160a2a0c0030bb914fe0018e648233000c08c453780063e92297c0030a6d14b60018efc8a2b000c64544e180063b4226bc00314e113460018cd2899b000c31d44c980061c02261c00317a512f60018e52896b000c58f44b380063b72257c0031e4d1226001854088f7000c799445780061ae2224c0030e0510de001870480a7000c02944358006392a076c00301d910ae0018e0c81df000c077402180060082207c00309a10a161978f1d1dae0a9a059c0b3050a23ec69b44038ade117420143eb800616ec291858283bf2c745b381df16b90f56302855882db05ac0b64309865e0c2202cc47700b1088e1a7822287770c745a9437d963a0df2065c03301950ebe3108ba4874b12f480341d589b607521cfc2e5073d0e6624d8fb4870f14fc1d24369800608dc00a8e9c866b18641c3418d831a19da182c31f20490b862838fd284030054170825104010b867f8801484030954411418984a200520adc6231de101de100815b0322064c0ff8077002a09443a2407780ee06241708335065a0c1219ac189002a0e6419a836904ce0944174871a86d30b8400a82510e3d0cd600a82510e2d062630c82cb13fe01c41dd83af02f20cd41b487d503121f147a087ca86d30e640c88195002a064c1b4828d19d608e467043699e3a1a843708619070e0da42f443af87760bd43a78015099e064c0ca8587075e1db21ddc32d065e1d3a1dcc6231c710da60cb81950baa176418a87fc8403056c1b4820105ea0ee2100c201077301dc3e48829002a133c0c98195104e161c1d7c57b1a7e08e46aa4399802a065c0c981951a9a08e4697420189960804283852886d301dc4148369075e1fe21b4c9ff05c2313a0adc07702b60da441487f907320ebe19387c8873301dc3c0819103260e6467081e517d10e6600a8191032a08e40e78cea86d300541258077002a08dc4f74363822a122474f415b82b61e6400a8077049620a20adc197032a0c4c089807702b60d8c3ab832d0e9d0d960168f7686c701dc0cb81950626044c0ad8363065e0054126872286c71e04197874882b701dc00a815b06c606a41b2415b82b600543f3824b0ef50d8e0c9819119c2065c697815b00ee0d941b182cf051a34cc69f82f70b8a235a1b2c197032a0c4c08981890f021e343a4861902f20cd21b1c197032a0c4c089874f0006064c0ca81970626044c0b483150c0a062403b8015099e132c26283631a76092c40d880f0a52123c5c08d390736204c1f086b286c70624241847b106d056e0cb8193032a0c541898603193d01de0ab836302b606440c980771f8a0782063c109018d0d8e0ad80150e2209543c94361832e064c48d415b8c4a0d740ad435b81d62f021acc191032607821a9c72b00e61d7a0cec4cf03390c163e487e106461f120d0c1e104061e1200ac015032606547198fc0802b00543d28191032a0c143a6817903421f0430c832f046a0cd403887b10f5206247a087a2866b06440ca823500e202620d0c3050f821d3400a879d067606840c487b0860b0c143da833508e62b4219ac2e10f461f043ce8713002a1e9430c817b066a1a843708ef4834300543d28179066a1a8437086a50d3a192c351868b06a60cbc0c9810b08f6175c1848e730252115c3de828f07d6068470c87a11e121eb21a9c0150f4a064c16d82cd0f7a06843d0430988f60c2219ac0150f4a0cb40cb81930de60b2c1668e910f410b860cb8195066e0b82182c7b9002a1e9412e871283a70b0c16085fd1ee900560cb8193002a246c3d04015962e00520e8cfc503a100563de80150f461e747f287c0802b065c0ca801506660c4c18a815d0bf60d6c3e083050e9a1e7419884cf0322064c03b82ef0b0e1dd469f8d0f03a6307a182c79d0af60bcc3de4189823e0622153c5f10be617ba152c3330bce12142c5427d80c638c2136c54d0aaa33a2116c59909e907ae66788f903d508166e681e987260e2c1c08c2283670cb44b4419f8006177c2f18a7083170ca45324189832e06542f2831a82b7313c4ff4159895e223a0a4c149065a0cac4b7414994fa0cbc4a140ff8daa1b4447f889a81c3163c47486f081470bc40ad40899d92) (ReplayFast.packedGroup 6 0x18a20b5c11502d51b0e60881e51a0505ae0b5816d02261b0a389c1a7038a11ae58e846a88df13ac35540ed82d611ba037c16700de03b218ac319022e10e418a45858bd21612388c483124918b63168db9081d1c3e2d184f4821b123c086848c8ddb14540cf42d9869205d211ec2d9047902ee376838f071a304a058c0b1017610b2386c4c10b091c2e1c7838b17f51b361c586cc85af18742e4860b05ad0b7e00781c285af18742e48bd70c0616ea11ec23d055a0b7c16b4403880610b2097c27b072604ba382c4a109ad1c0e7ed816f0d651c0634082c48dff060c71746d78d021b5a37ec08b08ad1be621d83588deb26ac2ec89e68de311ec18d46ef8832336a371c063079d1b7e2f4856b08591b7611f81fe8db718242ff85cc8bc7177c2f185608183030471246d989ce36e234cc34906b20efc34c46d58c1605c422346d38bbe0c6a368c3930716303a367cd9d071e3042366c37f1a291b2628a85c8875b0eb463f46c58bca3da2361c63b0bcd1afe136858a8d7317a42c346b79c4a2c4a35ac57b13250f562fd83d48d5717cc1bd46a78092070a2bac46b0ae91a9634083588d3b0d341228e11008a1a72351c045039112be25780fc812b02546ea469f8a7a08dc00a834d0c3a14541ac469d88d6072234cc5df081d1a5e77985a3081d09ee49f827b1faa34aa04ac39101291a46708868f82de058408143f78a820fda345c4eb06f11a163428bcd070a3312342c39507062f22340c5a50b42103a290c52106b119f62de85c306b119de0978395173919ce28e840e86fb0df42c340e3a042230a025c04b01c519c67fb8c8c8cdb362c1d68d8c8cd7069c58e84a1057e18ec207452d839214b407681748cd31abc1f2413f9a460e341c78bde826f04fc09b81748003000406746659b1e0a8c65b466381422eea32bc0090871194e14d8d0e8ca3187479485588c9f11ac0e5464d8a2a2bba325c52d02e911a62a08468824304840ba4649943a113c45945b986763eb2299c24d04ae27c2298c8b504962392237c60708dd0ac615882ac89f315741524499962e056221fc2a31b8110e62508276815f0ac46f38d811aba36d40578dda85fb1504237419f8692067c1ac42b1889e29fa13dc93f05460a2c6c340e3887e29ea05fcc19070a36b2055c5910c3610e424c8ec705aa038c29985310d921b0c34786a70dce0ac46d880bf0b72157c05582fd09f209ea2f6c34b01d205d210fc2f5152106be0d785ed192d046e10f811b1dd1079e0f281e71881126624c8343089e038c3278ec68093012402281748c8f108c5964565899e04c40ba42eb921a2eb41758e248ac701a40ba45578b0a19142b185650a9e155c1ac46459536161211ec2d9131a0ab416a89908313062411e45f3831217ca2c7c1890b1d13ae0c484ea84db062413643eb83120faa31ec1891b2518ee0c48a1088030624200463983122e5a318c1891edd0ff60c483fc8c5b0624338462983122dd2309c18916b118460c490088ad706242b545e9831233a22ddc189169d15d60c48a668a5f062468b44cf83123372265c1890ddd12860c48a72893f062479b40bb831202ea24dc189150511ae0c48e7c80a706240294459831239421e9c1890b750efe0c48e3a8737062470a43618312384a058c18901610d660c4861082eb06240ba43538212176478242a58a2a1732100c1890be60de20efc4c10a1906260c48b4d093612845768ba283130e041c88b3103120e4c59441d18b1203f20d8c4270b190686274846a833b13a42864189893e12847af4187889e2c1a0b2c9e70af62792096c5990b2e1342094c52f0a061342040c63103bd00761288257130900660468091095d004e00c80150026093438b40198032005400e825104aa004c3ec8ecd0f910076009871680331ddc009c0130322064c00e853b010204a400c85e90ab207841f0878e8033020400e8625003104a60408b170033005411b80188103020439c80131da60072040c01d1d9a004c76980810029028e2cd85cc803b028c00e812d02521c42096c12d014600743a0807704020b8c38d83330e8a3f9438f412d814600747f681910326074438840a381460054100825506c21fca051c01d00ee0054100825510f20ccc43e8fe51011007658b82008027007400983d907ba20b200ec72b00260f4c39340138026152400e80a30e721c7c3a28201002a061c38b83610e363f943a08f3f049e1c42094cfc506b1028e00a825500250076009854900ee0ccc1004013803a004c00a80a3049a09443c78ecd103d028e00987388103094440f401d90e2004e00a80130e7a21f4100824d06be00743c982f105c6202443c87f31fca1f6200ec33300ed006600c89ef04961c8a009c1890025006600a8237049a27ba009c0150322064c0098717003a0064051824d0eed006600c8014803b1c5c00a80191d9a1ddc2f48358803309443e44013899e00642c38a03002613141bc801d099e161c0c8819302ca02040c884cb032604a41f681e08253313c26587110e9201cc1f68574812b0e0463a40818322132c0c983ed0341007627b84cf0b0e00742528623093601dc26784cb0a9a02041a38e2f054a3b7a040c015046e06440c9820303c227ba00ec4cf036100660c881970032004c2628ba706f22e7c26583ed07062e7200cc623093601dc18e8015003a))))) (q (q (q (ReplayFast.packedGroup 6 0x105e2b78a6087ff388422e86f907fd101e20b840717511b665a5817486233c3c54985711e6909e60ba831104f10ffe2b583fe8da3306c1ca8dc28cc7198c240847f139d198e495847d123d102e20586628c6718cc56a831f156d102e20d841308151b3e70c8e1f05ed19b607584450a0317f428046639a4a105c2038df88caf323c1d88de28b4b1cbc57845018c06182434b44e1952609dc07280fc8937180c304860b0d2d11ee28d8e6e85b30b6413b4439896638aa18ac4bf09822d0c36b4031862a00c4009873083db07b479e43158062187400985010a96149c26885150b9a3dac2f442d18a8211c2166c51306ce12ea14dc2d105360b6c1668a9c85a30a6c54582d115a500c601882070dfe0c5411e80310db10c5600985a50e0d016e24b805b1d890b565bc8afe85370ab452d82d514890a06140829b050632a2140ccbf050235d2100c7851145017e2e98f728063154c018817d1ed6397c1028e490e8d00c6270842100be10e424d85030dfe1b3c1178030813f2a7c1668ada806322f4009809f00620d2423d8551044a0c520ddc5f302ea08040468020813f3c0c04f866280630d4401f81bb00622aa2270c6ff09c210e411e44e18936017c37f8ae50872152c2a8822f0e6e22b432b86b9024a0b0c39a8bc71121126e118805f8dfe1c640ff8439047a017c57287371132228c448854b0aa21ae4452857b0da110e600987070b421394268405f83fe1c6437f8013020200d42a585510a4e08cc1158e330a26253c02f807901a6036c270858d157220945c3843880bf1bfc0098e3104fa017c33687230936139c10245638d021c1a032c0650ac5126e24d8708897302d4314437586ea0ddc25f84b88ce319c41c98391177d1b466d083b518b91b3e36886ce8d673d7c1bd800f01223ad4359473795ca1cdc59e88988f131dbc3c48c108b3716642cd452393720cb44f3430f861e148a371c61d0026067c314441580ba1b8a036c06d08291e261c28d94858722344b0888685830f7444f406f85860b04340816f0a3601ba033c06702e91e1e14482a1194d1cfe4c889a7064e26fa027c169009d1b6636c8e271b491b661c8839318251846308807c8a7f1b64207853f0e7d1d6e29e875a8f0b26f4128898883df078c0f78bda8f071b1424747818a7a16021f9c3f308591dfe51e8f5e865327944dc82db132d06ee0dd83288b83109c2e045238a46179a3bec55302b5012e02583ce87d706541f5474789ce1aaa1f5c3eb0b811c7667d87188d871b0c3a381ef0d851c6638e87191ee1166e2cd837a8ef737ac1c7838d18751c26384840e842313a4108477986b213ac2d447778d020b0a14fc29f1b1917062e087758bd2162a3b9c13300911dc670f8e0b0882110c2788f8c8edf0e4c1c08c0c8e8f078c5ee467d89ce1432332c66519fd09e639d82788b8731645644579863e0cb455943298ee22aac1948aea829305243a38a5a8777170c2f483ba89db1dbc1bd43b38af21bca1d6c3ad09da0eca0d9c1b314b225041978a6e8777179c33e41af877606ba0d9c1b315920cc44ac41b3865606ca3b8c1bb12c51dbe72e84ea89db0edc276475782ce1d5a08cc11908e11cee05c873a8ecb0a346b6455f8c3e2c12290c59d0b91147e2af876485b302f405c82d904e90d5628f83aa82430d1c1aa83330241147e28f85208edb3d642944539816a14e23b5c76b1332224412a89788ed71dac126825b13f11dae463824f114d0b9e310859d05cd1da61a5859d0c751d662e187588c5b3a0c3164767a0320e441c08d968abf13fc2af8ae68ecb157c4dd475f8c7614a2352c34b0d491056473875e83bb10540ee475f8a4a3c047ca440b881637da358c75f0d611d8e12a897a8ec31d84127825b11751d86489824d14811d7e3af824f04b622e23afca3f049a2442358c6b113d11d76126825b14491d6e0df84bc8abf13f427d89bc89c31a04270418d8abe0632317c6eb0c5e3e023acc5bd0c7615722d2c5a10b4a1342173c2e720391d5e0af814a833f18740cf475581d23fea063c327018d160e00985828a6f01dc29b47538a3214a22c0cf5b0b011ce62418752896b004c25a4437802610da39bc7390e6d046e045811a88d7069c2354613869a184a093c615024d1d4e1948a768ea305f456c472f8e5e25aa289c513140d1d3e71281c10ae50a7614e829f19711bbe20984170ddd12ee25d89b5113609444c146b5939a1ad44e7474d80ee12cc4fd47018e02064c16043b3875a37741d88c84875b0ecc1d6474ba022258a0f2cc0f03ca3402382c61d032e152c3824749838212723a3cad50662256a3a2c6f50e551d0e61e8741872a37f22d6c6151e590bf623885ad05f913867f384e08e7f15ac222473d8e5e25cc23e896a8e7702f40ba47298e5200a239cc1d716391cde58e81d916451cd660581d91a65061e0c38b088caf195c33f47338c3a172a398c5270c991cbe23f848316151cb6191872b8c323b3a394c39316491bce30c8b370de516d630a857b0b69062e0c58a4c860b0c1455644698ad611a2393c0ef088901a603482208807100c2174031866200c2392ca8914262afc7bd8abc8e47088c4af47218926117421643ad876a0eb234bc69706b112de19684b68e3f3edc139471d8e322f540ec8cde8e3714f41ce4719839e07940f18be68e2f01ac1d347158616) (ReplayFast.packedGroup 6 0x186c56447c992622224128895886df0dbc223467399de0e4c3e4457597620f3c0b4816102de3f742ba42df8f220b7c1d5442f8ce615021f0ce63030a17cc1f081851d6e0dda20bc42f082e10b23e4c381184d0af615e81c48f3b1e740f981db17d1193e1ac82bd0c9d06b60d68e1d19610c3e250830f06b10d8609983608f5f12cc75446578f5e3392275c4eb06f514ce07b87c888cf0e4c299416da02e195a035c3cf00d6119c0b6475580121d523e6c90d17091f2e0c9804d0041119e23383aa8f9300e426447c7856e3dcc10247c597f61bac616453399223bb4299828d0702241a38bc76704c60a640f645c395323f94558446188c21c5a299cbd917fe0a346144471939a113c4e24119935a25f412a8894809f11c40278118849714cc12545798af2170a0d4c8d5117206a445147b78f6e07cc0ed8bf28753362428d8f8707511a8e72b86a304891f0e56188f104a2288a3b0c76111811e0e3c1833a8e9f39740e541ef8e9e158a0f2c1ef03c91f067b386de8f7b11ac0e547b5865a0c7c4d847b184a22882291c523132d1eb652f825711891c4638889e68f3b30740ec8d3c88d311a44b3897308ee25c23b1c25112f513d62aa86a481af0d6427a854080a7035c02945338a66253a125c891117e092c453476194b209444f9474f832e1b5a3a1c0d300a51cee4fe825114c91cde02081008e6b263c4ce832313211c266d183b718b50e266e78c33071237ba376c49b125d0a4679782908c0b17ec30246738a861c2220bc519082d0cf6009833c832b065433940ab889e02aa17ec54105f906261a481888cd718743764197832e19aa2b2c0350ac91b363668d128e2b1d3c2d346058c0a1c52033c47b00ce3ad2332c7571d5903c626085a101e112262448e108ca70da40ac4053834e2c74029429d94de29641918a4e85230a7414886650ca6325a332c2950526328214ec665053a341c1508c948e5f085c266449b8bfa126a14fc29f16de0a5414c8d088e4f2ebc7468718853f2dbc14f8d0087071c9c0778382896b25fc56f8a1c852f3e8425a4291852e0a4414c8cbe85030a045e343ff88460ffa21fc73b04e5094e21f82531fae3272234ca530f610c1618282ac81db13040768468887f32f421f8d0a825704ac19d439d9c162ec41ce44bd836e12f2394cb8f07961e32334c4bd0395171e036823487bf2a041ef88c4886b085c12143838bfa1be217fc33b06921ca20c5c78b175906061c982fe80830604020818b05ea14b40c0404183020e0c2e385bf00820d1c3af404187060104114866905ea05621f6c593148d0e0e21a8181856e06041f6849905ea060217fcc21070630ba0c0c2ff07da3e840c086b10b0e1dac0f6857b0d371d844c589eb04aa22920c0cfa107d20bfc1f6858703da3b5450e897f0af6060217fc3ed05fe243434d472982ea0c341ac469b808208bc0f083e907da08cc33881590d623c7c199876b05ca1c7c324876300e609544e54649912622547f288a485ff0fb4020822f05fd0fb602082290cd1010602083ed03160bd4020852d9f7214a21f6c04107da0fa40ce8e591e4605621f6c3e9008207f4296861f0b7e0fb428e863b046a058c39484ab0f5a1cd2296c041086b3ee41f6404180820ada071c72f071a0e3c620404180821ecc72c815905ea038a0c0ca1f146d038e3d980411cb2038c34d8a1d1baa11443248bb909163d4a071c2f50f66010472c80130e0e1ed450e82ff046208940fb81a307ca3df407184c908a232cc5dc40e392fe004c1e087370e8615ec071879d0916010a020c2b70cd21ecc21a87bf0082004c112822b042e1f741f28181069a3c2c04987911f4601343de852c8f7f085433440419cb201023ddcacb011e024c1bb44358f661eec0c0834d00260f943578f0b012608941158217036e1f7479584350f7b036401c47bb8f660f9472c86af042a1ee601f8dbe808301046df40e38afa038a3dbcc3f03b2352234dc69b00e91ed634d8dbe8f670fa415b47b195fe11e458847af83b2073c5ed440d987a103461c47ad828a3d9a15ac1e1056a2f8238fc919125109067cd863d04821c7a144c2891b8233641438d8684870da412140e381c615ec6258a348f57076c0f98bf68f531e2c48647a7918229ac12a89f28ec724540398980851f1d8c4d1428985120a841478d72851332c41448cbc8f4b2abc7f28afe8f47096c1268a388f4301ec2fa479f925201cc45144af830a12ba1ffc56b07fd1e7650f88f68d3725fc34d82c28f37187c364479982a239d4034479789461d7a3c9c6af1c220f940b089f68f231abc2928bb08f1f01e403d817d096617d239bcfa11f461cdc3b6478d9626387c5d642ff85fe080a020c9450e46010412d88848f171abc5c7843714c6090a0a5c16902c2052a3bdc1a7163909c61228437048618243028369016a09c23b9c1a703862c743b98e288e970da470842b99cce182c33642b78ef60e441c58393186909e615b82b904f205b40ba47378eb2161a39ac347069200fa182c9750e95088e2118e66831719f4102403f831600fc1118304873b24340e1839d008a0f3a0c5c223031600fa2f5c08d0bd50f3602283cc864b29644ac832515411cbe6f98395186d0b2616482f68e1f11442258b0e8e130dbc387470780520e4c1c88b2e8df3126c22240fd81fa04f609e813502e9)) (q (ReplayFast.packedGroup 6 0xd341a385c917061e140d4405f84621c1c02f85c51ed5017e02f8f6b0696382458e81a70c160d1c164405f8e0e03340148393070205c43058425088a2c9c659805e819b182c066802905b217142b386451cce1c3a0cdc1bd0ac5065e016863682bb188c75d412f82fa3d12094c0130f1d04960be80131d121e84332411d93ce11dc4e440ed81da043675680e702fa004c3c78ac481db03b405480f701b2034c089863906d2036c19b810d062e177c2c58a0c821b0bb417982f502fa1384704856d0b9218740ac40ed815202be0128040815302a46b8833700f902a60be80d90436028600984cc80fb044c188831280db3fcc7514063894209e202ac993132e018c02a406987f6398475b40639c72189c311825880ab0d9c4ca404f912201cc7ae89168077180c2fe846b057900ce77f86f6804f0c940138951063e2502013c3210656293a012c55302b6013c2a5855100aa154c0138013025217a42b58527014200cc283803b15da01a40128063085203dc00c80f90db101a62a5855100aa154c013801302520284054403b8076152c02a85510aa6009c00981290942140c050804f00fa17a42b5803303fa07ec036806901531b7c387802480db140c00985410852331c205870f0b4a37a2034cb6b0b8e051c1778782809f009c01981fb0076152c2a880550aa6004c094856b014207f4281877f19262bb4034806d0a820b4432a8167009e0374731406d891e12342f4856b0dbe04340a2823480d3152c2a880550aa6009c00981290bd215ac050842901d900ee2a5855100aa154c0138013025217a4250856b0a4e028401981fb0a0608a4115806d0efe324c3be8aed00d200ec21480ae80d30b440b482490bc201a201dc48d1dee123a019c02700aa154c2a8854b0026149c094856b0bd200ec214866d0aa2154c01380130252152c01d80330a0602a42d980550ad6129c57681ff075203b607680af8e1e1152054c54b0aa6009c2d980330a0602a201dc54b0aa6009c2d980330a06028401d80a9815207fa01dc0270a06152c01d85b300660ea40ff40a996263cc41e640a18a4e152c2a880550aa6009c00981290ad619b201dc0550a9615442a98027002604a42b585270076154c01385030a961dfc64980550aa2004c094856b0bd212842d98507014208ac1198825055a056c57680ae8143004c0ad80a10a820b4432a815d023a115a050c48f091a043406d81248077140401d844080fb1acc7658b20806700cc01385030aa2152c009852703dd00ce17480278aa60814019802680c7056c0c340558aa601545958393005101561c580288077139c3bf87030a7d009e2a585510026139c268803b121a009c018403b869a0dfc3dd856b0ee1009e273850f0b8a154c009854b0a4e19ac268803b004e0b34376837b0d66003c49b8e310b71009e01382cc80772c5c287403389ce154c2a8854b002616cc287877b00620dfc11788ad0b8a13442938027059a0d1c52a845902be150429f86b2804f139c21683f307ea1aca012c553040a009c0128589034200c2012c0290aa6081427385510a96004c019851d032a15ac2f484a1004a0dfc3dd87290a020fdc37240259a3e0814115878d07921774012838f177a10341da82a88067154c68f8027040a152403e83c90bba009438582390066098433c865b082100ce5c883dd0142104432c866f00c61f12013c0290aa608142a8854b004e347c01d807d00620f242ee802500660f740508bcb05523ec42028c3d0b8a161201dc553040a009c01484e70aa2152c01d822b1721009e11285530b6608c45c884e70a1e00a42a8854b002601f4018822f0b8a16fc22c819f0c76135c20b87050ad60a24013403380520adc2a8854b040a139c0cc803300761c2c03e83c90bba08e402a407d8f1615442a584e70f521e34589818b03f610f421d8197058901560cc80130a92098433c84d10cb617a4250812f033500ee0ca856b0dbe17a4250812f004f07ac46140258052004c15b85510a96152468f820509ce30c401384110cb2197c32e866f0d8219ec0128cc900762e4413082391aba06542b585e90942379c0978a75015100ee014822b1aba08e43758ddb1f0a146c229840f0ad617a42508de71bda29d40d64025882219643378c310076009c0148013004a2e4401a822b1aba08e437580d11bb601545b58f8500fa134408a85410ad611b2012c4db00491f4e28182088c5707e40ce40f581ea062a054c0a90c5516562ca85108f5730241c98d868e831d047598c408e830e4c3a047878f0e0cc419789908f0f245c196891c89d71a5c27541e783da07340f386a90ef72434112878a8d531eac6a541e783ce1aa232bc7871ac632e2061c0d3018516ce0fe87d28b633e3408145959d2600c224bc497092a2bda015c02b1f06390a26bc4d71419012e0b7804a88b7116c2d985b11a590b663bd820284f309e416c437f9e16343219fc657071e0dfc19f86cc895303dc3ab427d895212ac31183e4841f139c10741a1962601340fc81a11c6a1ea43b882190e29018e115823100c63e1458c8bfb183209f45b68c0505f6293a13ec0b51f0a2dac13e81311e2d018e0318035028601f21f8c48507e2165425586031f75027e156844b013d1c3e283877d030f1c3c0c347d383f200c21e6cbad079a072a3e8cb1d16e62d5c5cd47cf8c2a) (q (ReplayFast.packedGroup 6 0x3f945004061808a0954127889900c20ccc46c87a711ee032417882e311ea3f9446740c986be23c2030c255049e22640ab804580c206643b081d10192075c2bd804505b6186c0e88fef0d421b8418481d90f8604e6311812081931f241dc87c2808b284c1a281d103ae144c0e78139033e0dac01287c30c4604845e8816b1582066455e8b8f07a2125430a85d70a6a255435d80450bf20324544419f83a2004c0ed819f157e243c2d184d0833f237c0eb80130862113c01285270d02067c5e887c283b7009400081d70a26073c09c81990c2a284c1a281d10f86188c0908efb17a205ac1ac8497157e2af41e885d50b2214d476c843283b31ec447741d1804a07420ebc1cf077907460e784d50b1a1d020e7c0610026013c28941b18a0e1cc20cbc5270c3a009400986c883270f041ba41719b36078c68e411b8002064c352817106b1045e2f681c281af0f8c01383ce819f092c01d876a810f05f429b407183c208bc00081e1010e07c47c481db09a6046c08b80cf00e206440e688ad0082089433f8e810a4e2f8c003838d00ae2fbc0cb85550a9a0ec41db8bed0f6e2c5475a82d301ae1a940b8c51502c700ec17b40878236033c03881e1039a2fd40eb8f8902c61e744568041044a2f347478e3317fa08e40b882a1050e1aa40438c0682e30b8449640878cfe002400380410a4e089480a808716662c641d783ab0a260ec46174163845e078208dc1f303b20e4c6a3411783c2073408b81f303b2046c4568ca2823710646a3411783c2045c08d8bcd083230ea08dc1cd1159045e0f081cd03b6045c4568bc4822f10645f840cf819e078408b81db04622eda08bc0cf03c208c45df40cf83c208c462640cd800200942948ae91f4614641e98508817f050405f40cb883607ea060c1f91d19029e05380c114860cbc52540c186620cac54a40a7929624ec196894c810b0b2c3954077898616da019c215062605a4019405f88b616bc681402d80ee085408d8319046a045c0d18021036e090a014c0c10f95009e7fe83e88003000427b870680032c741a4834d004e00a40008171168e0ec45cd8f9516e608e4597809b114e383c45540018002058c7b5400182e2000411a802b8a3a0094294402982e200045c68027167e0ed45c4855300823daa013c001005200b45b98171168e0d341a48f9517362e341a3805f074a2d9c7d380270055017e014802d044a2dca013c123004d00a67b3820b0002017c11a8001041a02145c68b7702c600a45bf4085963a08e41068349069a00b45be82fb141100b61a68347004a0182014cb1d06960d341a381d7055623342d9899f0ec6224a000cf67000208bc012802900be08341a5834d068e233404283b7008200b2042c347069a0182016cb1d04d22cea014c02500522c741a5834d068e25fc466802d05560214146826b16c902160208b86805b08341358b7a80532c7430781b103a200a45b280cb0cc218d40168349068e08a45b8833b02460d92016ca3b004a3df2014c1d1074a0edc06682a900520e4c58d4001862200041358bb3076e08bc5b383a5019a0aa2000cb1d045e2d9c06586610c822d541888349068e00045da8f8b16fa029c145833b005a048c16880ce80032c741178b670196198432081cf16aa0c440168349068e0a8c20f822916e60cec11c812300020212188c171168d07461f7817180be3d9a0b1c17102c60742043c67f0012021a170c14b05c209643b587df06b90b867ae849d04950b6620f86ef083a37ea087c10f08ca403c6b342d1883200a2166c25711b107b603a81ed05421a1215ec0250c990a7602f8564836309ac0d840c381ca030a025c60900950a3e2d1836e811b02341d041c98c0e18120e1c1c90982064c24481c28513073439342798daa18b2120cf9d0481091e2628314836317040d841c58af20a720b5c0250ab104862428e7e80d7004c027c12d05c101161a186150b2617e201dc02500762c5c02283470c4a01ac2a986b91dde3b341178b93009e0ccc7ae81210c7a1c7c33b88a3134a26bc4e689ed02ee03142418f1a8243013c58b8045068e189403585530d723bbc7668b9306663d7411986490e3e1d0433880730d69013e58b8ecd1dde0ab41998f5d009d01ae12380458a96153415b403b9dde08bc3128b931d9a078438d85591dde382c37f8183068e09e40e181c50d4e00ec389800f0022011407384bf098205ac090846300d62d7c1f142798c4a2e4c76681e10e36156477782290d5e12c2027c993112226744c78917009e285a130c787137e2674195892a837b31ac20781bd04ed091e0128ee0844f111422184ef06f1088e0ac804106ad07f678584f31e6107ee0fd8bce8333066447b41fb872633620f7c27f0f5506b6217869683531cec46541a1804a0ada0cfcabd07b21c920ccca2904a22b220b9ce57048e1f4c0e54143851e224a040c207031601d2030cf8f1f261ab202fc07100be08c4030405f82860664040805f06920d2c1a6834700820a444bf41438052067c02f860102c612ac0a181a1080d050e0b18601033e12ac70b8199074a104432c866f044e050c040860f02e6182c1a6834707222dac1f285d30fa20f3c5dc82231ee5068605b8fae833f0d1c1a6808115c10336209802881032c740d38025010208c41014081804a017c1188f650102180458e834b0c16) (ReplayFast.packedGroup 6 0xa3650a8a31035b09744584001800206b20b9c00102e50196000806485170004275428980020f82031c00100c50a1e000857484db0004327426b80020d82134c001061d03f600080fc84cb000421f40678002019a12fc0010c21095e000879684ab00041ff413d800204f2120c0010dc508fe00084b8826f000409b41bb800206ea11cc00109d908860008778842300041dd420d80021d1a0fcc00107d507de00083548163000405841f580021d7a0f9c0010e0907c6000875883cf000435f41e380021a5a0f0c00108dd076e00086aa83b3000435c41d780021a2a0e8c0010d4d01260008048839f00042ab41bf800217ca0dbc00104d906ce000863c834f000431d419f800210020ccc00107f906360008628831300042b54175800217a20b8c0010b7505ae00084ce81cb000433a40cb8002132a061c00107a502ce000839a815700041ac4085800205d2041c001047e163a040c41d019501860008065044101160c28c110206381c0738395070a36947b98d94802f001c00b8060806702ac0408045010602cc0198013010a127404787ae8067000402280b30a7a020c0198013037207dc0be80e501921344120856b0186018406c815780f600e2072c0450026020c01981b705ba12cc0598ead02523aa425482291cad021600380848107020c059c0410101020e0728555015602cc022821501ca17ec29e8ec902d20c6c0aa86af1dd6009404186231b121e2c57685e1025611a41c440b381ca188c05580b315fa2a5c3d28a6881cb00940198045010606cc070c0c9067636fa064c5270a7a004c10a8ec91c6605a40dc840f0d3215b437840b38066011417a8001002604b4283861d0a7a172c2f484d10372081a055c03305d20202041c03305de02060198083010200941044089800205f432540818066011404185b3040e06dc766853d0026068c030801701ca10e40d980330b66011410381b5045e08940404085802e10d2041c083020200cc02280130d1e02141f28089067a081c0ff8249034617fc2a28fe3099a081427c817d1c521a0a044cb8f0409021604183e5008a085c3c5820481070114357804500eb08642944061897a1602019c0ab139201d401980e1008a232403085ab190e02240428fe501060e7c4568288815701d4019835f01c101d601980e100ea00cc030804505ca2324041808501123f94643408991ee096c581408594d6096c46040839532096c46740758066018402280e105ca23244e789a113523f944c94033807600cc03a89c880ff00946d24075971600ce03085ab008a00cc5e88e931e1500ce022825f00c216ac03a81f5006601fc0388e0b05ee1d9a03fd00b1a1a154c7498437044a0cfa03ac001008a097c293803300fe0be4311853d00c216ac35c81c5010601c40f38085171e13547b180748107004c68685531d26020c19f40858002188c022853d0d72004c35281e7082e1352041d00b1b3e19fc74986810ea901fe019804504be188c29e8013010a08547648245010605a40b0816f016602ac022853d04be021410a8245034e188c03085ab03ea01fc351826504221374044837d045e0bdc27f8da902e234146a984d9031902161668aa080ff011412f80610b5607d429e8215048a1e2c35181a709e21f3c27f808504ae2a2430686871df61b9c03f8abe810b13fc467860d0d0e3bec37388ed00ff113c73d4033808a097c311853d00c216ac44c89b3138205ec03f89a9042a273c122878b034e020c4e385d7019207d44d086a30b2613c4042803304ca0abc3468efb0d8e11c476389c4810b273c18e80848193011429e8ec902de05840b48215048a004c055c1c10156177c26840ab83820e6415f8188810709142f286c51c6e0afc34e407f938201fc4e380831132011412f89b302f6188c29e80610b56004c29389cf0d021a942ec83230a821d240e0816f058e0b2c042c6b50de5020e44c83d90106011412f89b302f6188c03085ab03ea26844e785d91fca0c8c1d980ab13860fc44e2407f808a097c4d980610b56176c03f81f5030a09f4239889902f61cb44e7407f88a60be444c804504be26cc0bd86230a7a01842d58013037e149c4e786a50bce39742b7837909be11c425b899280c3018403f802501c101fe58b89cd11ea096c12b8b0100762b1a030c04500c2273447a825b04ae2c04563825f15f9018603f89c90002021403080450a7a18747a58775032d021603f89cf00c2011404289b3113205ec293869f0baa004c30e891f065e272428a879b0ba215dc16586f2810b011412f89c880ff018403f800111ee0114293869f0baa004c28a853d0c3a2c5c46f8085111203b45c58c630ba20eec0cb4085962e05e41978b8b1bc21744239808480ff0114293869f0baa004c28a861d0a7a01c40d38257162e055c4ac817714b2032410a8ec90d3238dc3c5807f03822b041ad8a89092a042c55f8343059e0aca0abc045162e095c293869f0baa004c28a807101da0326564861d008a14f40e285d1000229645508045046e0b2c1768a890c7a382c133835b157e401418086890d2a0c0c105862f0d5e362455e836d1aed018658b80e0808b011401d804500c223cc3ae89cb16061e9c57d8fe106be396458082e30666170a030c06114520184457825b130201143d380c914120ccc0ab40c994463f841af8a2705c6)))) (q (q (ReplayFast.packedGroup 6 0x4341ca8da5004a008c1c78d9d045601fc1c281ff1b2a13a43a9804d035a142201ec23100470e546d280250322340c62d901f0d8606ec6a880230a1a3fb41c78d9d09b60e1446d80f31b29008e62d81bb1aa2015c0c886c31a06008c1ca8da509ce13a401e8d3508ea03420ddc395005636920c8c191071e36720c8c3951b4a06441c28d95006603ce2738c5b0e120ec40798d9880ff30441ca807f070a0e546ca867d1b4903d607a8b12836f13a429e850c8363082c39c41ad87d20f947a6861f0d5e16743de4069878a01a208ec11d13b50636055830b0319069e14c81ee833700942844193962607fa0bac68f04910516012861d0a7a064c0cd853d002618740a285cf02ea160c0b086fc828b066c29e861d002607c429082f50289066e0cd861d1cfe14f44bb83e31e1613cc036419b8c3a004c25f82bd05ea00ec36485990c6214f44bb8949084e1b3c3dd819b04223aa4764419b8242117c5d883e28327060425f851d0ed21a8c17a853d03023d642e74181802625dc30e81b082db391472385f682b7004c25f819a82a315cc38041458c3a1a8c28e855d0d9103c616f839c80071674399801307aa000c34f856901e1007600e8531113d050e012820282830ccc08cc1430d621a6c7f28118827702ac2a081f681e7064c10783c1000a004407983e308c212940dd412f81b20222096c3ad006504a609d826a81031bbc16c808119a901ae57883dd11f901a6113837680bb03dc07c829c80a7009402e80530ca1017602981970b8a0ada029c06b0aa615340cb81b70c3a004c09485bd034e103c0f3822b046600ec176812d00ba01ec029806880bb174c0e1805d1c623aa2096c071045a01f41308dbe8253004c29382bc821f081c35b818a821b14a4574851901863ee2082c04507d100060f1800108be150422e84f30209028e30f80a2803b00744dc824d1431003e58a83c1001e0f8c10984a303ad041626f828681fb0dec1e380e4819718cc52d8a51064629f204fc067075901a60be80131d1217d2028c01306d2085c028404582fa011413e8b5100d20f046f0807d0ea2036c2c6809f0e821354050c043072205b204fc04500d2378456884e70a1101f60be8013025201e403d81bf026217d2034c04500d23ab43a880e7025101b63398dd480d301147a9817d04fa12ac2ff85fb1bc22b445af801301b6034c06c858d0bd60f3c0348cc70816019c7a98069198e036c06c8de102fa004c0b380f7085610540a88fa3045e1424104879103b901a606c801301a617ac1e780db02fa2cb4087808d00a310ac04240458916121c0348051021a05f4028801301b2051c0228d71099a086c03e4045828a05f42458487008a014407680f704ce03f40f4823b019616343a0867103020ec426a4051808a05f42438051069e02840a2814700da03dc13380fd03d2050411d81c5019619c41d8818080db122c0228051069e121c0be80130d1e040c6b880e70f8e128c11c876f00da0a6c228809e81433ab40738129090e398c75680a1020227ec0098b21045208bc29940a19da61cda03bceb11d5901160be8077026a011458982670545011603b814700a202fc1468351008901de0be848b090e0284028834f02023ab475480e70f8e01dc6ea82bb020a17140f5815b093a04ba082ce631baa3aa4080834f025a07ac483812f0c2604141288c72825f0f947858bb880ef3ab407387c70946121c086823880a3122c24380511e3e01dc7aa810105963ab407480e702fa02843e384a3035a03b411c8dd50b8a07ac0978a5a835b039c3e38e63025a07ac56981ad05123e8c0ed41ad95aa241c2bd8a5a825b1c340e781db1ba901de0be8135054206b4154820502fa014409a82a1035a0aa403b85531ba901de251817d090e014409a848b054206b41548d710d1e051c00983e5025a3e8403b85a904ad04b62608543079e149403e812d09ca3752154cb130547076c0188fa28543121c15082a304cd0a86028828d840a032c6ea40519e3e0142133c17d002603dc06980d9026a04f42f58199837e0dda096c2a1015502863238ea9033101a60be82a300d1014624382a900a203ac223855b1eaa167c710405181420b2c243848b02fa4004076834105ea04b40b7819904ca0a34097844b15ba238c56b8a8d136e2a942bf8051064e099c2f78409180504be56a8acd159e2a8c1808a8a825b280c30f848b02fa004c75680fd01a603642f5812f025a079c06585c88553121c245817d0552400430f80ed0472039c02380fc8553121c151c0eb002605f475680fd01a6036409a80470bd606ec11384c11c4101a60758443088e167c03442a183ee0e8c2f340a18202122c0d6900114060d04076861f090e004c0be80d90142003c11c830702de01b6036807707c90a3652e844b14b501de3b68fa100ee3df41e7406d82de004c018806d0396395c28e82bc8363079c364415b8976141c5dc4015820a0054179815a802b041458b84bb020a005414681b114610a364588105162e3e7a0d6c17d1c91056e17a84ba820b28bc0ad81ad020a00ec1f2415b830a22c40d68a33142a05ec13e84730542056c4998487146a28b42eb89f51f860cb42d6415b946606b450a818504fa11cc1508a351f860a12082c10502b60a320d6ca2f035a3b4c51841ad916206b450a8ed504b6260a150c2db13e9) (q (ReplayFast.packedGroup 6 0x4543c08f0b074e0f9c0964083845201840be8065845614743cc406180ba013c06980db01b205f46ff8135028e0194041851d00a2018407384a901d200c40e1408381b6051c0698dff00ba08d2032c17d0036036409a80db028e034c6ff805d00260124259823500a2019407481d080bb006c456404f8026034c06c8113015202cc2f580450082009402e401b80360364069808301ee0114027813d002617ac02ec3e3056d006e04a808305de03dc17a80d301b60364022817d002601042c680570aaa15341f185eb0166017424f8111022a11ec0cf801b081600cc0c380cb18cd025611780d301b2020c094836905d2013c086820281172c4c075808a8107013c0be8083040d023e2f583e28117034c06c8013009a2e3c2f5812e810739240b0404f809e0094020868e809f020c027817d01ca08341024083804a0412027c11101b200940be801300821332021c1a7031d00f601e8656807f0ba40ad4037856a2eba01ac4c70ad21b5a016c9ed13ca00b4022803b114624a44f481770c2e0ab4198803513aa031c78c89ae806b185c4f280451252228c0bb802d0c4e04844e689df0f3e0262016c63f13ca00b40228928805b228c4f689cd040214f401a808b011e05bc4f28795095e00b201acec91c2206c44d7402d93aa0d9c019402b85aa1692005c00b090611fc56a400b92ca11f44ad400982f205ec4414003800600ac01b803500160024027802d012a153429385550d0202ac01f814300860b240e48e23017d010e01582ed000500fe02780950a9a002c293802b0d02155405580330aa600b401a80070106070409d86990a82036406e833b007e124480980428107000c01582e9000a020a04ac0410005020e71a890d00d9013e02b8002805b076c001c083013600dc0278003005a00ac01885a703a60b9c5998095017604fc07188c905321daa04dc02b0006020c0e985a70062013c04a833316890256002806d168613041bd4083800600b40158083121a2c4c4648a2a810701b4027c003005a00ac0c1816c800700b40158009000a020c04a8031057e000c71a81b704821652001c0950062013c01687cd006e020c04a8031009e149c016802b00062ccc0198baf001607040ae84d1058209bc04d80d90675026e14f87350d790256041804f005a00dc12c8159012a2e1405d813f0f160a6410a8b4901c5025601681df168608540ce84368107013c01580051c4a1f1a027c02d005600dc01a800b01d2013c0418e251d220b1458984f10b42134428882590c7e2ebc3b38263012a09fc16d851f112e026c6034083809e0374016802b006e020c288825902b203fc31f857d01a22d243a040d184de08543c585870e2d020e0158037006a002401882bf010615342aa818d1c6e02fe1348234810700c4016802b001600141238b43038e131c2b8853d09e9013e015859d1d32013c30e8083169208fc2a7873281071874015859d077e07cc577404f805600b412c81590f7e3a6401b8b4916c62d0c3dd81df0e2d00b601b8209004a07fc274802b0a12087c01a8037000a001c004800b005607fc10484e9004a1424027823501b200b426385170a36062419d8083091e124c08f8a6d05f9020e0168035006e082401280330a360fa41d6402d806a00dc00280070012002c01581ff041213a40128509009e08d406c8561005a0cec5748188805b06d40058009000a06f401686d2809f06d4114851d1f5a178c0de8317005b059c7d9402b817e002c01582f5009e06ea015c0bf006e00ac0ff8191041100ae05780bf006e080c015818500822a1c5c7806c805702fc01b800b005600b404182030232108408681b90a4e134402b81610aaa03420b0cb1300d90466020802a821b2eb40364083815e00aa016c02b05ea02fa015c037017e0824015819103fd00ae05f80370412009400281ff09d2072c01a800b0056178c0d6802c805700dc05f8209004a00140ff84e9039600ac1eb83df0d5e020c08682908057002413980bf006e0824012800503fe13a40e58237039a00d4003802b04161abc3c583e7023231240b9809b02c105ce20886590cde1bac3338c2a82330f9c36681191802303c13f88c4823304640b0c38518dd046626d88db070a0ec43338dc4805700dc05f8209004a00140ff84e9039600ac357878b07ce2fe41c28d56805702fc01b802b0411043601b82090016086428a81ff0dba0364274833b0c42043205fc1dd017e00dc00281191fea38bc018822902c205ca08cc005017e077401b81d7162e0d7c28580dd1e9e16341998229132e04643c5871683bb02fc0edc03b0081046608c80ce83af1c745d741758db605d205fc005017e149c0eb82f701ba065c012818103ce14ec7a341d7817e00140eb8030817f001405f81d799f6073e705806c817f056405f878b048a138c03640bf82b200dc020871901b208541148723017e19f46df41c5808222da0d6c041045206b20e1c159041207fc27481ca83773d440d6c005006e08240ff84e903962ba4348419189d2066a0c4c621075e2e84297830b047d030e30f80c3054904360558e6b03f21732014c5a700523cea079c3d107b6324c57640ef8a7a14ec64d40d183120ae200dc0ef004217ac1b8801b079d00362ec8eaf001901fe01a825e80af0684020403d852a0a4c0fd4023982200f41ca8da5004a) (ReplayFast.packedGroup 6 0x14c0ec806103aa048c00981370bd6007c2028539035e0ac41318e4d19ad007e05281d5030e094c131802f19ad003e007823300920022008c091002214ec02d83ce8003003c0048041004e079c00e85550a4e08a4117801b0d5e0cdc18e8f5d004a2f4429d80130596065c174817d009e01142468001030e09ec1568a7900660fb400f81a8804f08a43578009066e08bc020800f0aaa14ec005801d028609b417483630e9d003e00e82e90082007400580090036003c0138bad028608bc0d18086804f01040128b84802b006c04481a302ad003e0fe80631e61002e00480e700a10026020800f00ae002417a801c801300247fc80410aaa15340ec80090f82002c02080251d52398c75b80b108060784036400b8082004c268801d05d215342aa802502be06141f1848f00da0a3c39082208013010401581e7001202040208025004e124a004c04100561534293802503020104019802b0aaa0b2c0ed80090016240c44588e11202408419a400b805601042aa81db029200cc00e8025006e002c12880e1002900de01580410aaa076c004814900660074165803b007201740398055008e01f400a8335006d01764b7895b054e05ec783405584a2011e1658ad505d2049c54586fb0b261ba479083910b6900ee0208033003a25b45698b0d02ee01cc30c8ebd04a22ad4064801480730104019801d0af62b544b7807304a201f400a80378212032455b4009808200cc00e82cb055a296c53e88c31286186c004848300e609441428ebd1f7e0324528402b8082007401282f505de16340348bd109260204015849300d6052453c8db7045e2d8200ec041004a0074013cbd100d1007602080af00ae0074038855507c6009c01b85270236180c007803b00a60bb4705839d01e2019c04682d3029a38dc19d4037815e015c1f1803b001e00740388039004e15540ec8163006e1eb201cc225045e19fc35787a9000a092c0e381a503da130459c401d80ae003c01d83e3004e00e4118822f0066007413080550952052c31c4039807600e40198057004e0f8c00e807704c100e602b8555004e149c00985150156011c01d8033032e149c02b80af004e060421383e300261574029803900da00741b9831d010e098202ac72300aa1ed439f401d80ba0b2c4f389b9113e00740bd80931d921d12023c025006617ec1ea807f0466011a03fc03b001e0094019805d0da2098403b805302a501a601282b7001e0f8c0c28e631d6e066403640678a76149c00982ed00a614540a2890d034a03c40468e371f59018e0be83cb0a36359c0df80fc80b7050c0ab87ca803305a44cd400f81f203dc00d81a1004a01b4001806701aa153403f867106d6155401d8013006600640598063020e011c12a800f084e01a45e88b8f05ae01c43c0805b1b7e0bfc1868527093605c202dc03b0026098418282c305d2149c04b809d00e6029c37c83430106113c02d408392ba094449a4069891e04ac78087b8808f01b473f83e30782028200cc0130032011c03483e3084639fa033ce2902d6037c05b806880b324347058b130e2a387a022c067036500360068927008a278a006c08513b2020c016859100b2274c22688a102ee26642be89e3001a26ec19582db0159020e4f18083001a26ec1a08f7881073784239800d137601644e98999010627aa042c05913a6278c0c2800d137627ac2408e4905962664041c57f050901f630d82db095901664f18083008a249c00689bb13d60cbc45089cb00e601644ee848500fa31a4114815907ba1abc1f28c8480b322844e589bb13d60cbc091810b02b23d5c32186930d9601644e880930a8e1abc764820b1dcd01f609180fb139626644508073001a26ec197861902ee378473f802d0bfe15ec1288353130e26b466582150e9606ac03e400d9cb2189c4508177063a0ccc4f58999135a2c5c0168fe513460b940748e7f1d0e11cc062800c810701744e5407d86663b240ac406784e603bc132406589ce066a01ec03d050100ae39e802a80c3006c524405d88e601745af806100ba11cc08e811502fe006c0a7405d80c2019c02e86f501da006c03b405d80ce0194291899700ba26e444f817b00fa059419486f280fb051400e405d80ba26e2033c04500c10196030804513cd0186033871108e60184495847700ca248a030c067090611e403089e080cf198c490848313ad0186388847300c201965af8881123a04e412e892680c31c442398483114a2d7c4df813904ba27aa02ec89f04ba278a028c01b1d59013e00d87508093049400dc17d00360ce452a81c4803705f406c80d30036013c03e806700c20174022808b0106149c0248065045201443ad811508f63c3c07880f307c631440f28054809305f406c80d30036013c03e8067009205a41b48449048e0742041c01b01a6036432980d900ce05f400980830e5e01f4024c74300ba08d400d817d0266012408b408380fa1d0c030805d0036036c0be8065046a04cc2f6877280cb08a4032406780fa022c07b874300c201140be8083010a045403380d7013e00ca041c0d301b20114009808e80fb034c06c8045002601f404180310252023e04780568107006c06c808301a6090c0ac407d8106006c06980d902fa01f4121822280fb020c012805d046a01f4036408380c2034c06c804502fa020c02882170262))) (q (ReplayFast.packedGroup 5 0x540814007800e008a005c00b0012003400f897e801b002c00b800d00da00040128225021d001e0218006801b000400c8017104a002c1148025021e098c0d387668017008400c80010b9e005c004801304122ebc00d802d001a017c12c87410016069c3b24021844a1e2c036401f8036004a00cc0091bb20024009876d0c3e07d47be81850c3e002400084ab1e8a109c0258e86802f004c0008a9100123e8400b822f001209dc13a80bd043a14a200bc017003e09dc2b684c7098240540aa80090002004c1af8f4d0336009c1038071047a00b40068023089e006401040278026005c00f8277098200042b690151e9a066c0c282090b61007e05a80b900023a1c009401b80020d7a00bc0011522004e00b801b00260024000868f052d006e00d8027002e004c0008101041207fc10280030a0a01345898bad0b36007c175401b804e005c58b8009044a08143c58ae0802f002400b85110051005e00080170062081a00bc02b001200041f480310a562e145c78b13009a13cc5d6818b005e19a400b851d032a0fe400d4031801214b2017c5471ffd00ae015802980121eca00fc029003d00ae004819b007e1442014c009171e1e342b983e9070d009e00483e8804b00240ac802500023d3a012c0cf001200940ac83330d36009c00986b102b200a412788dd1fca234c172835f121500a64558fe511520b941af88b4804f004c358825b049a283c7f28a0502b20b941af87a2804b0024009815902820b940ac835f1435004e0048013093100862f889b68027000401380931e16009401081c10026160a010c021004e073c7854027804200247948e6b004e187c2af80750d39009e00483e700423ca4013868f171e0922013c021170900962e78021819a05d4004819c8027004c01a401f802600a200ec0130185006e00983828023004c008401980260ae200ac01309910046037851d0eed002600481a10aa601b2004c025000200441038025002200241e185270002251c58984f301ea062c0a88444801315542a6852700260024279804d16261344145856f05710026008802500110046293800100b200c2007c001154d002e27d84fd005900260008206800f33e41418d2a800b12d43c44001800201a402040018012006c00080410012004c00e800f000a0f040038231045601ec03c86af002200840a1878d09e62c4c1fc84d0800f003c0008005078a0024009801d00161d5c00a400184660002002c0090026001400f815f1d1210aa002c0410a4e002429d8019000a001c03d874c803f010429380090a7600644fd80410a4e004c007855504f2002429d8019003a00945e881cd0462) (q (ReplayFast.packedGroup 2 0xe000801306be0064000800d0016002431580031e9a165c2cc81950009003611780131cb2089400580090182000c54d8005886e25fa001c00b0462006400b8009000208bc112862b0026396401e800304e200440068065000900360058001002e08c400c822f007a000c1128013072e1b6c00e851b030a) (ReplayFast.packedGroup 1 0x980030016002400780030016006400b800900023d3405185990a1a064c0028467000d0016000801900123d342cc8597032a1b6c00d879312fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21000 : (runProg 6 (evenMask 217) (s21000,get4 s21000 0) p21000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h48 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s21000 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4488,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1018 u88 88),(R Z5434 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2134,(R Z6811 u68 68),Z2134,Z2134⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z308 15),(R Z4751 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R Z5581 u48 48) u90 90),Z1291,Z1291⟩,⟨Z2367,Z7013,Z2367,Z2367⟩,Z3557⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4887 u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1465,(R Z5814 u102 102),Z1465,Z1465⟩,⟨Z2678,Z7231,Z2678,Z2678⟩,Z3880⟩,⟨⟨(R u79 Z788 79),(R Z5213 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 (R u34 Z1820 34) 36),Z6466,(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨Z2989,(R Z7613 u108 108),Z2989,Z2989⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4540 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z5476 u102 102),Z1075,Z1075⟩,⟨Z2168,(R Z6848 u68 68),Z2168,Z2168⟩,(R u127 Z3297 127)⟩,⟨⟨(R u24 Z372 24),(R Z4781 u72 72),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1307,(R Z5654 u102 102),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7052,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3615⟩,⟨⟨Z669,Z5066,Z669,Z669⟩,⟨Z1503,(R Z5970 u68 68),Z1503,Z1503⟩,⟨(R u113 Z2743 113),Z7274,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4004 u72 72)⟩,⟨⟨(R Z889 u22 22),(R Z5238 u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1912,(R Z6634 u108 108),Z1912,Z1912⟩,⟨(R u127 Z3057 127),Z7672,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4620 u102 102) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1174,(R Z5507 u126 126),Z1174,Z1174⟩,⟨(R Z2236 u108 108),(R Z6882 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3418⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5720 u102 102),Z1388,Z1388⟩,⟨(R u113 Z2531 113),Z7137,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3697⟩,⟨⟨Z713,(R (R Z5106 u90 90) u102 102),Z713,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6065,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),(R Z7365 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4042 u72 72)⟩,⟨⟨Z961,(R Z5277 u102 102),Z961,Z961⟩,⟨Z2004,(R Z6730 u68 68),Z2004,Z2004⟩,⟨Z3108,(R Z7726 u108 108),Z3108,Z3108⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4680 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5539 u90 90),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2330,Z6984,Z2330,Z2330⟩,Z3495⟩,⟨⟨Z512,(R Z4852 u72 72),Z512,Z512⟩,⟨Z1416,(R Z5747 u48 48),Z1416,Z1416⟩,⟨(R u49 Z2610 49),Z7177,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3847⟩,⟨⟨(R u79 Z744 79),Z5145,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2932 49),Z7487,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4160⟩,⟨⟨Z980,(R Z5306 u126 126),Z980,Z980⟩,⟨Z2064,(R Z6763 u68 68),Z2064,Z2064⟩,⟨(R u127 Z3164 127),(R Z7808 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4418 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4502,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5445 u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2140,(R Z6817 u68 68),Z2140,Z2140⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4759 u72 72) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R Z5599 u102 102),Z1295,Z1295⟩,⟨Z2381,Z7026,Z2381,Z2381⟩,Z3574⟩,⟨⟨(R u15 Z621 15),(R (R Z4893 u72 72) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R Z5848 u48 48),Z1478,Z1478⟩,⟨(R (R Z2694 u100 100) u114 114),Z7241,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5220,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1828 36),Z6506,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z3015 u90 90) u114 114),Z7631,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4550 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5480 u102 102) u126 126),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6855 u68 68),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3317⟩,⟨⟨(R u1 Z415 1),(R Z4800 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z5660,Z1341,Z1341⟩,⟨(R Z2502 u108 108),Z7096,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3620⟩,⟨⟨Z694,Z5071,Z694,Z694⟩,⟨Z1510,(R Z5996 u68 68),Z1510,Z1510⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R Z7284 u108 108),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z922,(R Z5249 u102 102),Z922,Z922⟩,⟨(R Z1920 u102 102),Z6670,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3068,Z7686,Z3068,Z3068⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4636 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5519 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6910,Z2241,Z2241⟩,Z3455⟩,⟨⟨(R Z480 u12 12),(R (R Z4824 u72 72) u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1393,(R (R Z5724 u102 102) u126 126),Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z7153 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3724⟩,⟨⟨Z717,(R (R Z5114 u90 90) u126 126),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6098,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2859,Z7392,Z2859,Z2859⟩,Z4122⟩,⟨⟨Z967,(R (R Z5281 u48 48) u102 102),Z967,Z967⟩,⟨Z2024,(R Z6739 u68 68),Z2024,Z2024⟩,⟨(R Z3118 u108 108),Z7773,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4696 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,(R (R (R Z5555 u48 48) u90 90) u102 102),Z1248,Z1248⟩,⟨Z2342,Z6988,Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4857 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5751 u126 126),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2624 113),Z7185,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3860⟩,⟨⟨(R u79 Z748 79),(R (R Z5164 u102 102) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6230,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2947 113),Z7572,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4172⟩,⟨⟨Z984,Z5310,Z984,Z984⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6768 u68 68),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R Z3199 u54 54),(R Z7823 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4520 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R Z5453 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2146,(R (R Z6824 u68 68) u108 108),Z2146,Z2146⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4770 u72 72) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1299,Z5605,Z1299,Z1299⟩,⟨(R (R Z2399 u102 102) u126 126),Z7035,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3585⟩,⟨⟨(R u79 Z646 79),(R Z4901 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,(R (R Z5865 u48 48) u126 126),Z1492,Z1492⟩,⟨(R (R Z2699 u100 100) u114 114),Z7257,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5224 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 (R u34 Z1832 34) 36),Z6578,(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨(R u63 Z3024 63),Z7652,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4240 u48 48)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4596 u102 102),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z5491,(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2189,(R (R Z6864 u68 68) u108 108),Z2189,Z2189⟩,Z3352⟩,⟨⟨(R u65 Z434 65),(R Z4806 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R Z5677 u102 102),Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R Z7102 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3661⟩,⟨⟨Z702,(R Z5093 u102 102),Z702,Z702⟩,⟨Z1519,(R Z6020 u68 68),Z1519,Z1519⟩,⟨(R u63 Z2820 63),Z7331,(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4024 u72 72)⟩,⟨⟨Z940,(R Z5257 u126 126),Z940,Z940⟩,⟨(R u34 Z1931 34),(R Z6686 u108 108),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z3087,(R Z7707 u108 108),Z3087,Z3087⟩,Z4350⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4648 u126 126),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1190 24),(R Z5525 u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u36 Z2256 36),Z6960,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3462⟩,⟨⟨(R Z485 u12 12),(R (R Z4834 u48 48) u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1398,Z5735,Z1398,Z1398⟩,⟨(R (R u113 Z2540 113) u114 114),Z7159,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3739⟩,⟨⟨Z721,(R Z5129 u102 102),Z721,Z721⟩,⟨(R u24 Z1617 24),Z6146,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u118 Z2896 118),(R Z7429 u108 108),(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R Z4136 u90 90)⟩,⟨⟨Z972,Z5289,Z972,Z972⟩,⟨Z2030,(R Z6748 u68 68),Z2030,Z2030⟩,⟨(R Z3122 u108 108),Z7779,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4396 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4710 u48 48),Z247,Z247⟩,⟨Z1277,(R Z5559 u90 90),Z1277,Z1277⟩,⟨Z2347,Z7003,Z2347,Z2347⟩,Z3519⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1438,(R (R Z5798 u48 48) u102 102),Z1438,Z1438⟩,⟨(R u113 Z2635 113),Z7216,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3866⟩,⟨⟨(R u79 Z752 79),(R Z5183 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z6334,Z1809,Z1809⟩,⟨(R u113 Z2956 113),Z7581,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4186 u126 126)⟩,⟨⟨(R u24 Z988 24),(R Z5420 u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2110,(R (R Z6774 u68 68) u108 108),Z2110,Z2110⟩,⟨(R Z3203 u54 54),Z7829,(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R Z4456 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4532,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1053 86),(R Z5460 u48 48),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u34 Z2151 34),(R (R Z6834 u68 68) u108 108),(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u24 Z359 24),(R (R Z4775 u72 72) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1303,(R Z5622 u102 102),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7044,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3595⟩,⟨⟨(R u79 Z657 79),Z5060,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,(R Z5958 u68 68),Z1497,Z1497⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7264,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨Z864,(R Z5232 u90 90),Z864,Z864⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,⟨(R u127 Z3049 127),(R Z7662 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4250 u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4604 u102 102),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u24 Z1130 24),(R Z5503 u48 48),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2214,(R (R Z6869 u68 68) u108 108),Z2214,Z2214⟩,Z3392⟩,⟨⟨(R u65 Z446 65),(R Z4811 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5704 u48 48) u126 126),Z1371,Z1371⟩,⟨(R u49 Z2515 49),Z7117,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3683⟩,⟨⟨Z708,(R Z5101 u126 126),Z708,Z708⟩,⟨(R u86 Z1540 86),Z6042,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u127 Z2837 127),Z7345,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z4034 u48 48) u72 72)⟩,⟨⟨Z950,(R Z5264 u48 48),Z950,Z950⟩,⟨Z1977,(R Z6719 u68 68),Z1977,Z1977⟩,⟨Z3096,Z7715,Z3096,Z3096⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4668,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1200 24),(R (R Z5533 u90 90) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2319,Z6975,Z2319,Z2319⟩,Z3488⟩,⟨⟨(R u76 Z496 76),(R (R Z4840 u72 72) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1405,Z5740,Z1405,Z1405⟩,⟨(R u49 Z2550 49),(R Z7166 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3765⟩,⟨⟨(R u15 Z731 15),(R Z5139 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),Z6174,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2910 u88 88),(R Z7456 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4148⟩,⟨⟨(R u24 Z976 24),Z5300,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u36 Z2037 36),(R Z6755 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3128 63),Z7795,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4410 u90 90)⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4722,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1286 u90 90),(R (R Z5568 u48 48) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2357,Z7009,Z2357,Z2357⟩,Z3546⟩,⟨⟨(R u76 Z603 76),(R (R Z4879 u48 48) u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1447,(R (R Z5807 u48 48) u102 102),Z1447,Z1447⟩,⟨(R u36 Z2661 36),(R Z7222 u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3875⟩,⟨⟨(R u15 Z761 15),(R Z5208 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),(R Z6430 u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2977,Z7599,Z2977,Z2977⟩,(R Z4200 u90 90)⟩,⟨⟨Z1000,(R Z5428 u90 90),Z1000,Z1000⟩,⟨Z2125,(R Z6786 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3247 63),Z7839,(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4492,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5439 u48 48),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2135,(R Z6812 u68 68),Z2135,Z2135⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4754 u72 72) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,(R (R Z5582 u48 48) u90 90),Z1292,Z1292⟩,⟨Z2368,(R Z7017 u108 108),Z2368,Z2368⟩,Z3561⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4888 u72 72) u126 126),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1469,(R (R Z5815 u102 102) u126 126),Z1469,Z1469⟩,⟨Z2680,(R Z7233 u108 108),Z2680,Z2680⟩,Z3881⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5215,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R Z6474 u108 108),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2994,Z7617,Z2994,Z2994⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1107 86),(R (R Z5477 u48 48) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2169,(R Z6849 u68 68),Z2169,Z2169⟩,(R u127 Z3298 127)⟩,⟨⟨Z375,(R Z4782 u72 72),Z375,Z375⟩,⟨Z1308,Z5656,Z1308,Z1308⟩,⟨Z2494,Z7065,Z2494,Z2494⟩,Z3616⟩,⟨⟨Z671,Z5068,Z671,Z671⟩,⟨Z1504,(R Z5982 u68 68),Z1504,Z1504⟩,⟨(R u113 Z2744 113),Z7275,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u86 Z902 86),Z5244,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1913,(R Z6636 u108 108),Z1913,Z1913⟩,⟨(R u127 Z3061 127),(R Z7678 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4624,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z5510 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u108 108),Z6892,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3451⟩,⟨⟨Z455,(R (R Z4819 u72 72) u90 90),Z455,Z455⟩,⟨Z1389,(R (R Z5721 u48 48) u102 102),Z1389,Z1389⟩,⟨(R u113 Z2532 113),(R Z7140 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3716⟩,⟨⟨Z714,(R Z5108 u90 90),Z714,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6078,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2849 127),Z7374,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4044 u72 72)⟩,⟨⟨Z964,(R Z5278 u102 102),Z964,Z964⟩,⟨Z2007,(R Z6731 u68 68),Z2007,Z2007⟩,⟨Z3110,Z7727,Z3110,Z3110⟩,(R Z4372 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z5540 u90 90),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2331,Z6985,Z2331,Z2331⟩,Z3496⟩,⟨⟨(R u15 Z531 15),(R Z4853 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1425,(R Z5748 u48 48),Z1425,Z1425⟩,⟨(R u113 Z2621 113),Z7180,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3848⟩,⟨⟨(R u79 Z745 79),Z5146,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6214 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2940 113),Z7567,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4164⟩,⟨⟨(R u24 Z981 24),(R Z5307 u48 48),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z6764 u68 68),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3165 127),Z7812,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4420 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4508,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5447,Z1023,Z1023⟩,⟨(R u34 Z2141 34),(R Z6818 u68 68),(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z340 79),(R Z4761 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1296,Z5601,Z1296,Z1296⟩,⟨Z2387,(R Z7027 u108 108),Z2387,Z2387⟩,Z3575⟩,⟨⟨(R u15 Z622 15),(R (R Z4898 u48 48) u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R (R Z5849 u48 48) u126 126),Z1480,Z1480⟩,⟨(R Z2695 u114 114),(R Z7243 u108 108),(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5221 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 (R u34 Z1829 34) 36),(R Z6514 u108 108),(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z7635,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4552 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5484 u48 48),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6856 u68 68),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,Z3324⟩,⟨⟨(R u1 Z423 1),(R Z4801 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,Z5661,Z1343,Z1343⟩,⟨(R Z2503 u108 108),Z7098,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3632⟩,⟨⟨Z695,(R Z5072 u126 126),Z695,Z695⟩,⟨Z1512,(R Z6002 u68 68),Z1512,Z1512⟩,⟨Z2806,(R Z7286 u108 108),Z2806,Z2806⟩,(R Z4018 u72 72)⟩,⟨⟨Z935,(R Z5254 u48 48),Z935,Z935⟩,⟨(R Z1922 u102 102),(R Z6674 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3071,Z7697,Z3071,Z3071⟩,(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1187 24),(R (R Z5520 u90 90) u126 126),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u36 Z2244 36),(R Z6927 u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3456⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4825 u72 72) u90 90) u126 126),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1394,(R Z5728 u48 48),Z1394,Z1394⟩,⟨(R u113 Z2536 113),Z7154,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3733⟩,⟨⟨Z718,Z5116,Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6102,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 Z2886 118),Z7396,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z4124⟩,⟨⟨Z969,(R Z5282 u102 102),Z969,Z969⟩,⟨Z2027,(R (R Z6743 u68 68) u108 108),Z2027,Z2027⟩,⟨Z3119,Z7775,Z3119,Z3119⟩,(R (R Z4386 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4700,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z5556 u90 90) u102 102),Z1259,Z1259⟩,⟨Z2343,Z6991,Z2343,Z2343⟩,Z3503⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4858 u72 72) u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1429,(R Z5752 u126 126),Z1429,Z1429⟩,⟨(R u113 Z2632 113),Z7191,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3861⟩,⟨⟨(R u79 Z749 79),(R Z5174 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R Z6274 u108 108),Z1765,Z1765⟩,⟨(R u113 Z2952 113),(R Z7573 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4176 u48 48)⟩,⟨⟨Z985,(R Z5311 u126 126),Z985,Z985⟩,⟨Z2083,(R Z6770 u68 68),Z2083,Z2083⟩,⟨Z3200,(R Z7824 u108 108),Z3200,Z3200⟩,(R Z4436 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R Z5455 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u34 Z2147 34),(R Z6826 u68 68),(R u34 Z2147 34),(R u34 Z2147 34)⟩,Z3264⟩,⟨⟨(R u79 Z346 79),(R Z4771 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,Z5606,Z1300,Z1300⟩,⟨(R (R Z2400 u102 102) u126 126),Z7040,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,Z3589⟩,⟨⟨(R u79 Z647 79),(R (R Z4902 u72 72) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z5883,Z1494,Z1494⟩,⟨(R u49 Z2713 49),Z7258,(R u49 Z2713 49),(R u49 Z2713 49)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5226 u90 90) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 (R u34 Z1833 34) 36),(R Z6582 u108 108),(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨(R u63 Z3025 63),Z7653,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4242⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R Z4598 u102 102),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5492,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2191,(R Z6865 u68 68),Z2191,Z2191⟩,Z3375⟩,⟨⟨(R u65 Z437 65),(R Z4807 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5679 u102 102) u126 126),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z7104,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3668⟩,⟨⟨Z703,Z5095,Z703,Z703⟩,⟨(R u86 Z1528 86),(R Z6026 u68 68),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 Z2823 63),Z7332,(R u63 Z2823 63),(R u63 Z2823 63)⟩,(R Z4028 u72 72)⟩,⟨⟨Z941,(R Z5259 u102 102),Z941,Z941⟩,⟨(R u34 Z1935 34),Z6690,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z3091,Z7711,Z3091,Z3091⟩,Z4352⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4652,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1191 24),(R Z5529 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2295,Z6962,Z2295,Z2295⟩,Z3463⟩,⟨⟨(R u76 Z486 76),(R Z4835 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1399,Z5736,Z1399,Z1399⟩,⟨(R u49 (R u34 Z2544 34) 49),Z7162,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3741⟩,⟨⟨Z722,Z5135,Z722,Z722⟩,⟨Z1629,(R Z6150 u108 108),Z1629,Z1629⟩,⟨(R u118 Z2897 118),Z7431,(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z4140⟩,⟨⟨Z973,Z5295,Z973,Z973⟩,⟨(R u36 Z2031 36),(R Z6751 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z3123 u108 108),(R Z7782 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨Z262,(R Z4712 u48 48),Z262,Z262⟩,⟨(R Z1282 u90 90),(R Z5564 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,(R Z7004 u108 108),Z2348,Z2348⟩,Z3521⟩,⟨⟨(R u79 Z556 79),(R (R Z4873 u72 72) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1439 76),(R Z5800 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2636 113),Z7218,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3868⟩,⟨⟨(R u79 Z754 79),(R (R Z5189 u48 48) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1810,Z6338,Z1810,Z1810⟩,⟨(R u113 Z2958 113),(R Z7583 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4188 u126 126)⟩,⟨⟨(R u24 Z989 24),(R (R Z5422 u90 90) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2112,(R Z6775 u68 68),Z2112,Z2112⟩,⟨(R u63 Z3232 63),Z7831,(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1057 86),Z5461,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u34 Z2153 34),(R Z6835 u68 68),(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u24 Z365 24),(R Z4777 u72 72),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1304,(R Z5623 u102 102),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7046,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3596⟩,⟨⟨(R u79 Z658 79),Z5061,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z5962 u68 68),Z1499,Z1499⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7266,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z885 u22 22),(R Z5233 u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1873,Z6618,Z1873,Z1873⟩,⟨(R u127 Z3050 127),Z7664,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4252 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4608 u48 48) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R Z5504 u48 48),Z1142,Z1142⟩,⟨Z2229,(R (R Z6875 u68 68) u108 108),Z2229,Z2229⟩,Z3393⟩,⟨⟨(R u65 Z447 65),(R (R Z4812 u72 72) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R Z5707 u126 126),Z1375,Z1375⟩,⟨(R u49 Z2518 49),Z7122,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3684⟩,⟨⟨Z709,(R Z5102 u90 90),Z709,Z709⟩,⟨(R (R Z1549 u90 90) u126 126),Z6050,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u127 Z2840 127),Z7349,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R Z4036 u48 48) u72 72)⟩,⟨⟨Z951,Z5265,Z951,Z951⟩,⟨Z1999,(R Z6720 u68 68),Z1999,Z1999⟩,⟨Z3099,Z7717,Z3099,Z3099⟩,Z4360⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4672 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1201 24),(R Z5535 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2326,(R Z6977 u108 108),Z2326,Z2326⟩,Z3489⟩,⟨⟨(R u76 Z498 76),(R Z4842 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1407,Z5741,Z1407,Z1407⟩,⟨(R u49 (R u34 Z2551 34) 49),Z7169,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3774⟩,⟨⟨(R u15 Z741 15),Z5141,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,Z6182,Z1655,Z1655⟩,⟨Z2912,Z7460,Z2912,Z2912⟩,(R Z4154 u102 102)⟩,⟨⟨(R u24 Z977 24),(R Z5303 u48 48),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u36 Z2042 36),(R Z6757 u68 68),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3140 63),(R Z7798 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4412 u90 90)⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4724,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,(R Z5570 u90 90),Z1287,Z1287⟩,⟨Z2358,Z7010,Z2358,Z2358⟩,Z3547⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4882 u72 72) u126 126),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1452,(R (R Z5811 u48 48) u102 102),Z1452,Z1452⟩,⟨(R u36 Z2664 36),Z7224,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3876⟩,⟨⟨(R u15 Z766 15),Z5209,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z6434,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2978,(R Z7600 u108 108),Z2978,Z2978⟩,Z4202⟩,⟨⟨Z1005,(R Z5429 u90 90),Z1005,Z1005⟩,⟨Z2130,(R (R Z6788 u68 68) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3248 127),(R Z7845 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1020 u68 68),Z5440,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2136,(R (R Z6813 u68 68) u108 108),Z2136,Z2136⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z315 15),(R Z4756 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1293,(R Z5584 u90 90),Z1293,Z1293⟩,⟨Z2375,Z7018,Z2375,Z2375⟩,Z3566⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4890 u48 48) u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1470,(R (R Z5816 u102 102) u126 126),Z1470,Z1470⟩,⟨Z2682,Z7235,Z2682,Z2682⟩,Z3882⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5218 u48 48),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6482,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R (R Z3012 u114 114) u126 126),Z7622,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4544,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R Z5478 u102 102),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2172,(R (R Z6851 u68 68) u108 108),Z2172,Z2172⟩,(R u127 Z3299 127)⟩,⟨⟨Z406,(R (R Z4783 u72 72) u126 126),Z406,Z406⟩,⟨Z1309,Z5657,Z1309,Z1309⟩,⟨Z2495,Z7073,Z2495,Z2495⟩,Z3618⟩,⟨⟨Z688,(R Z5069 u48 48),Z688,Z688⟩,⟨Z1506,(R Z5986 u68 68),Z1506,Z1506⟩,⟨(R u113 Z2745 113),Z7277,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4008 u72 72)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5245,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1918 u102 102),(R Z6654 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3062 127),(R Z7679 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4628,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5514 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u108 108),Z6906,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩,⟨⟨Z459,(R (R (R Z4822 u48 48) u72 72) u90 90),Z459,Z459⟩,⟨Z1390,(R Z5722 u102 102),Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z7142,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3719⟩,⟨⟨Z715,(R Z5112 u90 90),Z715,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6082 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2850 127),(R Z7378 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4046 u72 72) u126 126)⟩,⟨⟨Z965,(R Z5279 u102 102),Z965,Z965⟩,⟨Z2010,(R Z6732 u68 68),Z2010,Z2010⟩,⟨Z3112,Z7769,Z3112,Z3112⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z5541 u90 90) u126 126),Z1235,Z1235⟩,⟨Z2339,Z6986,Z2339,Z2339⟩,Z3498⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4855 u48 48) u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),(R (R Z5749 u48 48) u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2622 113),Z7181,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3854⟩,⟨⟨(R u79 Z746 79),(R Z5147 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2943 113),Z7569,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4168⟩,⟨⟨(R u24 Z982 24),(R Z5308 u48 48),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6766 u68 68),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3166 127),Z7816,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4512 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R Z5450 u48 48),Z1038,Z1038⟩,⟨(R u34 Z2144 34),(R Z6820 u68 68),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z4767 u72 72) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1297,Z5602,Z1297,Z1297⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z7028 u108 108),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3578⟩,⟨⟨(R u15 Z634 15),(R (R Z4899 u48 48) u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R Z5852 u126 126),Z1483,Z1483⟩,⟨(R (R Z2696 u100 100) u114 114),Z7245,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5222 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6522,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z7636,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩,Z4234⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4590 u102 102),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u86 Z1119 86),Z5489,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6858 u68 68) u108 108),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3325⟩,⟨⟨(R u1 Z424 1),(R Z4802 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1344,(R Z5662 u126 126),Z1344,Z1344⟩,⟨Z2504,Z7100,Z2504,Z2504⟩,Z3639⟩,⟨⟨Z696,(R Z5088 u90 90),Z696,Z696⟩,⟨Z1513,(R Z6006 u68 68),Z1513,Z1513⟩,⟨(R u63 Z2814 63),Z7291,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4020 u72 72)⟩,⟨⟨Z938,Z5255,Z938,Z938⟩,⟨(R u34 Z1925 34),(R Z6678 u108 108),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z3085,(R Z7700 u108 108),Z3085,Z3085⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1188 24),(R Z5521 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2245,Z6929,Z2245,Z2245⟩,Z3458⟩,⟨⟨(R Z483 u12 12),(R Z4827 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1395,Z5732,Z1395,Z1395⟩,⟨(R u113 Z2537 113),Z7157,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3735⟩,⟨⟨Z719,(R Z5126 u126 126),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6110,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 Z2888 118),Z7412,(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z4130⟩,⟨⟨Z970,(R Z5283 u102 102),Z970,Z970⟩,⟨Z2028,(R Z6745 u68 68),Z2028,Z2028⟩,⟨(R Z3120 u108 108),(R Z7777 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4388 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4704,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R (R Z5557 u90 90) u102 102),Z1260,Z1260⟩,⟨Z2344,Z7001,Z2344,Z2344⟩,Z3505⟩,⟨⟨(R u79 Z550 79),(R (R Z4870 u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R (R Z5792 u48 48) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2633 113),Z7193,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3863⟩,⟨⟨(R u79 Z750 79),Z5176,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1770 36),(R Z6276 u108 108),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2953 113),Z7575,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4182⟩,⟨⟨Z986,(R Z5312 u126 126),Z986,Z986⟩,⟨(R Z2104 u33 33),(R Z6771 u68 68),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3201 u54 54),(R Z7826 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1051 86),Z5457,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2149,(R Z6830 u68 68),Z2149,Z2149⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z349 u72 72),(R Z4772 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1301,(R Z5607 u126 126),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7041,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3591⟩,⟨⟨(R u79 Z648 79),Z5058,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R Z5935 u108 108),Z1495,Z1495⟩,⟨(R u49 Z2719 49),(R Z7260 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5228 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z6584 u108 108),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u63 Z3037 63),(R Z7655 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4600 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5493 u126 126),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2192,(R Z6866 u68 68),Z2192,Z2192⟩,Z3378⟩,⟨⟨(R u65 Z440 65),(R (R Z4809 u48 48) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,Z5691,Z1369,Z1369⟩,⟨(R u49 Z2511 49),Z7106,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3680⟩,⟨⟨Z704,Z5096,Z704,Z704⟩,⟨Z1529,Z6030,Z1529,Z1529⟩,⟨(R u63 Z2826 63),(R Z7338 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4030 u72 72)⟩,⟨⟨Z948,Z5261,Z948,Z948⟩,⟨(R u34 Z1937 34),Z6706,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z3093,(R Z7713 u108 108),Z3093,Z3093⟩,(R Z4354 u48 48)⟩⟩,⟨⟨⟨Z194,Z4656,Z194,Z194⟩,⟨(R u24 Z1192 24),(R Z5530 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2300,Z6965,Z2300,Z2300⟩,Z3465⟩,⟨⟨(R u76 Z489 76),(R Z4836 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1401,(R Z5737 u126 126),Z1401,Z1401⟩,⟨(R u49 Z2545 49),(R Z7163 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3756⟩,⟨⟨Z723,Z5136,Z723,Z723⟩,⟨Z1644,Z6158,Z1644,Z1644⟩,⟨(R u118 Z2899 118),Z7443,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z4142⟩,⟨⟨Z974,Z5296,Z974,Z974⟩,⟨Z2034,(R Z6752 u68 68),Z2034,Z2034⟩,⟨Z3124,(R Z7788 u108 108),Z3124,Z3124⟩,(R Z4402 u90 90)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4716 u48 48),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1283 u90 90),(R (R Z5565 u90 90) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2355,Z7006,Z2355,Z2355⟩,Z3524⟩,⟨⟨(R u79 Z557 79),(R (R Z4874 u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),(R (R Z5801 u102 102) u126 126),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2645,Z7220,Z2645,Z2645⟩,Z3873⟩,⟨⟨(R u79 Z757 79),(R Z5191 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),Z6346,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2961,Z7587,Z2961,Z2961⟩,Z4194⟩,⟨⟨Z990,(R Z5424 u90 90),Z990,Z990⟩,⟨Z2115,(R Z6776 u68 68),Z2115,Z2115⟩,⟨(R u63 Z3234 63),(R Z7833 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),Z5462,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u34 Z2154 34),(R Z6836 u68 68),(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u24 Z367 24),(R Z4778 u72 72),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1305,Z5636,Z1305,Z1305⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7048 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3613⟩,⟨⟨(R u79 Z659 79),Z5062,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R Z5966 u68 68),Z1500,Z1500⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7269,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z887 u22 22),(R (R Z5234 u90 90) u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1894 u33 33),Z6626,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u127 Z3051 127),(R Z7668 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4612 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R (R Z5505 u48 48) u126 126),Z1167,Z1167⟩,⟨Z2230,(R (R Z6877 u68 68) u108 108),Z2230,Z2230⟩,Z3395⟩,⟨⟨(R u65 Z449 65),(R (R Z4813 u72 72) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R Z5717 u102 102),Z1376,Z1376⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z7123 u108 108),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3686⟩,⟨⟨Z710,(R Z5103 u90 90),Z710,Z710⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨(R u127 Z2841 127),Z7350,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4038 u72 72)⟩,⟨⟨Z952,Z5266,Z952,Z952⟩,⟨Z2001,(R (R Z6726 u68 68) u108 108),Z2001,Z2001⟩,⟨Z3101,Z7722,Z3101,Z3101⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4674,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),(R Z5536 u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2327,Z6981,Z2327,Z2327⟩,Z3491⟩,⟨⟨(R u76 Z500 76),(R Z4846 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1409,(R Z5742 u126 126),Z1409,Z1409⟩,⟨Z2594,Z7171,Z2594,Z2594⟩,Z3823⟩,⟨⟨(R u79 Z742 79),Z5142,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),Z6186,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2920 49),(R Z7469 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4156 u102 102)⟩,⟨⟨Z978,Z5304,Z978,Z978⟩,⟨(R u36 Z2043 36),(R (R Z6759 u68 68) u108 108),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3162 127),Z7799,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4414 u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z4726 u126 126),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1289,(R (R Z5571 u90 90) u126 126),Z1289,Z1289⟩,⟨Z2365,(R Z7011 u108 108),Z2365,Z2365⟩,Z3553⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z4885 u48 48) u72 72),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1453,(R (R Z5812 u48 48) u102 102),Z1453,Z1453⟩,⟨(R u36 Z2666 36),Z7226,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3878⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5210,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,Z6438,Z1817,Z1817⟩,⟨Z2981,Z7604,Z2981,Z2981⟩,Z4204⟩,⟨⟨Z1011,(R (R Z5430 u90 90) u126 126),Z1011,Z1011⟩,⟨Z2131,(R Z6790 u68 68),Z2131,Z2131⟩,⟨(R u127 Z3249 127),(R Z7847 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4478 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4500 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5443,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u34 Z2138 34),(R Z6815 u68 68),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z318 15),(R Z4757 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1294,(R (R Z5586 u90 90) u126 126),Z1294,Z1294⟩,⟨Z2378,Z7021,Z2378,Z2378⟩,Z3572⟩,⟨⟨Z618,(R Z4891 u72 72),Z618,Z618⟩,⟨Z1471,(R Z5839 u48 48),Z1471,Z1471⟩,⟨Z2691,Z7237,Z2691,Z2691⟩,Z3884⟩,⟨⟨(R u79 Z794 79),Z5219,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1826 36),Z6490,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z7626 u108 108),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,Z4222⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4546,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u86 Z1110 86),(R Z5479 u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2181,(R Z6853 u68 68),Z2181,Z2181⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4799 u72 72) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5659 u48 48),Z1311,Z1311⟩,⟨(R Z2501 u108 108),Z7095,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3619⟩,⟨⟨Z691,Z5070,Z691,Z691⟩,⟨Z1507,(R Z5994 u68 68),Z1507,Z1507⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7282,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z917,Z5247,Z917,Z917⟩,⟨(R Z1919 u102 102),Z6662,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3063 127),(R Z7681 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4630,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5515 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u108 108),Z6908,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3454⟩,⟨⟨Z478,(R (R Z4823 u72 72) u90 90),Z478,Z478⟩,⟨Z1392,(R Z5723 u102 102),Z1392,Z1392⟩,⟨(R u113 Z2534 113),Z7144,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3722⟩,⟨⟨Z716,(R Z5113 u90 90),Z716,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6090,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2852 127),(R Z7389 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4048 u72 72) u126 126)⟩,⟨⟨Z966,(R Z5280 u102 102),Z966,Z966⟩,⟨Z2016,(R Z6735 u68 68),Z2016,Z2016⟩,⟨Z3115,(R Z7771 u108 108),Z3115,Z3115⟩,(R Z4376 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4692 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5552 u90 90) u102 102),Z1236,Z1236⟩,⟨Z2341,(R Z6987 u108 108),Z2341,Z2341⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4856 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1427,Z5750,Z1427,Z1427⟩,⟨(R u113 Z2623 113),(R Z7183 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3858⟩,⟨⟨(R u79 Z747 79),(R (R Z5161 u48 48) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 (R u34 Z1723 34) 36),Z6222,(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u113 Z2946 113),Z7571,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4170⟩,⟨⟨(R u24 Z983 24),(R (R Z5309 u48 48) u126 126),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6767 u68 68),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R Z3175 u126 126),(R Z7818 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4518 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),Z5451,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u34 Z2145 34),(R Z6822 u68 68),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z343 79),(R Z4769 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R Z5604 u48 48),Z1298,Z1298⟩,⟨(R (R Z2398 u102 102) u126 126),Z7031,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,Z3579⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4900 u48 48) u72 72) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z5858 u48 48),Z1491,Z1491⟩,⟨(R (R Z2697 u100 100) u114 114),Z7247,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6530,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z3018,Z7642,Z3018,Z3018⟩,(R Z4238 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4592 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z5490 u48 48),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6860 u68 68),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3326⟩,⟨⟨(R u1 Z426 1),(R (R Z4804 u72 72) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R (R Z5676 u48 48) u102 102),Z1363,Z1363⟩,⟨(R Z2505 u108 108),Z7101,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3641⟩,⟨⟨Z697,Z5091,Z697,Z697⟩,⟨Z1516,(R Z6018 u68 68),Z1516,Z1516⟩,⟨(R u63 Z2815 63),Z7321,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4022 u72 72)⟩,⟨⟨Z939,Z5256,Z939,Z939⟩,⟨(R u34 Z1929 34),(R Z6680 u108 108),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z3086,Z7706,Z3086,Z3086⟩,Z4348⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4646 u126 126),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1189 24),(R (R Z5523 u90 90) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u36 Z2250 36),(R Z6941 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3460⟩,⟨⟨Z484,(R (R Z4829 u72 72) u102 102),Z484,Z484⟩,⟨Z1396,Z5733,Z1396,Z1396⟩,⟨(R u113 Z2538 113),(R Z7158 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3738⟩,⟨⟨Z720,Z5127,Z720,Z720⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨Z2891,Z7425,Z2891,Z2891⟩,(R Z4134 u90 90)⟩,⟨⟨(R u24 Z971 24),(R (R Z5284 u102 102) u126 126),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2029,(R Z6747 u68 68),Z2029,Z2029⟩,⟨(R Z3121 u108 108),Z7778,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4392 u90 90)⟩⟩,⟨⟨⟨Z244,(R Z4708 u126 126),Z244,Z244⟩,⟨Z1274,(R (R (R Z5558 u90 90) u102 102) u126 126),Z1274,Z1274⟩,⟨Z2345,Z7002,Z2345,Z2345⟩,Z3517⟩,⟨⟨(R u79 Z551 79),(R (R Z4871 u72 72) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1437 76),(R Z5797 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2634 113),Z7215,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3864⟩,⟨⟨(R u79 Z751 79),(R Z5177 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6330 u108 108),Z1808,Z1808⟩,⟨(R u113 Z2955 113),Z7577,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4184⟩,⟨⟨(R u24 Z987 24),(R Z5419 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z2108 u33 33),(R Z6772 u68 68),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3202 u54 54),Z7827,(R Z3202 u54 54),(R Z3202 u54 54)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1052 86),Z5458,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u34 Z2150 34),(R Z6832 u68 68),(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u24 Z356 24),(R Z4773 u72 72),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1302,(R (R Z5621 u48 48) u102 102),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7042,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3593⟩,⟨⟨(R u79 Z656 79),(R Z5059 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R Z5954 u68 68),Z1496,Z1496⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7262,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5231 u48 48) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1838 36),(R Z6610 u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z3045 127),Z7657,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4602 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5496,Z1129,Z1129⟩,⟨Z2193,(R Z6868 u68 68),Z2193,Z2193⟩,Z3380⟩,⟨⟨(R u65 Z441 65),(R Z4810 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z5692 u126 126),Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z7107,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3682⟩,⟨⟨Z706,(R Z5098 u48 48),Z706,Z706⟩,⟨(R u86 Z1534 86),Z6034,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 Z2834 127),Z7340,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4032 u72 72)⟩,⟨⟨Z949,Z5262,Z949,Z949⟩,⟨(R u34 Z1942 34),(R Z6715 u68 68),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z3094,Z7714,Z3094,Z3094⟩,(R Z4356 u48 48)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4660 u48 48),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1199 24),(R (R Z5531 u90 90) u126 126),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2318,Z6973,Z2318,Z2318⟩,Z3467⟩,⟨⟨Z492,(R Z4838 u72 72),Z492,Z492⟩,⟨Z1403,Z5738,Z1403,Z1403⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z7164 u108 108),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3763⟩,⟨⟨(R u15 Z726 15),(R Z5137 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),Z6166,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2902,Z7454,Z2902,Z2902⟩,Z4146⟩,⟨⟨(R u24 Z975 24),(R Z5297 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u36 Z2036 36),(R Z6753 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3127 63),(R Z7790 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4408 u48 48) u90 90)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z4720 u48 48) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5566 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2356,Z7008,Z2356,Z2356⟩,Z3525⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1442 u90 90),(R Z5802 u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2647,Z7221,Z2647,Z2647⟩,Z3874⟩,⟨⟨(R u15 Z760 15),(R Z5192 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),Z6406,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,Z7597,Z2965,Z2965⟩,(R Z4198 u90 90)⟩,⟨⟨Z998,(R (R Z5427 u48 48) u90 90),Z998,Z998⟩,⟨Z2121,(R Z6778 u68 68),Z2121,Z2121⟩,⟨(R u63 Z3237 63),(R Z7836 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4468 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4538 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1063,(R Z5463 u126 126),Z1063,Z1063⟩,⟨(R u34 Z2156 34),(R Z6838 u68 68),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u24 Z369 24),(R (R Z4780 u48 48) u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1306,Z5641,Z1306,Z1306⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7050,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3614⟩,⟨⟨(R u79 Z660 79),(R Z5064 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1501,(R Z5968 u68 68),Z1501,Z1501⟩,⟨(R u113 Z2738 113),(R Z7273 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4002 u72 72)⟩,⟨⟨Z888,Z5236,Z888,Z888⟩,⟨(R Z1896 u33 33),Z6630,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u127 Z3056 127),Z7670,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4316 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4616 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,Z5506,Z1168,Z1168⟩,⟨Z2235,(R Z6878 u68 68),Z2235,Z2235⟩,Z3417⟩,⟨⟨(R u65 Z450 65),(R (R Z4815 u72 72) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z5719 u102 102),Z1382,Z1382⟩,⟨(R u113 Z2530 113),Z7127,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3688⟩,⟨⟨Z712,(R Z5104 u90 90),Z712,Z712⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6058,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),Z7352,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4040 u72 72)⟩,⟨⟨Z960,(R Z5267 u126 126),Z960,Z960⟩,⟨Z2002,(R Z6728 u68 68),Z2002,Z2002⟩,⟨Z3106,(R Z7724 u108 108),Z3106,Z3106⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5538 u48 48) u90 90),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2329,Z6983,Z2329,Z2329⟩,Z3493⟩,⟨⟨(R Z510 u90 90),(R (R Z4850 u72 72) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1412,(R Z5743 u48 48),Z1412,Z1412⟩,⟨(R u49 Z2598 49),Z7176,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3830⟩,⟨⟨(R u79 Z743 79),(R Z5144 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z6190,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2921 49),Z7478,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4158⟩,⟨⟨Z979,Z5305,Z979,Z979⟩,⟨(R u36 Z2049 36),(R Z6761 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3163 127),Z7807,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4416 u90 90)⟩⟩,⟨⟨⟨Z300,(R Z4732 u126 126),Z300,Z300⟩,⟨Z1290,(R (R Z5573 u48 48) u90 90),Z1290,Z1290⟩,⟨Z2366,Z7012,Z2366,Z2366⟩,Z3555⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4886 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1464,(R (R (R Z5813 u48 48) u102 102) u126 126),Z1464,Z1464⟩,⟨(R u36 Z2667 36),Z7227,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3879⟩,⟨⟨(R u79 Z787 79),Z5211,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6450,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2984,Z7606,Z2984,Z2984⟩,Z4208⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z5432,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2133,(R Z6809 u68 68),Z2133,Z2133⟩,(R u127 Z3250 127),Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21000 ok21000)
