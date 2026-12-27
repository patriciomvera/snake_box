import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s25012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927848737165393964) (lf 57349) (lf 57349)) (node (lf 11544100996) (lf 963864884029161516) (lf 11544100996) (lf 11544100996)) (node (lf 64327135158341) (lf 990893082486964236) (lf 64327135158341) (lf 64327135158341)) (lf 16846250203)) (node (node (lf 2885787659) (lf 819734300642705424) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 1004393985495842824) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510666338460) (lf 11945869362) (lf 121510666338460) (lf 121510666338460)) (lf 3178761)) (node (node (lf 1204243) (lf 1080958476085461016) (lf 1204243) (lf 1204243)) (node (lf 136901614297257) (lf 1098983323848310826) (lf 136901614297257) (lf 136901614297257)) (node (lf 7181262891) (lf 14765654076) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 14698111115) (lf 1116978477548437532) (lf 14698111115) (lf 14698111115)) (node (lf 15638077639) (lf 1099000917779185732) (lf 15638077639) (lf 15638077639)) (lf 66528306159701) (lf 3383707))) (node (node (node (lf 872488965) (lf 1135014320159031342) (lf 872488965) (lf 872488965)) (node (lf 1035927981128999046) (lf 837765192497971246) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16443416725) (lf 9003056020057410568204) (lf 16443416725) (lf 16443416725)) (lf 1056891)) (node (node (lf 3020038157) (lf 756683906530738192) (lf 3020038157) (lf 3020038157)) (node (lf 16308986035) (lf 1044940126038065160) (lf 16308986035) (lf 16308986035)) (node (lf 942187) (lf 13288128572) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 1135009369000722456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 1802431) (lf 35738222026781) (lf 35738222026781)) (node (lf 16108044460) (lf 8560235117180634153034) (lf 16108044460) (lf 16108044460)) (lf 3359063)) (node (node (lf 121506840682637) (lf 9297933724652820332584) (lf 121506840682637) (lf 121506840682637)) (node (lf 6107553867) (lf 76974940848136) (lf 6107553867) (lf 6107553867)) (lf 16980582645) (lf 954870333050617872))) (node (node (node (lf 1006706695) (lf 1135014320964337722) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 1080963973643763766) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16577650839) (lf 990893083023835156) (lf 16577650839) (lf 16577650839)) (lf 2023663)) (node (node (lf 774704907479523460) (lf 9297996761853464100880) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93694038668630720082395158) (lf 1004403881905946644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7047274567) (lf 115462277578826) (lf 7047274567) (lf 7047274567)) (lf 3391789)) (node (node (lf 14295474325) (lf 756690503600504860) (lf 14295474325) (lf 14295474325)) (node (lf 1564847) (lf 1098983324385181746) (lf 1564847) (lf 1564847)) (lf 16040911055) (lf 3162467)) (node (node (lf 1319063) (lf 9297996775047603634216) (lf 1319063) (lf 1319063)) (node (lf 1504262753983479822) (lf 127552476479496) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16577650871) (lf 119859854393368))) (node (node (node (lf 13745036271623) (lf 1080980471888609364) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944579064430763) (lf 1135020364117164096) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 138003542139083) (lf 134151559610406) (lf 138003542139083) (lf 138003542139083)) (lf 8657969217)) (node (node (lf 7600842263877932630150) (lf 774711497837576216) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1004403883113906214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196226605860044900) (lf 1098979471933276216) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359035)) (node (node (lf 31338296188937) (lf 9297933718055750565916) (lf 31338296188937) (lf 31338296188937)) (node (lf 116561454579844) (lf 107764957872188) (lf 116561454579844) (lf 116561454579844)) (lf 1990771) (lf 3277173)) (node (node (lf 4362346525) (lf 7600842279266732589100) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 101164465455116) (lf 1728595) (lf 1728595)) (lf 141303956185273) (lf 1135014318951071772)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971124496269356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1135001672419377196) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832804051) (lf 114358605021196) (lf 14832804051) (lf 14832804051)) (lf 2072701)) (node (node (lf 11476770955) (lf 1116971880478343184) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 860285394489851912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827035) (lf 14765408306) (lf 1827035) (lf 1827035)) (lf 3326217)) (node (node (lf 5570207763) (lf 95661806960664) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 1564732) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925291) (lf 990902981849858116) (lf 1925291) (lf 1925291)) (lf 3342663)) (node (node (lf 33537051025429) (lf 9298113862040845713436) (lf 33537051025429) (lf 33537051025429)) (node (lf 15637995657) (lf 1044943978019749958) (lf 15637995657) (lf 15637995657)) (lf 66528306045013) (lf 13086752803))) (node (node (node (lf 4630618117) (lf 954870335600754742) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 954858784151830574) (lf 57728185999399) (lf 57728185999399)) (node (lf 9003002017000365523092) (lf 97866467393556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974959)) (node (node (lf 86321394720907) (lf 6420241635954756255760) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515699) (lf 14966423564) (lf 1515699) (lf 1515699)) (node (lf 1990887) (lf 15570108476) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 15944596496389) (lf 131948912050200) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723570860061) (lf 16376127604) (lf 68723570860061) (lf 68723570860061)) (lf 7584211047) (lf 3359067)) (node (node (lf 990879889489084564) (lf 7822203205952626606120) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053962173398212802) (lf 7231790284410349322248) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2023543) (lf 1116999919636250640))) (node (node (node (lf 4764852231) (lf 119859854393408) (lf 4764852231) (lf 4764852231)) (node (lf 58827026571307) (lf 9150539923744552026166) (lf 58827026571307) (lf 58827026571307)) (node (lf 2040023) (lf 936859783100186644) (lf 2040023) (lf 2040023)) (lf 1958079)) (node (node (lf 5301723147) (lf 1080943082922835984) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957911) (lf 891817739512496148) (lf 101717107957911) (lf 101717107957911)) (node (lf 6912794663) (lf 14094565458) (lf 6912794663) (lf 6912794663)) (lf 3195187)) (node (node (lf 5838675991) (lf 9150341751067296202780) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568800) (lf 1004410481391730744) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1974385) (lf 3178857)) (node (node (lf 1269911) (lf 1080956277062369320) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 9002893888271801679880) (lf 131405532717255) (lf 131405532717255)) (lf 70926621122665) (lf 878294296783290396))) (node (node (node (lf 9740061028098481635332) (lf 1080981571400237142) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 1117024657037197376) (lf 1417261) (lf 1417261)) (node (lf 120410684874907) (lf 11408998442) (lf 120410684874907) (lf 120410684874907)) (lf 17249018097)) (node (node (lf 1224996691971784712) (lf 92363272028184) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 1004418176765280294) (lf 66524816023607) (lf 66524816023607)) (node (lf 13282196226605860028456) (lf 9002893914660080746552) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3350935)) (node (node (lf 1946378251) (lf 6863008536317934354460) (lf 1946378251) (lf 1946378251)) (node (lf 12027736546106338197510) (lf 122609103093820) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7718199347) (lf 3375481)) (node (node (lf 270361) (lf 7822239236948668891180) (lf 270361) (lf 270361)) (node (lf 63227757748243) (lf 111060070252556) (lf 63227757748243) (lf 63227757748243)) (lf 2056315) (lf 878304193193394216)))) (node (node (node (node (lf 1597573) (lf 878304193596047406) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 9150539918246993887276) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510330785989) (lf 7453376395475658784780) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227619388)) (node (node (lf 11476885643) (lf 6862891436130552741904) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 122604673794056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2883616) (lf 108863999754296) (lf 2883616) (lf 2883616)) (lf 3490065)) (node (node (lf 10134659219) (lf 100059853537304) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 14966898758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846250155) (lf 1098999268511744068) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 10477894764999764770828) (lf 6715389554328785485864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1908933) (lf 122609641062482) (lf 1908933) (lf 1908933)) (lf 13724918087124272316500) (lf 878287698908119056))) (node (node (node (lf 13221568645) (lf 1116999922186387510) (lf 13221568645) (lf 13221568645)) (node (lf 11342766217) (lf 8855392014166615818286) (lf 11342766217) (lf 11342766217)) (node (lf 1540278906820018198) (lf 111060607123476) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2105591)) (node (node (lf 95117487743109) (lf 783705504295010320) (lf 95117487743109) (lf 95117487743109)) (node (lf 2007219) (lf 891817738975625228) (lf 2007219) (lf 2007219)) (node (lf 1990851) (lf 115461874925636) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 10182981044251920580612) (lf 1080980466318344216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570745373) (lf 882810542271004722) (lf 68723570745373) (lf 68723570745373)) (lf 7449927759) (lf 3318163)) (node (node (lf 270363) (lf 7600878305864728363048) (lf 270363) (lf 270363)) (node (lf 5033730061) (lf 93467615510536) (lf 5033730061) (lf 5033730061)) (lf 16712130803) (lf 107213926793240))) (node (node (node (lf 11208302727) (lf 954876383787122766) (lf 11208302727) (lf 11208302727)) (node (lf 102816082665643) (lf 1080966172667019322) (lf 102816082665643) (lf 102816082665643)) (node (lf 67626072694859) (lf 93469628776486) (lf 67626072694859) (lf 67626072694859)) (lf 8658067577)) (node (node (lf 9731956871) (lf 756690501989793816) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669463) (lf 945860935041040404) (lf 135802102669463) (lf 135802102669463)) (node (lf 16040911047) (lf 14765670482) (lf 16040911047) (lf 16040911047)) (lf 3326259)) (node (node (lf 12282159239) (lf 6862963500321660567580) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 122609506648120) (lf 614467) (lf 614467)) (lf 1657395039200723048) (lf 3342697)) (node (node (lf 1237135) (lf 8043735271623384268840) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297806) (lf 81373255860236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130805) (lf 878304192388087836))) (node (node (node (lf 9731907719) (lf 1117012567442522202) (lf 9731907719) (lf 9731907719)) (node (lf 1417387) (lf 9150566961834990714964) (lf 1417387) (lf 1417387)) (node (lf 9224371956933029675162) (lf 115460130095146) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 114908697043081) (lf 1116985074618007576) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953443865) (lf 12819185706) (lf 35737953443865) (lf 35737953443865)) (node (lf 136904835915945) (lf 120960239206456) (lf 136904835915945) (lf 136904835915945)) (lf 3473729)) (node (node (lf 6107389979) (lf 7600896313666168111132) (lf 6107389979) (lf 6107389979)) (node (lf 13893165191) (lf 891820491177246788) (lf 13893165191) (lf 13893165191)) (lf 16443662515) (lf 3187075)) (node (node (lf 10805813393) (lf 837764092986343468) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 127552744914956) (lf 133605361377491) (lf 133605361377491)) (lf 8255266907) (lf 963877533915988008)))) (node (node (node (node (lf 1204363) (lf 963877534318641198) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 9298276000423524368428) (lf 127005875298439) (lf 127005875298439)) (node (lf 16443482325) (lf 120960238845964) (lf 16443482325) (lf 16443482325)) (lf 17249050869)) (node (node (lf 1155085) (lf 9297861653864642740240) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 1004413776705437704) (lf 12550856883) (lf 12550856883)) (node (lf 843877) (lf 14765457464) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 12013723795) (lf 1116992771199516696) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 1704127) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980467885) (lf 120960239353930) (lf 16980467885) (lf 16980467885)) (lf 3490127)) (node (node (lf 121506572230805) (lf 7822194198753371848744) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638077577) (lf 1099000918718709842) (lf 15638077577) (lf 15638077577)) (lf 16712114419) (lf 878301992559493136))) (node (node (node (lf 1220741) (lf 963877535123947578) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 9150422830154240180278) (lf 128104447402121) (lf 128104447402121)) (node (lf 16577650899) (lf 127553281785876) (lf 16577650899) (lf 16577650899)) (lf 2056439)) (node (node (lf 702640716170477700) (lf 8855256889685120040976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2007189) (lf 12819005460) (lf 2007189) (lf 2007189)) (node (lf 7852564549) (lf 13960265798) (lf 7852564549) (lf 7852564549)) (lf 3309863)) (node (node (lf 117108525670547) (lf 1135043453861691416) (lf 117108525670547) (lf 117108525670547)) (node (lf 516151) (lf 122609506598962) (lf 516151) (lf 516151)) (lf 16175194319) (lf 3473761)) (node (node (lf 188431) (lf 837761893963087912) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 107761266884616) (lf 1695823) (lf 1695823)) (lf 16577880279) (lf 13086752792))) (node (node (node (lf 11208417415) (lf 1117005970372755534) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 9298239979323086733370) (lf 102816082649227) (lf 102816082649227)) (node (lf 1558312547386998810) (lf 108862791794726) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 8658034801)) (node (node (lf 13892706443) (lf 85766202163224) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1099000914557960212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15503777959) (lf 114361155158066) (lf 15503777959) (lf 15503777959)) (lf 3522871)) (node (node (lf 13745439023113) (lf 7895981168451274506268) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 122610311954488) (lf 1663171) (lf 1663171)) (lf 17248952553) (lf 3506545)) (node (node (lf 8191210140627507527822) (lf 9150548923247225389096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027448465) (lf 8560036924712169029644) (lf 14027448465) (lf 14027448465)) (lf 17249018101) (lf 963877533110681628))) (node (node (node (lf 11342520453) (lf 1135043458626453624) (lf 11342520453) (lf 11342520453)) (node (lf 25841409253391) (lf 14966980671) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733455517) (lf 7748461266753439596586) (lf 121510733455517) (lf 121510733455517)) (lf 3350935)) (node (node (lf 936828446616682632) (lf 837764092583575576) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11511056563710617518104) (lf 882810541734133802) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 16175145129) (lf 114362363183164) (lf 16175145129) (lf 16175145129)) (lf 3178821)) (node (node (lf 14698127515) (lf 927827290380304412) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 1004418178778546244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16846315699) (lf 3416479)) (node (node (lf 417827) (lf 9150422824656682041388) (lf 417827) (lf 417827)) (node (lf 8929188018558074372242) (lf 828739301277106188) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599003) (lf 1135014319756378152))))) (node (node (node (node (node (lf 155653) (lf 954870334929666092) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 981879282807078956) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 8560117989505461846028) (lf 46734814781461) (lf 46734814781461)) (lf 16846250171)) (node (node (lf 5033517067) (lf 79169132363792) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 860280996443275272) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135028616763703452) (lf 107764085456946) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211529)) (node (node (lf 1543675923) (lf 1116987273641295896) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 12819251250) (lf 16711622825) (lf 16711622825)) (node (lf 1958123) (lf 134154378182716) (lf 1958123) (lf 1958123)) (lf 3162439)) (node (node (lf 14698373275) (lf 1134992876326354972) (lf 14698373275) (lf 14698373275)) (node (lf 14027382921) (lf 122609506762822) (lf 14027382921) (lf 14027382921)) (lf 68727329415253) (lf 3441023))) (node (node (node (lf 1409359877) (lf 878304194132918326) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 7822257252446690033710) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134705007206597) (lf 91269397528596) (lf 134705007206597) (lf 134705007206597)) (lf 1056879)) (node (node (lf 3020005381) (lf 7822176171160722800656) (lf 3020005381) (lf 3020005381)) (node (lf 16308920467) (lf 1098983321566609416) (lf 16308920467) (lf 16308920467)) (node (lf 876611) (lf 13556596796) (lf 876611) (lf 876611)) (lf 3490077)) (node (node (lf 1220629) (lf 113254932676632) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 1827036) (lf 68723839311931) (lf 68723839311931)) (node (lf 16913350828) (lf 1044956073385853002) (lf 16913350828) (lf 16913350828)) (lf 3408215)) (node (node (lf 121506572181645) (lf 6862972514117985091624) (lf 121506572181645) (lf 121506572181645)) (node (lf 7181295691) (lf 6789032397843495747592) (lf 7181295691) (lf 7181295691)) (lf 16712114389) (lf 963877532305375248))) (node (node (node (lf 1543577607) (lf 113262784528448) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 1116992771199598646) (lf 1400875) (lf 1400875)) (node (lf 118211661586583) (lf 9002839851673342902292) (lf 118211661586583) (lf 118211661586583)) (lf 2023647)) (node (node (lf 1171471) (lf 927820693310537744) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 105013293056020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 14765604938) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 954848892909928580) (lf 7600815248872875294748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11806492703664705601592) (lf 105015708975160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040911023) (lf 3195235)) (node (node (lf 1319055) (lf 927833887450071080) (lf 1319055) (lf 1319055)) (node (lf 1504262753983447054) (lf 134149546344456) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 9150697582724241866934) (lf 131954482479128))) (node (node (node (lf 22541666230281) (lf 1117009268907638868) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981860438154) (lf 1080980466318344256) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510733373595) (lf 891803990382575654) (lf 121510733373595) (lf 121510733373595)) (lf 1056833)) (node (node (lf 1187857) (lf 783718697226534936) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1004410480183771174) (lf 1515577) (lf 1515577)) (node (lf 13282160193960349040680) (lf 936856486981173304) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391803)) (node (node (lf 10330428900450345598996) (lf 783712101364776988) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 122608700391484) (lf 1630279) (lf 1630279)) (lf 7986913395) (lf 3309941)) (node (node (lf 270365) (lf 7822203208151649861676) (lf 270365) (lf 270365)) (node (lf 50033618231379) (lf 9395732492) (lf 50033618231379) (lf 50033618231379)) (lf 17249018041) (lf 878296496611885096)))) (node (node (node (node (lf 1106053) (lf 1116999921515298860) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 7822347323339725979692) (lf 96218610196615) (lf 96218610196615)) (node (lf 14295916741) (lf 945832893065166860) (lf 14295916741) (lf 14295916741)) (lf 68727732084797)) (node (node (lf 13624254603) (lf 6198808649475800924176) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 860288693024784392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827031) (lf 127555295051826) (lf 1827031) (lf 1827031)) (lf 3293453)) (node (node (lf 5570224147) (lf 954858784151683096) (lf 5570224147) (lf 5570224147)) (node (lf 33539064422427) (lf 13154902084) (lf 33539064422427) (lf 33539064422427)) (node (lf 16040943819) (lf 945870284111102020) (lf 16040943819) (lf 16040943819)) (lf 3375437)) (node (node (lf 33537319477269) (lf 9298239962830412316700) (lf 33537319477269) (lf 33537319477269)) (node (lf 1712325) (lf 1098987173548294214) (lf 1712325) (lf 1712325)) (lf 68727329300565) (lf 117660831105059))) (node (node (node (lf 4630683653) (lf 963877534855512118) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 963865983540789294) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 101165002326036) (lf 1761367) (lf 1761367)) (lf 974911)) (node (node (lf 95117487743115) (lf 774698305040252944) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416606357) (lf 1004400582834143244) (lf 12416606357) (lf 12416606357)) (node (lf 1892547) (lf 16375513148) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 46731190542357) (lf 136347495432216) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738221912093) (lf 16376389748) (lf 35738221912093) (lf 35738221912093)) (lf 7584211023) (lf 3391835)) (node (node (lf 990879889489084556) (lf 9150368779262130241576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 981897982089117834) (lf 7748299118475156291592) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147479) (lf 1135014318145765392))) (node (node (node (lf 4765048839) (lf 131954482479168) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 9150666024534118629430) (lf 32438747488267) (lf 32438747488267)) (node (lf 2040021) (lf 120960238911508) (lf 2040021) (lf 2040021)) (lf 1827007)) (node (node (lf 5301723143) (lf 1116971880478670864) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 1004411578487455764) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040927463) (lf 1802448) (lf 16040927463) (lf 16040927463)) (lf 3227955)) (node (node (lf 5838921751) (lf 9297915703657241051164) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 891817741928415288) (lf 1597507) (lf 1597507)) (lf 1657395039200723048) (lf 3211625)) (node (node (lf 1269903) (lf 1116985074618204200) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 990902977823326216) (lf 113813078204559) (lf 113813078204559)) (lf 66528306077753) (lf 878296495806578716))) (node (node (node (lf 9740061028098951421958) (lf 1117010368419266646) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 33538124898317) (lf 1135039055815114816) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003407855771) (lf 107763548586026) (lf 138003407855771) (lf 138003407855771)) (lf 141304157634800)) (node (node (lf 79724190736521) (lf 927833887449874456) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772715033) (lf 122610311807014) (lf 31339772715033) (lf 31339772715033)) (node (lf 136905372803303) (lf 990900782021263416) (lf 136905372803303) (lf 136905372803303)) (lf 3375425)) (node (node (lf 3959660571) (lf 819740898383806492) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 127556167467068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577896691) (lf 3424633)) (node (node (lf 4362346513) (lf 7896026213243641315372) (lf 4362346513) (lf 4362346513)) (node (lf 102158438002440724053245970) (lf 13959790604) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8389615707) (lf 107213658521640)))) (node (node (node (node (lf 1138823) (lf 107214061174830) (lf 1138823) (lf 1138823)) (node (lf 127004935774343) (lf 9298113870836938735660) (lf 127004935774343) (lf 127004935774343)) (node (lf 134705007206611) (lf 9002902897670079692812) (lf 134705007206611) (lf 134705007206611)) (lf 1711438235534573628)) (node (node (lf 13624369291) (lf 702640711002193936) (lf 13624369291) (lf 13624369291)) (node (lf 11289920815357227327522) (lf 882810539452432392) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 23623368736) (lf 111063023042616) (lf 23623368736) (lf 23623368736)) (lf 3178773)) (node (node (lf 10403094675) (lf 927841584031383576) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 13557555274) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 936859786455629894) (lf 15772246187) (lf 15772246187)) (lf 3408207)) (node (node (lf 10478020867438799962132) (lf 6862963506918730334248) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1613961) (lf 14765654207) (lf 1613961) (lf 1613961)) (lf 13724936101522781798484) (lf 878294295977984016))) (node (node (node (lf 10000375941) (lf 1135014320695902262) (lf 10000375941) (lf 10000375941)) (node (lf 15637749927) (lf 9150539919346505515054) (lf 15637749927) (lf 15637749927)) (node (lf 1540295949585891350) (lf 13959856148) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2105583)) (node (node (lf 95118293082253) (lf 7822203192758487072784) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443138197) (lf 1098983321835044876) (lf 16443138197) (lf 16443138197)) (node (lf 133056612319426) (lf 14765555780) (lf 133056612319426) (lf 133056612319426)) (lf 3211559)) (node (node (lf 10182981046450943836164) (lf 1117009263874179096) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11658900734477227884572) (lf 891817741525762098) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 7449731119) (lf 3375457)) (node (node (lf 270359) (lf 7822239234749645635624) (lf 270359) (lf 270359)) (node (lf 22280749124) (lf 97865662087176) (lf 22280749124) (lf 22280749124)) (lf 16712130791) (lf 107214061027352))) (node (node (node (lf 13355786375) (lf 963883583041880142) (lf 13355786375) (lf 13355786375)) (node (lf 96218878664843) (lf 1116994970222854202) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033349713947) (lf 101166210285606) (lf 50033349713947) (lf 50033349713947)) (lf 8658067569)) (node (node (lf 11745239183) (lf 774704900767711256) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 120959098060820) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911015) (lf 134154512400466) (lf 16040911015) (lf 16040911015)) (lf 3359031)) (node (node (lf 14429642887) (lf 774704902110019612) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 945860937456959544) (lf 680003) (lf 680003)) (lf 202318730371176) (lf 3285391)) (node (node (lf 1826967) (lf 8855392010868080934952) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125265038) (lf 666609714691473420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712130793) (lf 107212853215260))) (node (node (node (lf 11342520455) (lf 1135026965952036954) (lf 11342520455) (lf 11342520455)) (node (lf 11611234445) (lf 122606687084582) (lf 11611234445) (lf 11611234445)) (node (lf 9224371956933029609626) (lf 127554758180906) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3285391)) (node (node (lf 114909770817677) (lf 1134999473395925016) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023593) (lf 860285396771553322) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638257833) (lf 9002956965054864048184) (lf 15638257833) (lf 15638257833)) (lf 3506497)) (node (node (lf 10537361555) (lf 7822257242551085383708) (lf 10537361555) (lf 10537361555)) (node (lf 15503909063) (lf 1004411581708681284) (lf 15503909063) (lf 15503909063)) (lf 16577880275) (lf 3219847)) (node (node (lf 10805805200) (lf 7600896322462261133356) (lf 10805805200) (lf 10805805200)) (node (lf 133605092909203) (lf 134149814779916) (lf 133605092909203) (lf 133605092909203)) (lf 8255135803) (lf 981891932425502760)))) (node (node (node (node (lf 1597579) (lf 981891932828155950) (lf 1597579) (lf 1597579)) (node (lf 819750800968704134) (lf 819750793988456494) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832803989) (lf 1098992667683880972) (lf 14832803989) (lf 14832803989)) (lf 17249050845)) (node (node (lf 1140957189) (lf 6346436645261274316816) (lf 1140957189) (lf 1140957189)) (node (lf 12282388627) (lf 122609506254856) (lf 12282388627) (lf 12282388627)) (node (lf 876645) (lf 127555697705016) (lf 876645) (lf 876645)) (lf 3326229)) (node (node (lf 12013756563) (lf 1135007169977434136) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 1827024) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980517037) (lf 1044949476316086346) (lf 16980517037) (lf 16980517037)) (lf 3539279)) (node (node (lf 121506572230797) (lf 7895981175048344272936) (lf 121506572230797) (lf 121506572230797)) (node (lf 1908873) (lf 134155184103540) (lf 1908873) (lf 1908873)) (lf 139104664576213) (lf 878304191582781456))) (node (node (node (lf 13221666949) (lf 981891933633462330) (lf 13221666949) (lf 13221666949)) (node (lf 12416524425) (lf 9297996782744185028662) (lf 12416524425) (lf 12416524425)) (node (lf 14430134423) (lf 134150351650836) (lf 14430134423) (lf 14430134423)) (lf 2056431)) (node (node (lf 774698310208405636) (lf 9150404794865009737744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134152768077972) (lf 14966489108) (lf 134152768077972) (lf 134152768077972)) (node (lf 1892455) (lf 115462009143366) (lf 1892455) (lf 1892455)) (lf 3326247)) (node (node (lf 14295408787) (lf 6346436651858344083484) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 945860937054306354) (lf 516143) (lf 516143)) (lf 16175194287) (lf 3490145)) (node (node (lf 516111) (lf 7600896320263237877800) (lf 516111) (lf 516111)) (node (lf 61028197556295) (lf 111059801817096) (lf 61028197556295) (lf 61028197556295)) (lf 16577880247) (lf 113262784528408))) (node (node (node (lf 13356032135) (lf 1135020368882270286) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 9298276008120105762874) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510733439179) (lf 13960003622) (lf 121510733439179) (lf 121510733439179)) (lf 1056889)) (node (node (lf 11745222791) (lf 954848888546885656) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 12819152934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870068535266164902) (lf 882806686598266936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211577)) (node (node (lf 31337759301641) (lf 8043555121041219354652) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 1044940129259290680) (lf 1728707) (lf 1728707)) (lf 16175145169) (lf 3539313)) (node (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (node (lf 132505178595473) (lf 93467883945996) (lf 132505178595473) (lf 132505178595473)) (lf 16712114409) (lf 981891931620196380))) (node (node (node (lf 11342585993) (lf 702640708586242064) (lf 11342585993) (lf 11342585993)) (node (lf 11142328850567594852390) (lf 1004379691844468744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 139103053766813) (lf 9002839863767970807850) (lf 139103053766813) (lf 139103053766813)) (lf 3449251)) (node (node (lf 936836693155233932) (lf 94562295316504) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11511308765289750265880) (lf 114362028474410) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16712016041) (lf 120959432949820) (lf 16712016041) (lf 16712016041)) (lf 3195205)) (node (node (lf 12550627475) (lf 954848888547180572) (lf 12550627475) (lf 12550627475)) (node (lf 1630405) (lf 122610312052804) (lf 1630405) (lf 1630405)) (lf 16309182643) (lf 3506557)) (node (node (lf 1417385) (lf 9297996777246626889772) (lf 1417385) (lf 1417385)) (node (lf 8929206032956583854226) (lf 7231952416195958210572) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980598971) (lf 878301994438541356))))) (node (node (node (node (node (lf 286725) (lf 963877534184423468) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1080958476085624876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158293) (lf 9002839847275296391180) (lf 64327135158293) (lf 64327135158293)) (lf 16846119099)) (node (node (lf 9597722763) (lf 954842291477086224) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 12818907144) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138553297944732) (lf 13960101938) (lf 138553297944732) (lf 138553297944732)) (lf 3260681)) (node (node (lf 1812111379) (lf 1135001672419213336) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475176) (lf 12819300408) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056427) (lf 7748524331441874059332) (lf 2056427) (lf 2056427)) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 7896161312436369653788) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1908935) (lf 1004418178912763974) (lf 1908935) (lf 1908935)) (lf 68727597867109) (lf 3506559))) (node (node (node (lf 4630585349) (lf 107214598045750) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 9150422825756193669166) (lf 1384489) (lf 1384489)) (node (lf 121510330671253) (lf 93468420816916) (lf 121510330671253) (lf 121510330671253)) (lf 1007735)) (node (node (lf 3020136461) (lf 9150341744470226436112) (lf 3020136461) (lf 3020136461)) (node (lf 133602945163411) (lf 1099000913752653832) (lf 133602945163411) (lf 133602945163411)) (node (lf 106994141370981130044981282) (lf 1703996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 15944596496403) (lf 116553870213144) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064438813) (lf 15570821224) (lf 33539064438813) (lf 33539064438813)) (node (lf 16913399980) (lf 134155184242804) (lf 16913399980) (lf 16913399980)) (lf 3424599)) (node (node (lf 720662262378037388) (lf 783718698434543656) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129207314800843) (lf 8559919828922833928200) (lf 129207314800843) (lf 129207314800843)) (lf 16980549845) (lf 981891930814890000))) (node (node (node (lf 2617319431) (lf 116561319460928) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 1135007169977516086) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798001593970114710) (lf 114359141892116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023615)) (node (node (lf 3154255887) (lf 954842291477413904) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 882810540257738772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7449927751) (lf 127556905664586) (lf 7449927751) (lf 7449927751)) (lf 3506479)) (node (node (lf 1237015) (lf 7822176177757792567324) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268288241696) (lf 122607895019576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040714415) (lf 3309923)) (node (node (lf 1564833) (lf 954855485616947240) (lf 1564833) (lf 1564833)) (node (lf 131405666967755) (lf 990893082218528776) (lf 131405666967755) (lf 131405666967755)) (lf 2039929) (lf 136352529055768))) (node (node (node (lf 9739988966106397196292) (lf 1135023667417153620) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578930204810) (lf 1117009263874179136) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 138003542139035) (lf 97867943788586) (lf 138003542139035) (lf 138003542139035)) (lf 17249050873)) (node (node (lf 10035172900632860393480) (lf 819747494782369816) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 1004411579695415334) (lf 35737953558569) (lf 35737953558569)) (node (lf 13282196222757368004648) (lf 7748515317645549535288) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506491)) (node (node (lf 10330428900450345598984) (lf 7600842270470639566876) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 47834057990151) (lf 108864469516348) (lf 47834057990151) (lf 47834057990151)) (lf 7852679251) (lf 3342709)) (node (node (lf 2214797329) (lf 6863008545114027376684) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 107761535320076) (lf 63228026216531) (lf 63228026216531)) (lf 16712016057) (lf 878297596123529256)))) (node (node (node (node (lf 1138821) (lf 1135014320024813612) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 9298086849239174463532) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443416787) (lf 120955674787852) (lf 16443416787) (lf 16443416787)) (lf 1711438235534573684)) (node (node (lf 11476787339) (lf 6346382602065745772560) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1004403881100640264) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 12348522552) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 5570256915) (lf 1116988373152940056) (lf 5570256915) (lf 5570256915)) (node (lf 67624059232299) (lf 14966882372) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040943787) (lf 120960239304772) (lf 16040943787) (lf 16040943787)) (lf 3391821)) (node (node (lf 33537319477261) (lf 9298275991627431346204) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638077637) (lf 1099000917913403462) (lf 15638077637) (lf 15638077637)) (lf 112434676557187077582389332) (lf 138551552344099))) (node (node (node (lf 9463472261) (lf 981891933365026870) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1116988373153087534) (lf 57728185999369) (lf 57728185999369)) (node (lf 65426781003847) (lf 9932603412) (lf 65426781003847) (lf 65426781003847)) (lf 14093889000144529899582)) (node (node (lf 95118293049483) (lf 7822194185559232315408) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443187379) (lf 860288693293219852) (lf 16443187379) (lf 16443187379)) (node (lf 1990891) (lf 111063828348996) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 10182728842672787832836) (lf 138546787123224) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311917) (lf 860288695843356722) (lf 68723839311917) (lf 68723839311917)) (lf 7584210991) (lf 3473755)) (node (node (lf 990878240020267148) (lf 6863008542915004121128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053955576127045770) (lf 9002677715489687502856) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8121147447) (lf 107212852920344))) (node (node (node (lf 9597689991) (lf 136352529055808) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 927843783054721082) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16644751572) (lf 990907376675209236) (lf 16644751572) (lf 16644751572)) (lf 9445859000902036996286)) (node (node (lf 5301985295) (lf 1134986279256588304) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 909832138022010900) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577798375) (lf 15570960488) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 12282159251) (lf 6420241642551826022428) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1004411580903374904) (lf 565315) (lf 565315)) (lf 202317723713640) (lf 3260777)) (node (node (lf 1564827) (lf 1134999473396121640) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125297862) (lf 120960238813192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13872528070710259515448) (lf 878297595318222876))) (node (node (node (lf 9740061028098951421956) (lf 1135024766928781398) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 164930771066892) (lf 1135043453861691456) (lf 164930771066892) (lf 164930771066892)) (node (lf 9224371956933029675210) (lf 111062083518506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162371)) (node (node (lf 114908697059469) (lf 954855485616750616) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279136297) (lf 1044957720237375526) (lf 66524279136297) (lf 66524279136297)) (node (lf 16175145191) (lf 936859785516105784) (lf 16175145191) (lf 16175145191)) (lf 3408193)) (node (node (lf 6107144219) (lf 7822239228152575868956) (lf 6107144219) (lf 6107144219)) (node (lf 14430101703) (lf 134153237332028) (lf 14430101703) (lf 14430101703)) (lf 16846332147) (lf 3449251)) (node (node (lf 270353) (lf 8855256905078282829868) (lf 270353) (lf 270353)) (node (lf 102158438020455122562727954) (lf 115458116829196) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8389615675) (lf 927848736896958504)))) (node (node (node (node (lf 1204359) (lf 927848737299611694) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 9150666019036560490540) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330785941) (lf 8560199054298754662412) (lf 121510330785941) (lf 121510330785941)) (lf 16980599029)) (node (node (lf 13624500363) (lf 7822122127965194256400) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 1004410478170505224) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 23623368736) (lf 13960151096) (lf 23623368736) (lf 23623368736)) (lf 3195157)) (node (node (lf 12013707411) (lf 954863182198259736) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 14966931530) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980517099) (lf 990902981984075846) (lf 16980517099) (lf 16980517099)) (lf 3440975)) (node (node (lf 10478020867438799962124) (lf 774711499179786280) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1908945) (lf 134155385569396) (lf 1908945) (lf 1908945)) (lf 13724936103172250566740) (lf 878296495001272336))) (node (node (node (lf 1155205) (lf 107214866481210) (lf 1155205) (lf 1155205)) (node (lf 101716168335497) (lf 9298113871936450363438) (lf 101716168335497) (lf 101716168335497)) (node (lf 1540295949585793046) (lf 115458653700116) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2105567)) (node (node (lf 95118293049477) (lf 819734301314039824) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515669) (lf 1004393986301149204) (lf 1515669) (lf 1515669)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3227943)) (node (node (lf 10182981046451145187332) (lf 1135023662652096536) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 532543) (lf 1004411580500721714) (lf 532543) (lf 532543)) (lf 16175194347) (lf 3408225)) (node (node (lf 270351) (lf 9150404808059149271080) (lf 270351) (lf 270351)) (node (lf 22280749068) (lf 101164197019656) (lf 22280749068) (lf 22280749068)) (lf 16712130775) (lf 107214597963800))) (node (node (node (lf 11208351879) (lf 981897981551394894) (lf 11208351879) (lf 11208351879)) (node (lf 129204361732267) (lf 1135009369000771642) (lf 129204361732267) (lf 129204361732267)) (node (lf 1558312547387064394) (lf 11140562982) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1056893)) (node (node (lf 13892722831) (lf 819740897712504856) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 1044940126843371540) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781959) (lf 16376365172) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 14429905047) (lf 7600833263271384809500) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 1004418177973239864) (lf 1614019) (lf 1614019)) (lf 16175194345) (lf 3457393)) (node (node (lf 1564815) (lf 9150539916047970631720) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905775456441) (lf 927848736091652124))) (node (node (node (lf 92918464454789) (lf 1117024662070427760) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417357) (lf 1826879) (lf 1417357) (lf 1417357)) (node (lf 9224371956382669815962) (lf 134151828045866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443)) (node (node (lf 720655664502898824) (lf 783720896249823256) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 860288695306485802) (lf 66524816023577) (lf 66524816023577)) (node (lf 16712081641) (lf 1044956072177893432) (lf 16712081641) (lf 16712081641)) (lf 3522881)) (node (node (lf 10537361547) (lf 8855274910680699322396) (lf 10537361547) (lf 10537361547)) (node (lf 14430036103) (lf 909834889686761540) (lf 14430036103) (lf 14430036103)) (lf 16577880243) (lf 3375485)) (node (node (lf 319523) (lf 7822257251347178405932) (lf 319523) (lf 319523)) (node (lf 8929206034056162730178) (lf 6789203536828359393292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599027) (lf 1080971124227833896)))) (node (node (node (node (lf 873778601320824964) (lf 1080971124630487086) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1035927981531660455) (lf 7822239238048180518958) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16443416773) (lf 990907376138338316) (lf 16443416773) (lf 16443416773)) (lf 16980549853)) (node (node (lf 24740957921293) (lf 6715371526736136437776) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 1004418174752014344) (lf 16308953267) (lf 16308953267)) (node (lf 942181) (lf 134152767569976) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 14161240211) (lf 102258876825624) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 14094426194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913400042) (lf 1098992671844630602) (lf 16913400042) (lf 16913400042)) (lf 3162451)) (node (node (lf 88521223348365) (lf 8855211866882985787432) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476048404616) (lf 1099005865245966440) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16980549875) (lf 107212047908880))) (node (node (node (lf 1613957) (lf 1080971125435793466) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 927841584031465526) (lf 15637881001) (lf 15637881001)) (node (lf 16577650887) (lf 7231952420594004721684) (lf 16577650887) (lf 16577650887)) (lf 2056415)) (node (node (lf 774704907479523466) (lf 837748699823554576) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 860285395295158292) (lf 1499191) (lf 1499191)) (node (lf 7449944167) (lf 14765572166) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 10537312389) (lf 6715371533333206204444) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 1004418177570586674) (lf 1564859) (lf 1564859)) (lf 16040943823) (lf 3514795)) (node (node (lf 10551816850932691550222) (lf 7822257249148155150376) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 43435743043599) (lf 13959757832) (lf 43435743043599) (lf 43435743043599)) (lf 16577781975) (lf 116561319460888))) (node (node (node (lf 7305658333200028598407) (lf 963886881576763476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204361715851) (lf 954876376337989696) (lf 129204361715851) (lf 129204361715851)) (node (lf 138003542139091) (lf 115459861659686) (lf 138003542139091) (lf 138003542139091)) (lf 8658034753)) (node (node (lf 13892706439) (lf 1116978477548142616) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 14966636582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1908841) (lf 945857082320977976) (lf 1908841) (lf 1908841)) (lf 3277113)) (node (node (lf 18143619751945) (lf 8855211860285916020764) (lf 18143619751945) (lf 18143619751945)) (node (lf 6778691653) (lf 1098983324787834936) (lf 6778691653) (lf 6778691653)) (lf 17248952529) (lf 3178869)) (node (node (lf 2214830105) (lf 9298275998224501112872) (lf 2214830105) (lf 2214830105)) (node (lf 16174948497) (lf 936842190377009164) (lf 16174948497) (lf 16174948497)) (lf 16712114361) (lf 1080971123422527516))) (node (node (node (lf 756683911430455428) (lf 756683904919994384) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328850567594852366) (lf 860268901815189512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103053717661) (lf 945870282366271530) (lf 139103053717661) (lf 139103053717661)) (lf 3482023)) (node (node (lf 936836693155233928) (lf 927836086473162776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12416639145) (lf 945860936517435434) (lf 12416639145) (lf 12416639145)) (node (lf 1117024664621465768) (lf 909835981346619452) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3260741)) (node (node (lf 14698111123) (lf 963856087936139292) (lf 14698111123) (lf 14698111123)) (node (lf 15637995717) (lf 1044942878508122180) (lf 15637995717) (lf 15637995717)) (lf 9224480056519836713138) (lf 3539325)) (node (node (lf 1384581) (lf 927836086473326636) (lf 1384581) (lf 1384581)) (node (lf 8929206034056095482002) (lf 936849886958518284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 878304193461829676))))) (node (node (node (node (node (lf 155655) (lf 981891932693938220) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1116987273641459756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 882782497342455820) (lf 64327135043605) (lf 64327135043605)) (lf 9298289549712696230074)) (node (node (lf 10403029131) (lf 1080943082922508304) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 14966390792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138553297895580) (lf 115460666966066) (lf 138553297895580) (lf 138553297895580)) (lf 3293449)) (node (node (lf 3422724115) (lf 819750793317302296) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 14966784056) (lf 1531963) (lf 1531963)) (node (lf 1925323) (lf 936859786321412164) (lf 1925323) (lf 1925323)) (lf 3293511)) (node (node (lf 1286173) (lf 8855392004271011168284) (lf 1286173) (lf 1286173)) (node (lf 1630345) (lf 120959568175174) (lf 1630345) (lf 1630345)) (lf 68727597867093) (lf 107212047671312))) (node (node (node (lf 1409392645) (lf 927848737836482614) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 927837185984954414) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704470204565) (lf 936842190913880084) (lf 134704470204565) (lf 134704470204565)) (lf 1007727)) (node (node (lf 80999653353768227677749252) (lf 9297915697060171284496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089973376620322962) (lf 12818939916) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1925351) (lf 1802300) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 46730922074131) (lf 119852807749656) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723570860077) (lf 15571083368) (lf 68723570860077) (lf 68723570860077)) (node (lf 1957999) (lf 1098999269451268178) (lf 1957999) (lf 1957999)) (lf 3490135)) (node (node (lf 8117288054694580748428) (lf 7600842277067709333544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 81372987424776) (lf 129206509461643) (lf 129206509461643)) (lf 1135043461982863572) (lf 1080971122617221136))) (node (node (node (lf 4764803079) (lf 117660831105088) (lf 4764803079) (lf 4764803079)) (node (lf 25841543503883) (lf 9150512902146787754038) (lf 25841543503883) (lf 25841543503883)) (node (lf 1761493) (lf 990899680093700116) (lf 1761493) (lf 1761493)) (lf 1958111)) (node (node (lf 5301739535) (lf 981863889644290064) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 1004410478975811604) (lf 101717107957927) (lf 101717107957927)) (node (lf 7986798663) (lf 134153975529546) (lf 7986798663) (lf 7986798663)) (lf 3162419)) (node (node (lf 3691192343) (lf 8855193845887406506012) (lf 3691192343) (lf 3691192343)) (node (lf 11806492703664705601568) (lf 882810542673657912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8855513644349823500462) (lf 3342691)) (node (node (lf 1826977) (lf 981877083783823400) (lf 1826977) (lf 1826977)) (node (lf 114912858300559) (lf 7748515291257270468616) (lf 114912858300559) (lf 114912858300559)) (lf 66528440393785) (lf 138551552344088))) (node (node (node (lf 9740061023700435124228) (lf 981902379597906006) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053944579064422538) (lf 1135023662652096576) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003407855819) (lf 101166478721066) (lf 138003407855819) (lf 138003407855819)) (lf 17249050865)) (node (node (lf 1224996691971784716) (lf 837761893560287256) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558553) (lf 122609506500646) (lf 35737953558553) (lf 35737953558553)) (node (lf 13282196226605860044840) (lf 990899682509619256) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3326269)) (node (node (lf 1269787) (lf 7822203199355556839452) (lf 1269787) (lf 1269787)) (node (lf 12027664488512300269574) (lf 122608834625596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7852679219) (lf 3252619)) (node (node (lf 4362346521) (lf 819749694476828716) (lf 4362346521) (lf 4362346521)) (node (lf 50033618214931) (lf 108861046964236) (lf 50033618214931) (lf 50033618214931)) (lf 9445854497302812360888) (lf 878301994170105896)))) (node (node (node (node (lf 1204357) (lf 878301994572759086) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 8855392013067104190508) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295916693) (lf 990899679556829196) (lf 14295916693) (lf 14295916693)) (lf 14020102025499227619388)) (node (node (lf 13624270987) (lf 6715317483540607893520) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 105012487749640) (lf 32439284424723) (lf 32439284424723)) (node (lf 2883712) (lf 107764488110136) (lf 2883712) (lf 2883712)) (lf 3457297)) (node (node (lf 5570453523) (lf 837769590141796376) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 13289119814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846250187) (lf 990907379896434756) (lf 16846250187) (lf 16846250187)) (lf 3457357)) (node (node (lf 33537050976269) (lf 6420241649148895789096) (lf 33537050976269) (lf 33537050976269)) (node (lf 14027366537) (lf 1098989372571549770) (lf 14027366537) (lf 14027366537)) (lf 13724936103172250681444) (lf 107212047581200))) (node (node (node (lf 1122437) (lf 1080971125167358006) (lf 1122437) (lf 1122437)) (node (lf 12416524455) (lf 1135002771931004974) (lf 12416524455) (lf 12416524455)) (node (lf 47834326425623) (lf 107762072190996) (lf 47834326425623) (lf 47834326425623)) (lf 2105595)) (node (node (lf 86321394720901) (lf 9150359758868735950864) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466517) (lf 1004403881369075724) (lf 1466517) (lf 1466517)) (node (lf 1925315) (lf 13960249412) (lf 1925315) (lf 1925315)) (lf 3522847)) (node (node (lf 10182981046451145187346) (lf 1117005965339246616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311901) (lf 122607492366386) (lf 68723839311901) (lf 68723839311901)) (lf 7449960527) (lf 3490139)) (node (node (lf 990879889489035404) (lf 819747495453573160) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1053962173196812426) (lf 91268592222216) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7986667575) (lf 107213658325016))) (node (node (node (lf 10134560903) (lf 138551552344128) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 954865381221597242) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794139) (lf 1098999265290518548) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 9731956875) (lf 9150539902853831098384) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 122609506353172) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638257831) (lf 16376266868) (lf 15638257831) (lf 15638257831)) (lf 3309875)) (node (node (lf 14429642899) (lf 6715389547731715719196) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 909832140437930040) (lf 581699) (lf 581699)) (lf 202318730371182) (lf 3309929)) (node (node (lf 1826971) (lf 9150512894450206359592) (lf 1826971) (lf 1826971)) (node (lf 8191291231262545068174) (lf 9002956938666584981512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872528070710259417144) (lf 878301993364799516))) (node (node (node (lf 92918464454791) (lf 1080983770423492698) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234445) (lf 9150539936938691559502) (lf 11611234445) (lf 11611234445)) (node (lf 8191345281055680184474) (lf 13960036394) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3187075)) (node (node (lf 88520417976457) (lf 1080956277062172696) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136281) (lf 1099000915765919782) (lf 66524279136281) (lf 66524279136281)) (node (lf 16712016103) (lf 990902981044551736) (lf 16712016103) (lf 16712016103)) (lf 3440961)) (node (node (lf 3959644179) (lf 9150404801462079504412) (lf 3959644179) (lf 3959644179)) (node (lf 15503843527) (lf 134155384815676) (lf 15503843527) (lf 15503843527)) (lf 16443662547) (lf 3506553)) (node (node (lf 532513) (lf 9150404810258172526636) (lf 532513) (lf 532513)) (node (lf 102158438020456222074355730) (lf 14765096972) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 8255332443) (lf 954870334661230632)))) (node (node (node (node (lf 1597575) (lf 954870335063883822) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9298239971626505338924) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832804037) (lf 945870280353005580) (lf 14832804037) (lf 14832804037)) (lf 16980599005)) (node (node (lf 7453250302387237781643) (lf 8855139796094808195088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 1004411577682149384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 23623368736) (lf 115461069619256) (lf 23623368736) (lf 23623368736)) (lf 3277077)) (node (node (lf 14161191059) (lf 1080963973643681816) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 1703999) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16175161517) (lf 945870284513755210) (lf 16175161517) (lf 16175161517)) (lf 3457359)) (node (node (lf 86322065875085) (lf 7600833269868454576168) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712265) (lf 1098993770618060882) (lf 1712265) (lf 1712265)) (lf 139104933028083) (lf 878297594512916496))) (node (node (node (lf 13221601413) (lf 954870335869190202) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 837769590544482358) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430134471) (lf 14765162516) (lf 14430134471) (lf 14430134471)) (lf 2105535)) (node (node (lf 6346382602072256233604) (lf 7822239221555506102288) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2007225) (lf 860280997248581652) (lf 2007225) (lf 2007225)) (node (lf 7047258181) (lf 134153572876356) (lf 7047258181) (lf 7047258181)) (lf 3260711)) (node (node (lf 10537312403) (lf 1117024657037197336) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 909832140035276850) (lf 516155) (lf 516155)) (lf 16175194343) (lf 3440993)) (node (node (lf 221199) (lf 9297978760649094119464) (lf 221199) (lf 221199)) (node (lf 22280699916) (lf 9127297032) (lf 22280699916) (lf 22280699916)) (lf 16712130743) (lf 107214866432024))) (node (node (node (lf 13355835527) (lf 1080977173353726030) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 9298086856935755857978) (lf 102815948431499) (lf 102815948431499)) (node (lf 1558312547387064346) (lf 107763280150566) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 8658067521)) (node (node (lf 11745222795) (lf 837755296490422296) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 1098983322371915796) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577781927) (lf 134155988795496) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 963870385950048390) (lf 7822194192156302082076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 120959098355768) (lf 1630403) (lf 1630403)) (lf 16175194321) (lf 3482023)) (node (node (lf 1826959) (lf 9298113868637915480104) (lf 1826959) (lf 1826959)) (node (lf 16174948559) (lf 6789149493632830849036) (lf 16174948559) (lf 16174948559)) (lf 16712130745) (lf 954870333855924252))) (node (node (node (lf 9731907717) (lf 1135039060579942512) (lf 9731907717) (lf 9731907717)) (node (lf 1433647) (lf 122608834625599) (lf 1433647) (lf 1433647)) (node (lf 139103053766869) (lf 7231952432688632627242) (lf 139103053766869) (lf 139103053766869)) (lf 3318163)) (node (node (lf 7674566190327676371080) (lf 819749693805658136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524279021593) (lf 105014769451050) (lf 66524279021593) (lf 66524279021593)) (node (lf 136905372803241) (lf 9003056044246666379320) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 12550643867) (lf 9150422815860589019164) (lf 12550643867) (lf 12550643867)) (node (lf 15503777927) (lf 122609506746436) (lf 15503777927) (lf 15503777927)) (lf 16846315731) (lf 3391869)) (node (node (lf 352291) (lf 8855274919476792344620) (lf 352291) (lf 352291)) (node (lf 8043744303020015894674) (lf 936846588423585804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019) (lf 1116999921246863400)))) (node (node (node (node (lf 1089541) (lf 1116999921649516590) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 9150404811357684154414) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295802005) (lf 1044956069225103372) (lf 14295802005) (lf 14295802005)) (lf 1153060609606975708)) (node (node (lf 1946296333) (lf 6862945479326081286160) (lf 1946296333) (lf 1946296333)) (node (lf 12550824083) (lf 122610311561224) (lf 12550824083) (lf 12550824083)) (node (lf 942183) (lf 13153894460) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 14161436819) (lf 954865381221548056) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026797) (lf 14966997074) (lf 35738222026797) (lf 35738222026797)) (node (lf 138554573144236) (lf 990907380299087946) (lf 138554573144236) (lf 138554573144236)) (lf 3293523)) (node (node (lf 121506840682645) (lf 9150359772062875484200) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (lf 16443662549) (lf 927848735286345744))) (node (node (node (lf 1105927) (lf 1116999922454822970) (lf 1105927) (lf 1105927)) (node (lf 15637749897) (lf 954863182198341686) (lf 15637749897) (lf 15637749897)) (node (lf 14430036119) (lf 7748461254658811691028) (lf 14430036119) (lf 14430036119)) (lf 2056383)) (node (node (lf 774704907278172292) (lf 7822257235954015617040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 860288693830090772) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986815079) (lf 13960298570) (lf 7986815079) (lf 7986815079)) (lf 3326251)) (node (node (lf 117108525670533) (lf 6862945485923151052828) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564855) (lf 1044940128856637490) (lf 1564855) (lf 1564855)) (lf 16040943791) (lf 3539297)) (node (node (lf 1319067) (lf 9150422822457658785832) (lf 1319067) (lf 1319067)) (node (lf 1504245711217672206) (lf 14765064200) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 16577781943) (lf 117660831105048))) (node (node (node (lf 1122313) (lf 981901280086278228) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 1117005965339246656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121510733439131) (lf 127554489745446) (lf 121510733439131) (lf 121510733439131)) (lf 1056881)) (node (node (lf 13892968591) (lf 1134992876326060056) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 1004400584578973734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642281) (lf 120958627577912) (lf 66528037642281) (lf 66528037642281)) (lf 3326265)) (node (node (lf 31337759285257) (lf 9150359765465805717532) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940565910645915652) (lf 1099000916973879352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1153054011731804368) (lf 3195253)) (node (node (lf 2214830097) (lf 783720897457799212) (lf 2214830097) (lf 2214830097)) (node (lf 131955422773392) (lf 97865930522636) (lf 131955422773392) (lf 131955422773392)) (lf 17249018089) (lf 1116999920441557020))) (node (node (node (lf 1138699) (lf 774698303697911824) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1004384089891045384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138553297944788) (lf 101167015591986) (lf 138553297944788) (lf 138553297944788)) (lf 3383707)) (node (node (lf 936836693155217544) (lf 954857684640038936) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16711622839) (lf 1044940128319766570) (lf 16711622839) (lf 16711622839)) (node (lf 1925227) (lf 120959835652156) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 12550627467) (lf 1080949679992602652) (lf 12550627467) (lf 12550627467)) (node (lf 1712327) (lf 1098986074036666436) (lf 1712327) (lf 1712327)) (lf 2007157) (lf 3359103)) (node (node (lf 1417349) (lf 954857684640202796) (lf 1417349) (lf 1417349)) (node (lf 1744981) (lf 7748461250260765179916) (lf 1744981) (lf 1744981)) (lf 16846315707) (lf 107213926957100))))))
set_option maxRecDepth 524288 in
private def p25012 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6f2353c6a9037919d635381bc801319d4004466d8cda0022212c03b084a0d82187c337061d0c4619b831087db0d4c1f64e0f8912383a701c1ef1c0537d61198df49bd70cf46f54d538912354a6e7c2311b9d34a61aa8d289b9b0d546e64db7867a36da6e5c35b1b9538d60f687149ad3198c6b44d958a0236526c4c57b1b1135be1ac8d6e9aef0d646bb4d63869e358a6aac3411aa91c1e19e87069a7b11ec69e428786820a1a1eac48d07a911b6244846c86c30d541b043ab86b20eaa1d4c35907510f3e24683ce879b12341e643d3891a0f4a16dc33f05b50b7e19f82de85c30cfc17043f586b60fd218ec33d06390c5e19e8316862b0cf418a43fd86b60ff21fbc35b07ed1116245844485b30cfc16c42dd867e0b721bcc35706f10eb61ac83ac875f0d641d743fb86b60fea23ac48908e911c6244847088df12242374473891211ca706c3571c1937061ad8dc09abf0cfc6af44278076109a719c38b01f138c629d855e9c5f03f402a821e9c5b058c715c7370d3f1db434f42898436088426982889c530a1406d80d300f9389e22f81d89c4b00ac1af4e238266364c1af4e218212290a393c73d0e4d1b563b686d49c3f094418a4e1d8b22386e1af8e198dfe1d8a70bc1071485385634c87629c27135c26785e69c2314542594e0f8302354a141c64d05060762706c05b09b20de2705c5fb0bea0a9a704c0db01ae00721afc34d06bd381e00882009c0b12ac00b821e9c07198c2494e01986e329c0c78bee9be7198c0958de51af237ca6ffc3211bdd37f62fc847b0c3d0fe61ad83f89bf70cac6f74df98682034c6aa4df7805e08026fac4cf0402002c1104df383c20c840b581928e47101468741b38cb637b41f187290e561e043bc87330e46124c0d984329be3078c39f81930d4b1bdc3524def83de37626f6c1710be6115e1f184569bd717ec18b4d759aea06426f4c5370a6a12ca6f3c7370ed71db43b54de583c6124a488c9111bca23a417488e49bcb0bd417789ae92230bdc17682f31221378e6f187af05ea1faa6f1c2f705e61ee26f0c0b30359377e26784fc9a4f03fc37c4d11989e34442018d2694870d3401581311b260d7a1fcc57b07f1246652189189bbb37543ef4ddb9b7626044bb831f12bd2b6656c8b9908062e02669ccb71876100c66943f9823e0fe2605c7f70f8a018c3d44c078fee213417887c497a7302c5e98403180d376633184931baf35ac1a34dd5909a0c8441f4dbb9b76281c19089f89ba700d413a82009ba312ac00b822086330cf418c4dcf805e014403e46bf8dd21afa521ca4305e20b9c4da4a4393960bac5214dcd807a0d8248cc91911e20b944954dcb822e0fea6e4c011002e01f26e3cdbf1b853716245844c9b8701441104dc18912122c1fa4dbf89ae134c3264dbd84a20c5a14ac1f9052936ee192832b14a536e61ad811707f136de2fd83189b6b0d6c1fc4db3840236c628c84b29b5f130402384e500d236b63a786878e621a1a6d5c7ed0f760bc44214da9899e08726d3c0c504fd0c6e19e831a9b4b0cf42fd831a9b4707c405980fa85170d041454da1896e13926cfc2871b3b150c29f84b29b3707dc040824e9b3312dc1af4d97845e0b741114d9583ee020c12746ff8e621bfa34cc7310d31364e380869b8dd21a6a6c8c03d04011b8626c86e09b1f133c0604d8d8cbe14b433e4d8b8cae0d1238ac65f09291b1e07f86928cff0304332864c8bc30d5c246848b06f117562ea85e10c990936041824c81ff1dc436340f981fe070c07c467b8e421c9433f867b0e661c5424a81b50785362608f83fc85870ce41614d878d061bea6b4c3351ad136161ab805701be0de26c1c01d1a7e0a9416e4d8184de35fe01a82009afb122c6a0801d02e60762361c7810d8535ee24a81911af31cd4350c7790d4103062fb85f5096502f605e800d018135de04583ac9aeb06dc0734d7382da11626b8c52d0aa10f4624680df07a135be04583ae9adb141c2904d6b8de61cee39e873a9ad307bc1a44d67867a180c29a864c835f122419e86050c9906b60d681bf035d359620381070265358e264804b06d51a0e3b986829ac317ec32646738ce61d842c94d5f8b82055416e4d5d8ab215543264d5b880a04240994d5983c6355e0de84930d4e1e0439946978ea61a5a6aac53b0515354e2fc8470816f022405b45df8ba6177c326467786b2144c04a83ac8ce312d434186870ce219dc3af874f0b22127c27247078c060c5a089c4b30a8e15b43264005800a000c3834111822604440ec4d4b8d8e1dc43ae46b19a961ac21e8c54507a135461a082889a9f12342a283d48e0f159c14a46bb891a0f4233cc6790d751c0e39887068cdf19bc3814d4d8e06352e3b887488e1f1d5c387442786aa109a36fc6790dbd352626083689a8f13943a5c6710e951b3633986cc8d671dcc3594427884e0d82142c34105091d9e3b886b08d7b1d9c35e4d45898613926a1c7390d1f1d5c3474d41829e054c00e4d3f82a2053400e4d3d8bf205e42384d3b81420ed2370c05b044106ee0dd81b70bda0c4430986e10f021dd21a3c335068d34e62968d378cbe07b469ac4950cfb1ce433e87550a9d01be0378075003934ce0e081c9035533be67383b119dd34c600b84ab044534be0e181cb035534b631b862f02ee0c62695c05500b20762694c03706c1) (q (ReplayFast.packedGroup 6 0xee41b44f538e96138a7a8cf45161d3d3e23f845b08893d362e2844c9d833b042724f4b8d3204ca7a4c4a9054d2e4e5c98dcc9e8f2204174888297270e2c20b8b929e8b0cfc1a08f4389b2016c1114f41894e3cfe00982229437286c17789089e7b15bc2d34f3b884634a279cc33d067e3cde08f857b054d3cd6283851c9e6729a41778a409e630f6c07e4f2f867a0d0448e8909048a23ea791c33d06823c8a796c33f13df281c17389ee9e570cf41a08e829e530ba41738f27826238542c84f2586120a5a791c08904bd3c862608f1f808e0daa78ec4c11b413c6e20e803180620d8278cc5670b213c5e19f834100a2086a78ac52d0a9d362e1ed8d8a9e270cdc2f6874287e70fcc22245758af215d2309c5ed0c253b0e00e8e091d853a660668e989e2316ac0a484348dd31cec374849503621162769c1ed018e3b4c24b4f0f82c61a7c39b84969e1b060c30284709d9f19547674f0b819e034400e430f82d617b41874f0987423462755c1ed1d553c1e2d7814b05893c160a485ab08651a9619486a48a971cdc39c876b0eaa173c314854a8db3125c77f86d90e7d3c0e69f801d05360b72780c1e302da35e277ac2ef1de93bfe17781470b5a0b1277ec15508893bee2f58e3c9df307a40b24ef78b5617324f5c147029227aa77ac1471de13bce0b981a49de3196c777c1e91c553bb60058013017d3ace06e85391d653bae0bb831a9c9b17fc30184b28dc738642c64311848a0c7c2f981711c9a0c4437186ec9dd30224773c50904c53b960bb8db69dc7350c0734ee181b6085414546ab8d56039a76fc1ed1dbb39f40744d578292355a76dc045040d3b1e2a28ec69db307441704ed786fe0f5276ac5eb0c253b4e1e08ed18e2e1ce2767c4931c721842766c3fd085106ee12281ba9d9738241454ec986b60d642374ec781be0a2a38dc6a90e351a960b585ed0d4a06526ccc0451b313b1611685509b33130c6cc4ec384a63542760c74b09493afe1048287050a19040e882de9c83037c7204ebd89ca1d2c37d4ebb873e0f5275cce3909253ade0e580fc9d6b060c18c4eb386e20f4a758c12b03213abe6a18e8c9d5b1cac39a46a3868e065435186f29d57031c0734e558c763952754c7210e66125a037c17302ea01ba6bec0af1af93a160b58e849d4f017c0b24ea582e605d400e4ea384060902742c3291d091aae34786aa9d431cac3894e9f82ee369274ec5b90c993a6e1d08e998a660f022bac5750c993a5e299827c9d2b14242904e8782ee3a1a749c39704813a4665983b119853a3e1288e5503963692746c0c501cd3a2e33a873309213a2632a84949ae31ce43aa868f0e661b0c062852d1ae21d8411580e89d0f094472a863b06353a162f683109d07142413042398a76034c2af823901f93a0632b83470c261d4c376423984723552715c4971c560592348c1b70d2139fe0b581950d421cd42484e7d9a86125a73dc6c30d1902c62f983a108b101d603a80b101f139e669f82de9cef181423a4e758a7639ce27c855e9ce302c4055801c9cdf16bc736c14b08691a461a3869101cd39ae06880fc9cd3034c72ac2511aa11df6329816d0bd60e843098e5508b11a9630986a50ef9399e03d80f89ccb05c422c4e6381a6368a730c051043d0e2606a83d30abe0e2407e4e3d8caa38f272fc17908e5397629583c09cb7072c07b4e598bd6116272bc38701f93956374877a8eeb07b42958d34837717b430981bb0eea1b0c13e455383061814239454d8aa6188c2a64e5183c23942729c9190de5394633083468d231a443794e4f81a63542726c663068d392e0698e429c93022c05f4d79832a35e424a4e478bf211ca3adc6f50eb5115e2f584568eb31cec3ac4e4581a60944721c53b1aa139062a28d509c7f14cc13f4e3d892638ee3098e398ea61cd271bcd4301d1387e379873b1c05378e37f86ac9b7b1afc3574da78e861cca6cfc3790739366600486ac9b2f06f43164d8b8a720f4a6c1c01300f935ee25c8e1c9acb17ac6b94d49818e03a2603c401185d1b96372865512331cec24947858a760a1a141c34105051e0e6cb821e8f030cfc6c141b38b5606ca3bfc3411b3d1de60f18d7a8eef196c2494773867a387a3b8c0251b311db66f18c068ec30cec6d34757868236f239ec91112311cc619a8d8a849b1404126472f869e352237bc02b1ac90a460fc829086930cd41a4427d867609f2127c1f7049d0dae1a7836a858b0ce4162420783ea081a102c1f5040909fe19d827e85830ce4160427b867609ea14bc1f9052d0a4e0fc8292868b0cd41a24343866a0d0a1f5c35307d50d9e1a7836686d30d3c1b443ef86a60fba354c6f70d511bd637b86f48db31bdc36c41bd8e7a06f2351c73d0d451c6639e87188dd31cf439746918e7a1a42373c6e90dcd1a2637486888da31ba436840098e620022345c7310d151c7e398871e8eab1d5c3aa47178eae1c5a392c76d0e491d4e3bc87768e571de4395470d8ef21c32371c7790dc51b063bc86c08e871e043a146758f0219d2394c7810e511c863c087208e231e0438846d38f021b4a3a3c7530ec11b763a986dc8db71dcc36d47418ee21d02336c7710cd91c763b8871c8c5b1e1431647458f0618b23a1c77f0c5912963a184a48e831d0425246af8e8e1292356c745094906f635681bc8d571aac0de46a98d5e) (ReplayFast.packedGroup 6 0x122c2448b42969715bc6e04b47834a12025a1c11707ed2afe2b3810706be1be438086fd01fe1a6c55f4b4186b6362259dc489091a1a8e28383a88d23027c0ef8653065e1a443514b378c0a060c18d4b33865e0ca448e400589721d743b180ff0dfe00141af4b319d222fba596cbd118620ec46174b0187ae0f4a57fc6671ac12bf60df8e5a95f717e42364af98a0e0eb257bc513075d2bd623f8179090d2bce23f848715b705e423a4ad78982011c1b44ad589863b6a569c4c109c92b462e08efc84af095c0bf8314959b006405f4ac588b6372a55fc747052e1bdc1948592957b006405d4ab783c21a8a368c5070a451abe14b86d10d5d2ace25685a68d8f041c01581310d8e0a5233cc6790e0123960af88e49563127c14a46938cda1a4a123c2b11652091c5854a9384de3c8a123ca93048e2a9a483c5cb1bb5091e56a857f1e720cf431b86451ba609d415782a9048e2adc57e8af515ee00ac2038109120e356c098815f150608fc2f38aff0b9636ea483c565080e1a643b185910b26172c3048aff0a4a156c57d4247960a2c2413a8dd3069a15fc19e86370c8a2ae458e802b080e15940848247047e179c59285cb1b76164470a8132848f2ae401f81f5067e0d04542804502be04c479786931e5219b447b8247120d2ab60af8a4295272a4c25c8b0a95270ac45944a8b802602ea53ec403163924462f283048e0b0ba417a89068d7f106c0a144a18b96164224ec0671b5a138a1b5c4c109c5092e2b78db4807f2b6c19f8341049600fa12fc55b1ad9092e1198da88493361c1af4083804a0d7c6c38066807f2e4c56d824b007e08bc582403f84960924592849d1eda3d1419f8341043608747ac803f0026005425384a90976020c5498a8b15120ad415b8a7d154600ac5584083867a0d0419f821d094e086c0098267097600fc7ac824b049209a424e8f4501062dc45a38b3115f20d3c15a82b703f22b145bf8b61020e159c184828f052e2dd47aa86ce81070cf41a0833f043a129c10d801304ce12ec2548015007e3d64125824904d22c9424e8f45004a020c4888ab1157a12842b4836b16962bd45a98b430612097c38486bf1b3636545568b4f0e0a35ba1b5c33d06820cfc10e84a70436004c13384bb0952005401f8f45056e2e2c5808b6d172e0c2412f87090d7e366c6ca8ab3171e35bc22d8b9a84bf18fc0e6836906d60ee421583ad04bd2af60fc834d067a0d0419f821d094e086c0098267097600fc7a28abd06be1be433780ff0e822afc15b8ad716022db40838f24957f0cf41a0826716962bd41b4850107720eb45a74abd83f20d3419e8341067e0874253821b0026099c25d84a9002a00fc7a283ff157a2d2c57a8abf08062d5c5a98db507f6116c2158b4f06d61404561c7030d592af61ff81f9069a0cf41a0833f043a129c10d801304ce12ec2548015056e2b5c5808b6d08060c245cd8b97051e0fec22d8b8e956309a448881f9069a0cf41a08267067e159c55883050b8a38741ff840708022b0c5698ad107f6116c5668ab706120a3a558c57f057524460fc834d067a0d0413382b505722d2c57a8b5d1686159c184828f169e0eb41d783b90e5e1c243688297021e2d4c382c45b16ad0fa63398704851f14046de8d94810700947a2834d067a0d0419f821d094e086c0098267097612a400a803f1eb2092c24e863f039a2ccc5968af3056a0adc0fb8abd1682101c1af86f90cde0da41b583b908560eb459b850101061d0433683e91676097e6da83fd081211ca125cb25093a3db47a28637067e19141a082e316162ac410d821d1eb200fc00984a70976092c5998a89004a08b41478daf02be1cf412f8abc851f0cfc488424b867a0d04133833f150a00941168b6516b608b401281f9069a0b8c19e8637067e19141a0815f05de0b9c39e8da1134a26e42f38749051e0ae4336824b156d2d96171833d0c6e0cfc32289ad135e1cf447285e70b42057c15c89b706462b0a5adc0690d121d444888da0959308b401287010df61a243a5806905de3682558c1fb0491097e15c85e684932c9424e8b0b16b608bc5828f4515622d6c1178ac9044a097c1244a2585de0bd44f34249804a0d3419e86370c8a0d045878af109823d740fb815f15720ae42f38b290b960abc6d08f2d16062c243a58567061212941248a2495933db45424ab19eda2ac40128a8495633d145ad8225045e2ac45828b5b044a1a243a8868101fe097c7b68f511e3a0ae41588af1150a2ae45848b0302be0c240838f2f05d20a42558c6890e020d7c19e86370c8a179c5588b0516fa2e2c2e58407170e2b240d18ddb16c92df63448b050ea23c742e58b2895631d445828ab107622c3c2608f1d09c6172c2a48d6d171d2ac65588ab30b963c725b5c4a70a452d6e19f834104362cfe005820084bf0cf419f834104c23d0412f449d9ede2df425c8b9d056e127457f8ad584e23caa24ecf6f16fa12e45ce8f4517123db45508025093a2d6c550833d067e0ac415c8b3f16d62b54184815f020e2474487829705ca1b3c3438f5c9edf12dc5854f6d84623c5a7b5c4a70a393da62d38f67895a14727b2c2e514913d8e2838d769ec318742d34f5f88b60fd270bc4071c2d3d7602380689eab1c0c7aa83ac9eb7378c1af4f59867a0cfc1a08f498436087400a8f489eaf011c0af80689eab))) (q (ReplayFast.packedGroup 6 0x2b962d682c295c702240428d508787125476883c295c308fc1004adf8c8218ec2be8de8834f07240e081a695bb140c2594ad9841e0b7a1dfc0c7077d2b2e0f880d103b12ad617f83030439081626182048f7f1efc2594aaf8a26025423d83ae955714f42594a9f818a3b8c71a4a918ae2169a231c09308c60eba53dc08904c929de2fd82990632072416c474582da1d123b7cded1d5a12420c9c1e303251d160f181948ce3196c77b46238ace0a52162c65b03d23aa4782424984e602ea0ebc1d704370e2c58d41d79d2e0b14091821b03ae36ec30585e116f2042453b8a9500460adc5a4815f1eae1a1434b81308437075c58682b909163c6c20e82b7089a16843a28b59045a2a7a0ebc1d70c461dbc10d84b71d2e0b14015810906be1be438080ff0d362abc1588b2f0ce22aaa10dc76f05c6188c0eb84b71b76182c32381d3039e190c74b8123058a00ac084824906be1c0434d821b152219c453d4249804a178425b82c504923d5a557c1090ad2290c17582948edf075c3b782b7155d1dbe31184b7162a009c162810906be1c0434d82b7168a19c60c781328c973bdc48c876e8c4736ec58f41d7856e075a144c65b1e01075e3058623044a2c1c116864b03ae074c3218a8700a20ac46c082888c47178425b8e97058a00ac1af87010d122c6c5838f57072e2a1a305ce970c162bbc31182c515b22b8c33884b706be1c0434d8ab5091204cc0c38dc515d61684241460b8c460b1456c8ae30ce212dc1af86fd0e8e2b2c57485650c161642311c2c515b22b8c33884b706be1bf43a387010d362b2c5748aeb08322bbc2b2862295972b2c5718ad987162b9a565c48b058a12dc3388acb1696370457785611e9a3872565c40915d52ad624584890212041c5748b4115bd19c60158e96858b1b5c26e8acb156a0ffc091848b091219c456e840715b20b145774add87fe122c2448ae316f20b1611783f71b82005425482c48ce30ffc3384ab595961b5c1ff81230bc2191c0e981cf0c862d2c5bc8ae9096e00ac15b8ab5043700bc028823104352ad65aa8ab515392b2e36b83ff080610145c08b5316f52ad66e2822d02be17146d74a7787c2191c0e981cf0c8600bc0288231056e086e158820105ba04846e88ec304351d160e381cf09123cec565472780463d5a36bc3ff1b9919c631a848b0c86179c226460b8b8a37122f0c48b091a2c447068adc85130b7414444bf8aca12dc01584031c3912f62ee8dc4806313040188f2316e50b1611082ff089900c626084c31d2e00c41ff840708062e345a5867080633a5c26084c300620b8c25f8499093e122c24684bd171a17742f08e0d070e3c9416282ad15bd178674b802b093200c426084c3097a2e342ee835f0df203fc17184bf093e12ec57285e11e3a3c9416282ad16690b16015835f0df21c7407f848b020e290c14a8159058a113436b840d0e4e19c421a83ea8bc30af41638b35020e0a5225ece97005613042618031097e12f424c849f1c3a172456e802b06be1bf43a385931c3a1784245848d1c1a182c3a286d514e60aa459a4a7380560d7c37c80ff020e0a5477f8a428c1712342458e0d0c162d9a2f0c48b091a29dc7068a728063178415880308ce3122c2468ae91c1a2e12018ce97098613045708b8d0b9618d432184dd0bce00c4792822d0916008c0af844d07fe3ca4003867100d100c62f08b7d098613045708499093e0e1c5c28de7156a2d340188dc3171a172c1c98e1d16e5370e15885e080630ffc201803116e52d36015839316e5178626184c115c212ec0e9864305ba379c55a85e115ca2d340118dc3152d2d3626184c115c2379c55a85e115ca074c32182dd09762d346e1c2311b852d366f38ab50982130c57085e1166a041c7928b4d1e53057c26084c30932127c1ff8aad02622dcc34c841d0ec612845c64b4d898613045708de7156a3c940af822d0bc218f431a81cf0c8613746e285e7169a23b42d081fb06322d9c49a88ff064e247a5a6c4c116962e142018b4d16e5178626184990976122c244848d1c1a17841c38adf15020dec00a810702be2dcc521840307fe0fdc5744f258916123454b8e0d1501379e0918de69e470dec5a6c38b17052b86245848d169a38345704f1d846a370a77ec4ad0a453b7e04482628e131a243844e979bce2aea72dc41b0901385670682409bcf2c8c6f381a30912120420d8b229bcf2c545544dbb881a2d2a59dc10f0ad21aba58acb3b162936262098b4a9adf35443c14b1596462aec2128b15161935860878296962b0ec458a4d5b88362aea5cec4c3008a08ac1024b9b8a1209925a7c415169d109e0f786631c3e0d22211c423084d2b2e0d28482956b122c24684c309822ad47068aca8e371c6c1e04b97818e3b7a5b9c48b091a130c2608ae31c1a2dca5c6c48b091a2bbc7068b8c807700ec1b04b478a12147a213cf3b038e073c2448427168d2e4e02584c906d12dd62b28b751ab52e3e0f4865b09262e2e6f385ce8c4712246ad8593030e188a5c4c7250d4d2e1e20d8dc48ce719cc37e4b5389122d4a5bfc1c7039e12245a346238c121212065c6230929032606480cb0cd92df6245848916812dd670a859296e30b7416f829d16db08442594b658b4211325b0c0cd1d2d2d5e5ab849496bb0f742af4b5b8cbe38d45abc7590aa12d4e30e847e969f) (q (ReplayFast.packedGroup 6 0x3e6c0f88f7300f63adc7d980f915963fa40578d29073a0a8c1bc4f738c7618cc7b94f9ba07e146c2ab85550a7214dc281863b0c66190403d8fb301f207f47cd80bf1bd22dc4009859d1fca0904154861f15be3f741b0848120420e7261acca5199e33344838c94980f301c61a47599eae1d642a64f8b9f161202820c1fb0a4140fe0fd8fa0a07b197c69a503b8c66190481cc5a10bcd40de195832113ed2dc617e8b7096db0bf40aa8d431f222db2797cdeb1e5e36da07bc1c103a203da81ac251054237aa4b7c96f05ce2372819c1170af9402624a83b50e1a1cd24c6d0090f8925de4c68323065e25da4c6c98d0642296a676c3b119d940c620b8dcca05f2b6c23f464b8cb6192a816c891119940a60f690289d0b078c3728e84a05711d423f5029813e35e2813c3211dfd409621d81568097012c1035023828206b2448c89111260ca445e489186460cbc448502187e20de280fc5030a3940760f68776a03707bc24b50199a520e7280bc7530c19039607284949717196c5c55015823e0fea7f0c63b0c823d1e14c8fe1063122ee45d8f4705ea0bbc45a48bb9196222417388baa0270cbc77f5011853a15f26b0c5671ac1403e0d5841b0349403609b81a49c4f10ec7134f8b8c7619047c548d591b20ba446a500b9f9e0ba43da5009909a0b9c41850078532095a802c65d06893ff61ab8ffca007045c0a14fdf8c7618cc23b8fde8583051c16050019b8e025a7ffc4d106f13ff61ac8fad1ff703541e74f3381a2017248bc91705d224a2525ca4b1e653fe60f781e303d223627fbcad91e053fd60f880b301e93c060e08f009fe703440a8805c9fe3004c005820f1a7e01727f7c12b14c529ae535897f065229423c1c78304813ece0e08fb29fdb09d407c4fad89563eb27f2c6490c76191c3198fe49fd7142c1d64fe98c92191c7f3c087010a0762286c50d04c53f966df82229fa3065c05f42a386ae13e429b86490c8210dc1ba843f1bd2007415187831fa22b7a75bc1bf1d6d3f8e14c8db71fc3072416e4fdf8b4a187a7eec5a50a6e14e431d8633088e0de41ce84170c3d3f6e01980bf1fb300640a14fd78832102456f4fd58ca2124a7d8c1c11f61369e6d38de49dc7035403d8ee29ab305b46ac4fd38a763e827e8c2b7048102de01a80b69d370a8474d4fcf8f720bbc4124b8b8eee16ac5c54fcd889a3f2e7e58ad106ae36727e5c35b1b393f2630e85229f8f0fc42be4fc583da125a7e1cb3709013f0606289e09f7f0e6c07c4f738b4a3dca7dec63b0c66187a7ddc3f115d93ad61508eb49f7335fc100802f01f13ede16e82db02a2087a7dacd5f08993cbe0bf82628d4f3cbc3534fb383a203f27d8c1d101f53ebe1bf84448323048c0c84fad895e151a7d5c5030a3d3ea60bb8fa785320c627d2c07b0481132e26584fc9f4719243238199027a3c2c0ec4fa18a061482555c54115553e7e15083189f3b25741978a169f37004400d80be9f2f0bf41048f969ef300947bc4f9984120c041204f97853a0b6a512c6330c820c0c2cc85e693df28944f74f9586b615ec2594f938f6212ca405c80b09653e4614e82dc9def0bfc2f34e5786fe395a21ac149058a3bdc2028f0e86cb07a43bb87370e4a1a7c2d58149086a3bc40b183650046019a7c2cf85145d3e3e32a848e81c303840ec474583c6124439a80a50d421d127c6c1e9080e38b2750c0b11d422d127c5c4751f1307242224f8783d2051c7164f85945a161c5144f838016004c0f880be8e630cb417a87309d733ae43094eff85ea3bfa7c0c40908e938be7308e2e9cbf11ec72f4e2d9c5a12427bfc15505c13df623a8409090d3dee0a584329be337c424a4f79808e3c847bbc70900cd292e17a82e714953dd619783429ee711f430f4f718b963bc2759c2e91d653dbe14c8db69edb0a646db81c905c12b960a38ae49eb3196c36cc1e90db13d5e32f848e9b5b011c6d6836a9eab04440ab4f518b5a0bbc2e74eef8cc63bba7a6c9df05ea23d27a2c18302f60fea6a1c15505bd03966a180e49e830cbc3984f3b8e5202c2797c6d515c93cb67068d8505093cae1cb80fa9e530bdc4944f25811602ea791c3e305892e7602d821e8d63130c5ce86b109c5013e028804f05c13c7632d81e9092d19e633c8b4a9e2f0ba447b40c981921d7277fc1e71dfd3c060e880f48687380c6b583429dff198c72983429b5b36b40334ee98a8a0f7a6d3c5f31b4d3b8e1ec80fc9d6716b42e74e9b82ee0c62728c0d3050938764ca89a10646264a3b4c0d303e203f2369c5ad0da61da2349c6930265371e0df81cb01e9370e18d8eeb02fe02fa6ddc1f10349362e4e683271371355e01584071a7b159c6bd4b8d82923bba5c2c567020e0a5a5bdc2a906312dd60f880f496e7041c31147698ed2173259dc35316752d9e2028b7496b312dc556428f86a20a3a5a9c1e91aad1e062588780894312d42504b4d9e2e371a56ec4cb15b92a7e0f68a9e969712dc7124aff867a2bfa5a2c0cd1d3502c60b880b0966b07ac7464ad982a22b62597c32b1ca12b561158ad4960314e458043f38b720fca187c329061d2c6e0f18e888ee30d343b8424d83ee09321a1c66306852b860178ae0962b09cc7744b1181aa362a583c3d71d652bb62448d3c8c17182c5764aef837e072c07d4aeb802237a2574c0371c912b9e26584cd0c99) (ReplayFast.packedGroup 6 0x1aea833c0d507a5419604983aea0c709d42914fd9801a3f62830c5050a0e11b282fc507096535de28385210a4600d4724808b1aee01ac05d505b894e14820a1c0150285415e20a8dca958b1054562505381160072828c08501161aea825c66f1e41107e20f803aa09315a414a4ee784e23b9a564c4c3008a1be456487671db509fe066827e8d4f041408181070d4d40ee19f85b70c9940d628b84b295ef14242914095812a2bda808c5b50bcd2af60078abc9a5734ac1114fe98a7635547f48286a01b036c11045738aee15cc3264ffd95f219dc06bc0d71aa13fa606b82649fcb15b42b5864c9f9b07ac1a3c32d068d3f2e09b813d1c113eb60f5831f068d38fe0668e3e83270cbc0c945b18b6616c4259471985e21c627cbc6691c2216c42cb85e69f2314ac2a7471980c63bba1c4c4ef018101b617a8d6880d714e41ed866703e20e22000c06d000201aa26ac4d50c9909fe2998e990e3209fa78bccb319aa101c61b4eb5894e147a74dccb319a2100c61b4e5f8386072c0598dbb201a04f47854e518a1e0ea238cc7190d8938a60eb8b269c4313dc09ac6690abd04be09a8003025d175625385050baa13f270dc1b7078136f6191893e9a872bd46dd84869a7b25e4526832914c133164a089cd065226e24c5c323131532d665a8bf107623312188c1ef0621334e0d1904a996316ec7cb4ae585de2b92614c6051d69301e2ff8e9a973b17e472f46af8b82350a1f9c4d91739053e0a783f28a8f07e435742a385e20bcc4994283999e33342e58546849b0a8c6e9824d0506290403b83971f62394464a4a41873640ea141c2830a3629025a6c86910de0f8c43048e78a160ea23fbd0351b39151e6678caf0b2a30ca25fc051179111a6049846903090ab65118a290642259a141c2a30c820a0c25f85a1055912fe1549049049a0e5c5778fb111ce3ff42a387f7089617141cd83930c7618cc30f848105c6182415a8b4d097e116c6578ccf165a165625c802b080e386c2ca44bf979e301c25f8bd1187630bc61480291a7912fe0c784bf17e5301e213897a897f2f945f884bf17d92f3e6588c0719a52d366408be3195630b464f8567080e009c6bd4a41849a01dc151820091cf0a0c1268077054638a4468c27104011fde141824d072e41247d882a30c820c14323c2a905c10a0e126839720923ec4577838700e20b8c151863b0c8e18cc2938641169a2f2417f82830fee076c0f8861f11ce113482b848107e23f2a3fbc59d0b4a3f32126c24d209219f61ee80f88a87197c33e8f568a7f034c07a44d389a60872126c24d209203e471082ff05c6371c293844b056a36ec7fc8427207a29044948fe91f0d09368248fa10a8607fc6e38f0101f20f64138853f0fee0a8c72884cb04d20e2c1bf824c8a8f07c478b81aa849b140c6338bb51922326c64781f704560d3c26084b718a6134c1108dd10a8e004c6ce827715f2158464985011b7a09323fbc2a31ca2149c32082dd0fee0abc6dd8ff911a114fe8248dc701f20f6478085030546149c32082e3056e0aa415a8fe5060a0b846dd84d31ff2151c1bf82150a7e239e2048bcf11a3109c81e884a855b169415690528fef1904468454385463e840ff88e720923c0407c8e211ca2149c2a1861d057206b43fb4e518c821cf43b688d19f220b7c2698db28a8718ec319861f2092371c78082a30a4e150c7d690110fef3fe482845438c7618cc7d0861f209203e41bf82711b8e0c6c4738e211e02140c15186470c82150c0698e5105063fd410181db11a214fc20d82bb051a1fdc2598f9109221cdc36a82c1135e24f41a147f78fee416c3f548e7a0920a8c15a8dc71b76239a82ec4111b99239e7fc82e30a4e4142468c8d111d2239c1908342927b26b4190893ca0b71f2481387e88eb71d6c7ee5059853237aa82bc30520ab2b442265053860a3dfc2265051a07a109c4e4504f88160d82808c1f11e2d2e965da8c9b0456314a5cfcba504522e7a716c99511c20bd44cf4e21872a40ea707c437024133ce0f48e2c8eb71d6c7b94ce99f3628124fac9ff12ae0c844fa4c439c1e2be261fc4b91c4130f661e8c43080230fa672c1090806290a5e7c63b0c82134c1108bc9202236725e4c4d3043d2f1e0128d7a975b103c8014bab9756101c2018cf2975733a42028ce497532f1c5d48bab08022eb25e3cbc7080e100c5e74bc7979210145e3504d8e7a3252825c033082a400a824c2a31ba532c66698405080e32c2566c00f1599411e2b28592a06f16746f44b57864240da489c65f16ad1436174891285030a0428650158056101c6bd4c59808e011462c457b8af6405259dc1f706122cea7c5c2e9084d389e0f1903c8a7f034c2a2853f0c8211342408e271e0211141ad83f11b39389e240844d0c92191c0798d771c4e3e2a822ceed1b8d27be4f788fa9f5b3eb41ec8ffca0873b4474c503782d62ada7d1c1fd00393c5e0d281371f4528f61778a3c92df27bc78b890291ab23544b7502183ce0bd47ee500b85663b927f7c2f5084d3e6e81b895d063e25d246ac2f511a931361228b60931b3e6c4c64c47989a10046234fe992523fbc4bf419382da064a7f2c63b0c660adc30f42a38a060a8c29d90409fbb19841a44fcf97e2172c5f94f9ba0160bd47e74f8b9f1611327b9c6610a9d0a8e81f85570aaa14e429b86490c8e)))) (q (q (ReplayFast.packedGroup 6 0x1eda385c187090916d60318ba08b071e6456887a289c3196c32f8874898b1eec7c887c2877f111c2e143bb8f9e2b443ec414b86b20d6c57d40cb8a5640f204dc09b0a761dd204dc79d06b20d6c0f68cc30136212473b88350296213c32a85ed092a1cd43508753019621341ae87d308f221141d9c5870c190d7604f819481971dd427a877501961514421835d077618a43ce81ed0296213c32a84950e6a1d4c39b872506b60d6404d88491cee20d41d988251cda112442343b38b6e0efa1aec79d03da052c4278655092a1cd43a9873306b60d6404d88491cee20d43ba8f130b520d7442683b3108e16bc41284f5077f19a42f6860d0afe3bda1d9c35d089221321aec35706b616b42d5882515a2211a0a5c35b06b2026c4248e77106a0cdc244879d03da15144218775018e0d043338aed0bf21f4c326816b0296213432d90cd0a361ffa0a5d03b0b6a2094423814b1d15032e3ce85451086031c0f680cb076a1514421879d018e07b466180cb013621243ba878906b20d6c04f87d3173a11e456d884f108a17a432a84950e661cd43888753077e0f04262852f0a920d2c1ac835b076618341ae84010b0e160c3a08d170e92156c2708d208137330c3ce81ed0a8a210c3ba80c70f120d2c22783a101960ed41d980a101361ffc28d884f08fe195474485eb07fe1ccc39a87110e521d4c1df83c108aa1834262852f0aca12e47ad40cb8e161c3c388873901960f02661c5451086006c008835921ca02e443188490742330a872c35506b22cc2871c14108511dd63ce85451086212c32f8774a1af0ca430945458a8a435a870c8350bd6436673b8848a1af0d5c1ac80df07a942060e481c103511fae3ce87b900c61faa73dc3dd09ea0e72732c35706b214e41ea4cff900e1e543fe880503da1dba606c5390799218e0bc8ec886230d541ac87d706222cc242ec63b07a91b4e257852086231b4c0bc885f02ee20dc0e58167003612bc422885d0f4202cc40182650622205c721852090bb198c0f785f310ba422c428485d86ae0d641ea85450a72205c69c88608f7b3aac73d8b608da71ef4606908110ba20dc7b78db71052211467f88630cc61b4a431ce9f0bf612bc86b46d38afe168443186d321b1217642286631d92217c2f98171060e0cdc3de908103d2217460684930e661ca433a8e6521c209343d090a3018a031c40b8e4110a121761ab835b028e052442e50e186ae0d6406183d507422142840c865210220dc42290df864637ba86ec0df1a9d42068408844a1b30a3414c8ae5105142063de842719ff303417182f505ce0bc443188290fde16dc14c82db062a082458a4c0d9a661ef44228c0d106e109c17182f505ce218c4148cfb85324202606c35506b243646068cfb076233fa86dc6f30e763f1286cc1ab108a198c0f887a103b634bc764885f063e0c8c40190d910c921764148ad110b943662f9817106ae0d6428d8861211634e44288d4f102d435e30f82730cce148286ac173026e06a2869ca191eea257a867c64d08ce433a868c61b0c2e1932867c57307f543360b58325014a368a865c3230c2543260f18e3ca18f117430350c588ce10a2861c5030a0a19321e1c0cd0a660f0a860cf75111503867f380e0a16314ec85849c7939626fc19189dc9373271c4dc80b1138542fe6ce84b30a12354285ec62f0af929ae75281f103b203ec0548d3e94b3140c2848e4e9317265449d8f75134125d6535898b12ea0cbc52c498b8642262a85dc56f07f50e9e06c83a6a173165c25950b78cd2414a046c5090119427e256909ea16b00bc0fd807c99ef12e425b8cf6a167159c14b50b18cce157a130c6310c82157a046cb9b04c2023414543a7874e1aea857c3f30dc239046af8e0ca15b187428e50ab8a723ffa854c0d30515429e06a853907b61aea852c3a1014a0ed2851c50904e629ea718c3dd0cd213d471840078ace001a7bfc5c11efd0db61b690a187b2419a18ec6030639427e12a877ea13b0adc1588d5e8757025472083aaa13708846d480551aa10fb638e83eca13308241454fa78c0a3e9a3adc2e70eb506560b583290329425e2ad851c9d3b122c74e50958872170a849c575054d1cb60528ab68e2f0e842f981710162116439681b50e2e0f02793c56502123c9a848cc6718fe0c24646508f83e206a249bca4b126d1aa619c81470d5142360e48318a1170e8422c4ead8b760a741704459892a3ab422c5089844e08ac2e74f9f8bfe3e7a843c6530c25412625b808289a7134c6d4855e9233197c48c4c3d85e635a25adc52d16b52eae5d58c3c9eab15ec568410f821e4122676cbeb195e0ec465f43af8a0e0eba671c4f109652ff67aa81d893df2ff46768ce292df25bc4f75085894e1472794c2f31e5129a649b82f114d1129e25384fca10712bc28e50818b6e0b7283fc29b05b10a5675281a4840f0b9c480400789860afc11484e50e921d9c07f8207000e0a5283ec039040141ee2b283eca0f3078c7674d6b9c6a35ac7ee4ded9c063ab46f6507783e202cc0d550539bd2157a6d1c1e31af1060672f8da282fb06040be402d805a414a83ac2b106310f2e1e683cb0d7541ce0c18605063141c60e081a4a0bf0d6482f417d82fa00721e5c1cb079611d22a0c36f0a820f4a837c1cb08e941b62fc84749cef060c73b506b8bfa180425950698a72) (q (ReplayFast.packedGroup 6 0x17ac0a482c30c5218ac2d78831131a216484583a11c3526360f485450472207c3d480c50cea05c441f829905760b8c17e8c0b1df10b0e32a84930e6e1c942f5873306ae0d6421983e5058621642a2881f06761d0c29384c7079a0f5c43a42c38caa124c39f86f50e661ca438887370daa17ac25884af0956422c5a283a1016206dc0b3881f107e397404d887515f60f743d48fcd10161dcc1468299106226341614afb86aa0d6468e8c49202a341a54fc69f0e6e3c723dec84703d219543de48638b5a2b9485985cc908f1f1c43c81e90cb61ef6249873f0dea01b40854671896a2d9a210c57f08421f1c43c81e90cb6124c39b876b0e62183632d835706b6173433882678b5a099a210c421083219542bf835906b6211c236810b1ff2380c39b87350e7e1dac3a986f50c1a1f7c438832f0f79183643187ad0c1a0bd42e64863865e3d043de82f50f8121261ab835b101e2b4440c48478afe17a44238849108a1eb2424c57f0bd2211c32a81e909261cdc3b588451091213e1ab835b0fe22b443f348498fbe18342e6873185ea042a306c35706b616ac2d683ba884310842bf84190c1a213c3988e0302151cc643186550e6a1cfc3a986f5109207a4085832d0e621ef4438484990c61f042f588490c21183643181230caa378430687c10f1e17ac0f6884a8c1b19540f484930e7e1bd439c868f0e6a1d4c39b876b024606b404c8de110c618340d48a9f0386042c43887a90f7a2cd4191881f1d0e20fa306c65503d2124c39a875310c605dc3064a9f83d206b404c8de1210219541ab835b0352070c08582f5200a192c2e683230b52111441c87a31d0e2cd440c484f90c6195425884af09563e4c40381e90bd6212e425849288431064210484d90ce2b44416484ba02e1cd2424c32d021510862108c36908f41e476781e90f592116197810a9087026c3d9483b81aa0f52306c60d0bda17ac41d48358a56244a412c3230215204e06183ce8fff027c54f47eb8a5a215a3e9c3a11ac91ef62f586570c211ee60e7864c8f3b0b8c3be876c8f130b8c1468203057e1f9c3bec5b705b51cae3b3804a8e3f05dc18a471381362072356c6551af118fe1268e4e8c4308cc110458b85320b6c16c86392119161e82586f8898f14b429588590a8a207a025c4c9009510b615c81ac84cf20cc568886c8217099c085823986ae0d6411c410b8216213c04d881306760d6c42180cd085a212457683ef0fa6059c0f184910e6619d4263884702921ee2263c35706b62b44412442d9086099c085884f0136204c00d84af07422d1475087130e2220d43958733098e1f4c74f817704c641dc23e8845085a0f747ab884a898f35cc3108de4885b0d541ac8d0706b6345c227810b109e0ffc2008403090234748058c4884cf1e740f6809b1026099c42583c38a5a40f2133c3c304cd0fbe1ac835b20d90f0e1e1810b0a36213a1e1c79d03da026c409835906b61ffc0508e8d0f7a1a341228711106a2d1486c4267821a210a0ddc1ed01cd043629c835906ae2bea085cdd110961df43e9809b1026042c4318849021a06ec7c7410d86b20c2c78488428217374442586090136204c085844f08fe043413380990616210c5a283a10e261c341da430b86ae0d6460642679f1e3744425877d0fa6026c40987330e222d144218e650396070c807410d82163744425810d1ba2212c32a809b102607b424a81bb8e661c445a283d71085042e32a877d0fa634841ac835b109239dc56d847902f220d431c862f108a042c0dd84951c7a1cd419387530ffe18342bf8587109a09d43be87d30c12005c1aa835b04ce36ec0fd90b50fd62ea2133c4af212e0ad42f341bb9ba2212c0f6810d87ba1e72085c77d0fa6212423c884506b20d6c56d863b1a42026c409878906ae0f3442181bb021607a43dc410b819a14cc32a833b06960d541ad849507861ccc39a87110e861d4c1e084c70c1a0e8c2b1858b0d5a1c7c0858d0b0762305a085c42d07de042c08686748377026c409877d0fa60d641ad8adb0c760d5c1e68843019a14cc23c88450c7e39dc41a801b095e099c0bc84890caa348419d8017013206840d181bb01661e7407081ed028a125471e87330e6a19d4386830b076e31f42018c26837720d404d865510261ffc19381ba9ba3026c409852d0a85209641281470f7134861ac835b0bda43823bec60921060d5c1ac877d0a722bee1eb83cc8efb078c32a809b10260d641ad8843092a1ccc39a87110ea62d144248e7721ae20d211cc3d91ff5026e11c8afb0fa6213c04d877d106a330e2f690c88efb026c57d8239109e330c425854510861f4c1ac835b1cee1df4424409b813608e457d884f0fa6034c1948331106a1ffc7348251050a18ec18b829903f63742661cafb013608e442787d319860ca419888351c8a1ffa661c23901362bec3e981e31c96090c427835906b63a1441a8e771df6212257dc09b003612bc1ac835b15f6212473b8cc31096392c28d82649987026c25785490a4209341388e4e95f71514421809b06b20e8457d884b07ba32fa57dc5451086026c25785490a56197c29087170da620d23bac07b07391b4e1268e688473026c0f88239016614fc1cb8e628473026c06982390da614ec84c8e06847312bc291809b0da637e46e881f10cce0f7411c47418c820a1a387c7c11cee) (ReplayFast.packedGroup 6 0x153c841835b06b239dc438854f10ea3d5c3998711098e0f942f88859074239740da903c8be3093409445ef8a9e21d47ab87330e5206541f28359104a173e43c8b9d10e202c411c88588a9f06541ac835b0a9e21c473b8aed107e21e432a85879f1e1cd43a990cb0215153e1ab83e5162221640ca81f10192113c2a7847f0216380c3998711168a207c06983dd21620e6c07e454f86ae0f94588885906b2153a0cac3e501920d5c1ac8587090221c40ca8b1110b2153e1ee8f08832b1f7c2c3887102da153c0ca81e307ca12c425784ab10ea138438a8da30e661cfc38886f5049a04a40858ddd10b22cbc5a2880b1cd2207a2c3c35906b639dc41f854f0fbe078c6ea8e7e8a9f065425784b109561f7c052880b0216380c39c87550cc6146c43a84c70a9d06563ef81e307ca03241ab835906b621e42438e8921061ccc39a8b110e521a8442c87d310e239dc764883f037e072c0ca809907ba03ea1f2c10b0f5203240f684910e72161c40f83e510f2195434787350ea60d541ac835b166a432c41f8e7708fe3a421f2c587103e1ea41f284af096212ac40581ed09221ce43aa810b0cc63c5428d88748b0f026c331854510b21ea41f284af096212ac40580c903da124439c87550d1e0d541ac835b1f223aac6f7887501322cc428d887908fe0c8c37443e583da124439c868f01423a3440f85451d5621621e7c35906b611d457a846c83233534569414b849a42a2064c0c9096212bc255814b1016042c331901b0e7e1bd46b481fb0ed9052e06487c503d2042c331901b1bae03240c8832b0f621f7a064c4470192064425884af06aa12ac1ab87bf03d20f9443483cf02960e7426e8587106a214a2c3c35706b215147fd881916b61e8a0a5c86903d2052c4338f1d0e661ce439f87110e521d5437a858708fa1f642e78545047220643ff87a28b9f21a442983df168a02c440c883901361b4c59788048b0f21a432d835506ae0d642c3885307be0e8441a80e31796345468484df1ef1161e2a28f1510310f3e1cb839b00be03241f28869095e12ac25887bf03d206440a5886706ae0d6478e8ef50e721a3c2c3835d1ff60f3c3d180c301d1161e78e87330e223c241d08e5d0832346c0dc8f711a390f9625784ab019212c43df81e90322052c433878b0cb60ffc1a5835506ae0d641f283970616214c78483a1092611f46898d070e661f641cd841b0e5235cc68d8c490be217bc1f3c4b7169613046f143e5895e12ac06484b10f7e07a40c8814b10ce196c1f2847d09261f6439b873302da1dac38883e707ba0f5c3d18853018e0e84845862707810f9e0f4865b06aa0d5c185839d10a6137427c908b1ea2213c31282f70b9d0f960a5886707fe0d641f2830b1e12214a1f2c35506ae0d641eb839510a60e8468a8d091796161c691436588fa10a2144c32b0e8904a61ab8359107503260c8814b06ae0d6441880c90f821eb409487110e52049439a870d051209341b2883b0f750d9625884af095642940588b451f261edc73487b285131eb43c7809f0f1e052c3e087ad024a1cfc37a87390d1e078c25884af09560a241b28f93021630f43de43659d1a0cac42141298e66049632d8de4819320c40c8814b01921f6c0ee81250e661dda092c191029620c406487db0e423c1430483ff0e62196c0ee81491e1e192c5c5812520f612d438e875d208d03260c881490b5618241ff835506ae196c0f480c901c62a7c094873102ca1ddc39b87330e7e1c943b586c30dea3c1478885cd0b9e0f9402384dd096a0fa41ce859307ba1d8c343836509be42246b48e3f0e2504a602f807b0eda3be2064c831032207a40a4877701921cdc36a87330f2204a41f386750e1f031c06287d50a8a1f321f3c16702e21f446db8f6f051a2b943e74129866a0cec04d87cc819307a43bb87370e4a3c141f383e50cb605240648d59066a042a064c1e90eee1cdc3928f110c120ffc42387870e6201240f4814907fe0d2c387864b171604a425a83e90192164a423c1e90eee1cdc3928f110092182406387310c962e2c1f4c4b507d21cba0a5c477029520c60c887b188fa0d541ad85a521c51c3e0f481630d3e1cdc3bb426786ae0d6c2d582668b0f161c3b846e99cee20fa315c1e91fa9108632a90db1f9906c66e3839715dd064e1ac835b0e1d06461aa835906b6108442381b1030e06443158e77090a10a4091819310e2404c085462b8322211c0d8865503c6124c39a875302160cbc77f8613107d160e14c82ba86bb0d5c1ad882715a2214a161c35706b6160a0c9c65503c6124c39a86a10326042a0c8c8470362108432a81e309261cd4350818706aa0d641ad82c30f1e0d7404f87b71cee1f04242816d032210a2161c2c304721eea161c65503c6124c39a87530e661ca41ac835b0fa61f0473b90d70f6d06c64238655084212c4257835509560d6c16187c50f5a050421484790f8217ac31587bb0742123c37487330de61c443948b45016239643d987b7036e06c404d8e5d0f861ec43c78e451f260cb471e47b18136195424787350e1a34ec61e87b10f7b07ec3d7462b8f8a12c425784ab06ae0d642a287b30676111c11c87bf0f1e16ac0f684930e661d0c293852d079a0f5c3e142c3908e10841aa835b0f7a1f7c0a0842908f221c4161844710d50b0e0f4865509261ccc38887370d3e))) (q (q (ReplayFast.packedGroup 6 0x20bc29386631a6902c670287e905321e72008c011024a02c405c835906b633041ac8401198d02c600880b101730d541ac8cac816300441ac835b19820494008840305720d646184011824a02c40ca835906b602e473b865b091e1cd435080c915da0fbc3e8816703c600441d88eb10f6d00461ad80b115da065432d848f0e6a1c34008851b06b60d6473b87d10ffa02941db40c9832a02c41ad8359017239dc32d848f0e6a1d4c09280c9079e21042f483b2821b16b417485cc81730044058810d01721eec1d0819281730654008810d024a02e409383a11e460d72093c0c906ae0d6c82a882c8173065417785ad0022152409280b106aa0d5c1ad865b091e3bd436c8f870e6e049c36a876b10c63d442e690890d9212d420284070e960dac682401181620654064835706b20d6c0da883d1cee21bc27080b9169a2b4441783390b5a123c399873f0022114422983a10e86215c293812907aa1e9c06187c303da1aa2008c195024a06d4270835b06b202c441e8e77019202e45a6848f0e6e1dac13386d506ae2b44417801106aa0a2468440b9836a0d5c1ad80b910d22b4441784e1002204941ac80b1107a39dc0ca80c906aa123c39b86d50ed6099c687828988fe3b941468ae50f85099e1ab835b15a220bc2d687c3028e0bbc7c685cc817306d40ca82c50f8500460da835b06b202c441e8e7710de1f740b68125032a032400d83550022196c6f284810e661c443948289103a2d1442b823901721e9c133809f181e100c3bc428986b60d6473b886f0a8a026c42b87d31e120a2443b83df049a39a4404427399de3002133c35506b20d6c68f8d0f076230720dac26701620654161810b1f1606d2133c26704e60d2c30e834b04e60d6c1ac8e77024a06540648355179e1204772810b05560ba464e8c970802323a1a5c27306b60d6473b80c908fd09ce09280c9096209cc2d3834a84e70d641aa8b31024a12bc1ad834b1d36148413982b31bd5099e161826686970d541ad831199aa33442008cb2858710ac1dd42678586150a0dac35706b620e45688822836718e430f41258192049443081950cb206cc08588170a8a21440f780ca83673634247412581920494432851b032a042c32e80c906b60d6405888371cee217c40181b503661f5a0dac0c90216049443280b1106e05dc06480b1106e065421382e91ede20a20d9c16d06561cb2092c0c9016220dc0ca86510c120d6c1ac8e7710be11fc0d981250e6a1d4c4228ed48367032418840b18162065432885868363432c71c8e0282e3153c3f58814816306c41ab835b02e22b4443681950192219405881b310e502c60d880c910ca02c43f0835706b605c4568886d036a065413383370be2216c32d848f0e6e1ccc3b587430a66208404d87c703de196c17a843482e306c405887e1036a0654133833706ae0d6432d834b10e60f9439987430a4e14c442d8129079a0f5c0b8453187ca3cec399434b832a196c0d8883301621f840da8267019221943c68337069617c442d848f0e6e1ccc39f876b0e861bd4299852b0a5e14c4410809b05d23acc30685890b0212943a58c3d09c517c60d880b10fc2065432d835906b62b6c31d81b504ce0cdc1ab8545079a208424787330e860f5c296887687cb1ddc0f487c6836b0d641ad85e90be62b6c43940b181620ca40ca865103c63ae2058c1b107ca0cdc0ca826710e6196c0928da70e66149c39480b110b604a40da43e5830e06c40648487079e3b2431c835703920d6c22283bb819211320dac6d3036206540b5865b03c640a475c87aa836317c40da83ef02ce06541f283bb036a06c41f745f1836a0d6c57681950cb6123c39f86f5021601b43d643bb836a0fbc0b3835b15da0cdc0ca85f10f22196c0f684930e7e1c3c374835706b62d4c35483ba8dd317c41ad81b515da1eb22f8c1950be206d41f781670216078419086e9024637c2374c3210dd2006c0da801106b62bb405c8195095e1c4c86683430f2a0bcc3c9851b20811c4e1aa835b013e2f4a374c1b507de059c0ca80c90f42196c81486d38642042a325c1e71fb917c632e810a87cb042c04c865d06422ada0dac1b507ca17c428d88068c4f3f14399873f0d861bd47d6809b189a206a2f8c10b0bdf0c7c6f743e5836a0f9408544c783da40740508eae87cb380c3998729016204340ca80c910a206cc1ae82e90a360d0c18f8800861b0d541ab8774858714ac296835d0a8a21220dac30d02e30654064835706b60f940da854505862184437881d0f4e06cc0b880c503da21a480e8ad10e7e20bc35487c285870f940da8545098e05c42f9854509c20cdc0ca80c906ae0d64247873f0e760b0c31685270a5a0f5440b8797018606cc0f688490d521eca161c5ab0b5a212469c82c2898f206c69c87a487cb13841f2809b098e14ac38b8d370f49173e0f7903c898f21bc750881c861b08e40da84c7061a153e295853310390c362708337032a1c5c437881b1eae1ccc39d86c30a9e18b40858def061a2d822a7c35706b616ac2d6884c898f026c11c81b507cb13840ca83e50e2e123c39f86f500da1f021f2c6270a5621bc0f78171211506d62708337032a0324428885710aa06cc2f9835d091e16b439d862d0a5a20547c5809a832b0d641f281950a9e21d47ab87330e6a1ca43a981b5107e17bc84385ce836b) (ReplayFast.packedGroup 6 0x363a1d3c0110cfd030600880c08227004408943a3802234fa1b5c0111a810076008801c86bb004425940d78cee0eac47380d686b72bbc04b435982923bba1abc1070ace151a1aac63b0abd0d2e0e687b88673078c356430f83d60d22186c22715910c2e0f78d6a858b07a424842c385fe33ea155c14d20fd0a4e29e83a6851f0044704428983ee0a3a13ec5bb0f01099e7208f2c848b035435d42398292195417b8e2a836b32141848c6e8363195c7e6418183ba1b94187416f80221fda0b0c01115fa02bc752415b80220602033c567099212e4012834d008a07d415f804b0d721adc35987030d0e1b342528b931eba019c31182930a5e0e8c063816102b605bc38d40058ace00142c8419586320c542888ede8327035479841718ba2176432641298aae15747f2410b8b66136a073c1c3039606a2072c1e3013e0392064c47508de17e424340b189720d7a04dc0472091005e1cb80b88023042c2138011002e02c411c87bb00f603243e1852b0b9e042a008c0b1002e1e3c04d80110f86197c71a87390eaa34e43d985450989004600b801106ae0d5427d839d03da12c425784ab07ae1eec06384910e721a3c07380a103f63e4a04dc0170f1e07b402f839701361f0c18587bb018e38dc248409b83da0d5c1ac865f1c6a1ce404d868f0f76204c07440b18162005c008835506ae04a427a87af0f1e37240f6839d07ae1eec24887390d1e031c1aa835901ce03a404c822d196904a600b87af0f1e1f0c71a81ed0cbe1ce46b887550f6615143dd809b0a563b12058c01701621ebc3da82e5021502c608580110b6e005c1718239016238c427a8e05019a162c3e390df0f6d02c600885b7002e0b8c25884af09561ebc3dd87c30cc607bc29587151bb21ccc39c86c30eaa154426e8229019a38fc3e387b306460cb43db8f931fc239a200dc66909ee179a00bc01b0022112c09480b1002e042c173882321be20ca058c1e9002e0d6c08582e7104620ac414876f1be620b457687ce80370044225801706b60af400d84fb0162042c0f382f1109e1fa43f7876f1be61fcc57687c88163006c00884fb032a042a00dc01b047202c4064801105c616dc066810b032a3e640b880170252112c0c981e72079065633182f1002e1fa40d887f88327004441e886910c221dc0f48e890ede19542f6873510de1d4c1e7862f0bce15fc4128610819300441aa83571cf502c600d801705c6004408582f100f603243f485b70736004406680b08253112400840cd8cca40e2064c2e705e21f9a05cc4fb0481006e00d801702160bc40858011089611241ad81fb0fd21fc43f78df31bda1f243f98aed0163437c3fc409b818e3b7200dc01705c6006c25782650162372405c809b1d7e0b9c41185ef0ff502e608580b1002e0b8c17381e70022372427d8dcf089602e406680c91045033600885b7019902e6008835506b61fec401877d05620abc5e740b1802e0b8c008835b0892112c05884fb048202e469885b70216079c06687fd100637cc6ec8cff0f960c8c576880c819b079c06680c90f35033600881e50192204469c8dd9107a0cb433490391081032618f8dd881730044058844b0892005c00d84af04ca0b8c1ad854501363afc17381e70f32208c3fd8827105620a46f9866308421dbc3e7883315da189a058c011089611240588017003612bc132835b0fd21e4c3f187f10fde02e404d8dfb1bda10843e487f315da1fe205cc7e900220d541ad8e050fca09146288c7118d61e24200840318ca31d41598c2481630bc4085401786b20d6c73b810b05ce0bc405c80b10fce20b400b87990192203c1ad83591cee20b40f38335060e004422588291c061cdc3998def0e4a1b0c3948449105605241f18675086610c40b386250c5211543b0827d0096090c35a8da50d7a20cc1968d948193151441387990cc63f1439a870d07420ed405081fb0ff5005e08582e701620d6c1ac8e77105a032441382e305e202e400b80cd105e14ac0f387150e661c441d083c0802f1f9c00880170956088c4078129105e13dc7d241298192209c0f386610a6634d2064c359214e04a441785270a8502c6171810b05e203240584127865e37ba064c01105321df410480c881630044171829919f6072418380b10ee6381a092c68f0e723f12064ccfb0392006c257831503f6098a05cc10b05e2079c17382e3002202e42a280c9018e209c3f6820905321df2064c10b05ce079c17880b90a8a03244138799019a032c41740cd9c620042064c10b05ce079c17880b90a8a0b8c00885b705323f8c3be82091b561fe43c986571c620d5c1ad8ad100220a643be82090fe20d6473b87f30b6e3f8c3fc87f50a5617ac0dc81b70022112c3f7845907c60ef433d843081730b8c00880b90b6e03347f180c8819b030c1ab8359018a031c09388148193004405c85b706b606dc06183591cee0b8c09280c91cca064c0ca80cd0fda13dc1ee830c832b0044334881b0fca212427b8e030bce1ccc2d1872908ae205a0c9c797019a1e7a093cfe107a9049641087ab019a049c42d40c981720b8c09280c9103a033442b81279fc204a2092c0110b6e030c1ab83590f2e03343cf885d1e8d03260db835b06b239dc1e1881b1c061ccc3948e591c061ce43aa83a1102a3dcc293812881730d6440780c5019a1e6441390a70252)) (q (ReplayFast.packedGroup 6 0x37c580445985fa1162268c18306360c6433b8f951ced00c601884d0825300c40944171806205c2070c03101c1177e01890c28bab00c48674591806243422bac0310be115ce0188bfc89c700c42ef44bd8062424a246c0311fcd122e0188572891300c47f2442f806234aa211c0310ba90fae018903a877b00c456543a780622b9a10dc03115fd0816018857483b300c46df41cf80620e9a0e3c0311ab905b60188d66822700c40894111806204420acc0310c99020e01881d880d7022c0358af8809312d40fa85908063086c0418b23072e01242e2844b00622e446c48b4f16fa2e540e38ace806301242e2808307362c9c0188397043605645ca84bd1c522d441148da10e9e3a5c37f84031695056602485c50436159480a8e968093086c041839b164e12dc1c38397170629e402f8b2309162e1c567802b02b211341ff841908120d7c5ca8b910df21c0437e8565021219bc38e869b0e8e0fac83d81330942411c217816d03ba059434e87290cea359402483bd0e5d071e38d901482d3249449a8323123d05665918ce5172236245be8b950eee2ce2041c08302d2102459140838106071c5aa8b230912056404181c716be05a41ff8565082e2d2425c841b0e8a02c437e87470b2618240e78ac0838f108c2468b2302d2105c10281c707fe05642718b271d2e08b438988f10d12172c38087711701138e1ca815902d20ffc59184170812106c24684e28b932224179888289c72b3c5ca8b91187e2dda246c1691646106c102815f157508160ac8aa5040a2c9c6f385cb02b22a940b483ff1646105c2048745153a15943ba4205872a2a6a0e3c1c7046608145408159154a08940b483ff1646105c204841b070a1d1454a8a9d14fe2a5c0848565097202c4521872b202908160b48b231ab608140b483ff1646105c2048b1f161a0424241c4b91559108e2258168840b056459541c782d20ffc0ac8b23164e3a5c10285cb082e10240e342059d2e056432180830c6a179c0fd816916462a1c0af892b120608145b7832b065a237423e8938840b020c74b8a8702be008c5938225096a36bc75185e083eb351c3af41d78ace0afc5b98d4b0941071e5528b81173204245ac41699b8a05a4157863501062c8c5a7864302b218f42be85e70072122427d84ef0402161c23f416982b2190c04186350bce2c8c27d8dd316fd05660ac8721164d0576179897682b32c8c20c80831d2e0564591815d08462d220aec0831d2e05640ae8b231b1205a46e68b7882d3075c1158e9702be1ba401180690d0a1a5c5918489021204b40c3861d090505760418e9702b21db4591415983ae00c45918d89091600ac25b876f02b22a3454e822908061dcc2264159805600c424586e9045611342e28da10e9e1a1c37f80690ee2057c2018b548107071c112823d1d2e08bc305821b164e12dc015834d03ea00c41718b23150e29d437484bd1656101c05880830df21c0437e86fb0ece1c7434d86890e8e1d2c1028ad500d21394271852d018a16b40ae81590b8a17243538dc50cda04cc2048169163e365c82385eb20f5086e10d8b0c83a73e7c1ae41cf82121c0434d870b0265071e0e98e97164e0ad45918489091a1a8c6e990310e8a2aa40e381cf07fe10243bf87710e021a6c38183b116d11c0e0c7870302651dfe1d88a98839f0ad46e98b7f1645071e0e381cf034a2c9c3a28aa916c6063c591848916fe121420c84090c122e043388b7883a7374c0e382b5039e06942f282a9056e074a3bbc4b91c2d074e591863d03a6190c2448dc5060a1024170857d099e377c1ae851509091dd654a8d7b154919e633c804a8ee7171475e835e8edf1064591476d88462a5225ecb23083212f2390c72116451d8e20c847e861b0c343b8472188321c82389c22d004601a439387128e571be4177872a8ec30bbc1768f5c8e8b1d14015802514fd1d1656380231529188626786208e870dfc26d473188960c12396c2f31ec91c862ed8dc48e3715842b285671b822cf238bc7390d1e06ea389c0450bc11c3e25685208e07042458f46e9808a011c2f046e580162a2a36cc46121891b4e59988d7064623622e6c209196207f415583ef0b9916be2d78f7a8d9b0c8c1a146b9801a360a35bce2f1f06087a35ac59906b91ace71086ad89ee28941dd46a9847a36420c8cf21045a064233fc15f1e4d19ee29c83d71ce5194e277835c8c67060c7d3462982ee423a313c3d90489188e06e801c8c2302bc6dd424981120922035c08b006e02ec57485070a4601ac290460d95860da2043c0871fa113a63298ed489cf190431985e689ab10546dc449989d2126427344d189a21352008c011216d17ce00890be8be3004453545cf802242e22e6c0111d9516c6008909e8b130044671402d802200b22c3c0111b611606008906a82fb00440be429580220a522a8c01120a5153e0088d7c8a8f004475245458022397a1c4c011071114c60088f968a5f00442d844e180223f2a264c0111cf1131600890348967004481b44b180222dc2257c01116d912ae0088fa280df004403744a580223fc222cc0111fed115e0088aaa88ab00447eb445380222b7a228c01115b910d60088ec288630044785442180223c0a1f7c0111b390f960088e4c879f004473843c1802238421ddc0111bd10ede008877e876700446d943ab8022) (ReplayFast.packedGroup 6 0x265417a81e704c215240718c530692326c377869f0ed6058c16f810d1321058e0a28ea71f65043617a81e7028e04340b281630b0a127240cc4f507ba3bf400847cf8cd215d6429855e81a30f7406844d38cce080c01f8820846f1f3c0ac40d181a2134c2ba8237103115d6269885f1031134e068822f01a2134c101803f05c621ac40e8305131607c4038882901a61da403b8574905303445b58e2e89a719a417f83031c62134a068c0d1105213e442fc911067e093433384ed103520a640e886b10be0bf4470899503ce268417f899f01a213741718eff17160c8c4cd88291325217e06884f91221215650c832313f10c6e42f88fa81a31fe40684193884e2652068c0d103260b8c435881d05fa262a0c9c85501a20f740f880f91f66098407e80af05c20a6c21840d18ff20f7442a8df905c621ac40e80f91d6e0d5404c8b1501a2076c0f8831b03260c0c352c81d10ea1a94504895313e21f9e1948cc28d4b434c3528961204e27ea352cf7512a20c8c77f41939342265449d89930cae1a92068c85501f21ecc7d98eb7032603f424680d10fce0aa425582b5024203e475b803516d602fc847905d073a10dc1bc47e781fa03440c980f9060a19a43f3855e90ab0f7440c887300f621ac40e89a106aa0b8c4ca8f7510aa3ea449d487380f621ca43ac8fb10be0d0a439c81d10d623844c8814700be0b8c77c869f0e6e0b12438c0a9015e0072401c179100521be6e980f882d7241447c816b11a521b60a9854e90d70f741128fb890d30bc417288f690cf0fcc1ce486585e2109a431c6af140121864f5816290bf241419188f890bb04dc09e801c8cbb197432b8a1890b7241419788d2900707341a581771005216642c8a0705e2240a42cc2f305ee23ea42bc99511c20b9c4c84855932a437c4c945b38a6216cc06648538a6a14dc35a84e690a3080c10e884f807e076240ec269103a21361ee8fb89093293c192897a908f072404b83a28ae7151c2b9416182c206a2422c60508e5210e19f83a3003a020c08d82e0908327341758a44907f0dbc588483d9846315c80a8c609073271417389b28f9b19745ab45bd8b7a1f32239c47308ea10246da44bf8a7612fa24ec0230939191e32382de906f0e8c182449d84561272419c4a90b4d19fe011867e90630bdc1788980905f011c0228c62905b0cfc1ae87c3040a3eda1d0c5c102aa0b7c1548f7e84ff0e8413f482b99522edc1158c54905305542e0882385320b8240ec81307ba01ec3d98eb71f6600d413483bd09f220741aa88191ec62dac4118361104f105c66548258da6237a411c39d19960de421b844720550cc61958331064a2952410c2111035207e5f8826b18e5207677190a703e2392240dc51501821fb240cc667049a157a40bc6670aa120562188b74902701ec33e4811820e0424643480f8f860b72406ced91aa91f2624487c890170f747df407180e239aa404c5df0a41021e01980868fa317fc301858882db0cf40ac816d0fa1201e70985e70b6e088a2a7c0a90a9d201679b84289007177c3034801891a02fa0abc01302ad1ff62458db48fcf112c69487e68ff707140ea80f48ff3199c1268b5c86ab18bc1aa47f7885e09023fac7ef091a06123f9c1d9085d1fc62058dcc8fdf03cc07680828fdb1f0c0ac47eb85fe1ad42f347db86820a1c6a880550fb51f9e3f3839c8fd32dd40f88f2a8fcf11247ff47e58b6e0bfc06647e38cca0faa3f0c87d05ce22723efc2e7136d1f764e688f31dfe27723edc1d904411f660ac81d90f8608823ebc5f1080e34423eac12100391f4e462888505ce22da3e8c5ff06b91f3e74e85bd06b91e3e3c78a6c8f9b0dcc26d47cb83d2220a3e4c48b08511f1e2238267073906462e581908f8b16047e347c38b7e16ec1ae47c182fa11ca287c50f02b11efe04682868f7b14241ae41578032055a3ddc1cb03a20a3c7078d848f73175c2f181588f6f301c13247b5849a3eaa3d9c1c503aa03f23d8c97f064a29423d7ca1f05ce24323d6c5230bea0d723d5c6690d6a1ea629785e68f4f22f419388cc8f4b22f475088c6800f172c25a80068f47177c2c88522887f10fc1ce47438e8603023d0c37f1e651e7e2e185908f3b371c6dd479b873a0ce621b844c82d705ac19c4799872a03e23cbc31b0c06074a3cac8b905ce2322049c09315f11e4e6f587070d0d1e461a7835119f91e3e52282ef12591e36529832714d91e2e2258dcc8f130f7c1bf8d4e8f0f080c01f820505aa177c1ae4781890a121c2c08f808eff0324240425b84b6074a3bac1c303511dce31c862f0bcd1dbe0d0819b0105086e22082d702ad06be10d81af08fd1db62238ecc8ebf1d7c196832b13111d7e533833112f51d2e21b8e0c8e8b39041ef472f8a2205c2395c5230e27199c09486150e251c861ea83de8e3b00dc05d4235846a398224ec0450986127238dc48d01751c4e0ec835c8e1714cc769447182fa11c2381c52f049a073a07dc1c503aa03ea37bc097003911b62c0846c8dd3292c48b89368d4f297c1738a4686a70d3c1a98cba85131594144469d8b0211ca0bfc17f0d3705ec00e43bd877a3bb2343c1fb0a4519b68218b1a874b0e94300906f07a9193602c80550105105620a8b428c8708b4393463d896a351231ac4b91c49182e20386f71b2602c22f8cc47189d17ae2fd861e8bc3))))) (q (q (q (ReplayFast.packedGroup 6 0x235e22b83cc8d3710642434259862e0c6412c869a918f1c8c4ba88d709be0ca64638a53065229b246fd0070d360c5246bc72312ea137c4bb48038a5a14ac4b2475f90060692197c75f142627fc1978956919737bc4e248c792ee260245ec6190c2a014a45cc1c920e122760be847491132c2c43ccab916520f6c58148779dd60a9a439cf55089920860158e2282330464410486b9f361ec63d88ce88cb31964292402f9ba600ba434c33f0e7a2c1242fc2a90c15210e6168c9f19560f6c64047ed8c8a18dc2f3451f8bbe185428f450b8a160ea2287c6650bcd142e285850e8def1bdc78b42a5854a0b8237bc45b179d0fde22d83f68d6f1adc015802917a11ae65e7881c894f129c2904383867e16dc2ef402f872600ba07dc6650f510346332861e80fb0e0c3904053867e1fb2026c5470ded00be1cb884301a233b464a85071e6a00bc026852f07360332026cced0a0e03ec79a873d0f862134665402f8a0e00bc35c8dcf00fa2be42c28053009a0f4c520873c90b70bc4172891a90b314bc066423992da25ec46d89870472259a42bc5190f862132427cd2716e52136126859090870adc15a82a9072e1c423ebc47b035917363eb87de84ab09542e648419082215a33ec84311de19f44e448439e5229a2420c86913ce0bac47d483f995630b42038c9e906f12a427e482991d626c417389c28687208c1a189c4903b207440c8a3f05d62492411c9bd138a0c8c4eb4813938a275c1978944901717442ec85df0a3920266478c2b0806325a3dac97313120c8c4bd475b884e2312396c1c5034908d611a85208e231ac465246b797ca009c61746b197d630cc0c7860a8cff2964727824d0a3919f617a89da886b3b8421a465d8c72208a32cc61910111836176835c8c1732bc6428ccf07b630ca2ffcf7f0899173610b835c8b0b1f0c264426787e6136413340d1872e03422a5ccb7198e0ec45f94357896a0d5a29ecc9317c20ec464744bf85320c5a10dc5010c19016602c821a895f101433f442385fa173211cc1e704710f7600287b487b700ac30543a58b8212ba1adc5ff0d4902de13780b680f314f41d2407380f201cc00e42ed8406213a163c6590a9508e6296875a846b140c211416584561ac2068cdf704ea0342077c4c50776136a068c0d1000a0e4c33484f50abe1ae429c8feb19d903ae184835681a30014068839b04c20c1435c802f1b9e20dc32340d18726145c00286b9073609840178dcf216a132458383ad13de1cf43fc8599002101de17b88ca80a32164716404f8e5a28fc1768a64800b059400285b700a2204c11a83dd1c62013c07c8fb305c2112c1f99018809f0014334823507ba157c0b285b700a2204c068804f00ee08e425f80ab01de03ac421423982ca00142db866900a2204c2af8fb1097e0b8211ac4f5000b204c6e9800483b3196c32a8a6c82b70e8c16e40058cfa202c028881302ca0cfc15e80d107ba2bbc7d882610a360d5413882dd05c20ad40ad8e4b046a0adc41f81d90c9e080c171805f07260c641638ff9073e0d6c1ff844709260014399873f0e461c4437a8d691a7a3a645158909145e08e4516400589261cdc67c8cd9188a340c36a84b90ace29cc002435b890e3fe424987330e7e1c4437a835b1ad234f474c8f851a490d6e2438d00858f1614665415d93aa271417a88ec80a319740288b1107b620a2028c0d102ca145c3e182c702ba01443fc857107ba00420aec0d10a2e1f0c19f85550ab2156c1028fb1098a133c16f405187ba03440b2829d098a0a6414d82c70a2e1f0c28d828d10263ec407c815b0aa20b7c7fc864f00a2085c03b8421086223441ad839f0d6e32544208ca502ba125439987111d322884517832912c51ade39186b690970bcc178890c908320e45308979149a0604491483985e60bc449746b78fba123c1f287330bda1c444dd8e9913450b1e0b280d1067e0b1c2aa8559040a1ada163c165058e0b2406885170f863ab426283bb09b60f74414c38701f1204e32e881289ab11d426a869c8aeb249c48e89091d42248a0b2c0d104ea204c0b285750e7905961ee81651929208608d8082893b0bc4369849c903b20e4476457589ea15d240cc2f105ca24523fcc6690bcd15162a28ff48aeb15d40b283dd20991dae64687238ed61c8a3efc84112591276178849d12411f5e3ef88f28aeb19a40b283dd0ae91e0e6e38db68ed73314197832113811c8e4a58dbd12811ade27684c48d4b0a8418b465d84ea03420b2c0d104ea0592232c465090917c668c8d0d076230620b2c67d00f6034428d81648b5b34443eb87230be1059618283dd02c916167be8484893b0c8441243e58caa38ec7c7416b8caa212a0b2c44b02ca121c665416582b6034606884f91099058e33383c101823a72068c7f901a1043627b85b281a3034452c852281a3043426e881901a221ac40e84ed09f2265447089a1133e0bd43668b8f132616a42d683e51e8e2642086c3dd02c609840868203007e2064068881d02ca01ec108820f1f6603e475b878301320a6c15782990a4621c428386a502d61e045e6815f189505ae47d885b02d50596086816501f22dac35b4165821a2dac7304163821a080c01f816300f63ecc07c8eb716d60ef4111416396d60872086c3dd01a23e9440c886b103a265447089a1133e197440e80d110d6) (q (ReplayFast.packedGroup 6 0x407c79a86a50396070c0b2c78116610476171811d056a0f7c720837f03fe0aa40fd86091bd605945e78f170c2e086c1568187038622e43eb82a500ba0a540e284690b8a11243dc83f5078a158441e854b196a130c25a858f045607d2156cf1709021bdc213854b165a32d42038bb918ae2f9411583c68437186c30b82e304060bb401f8587156a122c293844d07e212040c382a50436109c2a188c88437109c2a189c900c624a20b2c60907720b8c3368165030a061c152875b00c624c469c890a830b211c15681ed084e0f0c5314165995632a45db8c811942159c02383e8827f1e446558ca9176e31a46408c551942328c25a882f03ee159c261821a823b0adc15a811d076e070c79a901f0e8104761ff82a9056a07ec2258305057a1adc3a2811d0a3a3cd425f88c7196904760fd813f08960c1419f82a90a321f0c08e839d10ce059466584770792164208ec1fb08960c1428c87c3055237ac0f98ff9056a04fc19f82e307be0dfc08e8165078a136c2c888291c02193c2138497128225fc1638980823b0cfc166811d0c2e186c1768184823b10a4598811d05c91d166558c2d1952327c64084b5109e0d7a09fc1fb08960c140ff8e41027e085c3a2481585fa3d0a2dac09f0b691f1e12b88248e8b0f7c3e3474199da1a9676b83de876f11f40d642a5974e2ee45d983db1785070e0e581c3034904fe3a082a4827304e409f8814822b0a1c1db82850c8218ec147811520651a464eb89d31146271434889448c470a3c6a842a5876e0a140e882a5051d14fe29f874485c3109c4bf8803207905960b282e081b30364311405580aa0f4a0c2c203007e161c0608829043e1a9423b847d03090f261e486a290cf377c43348a1823212f20d9c6310365220662186a290fb14b429589a690b70bb42c3446388c60b92371c0b109721b8a42bc19f0332020a2bbc6170aee431a423c8c5112a0c8445f4845867e215a420c09706d520e67b58f3508e90dce21e843706e615f42c3482d874e13f2414c0c10c3d20961d182e088df3e24237480d891636e22ffcb370af60c5c18a85771e8911a62ff8304858f137c16341438016050a08ec11d08d1166e2cd86150062161a322c6390c82191411b47ab8a0e41923bec3af0d8312042f845d583da15c42ea8eab1a92027c03188d905e623722eac68d0d1e1b0c39c8e3f1c06407451644bf8c0612fa191ca0d13fa0c8c4f945719072297c17b882481c306840cd80e088eb160423a45318a022cea257c0131735060e59b8c290cee060c839829f10890f1e4a0809f11410dbe2e584b5095d0bbe00787fc80ef01dc43e418194920b9c532412585de0bd451f410b88721752010c36f004219a4085877d0b6e179c2b8812500220dfc07741258efa19a42db85e70ae20e0c1dd835d117a2daa085c36f004219a4429855f024a145c3d5837f021504961b7802104820f1c42986690abe210400283d706fe042c29885cd024a25940c043c78cd2214c2af824106fe374c29e810b0a0e1eaa172c3c7010509b639a86c104d9060647780a105ca0bc40c047e1865a37ba0c0c18105d622d2385c8d305ce253a092c841030219540508829024a0602172c88305ca22021b7c4f5004106063f088a082cb07440ff8846804300840b2870b04821cf428b851b0f860b7c16d81d1053a355407784c506fe0dbc6e989210e7a0a6414681d10e7a07fc1388847073e06043c7c72319491c2e0b2802109f21cf427685550ab2145c262882d0f86014c2bc880c861b19543c7416582ca090401080050e7a0144357844d07fe1c2c486887d01422fc45d08bd5061a2f92385c89f02cb13e42ac85550ab600842768dd30e7a05943c2882d02db141c67641658a1205b40464021930e229c64a83d70042146c5d28241000a323c5f082710f0a0ec43854021930e229c64a83d706fe2e9412080050a92323c5da8c5319362f8464884b7004236b40b282770762028442d48a7930e227e1208dd28d9b228445386cd113d261e2ad8c9492ef2f84633826b191925d645090c1114d252e1ca8c9491ab23544b588d905de2602455c42711551c2e4a584270caa22844d2870b138525b60e88846915f22ac45782f510fd25961128dd2811f023c0414963840a122415d494b884e273242dc99f131e226c42d8996927327f44ef8b45140524de4a9809f115524b67758b371ca11f7e20d84868f4f1e9c19687de921b243403b492b888e10e4817490d81422432490c2df03921abc16f891d889a0704807490985760464255443f887e1132418c1bb1d563f023efc8cd063e2302193c327065a2932336c4271389060633682f110620bdc529818114d919b63ef86d3104a37bc496866d11b1216e32d870a8c9b1934496832712390a8e2cd835c82bb0574151892505ee29922e4c4890b4d01de2e482f100ed209641c8922899314ec21a405b80b613223efc84b12111b4e3698825125a0c84490432992ee0ca20c2c015030917363ef885b0b99249e05280a11129246e2ef85c106f121261958848824b0494755472187021c8248bc7c305bd222e05280a1111505b63e1816c90fb21f445282f5114123be477890d973e08b41138bd89207133c84d464d865a0c7c49041858026061432648f78f860b6a477cc03174608ac5eb48eb82320a9a378c6f10eaa1532473c4570c4d) (ReplayFast.packedGroup 6 0x199c40d416183e2058222bc5b70fd5096e12d87968817181426843e7869e0f9a150c2a104b10f561c0805c87a732cc61b83db19110ee617a8a3c876f1ebc51643b386e20f4a1abc35719490dce1e180cb13c107d620781f486af2fac1358c6e869707240e8884086171f0c1854333863e25ca14acfbd1f5505f66028ce104d631ea0b9c42713bd04ee0d4817302f20ff203ec80f1abe072448e402780fa009c83e813b00fa009c820850703fa107c14a80bd02fa17c2185c96d05b905f65d6841b1cb6050c0be80c8852b410428384ff1d2a0ad4157841f0a4a1c3c0a08b9d089a372c6af8ccb034627bc45d896f0dd207b4050903d0eb2302460d8bf717ba305c29484b516750a0e4a9895d0616223209dc07d0276009c83e413b872a04ea09fc09f115904ee03e802720b61c3c1ef904103fa0ad47d08e950a0e390409f83df072e0dfc1a58bad0482005409d9055044504fe0fe8137069504562848f2f1d0501f60138115094e01f482d870f0a4a0aa41d98d911bee374c2908fa11d2a1c1c005850719da0dfc1ef86a5077243740e1821f027e0b8c21382950f6106d6213893682eb2af405e8e9f054d045603e8027045e08f415490411d2a13fc08a8dcd06f60e2c205835318b633340da8c851866333c2618356822b009c03e90410a0e0aa408a8175017a33b20bac1870c150456013807d0e1e410428382a91f4207f417e905b0a4a0f7c352834b039607440ea8abd02422cc430d90950f4501f601385250a423e8474a850700fa129c6e98d910c1205d41ef811482eb390467686a503863fe426f853c80fb0894013807d15c20e541c28391192a2ef465c8c33199e32bc0118727080e361c058407d80fa046e818838b199501f601385250c1201f41cb81158506325203ec0270576045405e81fd0a42141c7d0905b0e1e07cc199807d07be0e7470a844706ea10dc32e86c080fb0d2c08d807d0232037c3fb407d8682075403e8174866707f429085071f42416c3878525067e0a6c1a583df073a0ccc21e882e86670ccc10782408697115c06c86a4822b009c2928e951d3e14842838fa105761c3c08a82a71e6e05cc55e8365034a06b40e1844d038a1644352843d0739045629085070a4a2e747d0870f067e0a6c08a844d10e617041bf882e811f023c0ab83ae86670f7c6cf428f93d23d64508408f8f56023c1d7411588fa1db2013c69d004d00ee2e5863c804f009c1a5813d028204dc01d83d503f609d413882af005e0ccc14781151aa2067c7de433383f60ccc1ea802706960abc13a814100760dcc1db83c5895216ec7db437390d220dc2fa802f089a0dcc7dd85b91abe0e74351873d078a164464c433383f60d2c157827104ea009c1ea8609028200ec0c382691f6a0edc7da873d212232646468c9d191e0ccc56284b90dce325c3b28401208d0f561a58027028200ec0fd8275055e3cd42268d5f076f1cf429e434b804e061c0fd82bb04ea06b41ea8609076e1f5c30d86171b9a15ec1a586b7179e05746158c9d193619c464b43d5804e09d40e181ad1e6a407c8188740836b06d46524377870a09020c2c6310c8901f61ef872100fa0f547a18240804f09d40fd869d03fe153415d80271ed642140c28ff9005e137c6158c8d17c2326c0c788c70f020a6410e8ba4830b3d9c2d8829b06ed009e2a6827104ea07ec34e86090eaa3fe443484df1856323464e8be1004e063c2658c9b096a2d9c64b87f1191a323c29e8407102a06142048c98899713f426584cd0d6120be2c88cca8eab1a742a682bb03fe09c40fd8e4107be413414d829d06ed153613a854d1e6a107c3ef8b308a9b0abc0ff827104ea07ec34e8609083e07cc7fc802f175a045441284df193a326c63f9091191e325c25a84011ac2352c82344df8cfa0f0c38a87390eaa153429f84df109628b229fc8e313560bd44d24115822a14fc6ef90af0739019e1138066904b21a427e8ddf0996133416d85910e7a326240acb370f56369221ac723194d0dde1f7843484270ddc109805c89631f0c25847ffa05a22444608321113105d60ea86490d75025e0ba80968f733bac7e14791889634a23c0c975128e0c2c4a0475b8456308a2d8c51d1ed63d9c2d8900d0be51cb61ad88df04320d7222bc0d908ae1aea34ec11d0d3a1c5c41342c79ff20b1a38bc38b02391a766e6811c87a703641e9465d82fa11d208ec11d0b3708ec017407b80f600ba2c7c6190b350c5e14c865d062d104e2098f3c823b1a7408e85e50b1e42121a5c4fd099613341d3834b0e591bde27081c28d3b163c28c811d0d3a0cfc17f87c309961ac62c8839519951a762c789110239163e11e811c8ae7101c657448f9eb222da1facf350d490fc638b848e87d304f42b943c98ffe26aa1e3cbe3193e0ec465142e580c60a920b7c16f1d1d0256720809521b904e66e381391b750b86426861b0c890476138811c859b27344ee8fef11e503767b583df0d4a037410f40b58bba3da2056c0ad016a0072156c6150c32167442d421b902a0fca08ec275023a371c15a879d03f61fec171867f059a0ab410d8484859b1e747fc80f907b20b1e70082e0855b211442685d706090a562a187590a5a28b426f89a484373dac79a87810d39047615b811c83eb10dc1fc411d823a329415482b50d6105a63ad806302d1047615a811d1ed6))) (q (ReplayFast.packedGroup 6 0xb220a2cbcf028a19b20b4cbe917ce2f7c5f68bdb098214c20a2c3c7196a152c59684b5028a063c1528b67045631720a2cba104562f5200fc07d0a4a01f4100800d072e0e541eb855d0aae2be4598807d0a460aa428487070402003457c8b6b056e007c00582b505c60c1419f87a3028a0b3c3c24145857a087c7bf844d07fe1d142a58b2d028a1e9c19880a117ca0f6c5ef4145915621d40c985b505c904a60058015076503962868922816b0bb4111407d83f602d403e82b90c3a09d4700851b056e06b401782710a32168415682b111ee37ac412873d174a424449f40b5816a039403e82751ed2180422485d10bb216c459040dd8cba121445c8605037102d613a807d083202d420e80e51e6a17c205ac27503f601f42d18419081a167c05a80e5204603747b5901f1e6a1ef423682871ff2137c0a240dd81ca407c79a83f507be037c06e40b580fa039408e841d0169039603e828901ca04a427c84f50ab215542e48dcd06820cfc6d4839b004104a60fd80e51b9a01f415c802f05120084101803f01ca145c03e81290cd214bc2cc885302e2095c2f4857f04e20ac46e9871f035a22e43af84d505ba076c0b4816b0b9905a6404816884af121c2f4857f0562374c17b826720e6095c1d74267890e099c7fc8ca71c0212740b5898285ef121c64c41298042080c01f85a710662a44094863d073a09c40ff87bb1c85039603e841d01c906e62a387d481cb07ec03e859f098a13b4144802f004213641ce83d700fa167c262841908960a2428b82710562374c0ff902301ca41cc39681b881cb080c22580e5086a085c26d8c9885130adc03e4121882604820b4c16b084e299a03ec16900fa146c0134083840600fc2ae8557082a12f203ec34300fa145c343802e80fb0d0c03e84ed098a15541c883850ab2156c0ff85170d0e374c138816901060cfc3e18053053a122c2fe8ad1089a0a247db830b0bc2035a144c33f0686145c02985fd0d0e374c15a87c9090a070c58080ef8d4633b2041c39112060c14010407d82d20d0c28b868700fa09c40418b3704d20d6c26284bb051211fc07742c98d462cc2144cb37060e374c22387310e7a06e438f8eeb20462d041aa903107ae14a46478c671926327464b8cf7051106e639e8731028b121464c408380fa0d0c28b868702d2020c0a280e5888e1cc439e876b191a1ffc19486d301ca018c0dc8ef081cb109c0724267890e10d20a2c48701df1cf41828c98810701f41a185170d0e374c13880830282408c39881c3057640c40108e431e91020e1a1807d03fe145c3438dd304e205a46e6873d060a326423f844d0e7a0c140c28021192a080c370855d0aae00fc11b846108ba0d2a03ec1ff04e20d0c28b87c300fa0a6439687c680fb099c66581690686145c3438dd300fa09c40ff847904ce10d40a281f3088e1f0c19f855d0aae0f5c1c5837f0f92014c21484c501de17a4303846708d6085c101896d0106136c06183e50869099e0b483430a2e09c40ff807d028a1a1c6e98479088e1f0c81882f7073a099c323802105921c4217bc2f7090a07cc22387c3067e15742ab83d706fe014c23885e90b021b642328203042e25b404180c309b60f9621383e5078e039619486d30cb6018c5c680e512f90f963ff83e51199136e2ea807685ef1c8c3c787dd0aba155c02985e907c905163438123056a0abc3ef880f028a10d465383290da60bdc679447988f2121c6e68e01194e3c5c3da4479856a0f4e1578fb480fb0d0c28b87c3067e1a1c6e9827102d2061c03e8141088e408c23c88b9038640c43238e4304ce0e74580855d0aae014c30389630af20b8c1e984db084e0a94031857489b7109c234c8b10f4a230a1e9c6cd03da124410cc7330e52109c4dc407d8a2e1f0c0ff86871ba609c46e6807d05520abc14e829b0042131410c84d9003a0f4c226407d9b9a145c3e1833f0d0e374c138844d00fa11a40aa82b5038606b4721847f07e60e74222855d0aae117411b448f919e123c442447182b2136c2c0441584221e1a1e9c1ad11723d3c3024343804e05a62258169082a146c34e41699b9a05a43298471082a374c1548e01035f0f4c66a41698ca61054243818710be10542d6865308e2155c13a86690a2e14bc0d78487030e2bd401782e3034a07140ac84d505522f3c1a182a502d2210a329c2b5082916b634e841488e30c0c20ac4710ce2146432984ef071211241c88395082a0aec7ca829d0d61105633288290a3214bc01c82af0afa2eb46fe841488e311c434d82bb08920fe435381fb1ba61a446e685ac8d2306b43488e01112a26144bd88db02921c62238c4710d36332a238c3950ee61a9c34d81fb1ba600e41c586b91fb2050c8018471075f0ebc59846b9872a139c69783f48d371a9c34d46b189f61ae464a46a78a2e13d429787f88d3711fc57a869b107211241fc82ba8d372bd423f8f6b1ece3cd422484d088f311e481146718ee615dc06846459046232a31ec39d07e60082302c1c3012d01360d68d2f026e0132300c80b1ed116e63ca88868b63187479a90ad0d3611fc7b58af51ece18042ef847309a2071477945778a32186c3d4434b86961112265c33f0995153628a8712877b0ef437243b987721a9a01dc229007514a633b892c89ab14142bb43478cae0d1a268c58109a9133607987f48997) (q (ReplayFast.packedGroup 6 0x11244ac40e985e20d22031c8d308a6257c162895d000a14e429a853701d222344aa89610caa2e5c031893b0d6a1152162c1e90a4e40f2074c1e9000a14e429a8537111a2554063845312be173c22a893b00c603a4347873905891156320801b05c60a1a229cfef12a5111632d8655143110d67338415805e03e21faca05000a081e10389ec87cf08cc11f8020876709c41d983e5879636441e6c005003d0f2e1388e94876709c474a822f047a142413880051aaa3fa40e583af06aa2dea02acf4300aa088a1d7c38b003d0eb61d88bba87533ebc22643a1932a267c470893b1dfe0c843c1899286eb1d1464f802b18590d0631890bc835707c40d58137027a0d021b8c2b5047a04ea1b2c5210a0e239a17ec70f054d0b9620b839c852b10441b04245800a1c5a0cacdef092e3b4449c41579f3a281209dc005045e0a5401a827505fa0c0c15483dd215204ec75b8fb3032a055c1728e49048a20040ed835b994a0d2e435832581960b1a172c005211e11f429242c785ca0b1c4b8831f12f10b1e192832b1499055e14a8275055208bc1ee82fd060604ec75b8fb3006a34a41ba8e491d6e00142928ccb0686113209dc27507ba42a458a8035044a1e4c163838b000a1c3c29280f301da055c1b2847d02760dfc1b84157900202fc5668157088216441a58428858f09d400285210a0e141438783dd215200d46e682c706b607243d0854686b702a400285250fde423c1b58338858f03cc0028801159a0d6c1638239109227d2163c1c9058e3c5a1bac0a9073a11343cd83750fa90dc6054854f06d63cca1adc83f01c60ab21a5ceed204a2002163c481019210ec239429581f20e2c002811d0a4a001408e834b027203e411782e306b60a5485483d9058d0d6e002811d0696185c30d870f20b63e840ac844708960bf42e1434b9b8e36ec6e68005060607ec29283dd1b8e001422685210a0e2cc41a1c591090210e406443418862215a19cc70f20b61e7a198c65b0cbe276a194c61d0aed0c2e61c875b174d0c1e01a880085ef3374670840119b50b964fe8955064227ca167c0c101a10b260c28444855b2edc62a8045193e2edc8248ca8835f1c1c0d742a5822a2d1a147c80505750a1e213895284b30474100421b897219ca0f6c6390c5e147a0dac52520b620a20d7c35b06b906862968e2681eb0f3c07a40e183de03820b4c31f065a270206ec61d004d007e00f823b01b9051605e81a10e35037606e801f06060adc01340e183da1f2a06ec01f0606051400f80dd09f20adc15a822f055203840b4839d102e098419c857c82d3199c070861f0a2a155c22685bd02c606141e08b0b0f8a12040c38878828b007c06e86670cf6169428a84f900fa0b8c0fe822f0552038430f840908aa11f423b855f017a0dfc0a2828b01b609620a2c6a3022a3cbc0a283c7103e152c25a842702d202842344145996a152c1e384b5036a05a2070c6390c761d0c1aa40dd803e13e4070862f0aba03741ce801f089a10dc343850715e6332a06ec2b5003e13e4070855d073a007c34381fd0552332c283807d16d63bf43de8447081203741bc86e519d903761b8829301760372070c07d1dfa007c27c8551056a086c2ab801f09f2113403e801f056e1a1c154850701c22cc405e8187035d03863438507056e0dfc07085df028a2c2c55c84071651038631c80e084cf3ff42838f3f075908ae14788fe84370dfc03e801f09f2111c15a8efd16d60bf42e1821b0d0e2c842ef421b96d63bf417e85c307fe155c20c814585521a1c3d18b0309fe2c2c5928ab916522c3c0fc856707cd03864958486803f007c2f2801f0bba038400f807d005e112c1ce821b0456051212bc3550c3d08ae00f807d056a374c10080d1035a00342fc877c828b01f4070801f005e112c1ce84490bc6086c15a8dd3028a3c5c348421b8bc6175c2e2821b0c120ad40a2822b16162ca42ca8ab884573e842c8421b8bc614940a2c2570abd038600f844b0892086c304802f01c201f417f82e3056a0aa46e982010016003c35b870f20b614846da82210a0e051210dc05301c30f5c2ab801f0b8a0384304822b16162ca42ca821a8457145429786690b2205642fc83a91ba62cc2070c01f005e19a403e844b0bae038419e803f16162ca45428b2504561914203821b856a2ae2070c5df0a45007e15b80270436007c03e85030966148a00fc21b003e0384333859d0abe13b41e0425984b21efa10dc02f01c2086c276855509960c1210dc0e10cce007c1ce90b1102e157c10d83051d5a0a740a8826684af0804154800b04cd03860178257070a0a1c12b801f054a0c1419f85550ab201f429185090a0e177c3c283cd05a233b466586e501c10a9600f807d0a4602f40b6428784ae15642aa8287051301f42914287840600fc28485df059e240a12bc01f050e0e7403e825706090a1e143801f00fa02f429185070be10a1e182801f073a01f414382579dfa2dac19f82011ba60aa415a800b15d6148c3de88b90386141c834825706f218c46b783a0850f01f400f8efd16d608040058aeb0a46141c2828487073a111c204837907961212133c453086e42aa12bc33f16d60804005891b0a45014e03e8524803f374c029801f00fa1c3c82d80270c3a417c5984053803e0f5c2ab807d060a1454333833f0f86014c3d181b98bf2) (ReplayFast.packedGroup 6 0x1ff2165c3cb0cfd0a8e4458063013e226a13fccdf1802063c620426d80f61fea12bc07d00f638ca0dcc4ef0e0506762d2808681df34a413a80870a4900b6333867b033a00b427c81b90abe3f7c07741b98b4a199c33d8515000a067400f802d0aae0e5c01082570372187a12bc203007e106c30b89630c19067620e84170716199c27c8256805b09b4002851b017a11f428a8667005a14dc0ce402d8cce13e4016838b0abd00b6223851b000a00cc05e847d0dca2af428a86670f92007c1ae802d07fa1694214402d8cce17e45ce82ed005a0082045c00d01161972115ca7d157106761518466810b357c3c386ae806709d405e82b908d600cc0428275017505460a882d8810b0ad4165889f050e09d414782b9056a068c0ce81410596021482d8287002609d414782b9056a0abc0d1819d02820b2c04282231abe11341678524810b004c6e6802104fe080c246808b010a35fc169837f160208aa13fc669100d08ae226843b088211bc568831104fe08ac2478c99098e1c1451442d38d6610fa165c1a3072e332a163c64d06350a1e13a8286851f2c840d1803304ea02fc00c86be84db0014324863704da157c6e983af007e080c749426d89f200fc101833f07360e444888020843b00fc19e833f16062c2415f893d135d06d66ed8b08835700141fa41958f3a371c78081aa83070aa404d80872046112c0d980050e1e060c0ca873d1fc602e41364195813606cc002905b01e60abc0fe8195018206d410e87c10aa62b6479b41838136021c03d80f920463fe4223800507b20a3c0c1834b19bd0a3e1c583d90d4609ca136cff9000a19f4065834b0ae204ea10ec447168106d61c58428832b00146b6413b9bde0456002846d11d103ce03d80f9010f045404d807b000a021c07982b51ba606d431b813a81e703cc122808681e7021c03d87b306e2374a043c08704ea0454225809b00f63adc1438b151b4a3ee412081fd1f661ecc0d9800520b60ef41118421015230d2043c275022a026404d807b000a0f6407680f320b61c3c7b18dd303fa0a1c74a81b5018209046e1864f0c6e087415d80870282391c0ca8ff9000a125c1a5826c832b3fe4002834b0329087608c88eb06b20b4c2464115822a086613a8348822b0e5404d82190c6218dc002870f1d2a045405c807b06e20e4475b8fb31b4a08cc16f828f02823fe41ad4219800a026c0da4115800a04520eac4b90b25026e0ea809b000a112c1198dde83ab185c30d809b05da075413881fb108a18fc10e41d588fa186c7fc844b0136080c01f861705da01ec00281d505ca0f642238e950a423e8419c82bd0f0e1c1c1ba41d5800a1c3c04d84471c1a02e600283648137001410c81d508fa01ec7fc809b059602e41208e951f4213746b6883b060e0b1c18b8c8c858f21ac41a82c6860f0cf46d281bf03920c1c6e3431789ba3fe400287590dd20c5c53b834a862f0e5465242cb9ff201ec0028371038a3b8c0a5c33d06962c2204dc0050432026c08ac44b094d026e225807b03aa0b941ec8219013611f47fc8005060a09340a582bd067e164416582d1022a0c5c1bac3ff082e106c1a58374813711f47fc800520b60ffc03d80e3082e112c27e82e507b2026c33e80cb0786052c2b889a681372e946488c9b176a026c647421983aa186c30b807b03f6112c23c82e50c2e186c0fd83770a32112c23c847d1ff211dc03d800507b2374c1388f011b8e245c6d2873d174a0cc410c849488f301ec002882d1ba61fea1bbc005082e04720eac1d508f201ec1bb447986fe11ce03d886e83ab00140ea837f06f611c608e8fb883ab01ec1b881c503aa395a0f0c7b306e107760ee81e111f505a60b48e1c88db27244e181e901950f1614e83c488d701f483e84f909f6009a234ce550ead104630e84191f923bf45b585031ec20bbe2328170852b0a5420882ee88cf119430f852288cb14143d64461880e18d2207c40f1b7109562db850e84a707fc129827d04a9115e1d98ee688ab001403e43cd879a0472229c23b06e10f9e0028391003d0f8e118802e866f07ec19b4359803a083c153434980f61e6219bc02f0a8a01f2187c23d07cd09fe5198a6f04fe29c2180c7fb06e10b164368d32850f374c01a82c5050e428c28480890bf60a840a580ba8543082c10682a106b90b1601a82c515c6149400280ba858b14ec7d54287806a18fc55e8fd30c45018e03188d285071454258406380c60a0c292414992321bca064c7d108ad018e229895f058a018c49d886512a5018e141845312be001427b8063061e02f477e8b6b01920c044a98287129d0326225838b06ba121c283827280c7114c4af84f7050625840f4866905c6018c2d486250bce15fc0b5406380c60f5c1a4406382920a0c4b0865503d2125c39b872508660f84229895f0e660014446806312aa031c2258957090e0f8c4ad8f0d12a20cdc78986750a66059c4a68ffd01910d26229895f061f018c71042879c060d6439b805f0daa3c1c101830304810a0e031828712a6380c39f86f510ca24ec187895d05064084385895f06921f8a187c28712a6380c39f86f50cc62234229895f09ee0c3c17185b2869317d42fb85890fc90a1e002895d0cbe07a424b873f0dea254c143806d12bd0a1e0f4800512ba197c24b873f0dea254c074893b09f60a1c3f2870a858b)))) (q (q (ReplayFast.packedGroup 6 0x1c601d807104de022405b824105021cbc131820d0d6902de038826f011220cc5598a7b04c607f40e9831305420902038c5db0b4e15ac2b68a9115663604137808914f63e7c6038f47037e05ec6fa81fd095602dc072807083530fcc5e49066834b0fbc72741818076138a0bfc509059e0a220b0c03b05de1fe20a5c59d06b904fe01d83a705da0902092c12502670894017412582660494116822718bd04ce5d78bc1045204960048ba481cb0c640bf81c90396039208ec6650fca0e0c2c440ef88a2139a075c927027e018a073c251062a072c23440e587320f5205fcccd098232e2053c009057502360468125122a0ba4492408d830224ca02ec53b1dd1012601d861d0c0100fe1dc80e5125d00ee01d8009160900ee01f8b25072200ea01fc05d16060ac402e8b03055e2ae479c8b1d007e08a42618b290b961594202804880bb023415c805c811b029c01f405d807e0afc02e808d014f001c594405d957200fc11484dd05c60172046cf1b007700fc19e81c5039a0cfc585808d00122c1401d8247154e2c0c1478a93057e2ae457880a7017e2ca45848309146e07ec4f2832b065a25a451d861d0351029e017803b154e0a3c55c803f00122c141238b03057e023411484dd00bb080c19f824111ca2a1201dc03b16520ae401f8009160a00ec59482b100ba02640468229038a07340d280a703f6087201dcb0b00520024582808d096e00fc003803b16061d3c79c82af0dfe08ac1af405d80122c14046803f04d2017459480e7000e0abc581405d81320024582803f067a07140e6833f05620ae458181a51612017415f896b063e25a2073c09900122c1404684dd067a07140e68b290fda172c0d281b4814f02640e281cd01cd02365928b09011a00fc19e833f01d602641478a93048e2bc458180a706122c1415f8a3703f60aec4d682f30bb628e2075c08d04da01f2046cb09007e080c19e8649011a2c940758247007e0cf419f8af1154e2c0c14783091572029c5708b05150a0afc0af890e81d72c2c1d88b1304be2c62073c1a500c6017602e8ab8814f08f405340bf880e075a053c33f122102461dd8170810310dc125407f880e12e455f4061880e208202fc02b080e01aa004c05f001208ec6fb400980c2017c15b807f1b220c0c0f0802700be0adc03f8d91045e020411286a900120964154854917862ec45db8bb3175e2f0418484c3096a2e147a986c880ff018415b807f03c2007a03fc06100be3ee400f4061875e0b3c02f800904b20ad40308dd31bee1e745d08bb1176e063c1834061856e017c1d78061059e00140048259055208f411d84530a4200fc5518b0b15422a3c5418a8909fe130c1a684b901d50186002838f06b2364202fc05f048a0eba02fc1fb007b09d409940098012007c01e818700120aa415b82b500be374c444845280bf00f402f82b50f3900f6004805f05520adc15a803d00c209c400f80e3000a04740d7870f0a42416c10080b9001629643fd821f046a3fe41a5883f10560ab2035c21b01610186004805f056e0c0400f405d831e2c2201ecdd3006a09d472482b7017a114c1ee80bd000a189c7fc814a80130adc03081fb0122002403580bc80130aa403081fb0012024469483ff007a08bc0fb82590046017c15a81872062039c840837b0716413c02e81610e3a01fc62c835310221a4a048c0610012090c02f82b7056a0c041d7830b03f640c4700835700c5002600480619ba60d24165400980be0adc040800906020ebc6374009810208bc0fd800904b20aa415b806100d70014077406180d634a418180230e3a009c03f802d0a4613fc6328c6d18ea31440fc81070ace0d4425a8d9880130024030823d18e6020611e81fb05520b3c22b83b3075e02441528e8306aa0c62030c0091ba609c40408c728013018404082590046029c00482b7049e02fc030c2590046029c00482b704ea0184354824f8ace335a053c24304b20aa415b82690d52322c6548cd7164a041c184881f014e2e1469481870d9e0ffc7a540098012093c13a86a91951093e0408ca88267105403e40098012018405fc2a90102322a030c2a904ea1aa46454009807a0964011810706120a5c36786cb0d321af403086d70266061c004807f049e09d405f424f810240c460f4081847a0e3420a82ca801309640838023052e1b3c34c82b70d961af46ca86d70266061c07f875d03ee093c24d84a309fe00240238045007e02040538c13070a3082053c27505ca374a040c5930c12029c8318080814f3cd422a86d0810330541be8c1080c31a2c34c81f70046063c0408d9b014e04b425180610011096619c82590606374c17f82b5165a1cc46e6433984b20c0c6e9878b067109c613883e486730f34283830306720ebc00285208673105400f41af9bd63ad40d7425984b20adc15a8339003e2ae4229433984b2166c15b8339000a0d6622980ef0ff50ce615a83af18650c2e81881ac84b3096400f82cb80fa364212ccdd30b360ce415482b5000a0b3c3ce82cb06b2047412c852520b6002c6168c2517a2087c135830b07410d666e983498716105219cc39507ce0e4400f823d08e10c6e2c98e190ee10c5e2258480862321f481e430784d6018a172c45301790b4e23e847b0af50b2e00282ca8137187404d40e983ce03a2124c249059f00141e5410b8216) (q (ReplayFast.packedGroup 6 0xe5c09f405f80c20024026847d1b9a029c169810d0c120eec5e78561053a02346478c9d00be30aa039c55719d90136026807300ba025400e8fbd035a00d4053803b0cce2af40f040959d3e2c540d64073809a018400e9081050601ca026c04d00120252039c1b3004e0b141c480d0809b0174030801d0cce17ac7de8e731d0600e401983d70366187c09b8d2f1a6609140608097009a01cc109405d80ba3ef402e8009066e02bc33385eb00c2043401687bf041a058c22640af8012017404ac061003a06cc01384fb0a1d017600e80b500ba02bc0048061050e1bdc145820d012a1e24333824f07810256030801d016a017414386f70516083406082090416354423d819f055e09b442e827104ba08d41ae866706820f7c2218094816b018405a903f00c207ec03080b5050e1bdc74a8d50816b199c73a40af88f62abc72080d68153214426b8221095e1f6a030c33700c204f4100405180a2064a030c00900c2374c00e81ad1172029c3eb847d0af636440548e950402186c387800f026a009a054c02f0cce16cc010844d0a2a185c0c282c902b214ec1f94061801200bc030866707220804010800b0a2a15541d580e480c300740d28026807709243878174803b00140f8803b00c202cc07880af015203b400e90d510e202d4314908f02f2002407e80a703661c3c15d84591ba503f62d085a521760d8474d811901fa080208cc08d193103f610784a50702090205ac00900c200ec0cb822b03e2007407682a9028211341ca8118803b018405480af007603b412f83a308fa068c0cd80b3000a02d400e80a7002a382c16787b905f902d61b58b6480c301ec0ca403b886a00ec0a4803b015e096a01dc03b015e10c40e58061016a18748474061995e04040c38061186602d60d18cca80c3333c25c8060807707c403d80fc803f007c05a85970c2a00ea125c40d049502d622a801f0cd217441028522803f02d41c58791003d04d62f387730b6e21da00fc2a5000a04d400f84e6854b15540c084eb08aa119205ac669000a09d41438dd300121acc18785e70ee616dc37280b5002d07360e6835c81031034040428580fa0ab212dc41d06c1096630e841902e2169a0f4c5210a4613b433383c10aaa073a0f3c41b039e0a0482b843908ba05620d8c5571f4106962e9905b1f4206ba0b7c43500f9057625c80b11af61bec24f8d468293021c69441198b4203360d980cc81d33cd4283885880e311440c0401b80de22cc48581e500e203a451482e705e228744d485b7003628c408c84dd09e2052451a81af0a4e244a0a4c11909ba006c518806f116628a448580e905e226a417786f10361046651480e912160b9c50e80710fca28d40a489e3065a04620a4c90b01d228a417881fb135104666f78a28803703a44858a2905e226a41778a2900e2242c07482e7143a0bc44d484f70fca28d432b86690d5a0fac2f482e30b6e006c2bf806f11660cb40d886ed0ea6183a074c427145101c651484271466242c17a8a2880df07a4002806f01d2242c1788a310c961bcc39d866103ce125a037c2e100e2034c037802f1fea07a408c8935024e236a08cc0e910ca07a2074c07100de07a44d480d3005e3fd4074894511da079c00289d30cc21c5439a873f0ea61bd41a2881d05c2275c27487e713a218cc4de40e9928a204c190816f137901c603781e900e203a408c89d702920cac18f894505ca26f20a4c8ed03ce376208cc8ed03ce00144e98149068d03a6074807103d21f84432893481d305740f4807102320694171881905e203a20d2c1ef0cc2394c7ee415d83d201bc0ae8426823300140f48865126103a62db8fe30bde247a038c1e900de26640028a0f0cc223fc70f80e880df07a417481fb00de0024069828500f601c41068209041618845da822501c6326c6e68c8f2092011c648837f0ed23adc646825b05fd01c66f7807b01a601c45ba8dc7065e0bfc2fd907480e3108c171808d0b32168403881a480df07a417481fb1bde0bcc069820b060201bc05487e880df07c442e801d04b201bc152401d83e2217430880a702320072180c2e1065d0bfe4fa832b06650bce0698285859e0a12174c2e905df07ec4f142e985d237bc0f442e983d20cb451a832b12ce07a418f8a2305cb17ec1678eea848b05642fc824483d328a40f482cf1c810b86167863e83d329740028a630a5624940f4903c85972b5c0238f76858b0c0c06640919876172c61c403b807602420dcc03b03710aee01d88ea832b00ec0ca429580760a52156c03b08210aa601d82c4854b00ec1b842a180760d0a0a2c03b02890a5e01d8600811f00ec047428f807620b2144c03b0b1d0a0601d880c84e300ec1f4426f80760b82136c03b10ad09a601d88a0821700ec08542638076118a12fc03b0edd096601d8908849f00ec4b14119807604620f6c03b03d9091e01d884c848b00ec2854237807619620b1c03b02c508d601d8236845f00ec266422b80761fba114c03b0fe5089e01d854c843b00ec395421b80761e8a018c03b006105c601d8170840b00ec2ef41f7807616420f0c03b0979075e01d848c839f00ec24541cd807612220e3c03b085d071601d83a6836b00ec10241af8076073a0bdc03b038d044e01d8112822300ec088415980760562072c03b0fb102de1938a57063e2982044c17720e9) (ReplayFast.packedGroup 6 0x9ac63b8c790aca02d2037c94b0c3a09542e280b70c1230ac053878b07f22eac06280eb00de063c13b8238818b33842ca8cda817702dc30e80270136113205bd031129602dc1dd83c1102e07dc26b8397004102de28d80b70362325205bc5610c3a252c30d86090abe073c1cb8bb5191e327464b8025016b100403540af8c3a001438780ef0cca185c00b80b500c6077400280ae816b005c03181dd0c3a1c3c0778061059e323418b8b3710d60f0c0b940af80c20fac29085070356189c1b940a9806e0e4c07c403787260e2c004803704b60e4420f87f1186632546668bbd199e0dbc6644095a07a1ba2048c52107be141c86e408d811a23540d086e881171dfc822865c811300147f6852480a7037402940779b96029a02bd00307f2029a026c1691b16387201dc76701fe2ac476d401180ee07ec008401f8d5e0844042401185c6007c03b803b002e015c211808b1e9a0cec04488fb141227c402686510bda1b140548011064614cc71f862d040616ac43140118022007c00288af012a0f5c04840a98ef62824328861281130bd4044409583d6079447d4091812a022c00f801700ae024450489f10bda05ac2e58ccc8123005c02b808b003e0bd447c8905058e17b4740408b8022007c00b8057140e21546f74089858e37bc47d404d8e763c7200fc04d003e32ac04a804d0112172c654404d803e025404480770076005c02b8423000a0b1c741804d04d63f3c019809102be022c2e58bc1072e3332045cbc3072e333a044c0570022005c04482c701521e32044c0890115023e6198bbd199e333465c815f004612d46d7408b80ee025400f803b057a08942a48cab195230b424c874f0ea21bfc36f846105f6327c0af8393176d02261718011007605041e9405782ee00ec03b82e31f52162c282821103a5013663985cb18e900ee03b8017007614d4343403b800a004445d896f0142015c03b8e730c9e038401d804d17d5015e1eb8011000a22ec01f80c7002e015c4b780a107e1015e331830c807700fc0508e7d1d55007e008803b12de001445d8077002e2dac77e852320be028400f83d7000a235c5f5829320d2015c55e84aa803f005c5b5800508ca3bf400885a7028200ec45d801f00ee00fc0458e730c9e0222045c011002e2dac77e85230aba0efc1024089802e30cc0448ca5058e057c5cb403b8076050417182b300223ed201dc01100ee005c17182b103fa023c2a3808b0b7e16ec82f87bd015e10b445c8605007612aa057c0170022022c04a80050c723ea4130807703fa0ac421182e3013202ec057814505b2075c10181db016a329c00282c70f4e02a41eb80b7018e06ec346868f0d861ce471f8e89145d02d622284970e721a3c00288af07ae20c2057c08b0b7618e400f8259210102a6196831f05ea296a045c2e300ee005c00882b1011e07f416e82db02b6420445c82110826022c3b1401f8a6a005c2914011802e004425684550a450046002807d0022005c5b54011812a131417180110aae058403b80a90b6e17443de801f072e0904057801504461bdc2f940af8cd204d405340a988960b8c00b8095003e19a415c87f920221dcc273826105020e2c3d48507012f2bcc5984077800a01f403b8669012a0b8c04b8853015e0e0c10285050a123bac05440af80ee025417186690f52025403b82e30f9e087404bc02f05c601dc04a802107161f3a03bc02f05c6025439e8097004201dc16f838b04c101de171873d012e00bc01080170d5e0254092800500ee07446aa853f018a11340a08417034e02640574097812e005c22a820100162dac10f409785c61cf400b8217012e02d428488d1001a1edc3de40b58a7635442708dd3038502be03b82cd0caa0fc204bc2150a7607fc12984c90a8e35440a68137053600ec3ba409588aa13e417184f50e7a00bc1c88021099e025429d8535078a0d7204ac4f905c600bc1c88021099e025459f821e812b13e417184f5005e0e44010873d012e025416a83950b82061c2268ccb0832182a04bc4f909ea025400280971aa2030c0e18017015e198c0ec40af80ee02641f8409782f613e401782e309ea1cf404a83910042133c3178511039a160c132800d0401025627c845520f9023e1078150811b0edc3828a1a80e7032c4a14061859e393a02fcccd045a2ef202dc00501aa034c08940138026016a01dc121014d007604f887e802f0cdc00b801d0c3a0ae40d680350b4216940048f25173a017c30e8d2900763a6c08c405f8b4a168484e844c80bb325461980bf177a32e478f87090e4d013655e86e520a212aa01dcabd2175005e19b808d007601340cc819f034601740048061003a185c30d805f0e1e009c08e8229002e3a541ab405f809a186c30b805f0076068c23e847b0012018408685150cf61a8c22680730469023602f803b009a068c23e847b0012018430d808d021a145433d86a30a7a02544b7408d811a013403080090076068c02f861b0332067c23d805d0e1e416c04b811d2022071c047801719d9025e00e8026811b013400e80610c2e13e47d08181004d017e20f803b80be3e84026861b003a0184004804d00be023405381b5023a025c23e8dcd03fa410401d816c812f07f405384fb007603a40e186a4812b0e94226408d803a009c02fc04d0012018433380a70c2e017c73981b50782))) (q (q (ReplayFast.packedGroup 6 0x1c5de8ccd197230cc01183ff004a2c5c15b8c9500ba057c321842b0d0a092c1fc8697020232140968ca5031e2fac0008d29057e010462d40398012333415c8ccf096a00ac1ff8025000e2ef464a8039197200f40c88069190900e601c8ccd07fe009403f8cca807b0ae4667856703f233342e5800700be12d401c8025022e00ac1ff8bbd197202fc1a781911d8210ac66583f7197e23442808c6e805700ac619803d20f900ae0038bbd0056057c0048c94805700ac34b8007177a008c02382b10262041c6424047800e2ef40118ccf024600bc02587010d121be4337803f199a0e1465c804700ca0024027406988560fe2027c025199e32bc0038bbd070a32e4023802b0d2e1d1c01183e1162e3254241812f020a040c0ef804f03aa35ec32885c700d20d9c063809f0d5501a61f08ea90865013e023849f0ac63c7c1b48433018e2e22017cccf000e0dec0048391192a333402f85cb011d00ae37e8685000e2ef4011802b199e012c1bd800919723254321802e809702c4657402b8d0a0094206856f199600ac02b80438bb63d82015c2b7192a001c5de839106f633343218cb8804b00940158ccf0832332a015c57f004a001c015803f199a01a4619841b199500ae41380258056333c0218c33000e012c6648caf080200fc66682b5192a2ef40128565070a32e40588bc70df21c0407f86890ec2043c037404b8086107c61940438056012c1c880688057332402182b91866100c01540438012010c6648007177a325402f82b90bb60e446198caf02be0ac415c8c33192a32142b486c7057a013a021c043057230ca02bc007007e3332025c007199a373401f4043999204240038bbd0046002464a815f02621a54341804b199a2d647ae8043195d012e00383850077015c5de402f87223332015cdcd195d001e2cd8393192a001c6198caf073633340408c850056333c2e58d568057001c6198081073633340178caf00560894025803a810302041588cce810332bc0038c33073633340158407026600ea003c0070572333a003c39b199a00bc1f1823b18b63254003806f855e321201fc03f001201ba01fc4dd073a32bc1ff803f186600e415c8ccf0802332c664800900ff10dc08b83f703ea321466784dd192a001c62d874b01b21aec273844c807f13741ce8bbd195e101c2018ccf19920adc0408c95023e017c6428041007e0afc62d406f89ba32545de8caf00be009401dccaf00de30cc0048c9500fe333c1588c85020e2d645de802f07c600ec62d407f8b960572037ccaf096e0d7c37e8747055e0ae46428ccf0ace00242508c9480d30e6c6678009195e33242018109177a120c64a40579eba32e2022c2250076316c1198041199a2ef40af8023190a041c6e683ff02621a54341864300870dec65c4041999a2ef40af8023190a041c65784b716b21ddc20183ff1996333c664856f007e0af40208cb900ae36ba020c74b086e3d0c7af83d0807f32140838caf16b20ffc665815f0eee333c2018cc90ade32940118b17000204b434a86db00ae0bea000c15f0046041c0c58189031e0004340868501fe1b7414882fb0f9a0be2000c0690002010402186aa807732140838225057e00fc5de802302be011401d868100d100fe11f8ccd190a00fc0038cce807f137417182030482012c64282bf044a3c6c6578679007d012e665823118b608ec64a823f044a0ffc78d8caf080633242b7804b00af17147b0404b995e333425b8c85057e130c025874909c9012e3b3804b007f0e1c65c4029813e0284031401d800a0232007c07b0136005c167861b0c2e187400e839507b21ee4014803f09ce0954808800520b612042908507001e07f402b808a80d714ac296880313c237ec513400fa0fa0804053800f03c100fe0028003002e3fe422680350b82091a01ac6e9012a14ac01f4029803a0e5404d80350652113200ec09b003a14640358329005101ae04d801d0a3200d40dc844c806b1464137401d8136001400180170c36185c00e81c51f420604226808500c2023200ec07b0136001400b861b0902416c00e8d291ada3e8457e847505420a5200ec07b01f201ec1ce801d087a091a00ec005002e3bb482d870f01720de2001c94b00061464194801d013600a6137844c803b01f4001c017016e1874001844b0136009a001cdcd0c3a00740148c051296300c25a80b70c122fec01a8bff0aca100403580270b8a163437184810eba000c22783ec80d712d403d831b174500d6014801d17f602dc4a5861b0c3a01ac01a802680d72fe460284e72022079c1fc8c2b17ea00ac03f40358902116c00e802917f202dc1678ff90bfe21ac4f783d9064900a605b870f1296186c30e80bd010e0524566807b005236d41fd845f08764044115879a8053187405e8087016e416c7768481006a35dc32e401d802e187405b861b129600748088027013600a416786170f723e840fb84390b8201ac6b6877e80d706fc0e58269014d00a604d86170902186c0a18fd9049a0db40f38af90072227200ec0170176112c30e894b09ce186c304806f084a079c00e8ce119ba0bdc66d8565005201aa00ec61b0c3a252c05d84e7089601bc0f3812304aa02640578063031a124439b869f10c20072057c0a50142223c7c3887a8133109430e8609059e026405280ae8133026403180a302fa) (ReplayFast.packedGroup 6 0x1d1c00883ff088e106c2258f190d6e170c05887871905004600884868033002428a85b3005a134c00b800304ce12041e3840b196a241c2a5400d8026000400580330aba155c598850701261a8c57c85231aa60064016810a80170004009803304020034005855b00122be429e8cb5045a2ee41d68ba08017004c100800d001600cc00080130ab60024010800515f200742d98017044e00ec011401d801215742ab80211dfa2dac0bf8523043e08842f9878703960c7402683c6802b0f5c000401380fa003e004801d00f60014071800f0072004c1ec837f004a00542928237002e17447fc801f089a10ac2e08035006e0894023401f801e001400a85a50a490056007800500260094167801f081a112c223802b1ed63d9c28e901f20c201840fd866b040a170c018821f05ae005402080b3097e08ba020c0050056003c0128f3500722cc2018c00500563dac0048013003e111c7b3844b001e147433582050b860dfc03d82ab1fe60f3c004807b05623c0416c402b803e1694007401f801e001400e82970c32185400f858716ca0bb412685bc803f003c0028013052e146430c837f00f612a42b585970ade016c22683a9029e070402040138072003c00e807b000a0e74009801f052e186430a85190062052a00fc013001e00e400e807b073a0a240444013801e001401c801d00f60e740f68525046e3e840b8843d0b4a1132007c01f04ea007c12b801f000a003c7b5807b04ea371c79a801302720592009c01f000a003c7b5807b04ea371c0098f351ece2cc423f84d11a85004e224801f001e001480f851d0a0a3cd4335815904ea111c21c8096801f007c004801d00f6003c28c802b07b203547de854100c2419c021824100ea004c02a404387b203542a085870012003c7de812906da018428c801d01f606a4004800f00f6113404380f719e23ab439e402b8012003c00e80cd003e00ac004800f1f7a01840fd80050cfa0cdc7fc8045062100ae004800f1931007e0028525002e01ec0028525003e021c00480431ff2112c02483d9009600d40c1802a809700141c583d9088e1494004800f0e1e0b3c4bb806304e62204207827e8093007c00280f30a49007e00e8009000a007c292800f0199007e00285250e1e02e400f824d00c2005c002803f00d6150a01bccf5178a33ac7bc8ce6803f0014292800900860124387800f0172416c16781fd20820304283804b1b86005c01b8acd1dda029c15387c1003e0002025c07b000a012c00b8ff9006a25da025c1fd08b2033c8004049800a1c3c2928009001e02e4024813b022a01441958dd320fa06b47fc8073128d012600285250012003c023c0051ba641f46e68521035a141c7fc82730cfa01160658570803f11340aa837f075221cc03b401d80120e540228047049a007427781810c7206ba00ec047001e09341ca801f00c2005c00e8cf0803f0014253801f008e0e5403d80490c62012c0aa80f7010e1132025c23305bd0126279801f008e003c414401f808e093400286190b4a1854147801f0899011e00282190a4901160fd84728087003c0d9404182a603d201fc041030e00fa020ca0500c6109c00b8a1700822854171890105e2267417389ed0086437c4fb40438b160a647d482111a5a180c064404180c60104480862b0e7e1bd40368a04807f28146f7803f084d010600b8a16807f28144358157007e3dbc103403f8392240417a82e7142a0b0c4f64037833a3f6a009c7c3002600dc26c835d01f202ac13e40378b0a245c05580f68067001405e8001002e2bdc0028b6b08ca3bac55e8dd30012061c01b80330022323c615803f193a0f6c63f83970106008201fc2ad1931004e0058012807b02740ef8d7480770a8c7e78be08047008c01e803a80470104021899f1396008c128842720b21cf2011c03f0046276c452803d07922522011c043133e272c01f89db007a25240f18041008a35a437586c30dde1c941268e69135614b4011827b008e080c1828f6d05a216fc75685868047093473489ab0dde1b54379804513960cd447882431b4a37ac82c8167051a26d416081470045011e126827b16c2080c4e78a7721420db44da83631cde2762022c2e30e7a3f8c2df85bb0b0d010e01f833113b600f44a481e300861cfc24940438dea2cbc4e54041937e272c01e8dff129100fe28d803d1292267c6fd89ca807b272c01e899f002e1f844ee403d9396005c01e89ab007e37ba01ec9cb03de00f41e189da807f271c0738e87053e036c05686f6807b272c0088426807725244e5812713b900e61c580a8805f0e5c000402b9e020b72012c4190091008e13c81bc800f19dc2898262800300ac000838500ad00060158caf00460ae46678009192a00040038bbd162e32e4012823318b6019c037402599720094665840900460ae4667802b195e12e40038bbd0012325408b8ccd032210ac1fb8cd319d9008e0128ccb081230cc0008007005e325402283f9086e32e42158bbd02be008c112803b0d02017433782331ac6316a017c001000e08f4666803f00571fc40124001999600ac0128cd3000200941c8816f19da141c0f4402b80020e44657802b07fe00946198ccb080e333c2b7804280030004666800706f600fa000c039199a001c5de802f056e00041168c94805f30cc0158ccf005e15ca000c02b0072)) (q (ReplayFast.packedGroup 4 0x1c401282550892171408d80170902000c016801b0c12003c0008491001a1cdc39a87390e4a1a843478011013a00f45f2859517e500461bf800511b225f44b582eb0b5e25041f080792081003e0038009000a004c3878025006a03bc00b8e030e6a1ce4386868f005200040dd83b506fe00340618eba800f005c0028035001200ac009870f0c2e01c401282550a1e000c016801b001e00bc0038019003e0b9c00a400780020014018800d06fe37ec1e18011004204ac72090dd01be3b1c0528bd1000e044402c401b802e004c002803f00c6006c0f1800107860dfc01b8022803700041bf80170026018c0ef8005007e38d406583c30e6a1c3401d8a0b00364374019839f076900ee0098005007e005c031865f007604ac0148779036e0fc201dc06303be197c0658001078623f41bf88f521ba0e7c01490088073004c005400f801e16e201bc00f012100d600780528067003c0754031801e0382013c00f004d00be00787d2805b003c05e402b801e07ca011c00f1151008600788b0803f003c449401d801e225a00cc00f10f50056007888e8023003c441400d801e0f7a005c525000b0054017811b0012008400980010016155c2ae800d0436135c2ad8033044a00142a4828500323bf429185070a7a32d42a584b50b9612643a7874d0dfe) (ReplayFast.packedGroup 2 0x10072169400080050896009a000c0130016006c00b8013005a000c00080a517dd00060018017002600b400d8005001232645f78029014600742a180010eb214ac1cb837f177e32f411682ca8007001c0028035001200c4009870f0c2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25012 : (runProg 6 (evenMask 217) (s25012,get4 s25012 0) p25012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h46 h48 h76 h82 h88 h90 h94 h96 h100 h102 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4284,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),(R Z5367 u96 96),(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z2144,(R Z6978 u46 46),Z2144,Z2144⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z200 1),(R Z4738 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z5968,Z1168,Z1168⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3351⟩,⟨⟨Z406,(R Z4949 u76 76),Z406,Z406⟩,⟨Z1429,Z6346,Z1429,Z1429⟩,⟨(R u49 Z2719 49),(R (R (R Z7714 u40 40) u46 46) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨(R u79 Z659 79),(R Z5146 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1850 100),Z6568,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2968,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4368,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u81 81),(R Z5443 u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u108 Z2178 108),Z7035,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u38 Z263 38),(R Z4773 u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u90 Z1268 90),Z6018,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2518 49),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3452⟩,⟨⟨Z455,(R Z5001 u76 76),Z455,Z455⟩,⟨Z1503,(R (R (R Z6386 u24 24) u46 46) u88 88),Z1503,Z1503⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z7805,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,Z3716⟩,⟨⟨Z712,Z5207,Z712,Z712⟩,⟨(R u38 Z1873 38),(R (R Z6717 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u90 Z3004 90),Z4024⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1021 u88 88),(R Z5605 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2225 108),(R Z7114 u46 46),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z299 u102 102),Z4848,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1362,Z6124,Z1362,Z1362⟩,⟨(R u49 Z2597 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3528⟩,⟨⟨(R u90 Z504 90),(R Z5062 u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6446,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2849 127),Z3765⟩,⟨⟨(R u79 Z743 79),Z5257,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6803 u24 24) u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u127 Z3063 127),(R Z4104 u76 76)⟩⟩,⟨⟨⟨Z146,Z4664,Z146,Z146⟩,⟨(R Z1071 u81 81),(R Z5731 u96 96),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2329,(R (R Z7319 u24 24) u88 88),Z2329,Z2329⟩,(R u63 Z3273 63)⟩,⟨⟨Z349,(R Z4921 u76 76),Z349,Z349⟩,⟨Z1393,Z6248,Z1393,Z1393⟩,⟨(R Z2668 u36 36),(R Z7642 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3589⟩,⟨⟨Z582,Z5087,Z582,Z582⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6494 u94 94),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z2912,Z3847⟩,⟨⟨(R u15 Z761 15),Z5319,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,(R (R Z6947 u24 24) u88 88),Z2083,Z2083⟩,Z3115,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4304,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z948,(R Z5372 u96 96),Z948,Z948⟩,⟨(R u108 Z2163 108),(R (R Z6985 u40 40) u94 94),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3177⟩,⟨⟨(R u65 Z226 65),(R Z4749 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),Z5978,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7497 u24 24) u46 46) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3359⟩,⟨⟨(R u1 Z415 1),(R (R Z4955 u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1452,Z1452⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7744 u46 46),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3651⟩,⟨⟨Z677,Z5177,Z677,Z677⟩,⟨(R u100 Z1854 100),Z6590,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2979,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4444,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R Z5457 u96 96),Z979,Z979⟩,⟨Z2187,(R (R Z7082 u24 24) u88 88),Z2187,Z2187⟩,(R u63 Z3241 63)⟩,⟨⟨Z275,Z4784,Z275,Z275⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z6048 u24 24) u88 88),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u113 Z2531 113),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨Z470,(R (R Z5009 u76 76) u96 96),Z470,Z470⟩,⟨Z1510,(R (R Z6398 u24 24) u88 88),Z1510,Z1510⟩,(R u63 Z2811 63),Z3733⟩,⟨⟨(R Z720 u94 94),Z5215,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1918 u102 102),Z6738,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3018,Z4044⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4536 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,Z5636,Z1027,Z1027⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7145 u40 40),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z315 15),(R Z4856 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1370,Z6134,Z1370,Z1370⟩,⟨(R u49 Z2610 49),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3555⟩,⟨⟨(R u15 Z519 15),Z5071,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1631 u24 24),Z6456,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2859,Z3793⟩,⟨⟨(R u79 Z747 79),(R Z5265 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,Z6847,Z2015,Z2015⟩,Z3082,Z4124⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4684,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1076,(R Z5750 u96 96),Z1076,Z1076⟩,⟨Z2339,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2339,Z2339⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4926 u76 76) u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,Z6272,Z1401,Z1401⟩,⟨(R Z2673 u36 36),Z7651,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3613⟩,⟨⟨(R u15 Z620 15),Z5115,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1788 u36 36),(R Z6504 u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u49 Z2932 49),Z3858⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5345,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2099,(R (R Z6951 u24 24) u88 88),Z2099,Z2099⟩,Z3124,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4324,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z5401,Z952,Z952⟩,⟨Z2167,Z7001,Z2167,Z2167⟩,(R Z3200 u46 46)⟩,⟨⟨(R u65 Z237 65),Z4756,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R Z5988 u94 94),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R (R Z7503 u24 24) u88 88),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48)⟩,Z3397⟩,⟨⟨(R u65 Z434 65),(R (R Z4980 u76 76) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R (R Z6368 u24 24) u88 88),Z1471,Z1471⟩,⟨(R u113 Z2744 113),(R Z7765 u46 46),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R Z693 u46 46),Z5195,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6632 u40 40),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R Z2989 u26 26),Z3980⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4464,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z999 82),Z5491,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z7087 u24 24) u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u127 Z3249 127)⟩,⟨⟨Z285,(R Z4802 u96 96),Z285,Z285⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6066,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u113 Z2537 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3498⟩,⟨⟨(R Z483 u26 26),(R Z5039 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1520,Z6410,Z1520,Z1520⟩,(R u63 Z2823 63),Z3756⟩,⟨⟨(R u15 Z726 15),Z5239,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1931 38),(R (R Z6779 u24 24) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u127 Z3045 127),(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4624,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1051,(R Z5660 u96 96),Z1051,Z1051⟩,⟨Z2312,(R (R Z7293 u24 24) u88 88),Z2312,Z2312⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z331 79),(R Z4904 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1377,Z6146,Z1377,Z1377⟩,⟨(R u113 Z2632 113),(R (R (R Z7553 u24 24) u46 46) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩,⟨⟨(R u79 Z555 79),Z5076,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6468 u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2884 u24 24) u40 40),Z3800⟩,⟨⟨(R u79 Z751 79),Z5293,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2027,(R (R Z6887 u24 24) u88 88),Z2027,Z2027⟩,(R u108 Z3100 108),Z4144⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4704,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z5845,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨Z2344,(R (R Z7405 u24 24) u88 88),Z2344,Z2344⟩,Z3320⟩,⟨⟨Z392,(R Z4935 u76 76),Z392,Z392⟩,⟨Z1411,(R (R Z6294 u24 24) u88 88),Z1411,Z1411⟩,⟨Z2682,(R (R Z7669 u40 40) u46 46),Z2682,Z2682⟩,Z3617⟩,⟨⟨(R u15 Z634 15),Z5130,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1798 100),Z6534,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u113 Z2947 113),Z3866⟩,⟨⟨(R u79 Z786 79),(R Z5352 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,(R (R Z6956 u24 24) u88 88),Z2121,Z2121⟩,(R u63 Z3138 63),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4348,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z963,Z5417,Z963,Z963⟩,⟨(R u108 Z2174 108),(R (R Z7018 u40 40) u46 46),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u118 Z3214 118)⟩,⟨⟨Z247,Z4767,Z247,Z247⟩,⟨(R u90 Z1262 90),Z6000,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2509 49),(R (R (R Z7508 u24 24) u46 46) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨(R u65 Z446 65),(R Z4989 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z6374 u24 24) u40 40) u88 88),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 Z2788 118),(R (R Z7799 u40 40) u46 46),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3686⟩,⟨⟨Z704,Z5201,Z704,Z704⟩,⟨(R u100 Z1863 100),Z6672,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u90 Z2995 90),Z4000⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4492,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1006,Z5596,Z1006,Z1006⟩,⟨(R u108 Z2218 108),(R (R Z7092 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z295 u102 102),Z4835,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z6114 u24 24) u88 88),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u49 Z2549 49),(R (R (R Z7532 u24 24) u40 40) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3505⟩,⟨⟨Z492,(R Z5056 u76 76),Z492,Z492⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6424 u40 40),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2840 127),Z3761⟩,⟨⟨(R u15 Z735 15),(R Z5247 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R (R Z6796 u24 24) u88 88),Z1977,Z1977⟩,(R u127 Z3056 127),(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z5706,Z1063,Z1063⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7311 u24 24) u88 88),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4910 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,Z6168,Z1388,Z1388⟩,⟨(R u113 Z2636 113),(R (R Z7581 u40 40) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3579⟩,⟨⟨Z567,Z5082,Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6480 u46 46),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u118 Z2896 118),Z3831⟩,⟨⟨(R u79 Z757 79),Z5301,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z2063 100),Z6929,(R u100 Z2063 100),(R u100 Z2063 100)⟩,(R u108 Z3109 108),Z4168⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4732,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1141,(R Z5926 u40 40),Z1141,Z1141⟩,⟨Z2381,Z7428,Z2381,Z2381⟩,Z3328⟩,⟨⟨(R Z402 u88 88),(R Z4940 u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1415 u26 26),Z6310,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u100 Z2692 100),(R (R Z7690 u40 40) u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),(R Z5140 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z6548,Z1817,Z1817⟩,(R u113 Z2956 113),Z3875⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5361,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2133,(R Z6971 u94 94),Z2133,Z2133⟩,(R u127 Z3153 127),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4288,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5368 u96 96),Z917,Z917⟩,⟨Z2145,Z6979,Z2145,Z2145⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z4740 u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,Z5970,Z1174,Z1174⟩,⟨(R Z2397 u112 112),(R (R Z7491 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3352⟩,⟨⟨(R u1 Z408 1),(R Z4950 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1435 90),(R (R Z6350 u24 24) u88 88),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7717 u40 40) u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3642⟩,⟨⟨(R u79 Z660 79),(R Z5147 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1851 100),(R Z6576 u40 40),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2971,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4424,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u81 81),Z5447,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2179,(R (R Z7054 u24 24) u88 88),Z2179,Z2179⟩,(R u63 Z3234 63)⟩,⟨⟨(R u38 Z266 38),Z4777,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u90 Z1271 90),Z6026,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2519 49),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3456⟩,⟨⟨Z459,(R (R Z5004 u76 76) u96 96),Z459,Z459⟩,⟨Z1504,(R (R (R Z6388 u24 24) u46 46) u88 88),Z1504,Z1504⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),(R Z7812 u46 46),(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,Z3718⟩,⟨⟨Z715,Z5210,Z715,Z715⟩,⟨(R u38 Z1874 38),Z6719,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u90 Z3007 90),Z4028⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4524 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R Z5606 u96 96),Z1023,Z1023⟩,⟨Z2230,Z7117,Z2230,Z2230⟩,(R u127 Z3258 127)⟩,⟨⟨Z300,(R Z4851 u96 96),Z300,Z300⟩,⟨Z1364,(R Z6126 u94 94),Z1364,Z1364⟩,⟨(R u49 Z2598 49),(R (R (R Z7542 u24 24) u46 46) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R Z507 u76 76),Z5065,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1628 u24 24),(R Z6450 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z2850 127),Z3767⟩,⟨⟨(R u79 Z744 79),(R Z5260 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6805 u24 24) u88 88),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3068,(R Z4112 u76 76)⟩⟩,⟨⟨⟨Z158,Z4668,Z158,Z158⟩,⟨(R Z1072 u81 81),(R Z5735 u96 96),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2330,(R Z7344 u94 94),Z2330,Z2330⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z353,(R Z4922 u76 76),Z353,Z353⟩,⟨Z1394,Z6256,Z1394,Z1394⟩,⟨(R Z2670 u36 36),(R Z7645 u40 40),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3591⟩,⟨⟨(R Z588 u44 44),(R Z5091 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,(R Z6496 u94 94),Z1765,Z1765⟩,(R u49 Z2914 49),Z3848⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5320,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2084,(R (R (R Z6948 u24 24) u88 88) u94 94),Z2084,Z2084⟩,(R u108 Z3116 108),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z949,Z5390,Z949,Z949⟩,⟨(R u108 Z2164 108),(R Z6986 u94 94),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3184⟩,⟨⟨(R u65 Z227 65),Z4751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),Z5982,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7498 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3378⟩,⟨⟨(R u1 Z421 1),(R Z4959 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1455,(R (R Z6362 u24 24) u88 88),Z1455,Z1455⟩,⟨(R u113 Z2738 113),(R Z7748 u40 40),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3671⟩,⟨⟨Z683,Z5191,Z683,Z683⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6598,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2982,Z3950⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4448,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z5458 u96 96),Z980,Z980⟩,⟨Z2189,(R (R Z7083 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3243 63)⟩,⟨⟨Z276,(R Z4788 u96 96),Z276,Z276⟩,⟨(R u90 Z1317 90),Z6052,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u113 Z2532 113),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3464⟩,⟨⟨Z472,(R (R Z5010 u76 76) u96 96),Z472,Z472⟩,⟨Z1514,(R (R Z6400 u24 24) u88 88),Z1514,Z1514⟩,(R u63 Z2814 63),Z3735⟩,⟨⟨(R Z721 u94 94),Z5220,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1919 u102 102),Z6742,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z3024 63),Z4048⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4544 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,Z5650,Z1037,Z1037⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z7154 u40 40) u46 46),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z318 15),(R Z4857 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,Z6136,Z1371,Z1371⟩,⟨(R u113 Z2621 113),(R (R (R (R Z7548 u24 24) u40 40) u46 46) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3557⟩,⟨⟨(R u15 Z531 15),Z5072,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,Z6458,Z1659,Z1659⟩,(R (R Z2880 u40 40) u54 54),Z3794⟩,⟨⟨(R u79 Z748 79),(R Z5266 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R Z6859 u46 46),Z2016,Z2016⟩,Z3086,Z4128⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4688,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1084,(R Z5751 u96 96),Z1084,Z1084⟩,⟨Z2340,(R (R Z7401 u24 24) u88 88),Z2340,Z2340⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z380,(R Z4929 u76 76),Z380,Z380⟩,⟨Z1402,(R Z6280 u46 46),Z1402,Z1402⟩,⟨Z2678,(R Z7656 u46 46),Z2678,Z2678⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R Z5116 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R Z6522 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2940 113),Z3860⟩,⟨⟨(R u15 Z766 15),Z5346,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2107,(R (R (R Z6952 u24 24) u40 40) u88 88),Z2107,Z2107⟩,(R u63 Z3127 63),(R Z4212 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4328 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z953,Z5402,Z953,Z953⟩,⟨Z2168,Z7008,Z2168,Z2168⟩,(R (R Z3201 u46 46) u54 54)⟩,⟨⟨(R u65 Z238 65),(R Z4757 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1257 u26 26),Z5990,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R (R Z7504 u24 24) u88 88),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48)⟩,Z3412⟩,⟨⟨(R u65 Z437 65),(R Z4983 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R (R Z6370 u24 24) u88 88),Z1493,Z1493⟩,⟨(R u113 Z2745 113),(R Z7769 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩,⟨⟨(R Z694 u46 46),Z5196,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6638 u40 40) u46 46),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R Z2990 u26 26),Z3984⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4468,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1000 82),Z5492,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R (R Z7088 u24 24) u40 40) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u127 Z3250 127)⟩,⟨⟨Z287,Z4806,Z287,Z287⟩,⟨(R u90 Z1324 90),Z6098,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R (R Z7527 u24 24) u46 46) u88 88),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3500⟩,⟨⟨(R Z484 u26 26),(R Z5040 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1525 u26 26),Z6414,(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u63 Z2826 63),Z3758⟩,⟨⟨(R u15 Z727 15),Z5240,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R Z6793 u24 24) u88 88),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,(R u127 Z3049 127),(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4628,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1052,(R Z5661 u96 96),Z1052,Z1052⟩,⟨Z2313,(R (R Z7308 u24 24) u88 88),Z2313,Z2313⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z334 79),(R Z4905 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R Z6154 u46 46),Z1381,Z1381⟩,⟨(R u113 Z2633 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3572⟩,⟨⟨(R u79 Z556 79),(R Z5077 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6470,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),Z3823⟩,⟨⟨(R u79 Z753 79),Z5295,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2028,(R Z6890 u94 94),Z2028,Z2028⟩,(R u108 Z3105 108),(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4708,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u118 Z1112 118),Z5890,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2345,(R (R Z7408 u24 24) u88 88),Z2345,Z2345⟩,Z3324⟩,⟨⟨Z394,(R Z4936 u76 76),Z394,Z394⟩,⟨Z1412,Z6298,Z1412,Z1412⟩,⟨(R u100 Z2683 100),Z7677,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),Z5131,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1799 100),Z6536,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u113 Z2952 113),Z3868⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5355,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2125,(R (R Z6958 u24 24) u88 88),Z2125,Z2125⟩,(R u63 Z3140 63),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u81 81),(R Z5432 u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 Z2175 108),(R Z7021 u40 40),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u118 Z3217 118)⟩,⟨⟨(R u38 Z260 38),Z4768,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u90 Z1264 90),(R Z6004 u40 40),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2510 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3420⟩,⟨⟨(R u65 Z449 65),(R Z4990 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u94 94),(R (R (R Z6376 u24 24) u40 40) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u118 Z2794 118),(R Z7800 u40 40),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3688⟩,⟨⟨Z706,Z5202,Z706,Z706⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6698 u46 46),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2997,Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4496,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1010 82),Z5597,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u108 Z2219 108),(R (R Z7094 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z296 u102 102),Z4836,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z6116 u24 24) u88 88),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2594,(R (R Z7533 u24 24) u88 88),Z2594,Z2594⟩,Z3506⟩,⟨⟨(R u90 Z495 90),Z5057,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6426,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2841 127),Z3762⟩,⟨⟨(R u15 Z738 15),Z5250,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1989,(R (R Z6798 u24 24) u88 88),Z1989,Z1989⟩,(R u127 Z3057 127),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4648,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,Z5707,Z1064,Z1064⟩,⟨Z2326,(R (R (R Z7313 u24 24) u40 40) u88 88),Z2326,Z2326⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z343 79),(R Z4914 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R (R Z6238 u24 24) u88 88),Z1389,Z1389⟩,⟨Z2645,(R Z7633 u94 94),Z2645,Z2645⟩,Z3582⟩,⟨⟨Z573,Z5083,Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6482,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u118 Z2897 118),Z3832⟩,⟨⟨Z758,Z5310,Z758,Z758⟩,⟨Z2066,(R (R Z6932 u24 24) u88 88),Z2066,Z2066⟩,(R u108 Z3111 108),Z4172⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4733 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1151 u24 24),Z5956,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2384,Z7433,Z2384,Z2384⟩,Z3333⟩,⟨⟨(R Z403 u88 88),(R (R Z4941 u76 76) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1418 u26 26),(R Z6322 u40 40),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u100 Z2693 100),(R (R Z7693 u46 46) u94 94),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3633⟩,⟨⟨(R u79 Z656 79),(R Z5141 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6556 u46 46),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u113 Z2958 113),Z3878⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z5362,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2134,Z6972,Z2134,Z2134⟩,(R u127 Z3154 127),Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4292,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5370 u96 96),Z940,Z940⟩,⟨Z2146,Z6981,Z2146,Z2146⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z221 65),(R Z4744 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R (R Z5974 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z7494 u24 24) u40 40) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3355⟩,⟨⟨(R u1 Z411 1),(R Z4951 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6354 u24 24) u88 88),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7735,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3647⟩,⟨⟨Z669,Z5172,Z669,Z669⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6580,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2976,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4428 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5452,Z970,Z970⟩,⟨Z2180,(R (R Z7068 u24 24) u88 88),Z2180,Z2180⟩,(R u63 Z3237 63)⟩,⟨⟨(R u38 Z267 38),Z4782,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1277,Z6028,Z1277,Z1277⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z460,(R (R Z5005 u76 76) u96 96),Z460,Z460⟩,⟨Z1508,(R (R Z6390 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),(R (R Z7829 u40 40) u46 46),(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,Z3719⟩,⟨⟨(R Z718 u94 94),(R Z5211 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1911,Z6728,Z1911,Z1911⟩,(R u90 Z3010 90),Z4032⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4528 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5607 u96 96),Z1025,Z1025⟩,⟨Z2241,(R (R Z7121 u40 40) u94 94),Z2241,Z2241⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z308 15),(R Z4852 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1366,Z6130,Z1366,Z1366⟩,⟨(R u49 Z2606 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3542⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨Z1629,(R Z6452 u94 94),Z1629,Z1629⟩,(R u127 Z2852 127),Z3773⟩,⟨⟨(R u79 Z745 79),(R Z5261 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2006,(R Z6825 u46 46),Z2006,Z2006⟩,Z3071,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4672,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1074 u81 81),(R Z5736 u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2331,(R (R Z7398 u24 24) u88 88),Z2331,Z2331⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z375 u40 40),(R Z4924 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1399,Z6260,Z1399,Z1399⟩,⟨(R Z2671 u36 36),Z7646,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3595⟩,⟨⟨(R Z590 u44 44),Z5094,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1783,(R Z6498 u94 94),Z1783,Z1783⟩,(R u49 Z2920 49),Z3849⟩,⟨⟨(R u15 Z763 15),Z5340,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,(R (R Z6949 u24 24) u88 88),Z2095,Z2095⟩,(R u108 Z3117 108),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z950,Z5396,Z950,Z950⟩,⟨(R u108 Z2165 108),(R (R Z6988 u46 46) u94 94),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R (R Z3198 u46 46) u54 54)⟩,⟨⟨(R u65 Z232 65),Z4752,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z5984,Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3392⟩,⟨⟨(R u1 Z424 1),(R Z4964 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1456,(R (R Z6364 u24 24) u88 88),Z1456,Z1456⟩,⟨(R u113 Z2739 113),(R (R Z7750 u40 40) u46 46),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3672⟩,⟨⟨Z685,Z5192,Z685,Z685⟩,⟨(R u100 Z1856 100),Z6600,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2986,Z3970⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z5462 u96 96),Z990,Z990⟩,⟨Z2203,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2203,Z2203⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z281,Z4792,Z281,Z281⟩,⟨(R u90 Z1318 90),Z6054,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2534 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R Z480 u26 26),(R (R Z5011 u76 76) u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1515,Z6402,Z1515,Z1515⟩,(R u63 Z2815 63),Z3738⟩,⟨⟨(R Z722 u94 94),Z5235,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1920 u102 102),Z6747,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z3025 63),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4548 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1046,(R Z5655 u96 96),Z1046,Z1046⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z7159 u46 46),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z320 15),(R Z4858 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,Z6138,Z1375,Z1375⟩,⟨(R u113 Z2622 113),(R (R (R Z7549 u24 24) u40 40) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3559⟩,⟨⟨(R u79 Z550 79),Z5073,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6460,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),Z3797⟩,⟨⟨(R u79 Z749 79),(R Z5267 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2024,(R (R Z6865 u40 40) u46 46),Z2024,Z2024⟩,(R Z3094 u44 44),Z4132⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4692,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z5752 u96 96),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z2342,(R (R Z7403 u24 24) u88 88),Z2342,Z2342⟩,Z3317⟩,⟨⟨Z383,(R Z4930 u76 76),Z383,Z383⟩,⟨Z1403,Z6284,Z1403,Z1403⟩,⟨(R u100 Z2679 100),(R Z7660 u40 40),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3615⟩,⟨⟨(R u15 Z622 15),Z5120,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1796 100),(R Z6530 u94 94),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u113 Z2943 113),Z3861⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5349,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2108,(R (R Z6953 u24 24) u88 88),Z2108,Z2108⟩,(R u63 Z3128 63),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4340,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5415,Z960,Z960⟩,⟨Z2169,Z7013,Z2169,Z2169⟩,(R u118 Z3208 118)⟩,⟨⟨(R u65 Z239 65),Z4761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),Z5992,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48)⟩,Z3413⟩,⟨⟨(R u65 Z440 65),(R Z4984 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),(R (R Z6372 u24 24) u88 88),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u118 Z2781 118),(R Z7772 u46 46),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3683⟩,⟨⟨(R Z695 u46 46),(R Z5197 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6652 u40 40),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R Z2991 u26 26),Z3988⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4472 u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1004,Z5493,Z1004,Z1004⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7089 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u127 Z3251 127)⟩,⟨⟨Z290,(R Z4827 u96 96),Z290,Z290⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6108,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u49 Z2543 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3501⟩,⟨⟨(R Z485 u26 26),(R Z5041 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6416,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2834 127),Z3759⟩,⟨⟨(R u15 Z728 15),Z5245,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R Z6794 u24 24) u88 88),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,(R u127 Z3050 127),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1053,(R Z5662 u96 96),Z1053,Z1053⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z7309 u24 24) u88 88) u94 94),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z335 79),(R Z4908 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,Z6158,Z1382,Z1382⟩,⟨(R u113 Z2634 113),(R (R (R Z7563 u24 24) u46 46) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R u79 Z557 79),Z5080,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6472,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u118 Z2886 118),Z3829⟩,⟨⟨(R u79 Z754 79),Z5296,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R (R Z6918 u24 24) u88 88),Z2029,Z2029⟩,Z3106,Z4160⟩⟩,⟨⟨⟨Z179,Z4724,Z179,Z179⟩,⟨(R u118 (R u82 Z1121 82) 118),(R (R Z5898 u24 24) u88 88),(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨Z2347,(R (R Z7410 u24 24) u88 88),Z2347,Z2347⟩,Z3325⟩,⟨⟨(R Z400 u88 88),(R Z4937 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1413,Z6302,Z1413,Z1413⟩,⟨(R u100 Z2690 100),(R Z7682 u46 46),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3619⟩,⟨⟨(R u79 Z646 79),Z5135,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1800 100),Z6538,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u113 Z2953 113),Z3873⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5356,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2130,Z6959,Z2130,Z2130⟩,(R u127 Z3151 127),Z4244⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4360,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z965 u81 81),Z5436,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2176 108),(R Z7023 u46 46),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u118 Z3220 118)⟩,⟨⟨Z261,Z4771,Z261,Z261⟩,⟨(R u90 Z1265 90),Z6008,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2511 49),(R (R Z7511 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3432⟩,⟨⟨(R u65 Z450 65),(R (R Z4991 u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R (R Z6378 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z7802 u40 40),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3697⟩,⟨⟨Z708,Z5205,Z708,Z708⟩,⟨(R u100 Z1867 100),Z6706,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u90 Z2998 90),(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4504,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1011 82),(R Z5600 u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 Z2223 108),Z7108,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z297 u102 102),(R Z4838 u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨(R u49 Z2595 49),(R (R (R Z7535 u24 24) u46 46) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3521⟩,⟨⟨(R u90 Z502 90),Z5060,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2846 127),Z3763⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5251,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1990,(R (R (R Z6799 u24 24) u40 40) u88 88),Z1990,Z1990⟩,(R u127 Z3061 127),(R Z4096 u76 76)⟩⟩,⟨⟨⟨Z139,Z4652,Z139,Z139⟩,⟨Z1065,(R Z5725 u96 96),Z1065,Z1065⟩,⟨Z2327,(R (R Z7314 u24 24) u88 88),Z2327,Z2327⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z344 79),(R Z4919 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R (R Z6240 u24 24) u88 88),Z1390,Z1390⟩,⟨Z2647,(R Z7637 u94 94),Z2647,Z2647⟩,Z3585⟩,⟨⟨Z576,Z5085,Z576,Z576⟩,⟨(R u38 Z1729 38),Z6490,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u118 Z2899 118),Z3842⟩,⟨⟨(R u15 Z759 15),Z5312,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z2075 100),(R Z6939 u40 40),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u108 Z3113 108),Z4180⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4734 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1153 u24 24),Z5958,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2393,(R Z7468 u40 40),Z2393,Z2393⟩,Z3335⟩,⟨⟨(R Z404 u88 88),(R Z4944 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1422 90),Z6326,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2695 u114 114),(R Z7697 u94 94),(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3637⟩,⟨⟨(R u79 Z657 79),(R Z5142 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1847 100),Z6558,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2961,Z3879⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z5365 u96 96),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2135,(R Z6975 u40 40),Z2135,Z2135⟩,(R u127 Z3162 127),Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4296,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R Z5371 u96 96),Z941,Z941⟩,⟨Z2156,(R Z6982 u94 94),Z2156,Z2156⟩,Z3175⟩,⟨⟨(R u65 Z225 65),(R Z4748 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R (R Z5976 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7495 u24 24) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3357⟩,⟨⟨(R u1 Z414 1),(R Z4953 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z6356 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7741 u40 40),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3649⟩,⟨⟨Z671,Z5175,Z671,Z671⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6586 u46 46),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2977,Z3894⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z978,(R Z5456 u96 96),Z978,Z978⟩,⟨Z2182,(R Z7075 u40 40),Z2182,Z2182⟩,(R u63 Z3238 63)⟩,⟨⟨Z268,Z4783,Z268,Z268⟩,⟨(R Z1287 u81 81),(R (R Z6046 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨Z463,(R (R Z5007 u76 76) u96 96),Z463,Z463⟩,⟨Z1509,(R (R Z6392 u24 24) u88 88),Z1509,Z1509⟩,⟨Z2806,(R Z7839 u46 46),Z2806,Z2806⟩,Z3722⟩,⟨⟨Z719,Z5214,Z719,Z719⟩,⟨Z1913,(R (R Z6734 u24 24) u88 88),Z1913,Z1913⟩,(R Z3012 u114 114),Z4040⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4532 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,Z5630,Z1026,Z1026⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7133 u46 46),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z309 15),(R Z4854 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,Z6132,Z1369,Z1369⟩,⟨(R u49 Z2608 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3553⟩,⟨⟨(R u15 Z518 15),Z5070,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1630 u24 24),Z6454,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2855,Z3774⟩,⟨⟨(R u79 Z746 79),(R Z5263 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2007,Z6842,Z2007,Z2007⟩,Z3075,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4676,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1075 u81 81),(R Z5737 u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2338,(R (R Z7399 u24 24) u88 88),Z2338,Z2338⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4925 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1400,(R Z6268 u40 40),Z1400,Z1400⟩,⟨(R Z2672 u36 36),(R Z7648 u46 46),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3604⟩,⟨⟨Z618,Z5095,Z618,Z618⟩,⟨(R Z1787 u36 36),(R Z6500 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u49 Z2921 49),Z3854⟩,⟨⟨(R u15 Z764 15),(R Z5341 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2096,(R (R Z6950 u24 24) u88 88),Z2096,Z2096⟩,Z3119,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z5400,Z951,Z951⟩,⟨(R u108 Z2166 108),(R Z6997 u46 46),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R Z3199 u54 54)⟩,⟨⟨(R u65 Z233 65),Z4755,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R Z5986 u94 94),Z1247,Z1247⟩,⟨(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R (R Z7502 u24 24) u88 88),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),(R Z4979 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R (R Z6366 u24 24) u88 88),Z1470,Z1470⟩,⟨(R u113 Z2743 113),(R Z7755 u46 46),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3675⟩,⟨⟨Z688,Z5193,Z688,Z688⟩,⟨(R u100 Z1857 100),Z6626,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2987 u26 26),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4460,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z998 82),(R Z5463 u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2204,(R (R Z7085 u24 24) u88 88),Z2204,Z2204⟩,(R u127 Z3248 127)⟩,⟨⟨Z284,Z4797,Z284,Z284⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6056,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u113 Z2535 113),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3467⟩,⟨⟨(R Z482 u26 26),(R Z5034 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1516,(R Z6408 u94 94),Z1516,Z1516⟩,(R u63 Z2820 63),Z3739⟩,⟨⟨(R Z723 u94 94),(R Z5236 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1922 u102 102),(R (R Z6765 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z3037 63),(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4552 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,(R Z5656 u96 96),Z1048,Z1048⟩,⟨Z2295,(R Z7169 u46 46),Z2295,Z2295⟩,Z3264⟩,⟨⟨(R u79 Z328 79),Z4887,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R Z6144 u40 40),Z1376,Z1376⟩,⟨(R u113 Z2624 113),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩,⟨⟨(R u79 Z551 79),Z5075,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6462,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),Z3799⟩,⟨⟨(R u79 Z750 79),Z5290,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2025,Z6873,Z2025,Z2025⟩,(R Z3096 u44 44),Z4140⟩⟩,⟨⟨⟨Z173,Z4700,Z173,Z173⟩,⟨(R u82 Z1108 82),Z5821,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2343,(R (R (R Z7404 u24 24) u40 40) u88 88),Z2343,Z2343⟩,Z3318⟩,⟨⟨Z390,(R Z4934 u76 76),Z390,Z390⟩,⟨Z1404,Z6292,Z1404,Z1404⟩,⟨(R u100 Z2681 100),(R Z7663 u46 46),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3616⟩,⟨⟨(R u15 Z630 15),Z5125,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1797 100),(R Z6532 u94 94),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u113 Z2946 113),Z3863⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5350,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2109,(R (R (R Z6955 u24 24) u46 46) u88 88),Z2109,Z2109⟩,(R u63 Z3136 63),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4344,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5416,Z961,Z961⟩,⟨(R u108 Z2173 108),(R Z7016 u40 40),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u118 Z3211 118)⟩,⟨⟨Z244,Z4765,Z244,Z244⟩,⟨(R Z1260 u26 26),Z5996,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z7506 u24 24) u88 88),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,Z3417⟩,⟨⟨(R u65 Z441 65),(R Z4988 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),(R (R (R Z6373 u24 24) u40 40) u88 88),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u118 Z2783 118),(R Z7797 u40 40),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3684⟩,⟨⟨Z702,Z5200,Z702,Z702⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6670,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2992,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R Z5587 u96 96),Z1005,Z1005⟩,⟨(R u108 Z2217 108),(R (R (R Z7091 u24 24) u46 46) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3252 127)⟩,⟨⟨Z294,Z4831,Z294,Z294⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6110,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u49 Z2544 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3503⟩,⟨⟨(R u90 Z491 90),(R Z5054 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6418,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2837 127),Z3760⟩,⟨⟨(R u15 Z732 15),Z5246,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,(R u127 Z3051 127),(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4640,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,Z5686,Z1057,Z1057⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7310 u24 24) u88 88),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z340 79),(R Z4909 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1387,Z6166,Z1387,Z1387⟩,⟨(R u113 Z2635 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R Z562 u76 76),Z5081,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6478 u46 46),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 Z2888 118),Z3830⟩,⟨⟨(R u79 Z755 79),Z5297,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z2062 100),Z6920,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u108 Z3107 108),Z4164⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4728,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1129,Z5918,Z1129,Z1129⟩,⟨Z2380,Z7424,Z2380,Z2380⟩,Z3326⟩,⟨⟨Z401,(R Z4939 u76 76),Z401,Z401⟩,⟨Z1414,(R Z6306 u94 94),Z1414,Z1414⟩,⟨Z2691,Z7686,Z2691,Z2691⟩,Z3620⟩,⟨⟨(R u79 Z647 79),Z5136,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1801 100),(R Z6544 u40 40),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R u113 Z2955 113),Z3874⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5360,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2131,(R Z6964 u40 40),Z2131,Z2131⟩,(R u127 Z3152 127),Z4248⟩⟩⟩,⟨⟨⟨⟨Z35,Z4364,Z35,Z35⟩,⟨(R Z966 u81 81),Z5441,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 Z2177 108),(R Z7031 u46 46),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u38 Z262 38),Z4772,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1267 90),(R Z6016 u46 46),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2515 49),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u65 Z452 65),(R Z4995 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1502,(R (R Z6380 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u118 (R Z2801 u114 114) 118),(R Z7804 u46 46),(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,Z3704⟩,⟨⟨Z710,Z5206,Z710,Z710⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,(R u90 Z3001 90),Z4020⟩⟩,⟨⟨⟨Z88,Z4508,Z88,Z88⟩,⟨(R u82 Z1012 82),(R Z5601 u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u108 Z2224 108),Z7112,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z298 u102 102),Z4842,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1343,Z6122,Z1343,Z1343⟩,⟨(R u49 Z2596 49),(R (R (R Z7539 u24 24) u40 40) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3525⟩,⟨⟨Z503,Z5061,Z503,Z503⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6438,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2847 127),Z3764⟩,⟨⟨(R u79 Z742 79),Z5256,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R (R Z6802 u24 24) u46 46) u88 88),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,(R u127 Z3062 127),(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z141,Z4656,Z141,Z141⟩,⟨(R Z1070 u81 81),(R Z5730 u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2328,(R (R Z7317 u24 24) u88 88),Z2328,Z2328⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z346 79),(R Z4920 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z6244,Z1392,Z1392⟩,⟨Z2665,(R (R Z7639 u46 46) u94 94),Z2665,Z2665⟩,Z3587⟩,⟨⟨Z579,Z5086,Z579,Z579⟩,⟨(R Z1736 u36 36),Z6492,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2910 u88 88),Z3843⟩,⟨⟨(R u15 Z760 15),(R Z5316 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6946 u24 24) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u108 Z3114 108),Z4184⟩⟩,⟨⟨⟨Z194,(R Z4735 u76 76),Z194,Z194⟩,⟨(R Z1154 u24 24),Z5960,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7489 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3341⟩,⟨⟨(R Z405 u88 88),(R Z4945 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1424 90),Z6338,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2700,(R (R Z7708 u46 46) u94 94),Z2700,Z2700⟩,Z3639⟩,⟨⟨(R u79 Z658 79),(R Z5145 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6566,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2965,Z3880⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5366 u96 96),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2136,Z6976,Z2136,Z2136⟩,(R u127 Z3163 127),(R Z4272 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25012 ok25012)
