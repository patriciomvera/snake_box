import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 118758396592166) (lf 57349)) (node (lf 1466531) (lf 819734300642705424) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 8265042170506912530496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731907719) (lf 3277175) (lf 120958225186866) (lf 9731907719)) (node (lf 1466419) (lf 927840484519739416) (lf 1466419) (lf 1466419)) (node (lf 63227623530515) (lf 8265123242996786741326) (lf 63227623530515) (lf 63227623530515)) (node (lf 16443662515) (lf 9127264264) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 878300895061114926) (lf 9002983988851651575868) (lf 5570207763)) (node (lf 1405154423445291032) (lf 8264952088618760306734) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287332425) (lf 1062954524816015372) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007735) (lf 882782497342423052) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 1098993765584797778) (lf 12550627467)) (node (lf 97926681115943860034904130) (lf 900818889842688052) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12987084341976450662432) (lf 122608163455032) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3408159) (lf 972858889278521364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3473751) (lf 882798990016839722) (lf 1335435)) (node (lf 1400875) (lf 6862999522521609830416) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1080969471202066496) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1826920) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624500363) (lf 95668450910254) (lf 891820483057057848) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 918836583665713176) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610195) (lf 981902374833176662) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662517) (lf 7748524298456525225992) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 8117513256112264724548) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 864786791604420654) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398212635) (lf 1004421474092253204) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 8117450174931155845132) (lf 2023647) (lf 2023647))) (node (node (lf 14832279693) (lf 105564056027200) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821735768226848834) (lf 8855401024664405458996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 134153237332024) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 7969903248337021779988) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 891806191687614506) (lf 9463472261)) (node (lf 892971) (lf 864770298930003984) (lf 892971) (lf 892971)) (node (lf 130305886871749) (lf 927851482723237960) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211047) (lf 1062972122370768988) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 1062960569982206008) (lf 1140973575)) (node (lf 7852236853) (lf 109956800512024) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045589) (lf 9127583752) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896665) (lf 6272559594774731063308) (lf 16577896665) (lf 16577896665))) (node (node (lf 12282159251) (lf 1008905283517022260) (lf 129755660517446) (lf 12282159251)) (node (lf 12953559221) (lf 963865986091106350) (lf 12953559221) (lf 12953559221)) (node (lf 53332555817037) (lf 860285396771553322) (lf 53332555817037) (lf 53332555817037)) (node (lf 17248952513) (lf 134149814779916) (lf 17248952513) (lf 17248952513))) (node (node (lf 516119) (lf 981897979403911246) (lf 516119) (lf 516119)) (node (lf 8486466154191170060422) (lf 8855301946572114755638) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 990873288862040084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 990889780730855474) (lf 11208351879)) (node (lf 11745452175) (lf 79173159387152) (lf 11745452175) (lf 11745452175)) (node (lf 12322848423038629232654) (lf 963882476215369804) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200723052) (lf 7453151213295266594824) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 102265520603160) (lf 129749620686904) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 123151745450008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 860290892316508172) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 6936741460621285212172) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 981891933365026870) (lf 129756465823826) (lf 84628054144109948558278664)) (node (lf 12953559201) (lf 837768495059386420) (lf 12953559201) (lf 12953559201)) (node (lf 15101305037) (lf 1062954526829281322) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 93468420816916) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 10939760724) (lf 1564815) (lf 1564815)) (node (lf 119310502125765) (lf 1080963974449463350) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 1004413780866187334) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 7231970444888118886438) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 134151559610406) (lf 155659)) (node (lf 1324114369164197927) (lf 918813493921251344) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 120410416455883) (lf 918839882737614912) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 1062972121162809418) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 3375485) (lf 7969939293626715226162) (lf 13490069641)) (node (lf 11289920815357093109778) (lf 1008905279020367896) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102158438002440724053245970) (lf 1008919574550937678) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1098953083654176776) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 878304193596047406) (lf 108864805060676) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 819750795330633774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438565960) (lf 860280997248581652) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 909407) (lf 1062926485121597452) (lf 909407) (lf 909407))) (node (node (lf 12684845205) (lf 918841539252813888) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115943859833552900) (lf 8265060178308352278580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764448) (lf 122609103093816) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178789) (lf 103364025614356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 1062942977796014122) (lf 7158066364012550996100)) (node (lf 10994736881380318601226) (lf 7600869285471334072336) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 59929625469003) (lf 8265123235300205346880) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389501005) (lf 15839518828) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140957189) (lf 783715955024183312) (lf 972885277557686328) (lf 1140957189)) (node (lf 31339638579221) (lf 102262903357464) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 1080987064193646688) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798679) (lf 7748542312855034740744) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 95668451377198) (lf 8707836088069808390212) (lf 83418980840614172431630340)) (node (lf 4362575931) (lf 900815588623450158) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439179) (lf 1099000914557960212) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445859000902036996286) (lf 108861046964236) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889287708812) (lf 927851487487967304) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217821735768159698950) (lf 981883683135504436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 1004411581171810364) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 120956211920916) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 118758665027626) (lf 13221601413)) (node (lf 499725) (lf 7527172381168909221904) (lf 499725) (lf 499725)) (node (lf 130305886871693) (lf 1080973869248577608) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194347) (lf 1099008066416705644) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 963877532305375248) (lf 852024) (lf 5301985295)) (node (lf 134702322573461) (lf 109959484866584) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 990896930509520904) (lf 1761367) (lf 1761367)) (node (lf 140753999134936) (lf 81373255860236) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 14429905047) (lf 98966986260532) (lf 1062958370959196230) (lf 14429905047)) (node (lf 516151) (lf 7084369478396991160372) (lf 516151) (lf 516151)) (node (lf 68725718605901) (lf 891817740988891178) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195139) (lf 972854492306014220) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 1080977171206242382) (lf 1319067) (lf 1319067)) (node (lf 57729259987013) (lf 7896107283534492270646) (lf 57729259987013) (lf 57729259987013)) (node (lf 893029) (lf 13154115652) (lf 893029) (lf 893029)) (node (lf 3506491) (lf 1098959680724336660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3408241) (lf 103366038880306) (lf 13356032135)) (node (lf 96218744414351) (lf 810743593928343576) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 112158508220492) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952557) (lf 7748380183268449107976) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 109964249595928) (lf 7969876248729490063420) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 1080981565829988376) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1004411577950584844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366109) (lf 7969759128750899150860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 107214598537270) (lf 129756868477016) (lf 84628054252200188107194376)) (node (lf 565315) (lf 864790090139303988) (lf 565315) (lf 565315)) (node (lf 778331) (lf 122607492333618) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 8707628896098669903892) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 1008926174237950042) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303684) (lf 8855337977568157040698) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781959) (lf 945864786217418822) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 8117414160427787976742) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 8707836071577133973542) (lf 1204357)) (node (lf 11745419399) (lf 1008885487810838544) (lf 11745419399) (lf 11745419399)) (node (lf 120410282221707) (lf 8855355995265201438784) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250155) (lf 14966997074) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3473789) (lf 1062947375842918450) (lf 9597722763)) (node (lf 102816485367955) (lf 900819985864507416) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605092909203) (lf 117656066375764) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415221) (lf 846751503716155400) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 918829992434565166) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 103916399648923) (lf 7084387489496965791790) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509769) (lf 891817739512496148) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105583) (lf 7969840193544191967244) (lf 2105583) (lf 2105583))) (node (node (lf 14832607387) (lf 107215269298240) (lf 14832607387) (lf 14832607387)) (node (lf 918844288368394372) (lf 8043708256622689763380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 1826872) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 7748515297854340235284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73733) (lf 3473755) (lf 8117414162626811232298) (lf 73733)) (node (lf 129205167022219) (lf 810727106085814288) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458639373) (lf 7600977402648716738632) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080994218402152652) (lf 1004421478253002834) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112709673787531) (lf 819744752043212816) (lf 1098986069003108408) (lf 112709673787531)) (node (lf 7852171315) (lf 105558753935384) (lf 7852171315) (lf 7852171315)) (node (lf 51133264076869) (lf 1004393985495842824) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023655) (lf 9127657480) (lf 2023655) (lf 2023655))) (node (node (lf 12147925125) (lf 864790095440904244) (lf 1062957271447568452) (lf 12147925125)) (node (lf 8389107771) (lf 927837186387722286) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 1004413778718703654) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 8707754992490189996044) (lf 8658067521) (lf 8658067521))) (node (node (lf 990895282853150860) (lf 1008916280780783688) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 127008023060679) (lf 7379535399074901999670) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 14966816828) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 7969939277134040809492) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 134151828045866) (lf 1006706695)) (node (lf 1351139265865924620) (lf 918813494458548240) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130306960629901) (lf 963880279742267464) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 1008913528579162128) (lf 990907372917112888) (lf 11745222795)) (node (lf 1098981675319574676) (lf 981896874993221656) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151174) (lf 1098983321566609416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056315) (lf 8707529812508821061644) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 878304194132918326) (lf 13556842570) (lf 31337759301641)) (node (lf 1564855) (lf 8264961099116549947444) (lf 1564855) (lf 1564855)) (node (lf 68725718556749) (lf 12819185706) (lf 68725718556749) (lf 68725718556749)) (node (lf 3318163) (lf 1062926485121990668) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 117660831105108) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 7896125297933001785398) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 972885284470063172) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 7305676356389798494246) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133315338247) (lf 3506545) (lf 9002857882564526833714) (lf 40133315338247)) (node (lf 8781505959233624260750) (lf 918829986595848216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998050958) (lf 8855446073854818779212) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 7231889363602151653384) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 13086916632) (lf 891816087292264508) (lf 9731956873)) (node (lf 1107989974220161174) (lf 119855089664024) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 9396019212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 801717703244398604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 918836589504331834) (lf 134155183489116) (lf 3959644171)) (node (lf 1614019) (lf 8855301945472603127860) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 891817741525762098) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 97866467393556) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 1080987066810892384) (lf 6510092321) (lf 6510092321)) (node (lf 118760746303624) (lf 1008908577555513402) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454243913) (lf 108864469794886) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342663) (lf 7748515307749944885286) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 7305712387385840779306) (lf 1204359)) (node (lf 15503515783) (lf 6862972500923845558288) (lf 15503515783) (lf 15503515783)) (node (lf 8043708269824413548682) (lf 927847084676726848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930667) (lf 14764728412) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3383707) (lf 972880879511109688) (lf 11476787339)) (node (lf 133603213598867) (lf 1008906378532012056) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089990970752647314) (lf 1080987063388209236) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936101522781667380) (lf 7748515291257270468616) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1220629) (lf 107214061338670) (lf 13154189380) (lf 1220629)) (node (lf 102816351084699) (lf 8855274920576303972398) (lf 102816351084699) (lf 102816351084699)) (node (lf 123159866687688) (lf 12819005460) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056431) (lf 7305793435686459179020) (lf 2056431) (lf 2056431))) (node (node (lf 12684894349) (lf 1008911880586788928) (lf 12684894349) (lf 12684894349)) (node (lf 1630279) (lf 981883680853753908) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 122610311200824) (lf 942187) (lf 942187)) (node (lf 3309863) (lf 8707745989688981749780) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 882798992432857130) (lf 4630618117)) (node (lf 1053944578863022218) (lf 819734302656217104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124496039062568972) (lf 8855355999663247949896) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307833233612) (lf 1062972121699680338) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13758472325) (lf 864780748316999696) (lf 108858631045176) (lf 13758472325)) (node (lf 3825639445) (lf 1080969471201902616) (lf 3825639445) (lf 3825639445)) (node (lf 48933972254741) (lf 891817738707189768) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 8707809033486695284744) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 927848737702264884) (lf 115462009143366) (lf 5838675991)) (node (lf 8389107765) (lf 1080959575597416494) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 118756651761676) (lf 2105585) (lf 2105585))) (node (node (lf 778273) (lf 112161125793868) (lf 778273) (lf 778273)) (node (lf 127007486173319) (lf 7379562420672666271798) (lf 127007486173319) (lf 127007486173319)) (node (lf 8929278100447367282850) (lf 1004423675799896124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 9002956945263654748180) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 1098971775352242218) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 8265069165716397735952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097464460) (lf 8855446071655795523656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855513644349823500462) (lf 630578721601978376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 107212048400400) (lf 118754235842616) (lf 13892968591)) (node (lf 1499191) (lf 1008919572671741976) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 860285394758287372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846315739) (lf 91268860657676) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846101) (lf 100066497560630) (lf 1062960569982451786) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 7527109350565335220276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12839492372788973043788) (lf 1004418177033715754) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3211529) (lf 7748380189865518874644) (lf 3211529) (lf 3211529))) (node (node (lf 1826971) (lf 123151745450051) (lf 1826971) (lf 1826971)) (node (lf 57730333745161) (lf 1008906378532257846) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1062972120760156228) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 97867675353126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 7969885250431186681906) (lf 9740205138888510980100)) (node (lf 1581201) (lf 95665833492504) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 981897974504915022) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 8707628889501600137224) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 131954482479128) (lf 134153036005436) (lf 10805715081)) (node (lf 31339772813337) (lf 7084360467899201519662) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 990896930777956364) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792886373586534460) (lf 7969795157547918180364) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1532059) (lf 963877535123947578) (lf 9002984000946279481426) (lf 1532059)) (node (lf 1613893) (lf 900818887158333492) (lf 1613893) (lf 1613893)) (node (lf 12987084341976450695256) (lf 945860937054306354) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3424537) (lf 9002812830075578630164) (lf 3424537) (lf 3424537))) (node (node (lf 15100813457) (lf 131952335093872) (lf 15100813457) (lf 15100813457)) (node (lf 50032947060747) (lf 981886981670387770) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621357445551800392) (lf 1099000917913403462) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3195211) (lf 108862791794726) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 120957419880486) (lf 155653)) (node (lf 434181) (lf 837748699420622864) (lf 434181) (lf 434181)) (node (lf 99740291179273090748661770) (lf 8855337980866691924032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 1004423676739420234) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3449251) (lf 11946229810) (lf 13490004103)) (node (lf 32439284441139) (lf 98961684070424) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026183699) (lf 8855419053356566134862) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 945830694041878536) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 819750800632234030) (lf 990895279094595644) (lf 5570453523)) (node (lf 1405158271937314840) (lf 8855247898978539700270) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287332377) (lf 1062972117002059788) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007727) (lf 9395699724) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 1080971125435793466) (lf 9003074072938827055186) (lf 14698111115)) (node (lf 97926090784102505085681668) (lf 918833285667848244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345474265) (lf 107764957872184) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 990873288056438804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597579) (lf 3490135) (lf 11408965674) (lf 1597579)) (node (lf 3959808043) (lf 7084360451406527102992) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688581) (lf 105561438453824) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930637) (lf 15838576703) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 10939760707) (lf 909834881834975288) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 102260219002904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 8855446079352376918102) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443547829) (lf 8117459179931387346952) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 1008913530592428078) (lf 945863680867319876) (lf 10182836929063844724740)) (node (lf 9224227824150619963546) (lf 8265006131814288850990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626072629275) (lf 105013293416468) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023615) (lf 882782499758440460) (lf 2023615) (lf 2023615))) (node (node (lf 14832607381) (lf 107215269625920) (lf 14832607381) (lf 14832607381)) (node (lf 98530627489893313900199942) (lf 963869284625989684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 134155384815672) (lf 1876163) (lf 1876163)) (node (lf 3457325) (lf 8707773011286746021908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8707755008982864412714) (lf 10000343173)) (node (lf 4093992973) (lf 8043645186436697161744) (lf 4093992973) (lf 4093992973)) (node (lf 112713566560397) (lf 963880277192114248) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1098999268176199772) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 927848735286345744) (lf 14093533240) (lf 3154255887)) (node (lf 7852171285) (lf 963880277192015896) (lf 7852171285) (lf 7852171285)) (node (lf 64327135043605) (lf 14966390792) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985305) (lf 6567707499954620760076) (lf 17248985305) (lf 17248985305))) (node (node (lf 14429642899) (lf 1008913530995081268) (lf 134153707094086) (lf 14429642899)) (node (lf 105565801365684) (lf 8855446057362144362542) (lf 105565801365684) (lf 105565801365684)) (node (lf 68725987057755) (lf 122606955462698) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248821441) (lf 8117513225325939146764) (lf 17248821441) (lf 17248821441))) (node (node (lf 516111) (lf 981897981551394894) (lf 516111) (lf 516111)) (node (lf 8486466157489704943750) (lf 864791192335286326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 860261) (lf 1004411581708681284) (lf 860261) (lf 860261)) (node (lf 3391803) (lf 8707854076080038838292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1062947375842525234) (lf 13355835527)) (node (lf 16040452267) (lf 8265123208911926280208) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339945998) (lf 981896874993287244) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 81372987424776) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 107214866432024) (lf 1099008059235991608) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 131948912214040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 882810539720867852) (lf 119311441649815) (lf 119311441649815)) (node (lf 1130536563082215610) (lf 7231889365801174908940) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 84628054252200188107210772) (lf 1008913531129298998) (lf 134154512400466) (lf 84628054252200188107210772)) (node (lf 17248559293) (lf 7379562419573154644020) (lf 17248559293) (lf 17248559293)) (node (lf 123160135155916) (lf 1098983323848310826) (lf 123160135155916) (lf 123160135155916)) (node (lf 3375377) (lf 7748398204264028389396) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627507527822) (lf 1008923977362178134) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514274869385) (lf 7379562422871689527354) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 13289119814) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 103365233573926) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9518817189505810874372) (lf 3457359) (lf 7969939287029645459494) (lf 9518817189505810874372)) (node (lf 1324114368627269638) (lf 79170474541072) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 129206509478091) (lf 7896125303430559924288) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 1099000918181838922) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 3391869) (lf 8707809056576439468082) (lf 900799099506311300)) (node (lf 102816619602099) (lf 1080962874132037656) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020455122562727954) (lf 981902372551442516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 7231970428395444469768) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 8264961095818015064110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 860285395295158292) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 115457138689183988937637950) (lf 1098955282677432332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832328853) (lf 927847087293972544) (lf 14832328853) (lf 14832328853)) (node (lf 125907840344261) (lf 8855355988668131672116) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 516152) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195173) (lf 7969840197942238478356) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3293529) (lf 1098971775351849002) (lf 1089541)) (node (lf 102816082649227) (lf 810727103401459728) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 981890280205271104) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 16376127604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5167521805) (lf 878297594512916496) (lf 990899676335603768) (lf 5167521805)) (node (lf 64325255864371) (lf 900825483422728216) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 860264503768612872) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 115457848393736) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645083369476) (lf 107214061666350) (lf 990899677141106756) (lf 10182981059645083369476)) (node (lf 68723839311931) (lf 8855337970971087274030) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139091) (lf 1004400584578973734) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 7748524300655548481548) (lf 2105473) (lf 2105473))) (node (node (lf 990895282853200020) (lf 109964249694280) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 118211393167559) (lf 8855446060660679245876) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 1004413780195098684) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 9932963860) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 120957688315946) (lf 13221666949)) (node (lf 892989) (lf 8265042144118633463824) (lf 892989) (lf 892989)) (node (lf 130306960629957) (lf 109959484964936) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194343) (lf 5460866824533992112136) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 15838576696) (lf 9731956875)) (node (lf 134702859460757) (lf 927853678659469336) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 105012488110088) (lf 48934106587207) (lf 48934106587207)) (node (lf 16510779608) (lf 7748299120674179547148) (lf 16510779608) (lf 16510779608))) (node (node (lf 963870385950048390) (lf 98964368547892) (lf 115462277578826) (lf 963870385950048390)) (node (lf 516143) (lf 7379517383576880857140) (lf 516143) (lf 516143)) (node (lf 53332555767885) (lf 891806191083634730) (lf 53332555767885) (lf 53332555767885)) (node (lf 3219847) (lf 8707836057283482812428) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 1319063) (lf 1319063)) (node (lf 40136939708425) (lf 8855337975369133785142) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 14966882372) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 7748479285549995622450) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 837765192095219736) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 8265105227498765598796) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 6567806576947399835656) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1224996691971768328) (lf 112161125400600) (lf 882808888037507132) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 117656066375704) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 909832137485139980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366077) (lf 8117333081340843999244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 864793393975787578) (lf 134154915053656) (lf 1269787)) (node (lf 581699) (lf 7896071253637961613364) (lf 581699) (lf 581699)) (node (lf 778327) (lf 860290894866645042) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 801722101290909716) (lf 3490065) (lf 3490065))) (node (node (lf 6509830169) (lf 1008926176385433690) (lf 6509830169) (lf 6509830169)) (node (lf 972888033719779464) (lf 900822188377571386) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577781927) (lf 1004418178912763974) (lf 16577781927) (lf 16577781927)) (node (lf 3227975) (lf 8707709970787567370278) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3227987) (lf 801734195918815274) (lf 1335429)) (node (lf 15503581351) (lf 1080943082922508304) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439435) (lf 918839885421969472) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 14497079384) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3506557) (lf 882808885621522488) (lf 10403029131)) (node (lf 133603213615283) (lf 918834384642424856) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 1008926169741606996) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 8707709954294892953608) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 927837191689322542) (lf 115461874925636) (lf 14161240211)) (node (lf 138001394393267) (lf 7527109347266800336942) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272279) (lf 1004411578487455764) (lf 15101272279) (lf 15101272279)) (node (lf 2105567) (lf 846753702739410956) (lf 2105567) (lf 2105567))) (node (node (lf 10805747853) (lf 963877535526600768) (lf 10805747853) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 8265069185507607035956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 115461539381304) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 7969876226739257507860) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7305793452179133595690) (lf 4630585349)) (node (lf 837765199679471754) (lf 7084369458605781860368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551661581) (lf 918844280784126024) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957302051044) (lf 990907379560972370) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13758472331) (lf 878301992559493136) (lf 13288128568) (lf 13758472331)) (node (lf 64324987412501) (lf 963875879145439256) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 860280996443275272) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023639) (lf 129751499767816) (lf 2023639) (lf 2023639))) (node (node (lf 98966046916740) (lf 864790088998453300) (lf 1098986069003403332) (lf 98966046916740)) (node (lf 4362575925) (lf 963865983540953134) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029675210) (lf 12819152934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 9002902897670079692812) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 1080973874818842696) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 837769591886659638) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 945860937725395004) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 8117513229723985657876) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 8707836073776157229098) (lf 2617319431)) (node (lf 1433647) (lf 7896125277042280857616) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 8265123239698251857992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 7305541231908302716936) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 1062964968028782648) (lf 13892706443)) (node (lf 134152566751380) (lf 1008918473160097816) (lf 134152566751380) (lf 134152566751380)) (node (lf 103366625961301253300994070) (lf 860268902083624972) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389615707) (lf 9002677717688710758412) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945346057) (lf 864791194952532022) (lf 129755928952906) (lf 48929945346057)) (node (lf 1564847) (lf 8855256909476329340980) (lf 1564847) (lf 1564847)) (node (lf 105181121531399715726983244) (lf 11409285162) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3326211) (lf 1098955282677825548) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 119857706909780) (lf 1269911) (lf 1269911)) (node (lf 57730333745221) (lf 8265060179407863906358) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 990899682979577924) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 93469628776486) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271621) (lf 3539313) (lf 107764085456946) (lf 13745036271621)) (node (lf 1581231) (lf 95663149137944) (lf 1581231) (lf 1581231)) (node (lf 1071978770998018190) (lf 1008918475039309900) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 7453250292487068925960) (lf 7852679251) (lf 7852679251))) (node (node (lf 88520417976457) (lf 117658683621400) (lf 120958896275516) (lf 88520417976457)) (node (lf 1107989974220062870) (lf 1080987063388209176) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 14966423564) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419772) (lf 6936777489418304241676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 15838576744) (lf 6107389979)) (node (lf 1630403) (lf 864790092823658548) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 1004413779524010034) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 7969795161945964691476) (lf 3293461) (lf 3293461))) (node (node (lf 1319057) (lf 1080987068958376032) (lf 1319057) (lf 1319057)) (node (lf 118760746287240) (lf 1080966172667183162) (lf 118760746287240) (lf 118760746287240)) (node (lf 1621357445551800420) (lf 1062958376529264710) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424585) (lf 7969876236634862157862) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 8707664936990316838954) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7527055287578597376016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 963875879145603136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194667) (lf 14967079004) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624270987) (lf 3473791) (lf 990895278289027128) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 1080963973643681816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 123153624596564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724904574675183108148) (lf 8707745983091911983112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29138736029715) (lf 963877534318641198) (lf 129755526299716) (lf 29138736029715)) (node (lf 138001260109995) (lf 837765196524503086) (lf 138001260109995) (lf 138001260109995)) (node (lf 1794139) (lf 9932890132) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 107761535320076) (lf 2056415) (lf 2056415))) (node (node (lf 14832377997) (lf 1008913531800387648) (lf 14832377997) (lf 14832377997)) (node (lf 47834058006599) (lf 1008905279020630068) (lf 47834058006599) (lf 47834058006599)) (node (lf 13060808272824844976194) (lf 12818645048) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3326247) (lf 9002893894868871446548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 172037) (lf 3277149) (lf 8707746001783609655338) (lf 172037)) (node (lf 8633913991695749628042) (lf 837748701165731856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249124504285601153036) (lf 918844283468480584) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957302001868) (lf 1098993770618060882) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 918813498284261508) (lf 878307490117713936) (lf 13556596792) (lf 918813498284261508)) (node (lf 7852204085) (lf 105561438289944) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610133) (lf 1004411577682149384) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781975) (lf 8707836055084459556872) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 963877534721294388) (lf 118760544075846) (lf 5838659603)) (node (lf 106115557187765) (lf 95665833803822) (lf 106115557187765) (lf 106115557187765)) (node (lf 9224371956382669815962) (lf 1004421475300212774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105569) (lf 120955675049996) (lf 2105569) (lf 2105569))) (node (node (lf 221207) (lf 113260637093966) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 7527136373262611120182) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 105015977771068) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 8117540251321749930004) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 846774590507515954) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 981863889644453904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 1008916276016054344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8707493781512778776584) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 95668450738200) (lf 1062968266563715128) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 1080977167783411736) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1004400582834143244) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 7969741114352389636108) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188937) (lf 107214598209590) (lf 118761349382226) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 837768492375031860) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977997) (lf 990896932791222314) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293449) (lf 9002758786880050085908) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 123158389325908) (lf 1237135) (lf 1237135)) (node (lf 12101460469257547055112) (lf 1080963973643927606) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1098986074036666436) (lf 7449944167) (lf 7449944167)) (node (lf 3178821) (lf 846767993437749286) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143286557491204) (lf 3309941) (lf 8707755013380910923826) (lf 9740205143286557491204)) (node (lf 1974465) (lf 864790088797028376) (lf 1974465) (lf 1974465)) (node (lf 47834460741651) (lf 1008919572671791182) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 7453286321284087955464) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 10939760664) (lf 8117513251714218213436) (lf 720655664502898824)) (node (lf 35737953558553) (lf 7379508373079091216430) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 1004423672578670604) (lf 53332287348809) (lf 53332287348809)) (node (lf 1056887) (lf 801717706465624076) (lf 1056887) (lf 1056887))) (node (node (lf 1794203) (lf 981886984287633466) (lf 990907373722501202) (lf 1794203)) (node (lf 46734412161093) (lf 8043681235024925491252) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517664) (lf 990896933328093234) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473689) (lf 882786895388934164) (lf 3473689) (lf 3473689))) (node (node (lf 15101075617) (lf 131954482577520) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 7527172407557188288576) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551784008) (lf 13557555274) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3244363) (lf 7969885243834116915238) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 11140923430) (lf 90119)) (node (lf 160535408967684) (lf 864770297587499024) (lf 160535408967684) (lf 160535408967684)) (node (lf 99740291233316286277107722) (lf 900825486912454720) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846266603) (lf 111063493050442) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731907717) (lf 3187075) (lf 129754318340146) (lf 9731907717)) (node (lf 11289668611578937106450) (lf 963869282075574296) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 102158438020456222141603906) (lf 981897976786665550) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 972852292208754696) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 878301994572759086) (lf 8707854098070271393852) (lf 10134659219)) (node (lf 1531963) (lf 810743598760230958) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 1098983321835044876) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007711) (lf 945832893065134092) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 102265521143866) (lf 9003002018643323879512) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 122608700391480) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490079) (lf 1062930883168108564) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335443) (lf 3178841) (lf 972870983906426922) (lf 1335443)) (node (lf 3959775243) (lf 7379508356586416799760) (lf 3959775243) (lf 3959775243)) (node (lf 59928551710789) (lf 8265105220901695832128) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389533805) (lf 15839256684) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 89619861536784) (lf 13153894456) (lf 1155085)) (node (lf 1482805) (lf 1008908577555300376) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 1008923972597448790) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706416615604) (lf 891787499989942280) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10182981044251920580612) (lf 1080959579020197934) (lf 8707809066472044118084) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 864786794288775214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961242) (lf 1062954525352886292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 8707745985290935238668) (lf 1958111) (lf 1958111))) (node (node (lf 14832607373) (lf 918844286085726280) (lf 14832607373) (lf 14832607373)) (node (lf 98531217785703672605851654) (lf 8265123228703135580212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 882810542942093372) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 115458653700116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 111062083518506) (lf 13221568645)) (node (lf 7315365931) (lf 8265006115321614434320) (lf 7315365931) (lf 7315365931)) (node (lf 130306960629963) (lf 981894675970031688) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584210991) (lf 129755190755432) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 89619862028304) (lf 14496235576) (lf 5301739535)) (node (lf 103915996995733) (lf 1008916274136809496) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762089264516544363790356) (lf 945860934235734024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753999134936) (lf 7231790286609372577804) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12282159239) (lf 1080962877555081268) (lf 7969939304621831503942) (lf 12282159239)) (node (lf 532543) (lf 1008901982364893230) (lf 532543) (lf 532543)) (node (lf 51133398294605) (lf 860290894329774122) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162371) (lf 945832894541742092) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 1008919577168183374) (lf 778255) (lf 778255)) (node (lf 1646665) (lf 7527172402059630149686) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1004413780731969604) (lf 7852630117) (lf 7852630117)) (node (lf 3440955) (lf 9003001981259928535060) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 1098976173398360114) (lf 11208417415)) (node (lf 11745419407) (lf 981863891926204432) (lf 11745419407) (lf 11745419407)) (node (lf 12322920488879339913230) (lf 1008918473160163404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 8707529810309797806088) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 105564055535640) (lf 7305793462074738245692) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 8322187288) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1004410478438940684) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084829) (lf 7305676342096147333132) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84628054252196339615170568) (lf 1080971125167358006) (lf 120960775323736) (lf 84628054252196339615170568)) (node (lf 1153027620231151776) (lf 7527136372163099492404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 7969759133148945661972) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 1080981571400237142) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 864793391358541882) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 13288333382) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 7748479278952925855782) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 9002956955159259398182) (lf 1106053)) (node (lf 1324114369164140550) (lf 963849490866044944) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 113813212455051) (lf 8043699256020504772672) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943787) (lf 14094426194) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3416479) (lf 972875383026942002) (lf 5033271307)) (node (lf 100617462112403) (lf 98964368424984) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361377491) (lf 1008923970718318676) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 7305757404690416893960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 8855256906177794457646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210438467608) (lf 105013293023252) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2105595) (lf 7231970430594467725324) (lf 2105595) (lf 2105595))) (node (node (lf 12684845197) (lf 927848738507571264) (lf 12684845197) (lf 12684845197)) (node (lf 112713432342661) (lf 918833288352202804) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564941984) (lf 1564728) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 7453367392674450538516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3359067) (lf 103365502009386) (lf 872488965)) (node (lf 129205167055019) (lf 8264952072126085890064) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 1008911877969543232) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 16375513183) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797105876965343236) (lf 810737552788455440) (lf 107759119401016) (lf 9887797105876965343236)) (node (lf 4094074931) (lf 918839882200645656) (lf 4094074931) (lf 4094074931)) (node (lf 46734814781461) (lf 1004379691844468744) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798700558169410289718) (lf 118756383326216) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10182981059645284720644) (lf 837768497676632116) (lf 8707854102468317904964) (lf 10182981059645284720644)) (node (lf 4094124085) (lf 900815591307804718) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 122606687027238) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 7969885229540465754124) (lf 8658067569) (lf 8658067569))) (node (node (lf 990895282853200012) (lf 963880284506996808) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 127007486189767) (lf 1008905280899776564) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 12819333180) (lf 1892515) (lf 1892515)) (node (lf 3506479) (lf 129752305074196) (lf 3506479) (lf 3506479)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 11409358890) (lf 882786900221427845)) (node (lf 892941) (lf 8855337954478412857360) (lf 892941) (lf 892941)) (node (lf 121509793800333) (lf 8265105225299742343240) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 6272523563778688778248) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 981891930814890000) (lf 16375513144) (lf 9731956871)) (node (lf 103366241173652) (lf 112155823800344) (lf 103366241173652) (lf 103366241173652)) (node (lf 65426915254343) (lf 74773770788872) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181884632) (lf 7969660049559096819724) (lf 17181884632) (lf 17181884632))) (node (node (lf 31337759301653) (lf 107214464319540) (lf 118760812511306) (lf 31337759301653)) (node (lf 1581247) (lf 7527091336166825705524) (lf 1581247) (lf 1581247)) (node (lf 68725987057749) (lf 909832139498405930) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 8707854071681992327180) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 113260637421646) (lf 1319055) (lf 1319055)) (node (lf 57730333745223) (lf 900819989354315830) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 945863686705791044) (lf 958565) (lf 958565)) (node (lf 3375425) (lf 6936741474914936373286) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3457393) (lf 8117414167024857743410) (lf 1122313)) (node (lf 131403384971407) (lf 864786790262095896) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998051014) (lf 8265123241897275113548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 765686707202113544) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 112163272884248) (lf 8707746011679214305340) (lf 79724190736521)) (node (lf 855784546461073558) (lf 1008926169741606936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 1004413776973873164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329235005) (lf 765688909446594572) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 878307492936286266) (lf 14764802140) (lf 3959644179)) (node (lf 614467) (lf 8043645206227906461748) (lf 614467) (lf 614467)) (node (lf 778319) (lf 1004406082942500914) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 7231925398996240449556) (lf 3522833) (lf 3522833))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 110514207752328) (lf 918836584202731578) (lf 110514207752328) (lf 110514207752328)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959)) (node (lf 3260743) (lf 7453367402570055188518) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 6936777505910978658346) (lf 1597573)) (node (lf 12282290311) (lf 79173158895632) (lf 12282290311) (lf 12282290311)) (node (lf 129206509461643) (lf 927847081992372288) (lf 129206509461643) (lf 129206509461643)) (node (lf 9224444023324234301610) (lf 14496292952) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3539325) (lf 12616958008) (lf 11476770955)) (node (lf 102816619585683) (lf 100061195714584) (lf 102816619585683) (lf 102816619585683)) (node (lf 981902380672499858) (lf 1080983764853276756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724936101522781798484) (lf 7305793433487435923464) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 927848737299611694) (lf 118760409858116) (lf 14161436819)) (node (lf 103916399583387) (lf 837765193840148526) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 1004413777510744084) (lf 14564384969) (lf 14564384969)) (node (lf 2105535) (lf 8707709956493916209164) (lf 2105535) (lf 2105535))) (node (node (lf 12684894357) (lf 981890282822516800) (lf 12684894357) (lf 12684894357)) (node (lf 1026930679425286276) (lf 8855364995867386429492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876647) (lf 122609640030264) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 8117450179329202356244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 107763548586026) (lf 1409392645)) (node (lf 1053944579064422562) (lf 7379517363785671557136) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468941) (lf 7896125307828606435400) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080994218402152652) (lf 1004423677276291154) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731940485) (lf 837759150552727568) (lf 945864778902454328) (lf 9731940485)) (node (lf 4094107701) (lf 981890277923356696) (lf 4094107701) (lf 4094107701)) (node (lf 51133264076821) (lf 860285394489851912) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023607) (lf 134149546344456) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 900827139937992756) (lf 9003074065242245660740) (lf 1237015)) (node (lf 68723839311925) (lf 981880382318870574) (lf 68723839311925) (lf 68723839311925)) (node (lf 8191345281055680184474) (lf 11140849702) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 111060070252556) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 109959484866627) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 7896044233139708969014) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 1004418178241675324) (lf 1990851) (lf 1990851)) (node (lf 3309875) (lf 945837292588253204) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 8707854088174666743850) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 8855355968876922372112) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990904631520952460) (lf 8855419050058031251528) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 76974940848136) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 1098993765584617528) (lf 11745222791)) (node (lf 1098981675319574676) (lf 1080976068271767576) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151126) (lf 1004393985764278284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615675) (lf 6272640659568023879692) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 134153975529546) (lf 31337759285257)) (node (lf 1581121) (lf 819754096549871668) (lf 1581121) (lf 1581121)) (node (lf 12839366271999406669900) (lf 14966669354) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 119859854393428) (lf 1269903) (lf 1269903)) (node (lf 48933166948361) (lf 918834387863830582) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 107764958167108) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 8707628905994274553894) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 7969876243231931924530) (lf 40133852274697)) (node (lf 1433745) (lf 1008901980485435416) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 1080976069077368908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 93467615510536) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 117660831105048) (lf 12617318460) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 123153624596504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 945860934504169484) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852675792889672658288700) (lf 97865930522636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269907) (lf 927848738104918074) (lf 16375513192) (lf 1269907)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 12819251250) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 801722104512135188) (lf 3326229) (lf 3326229))) (node (node (lf 1581217) (lf 123156242071648) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 102262903570490) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1062972120894373958) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457353) (lf 8707745999584586399782) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 9002812842170206535722) (lf 1597575)) (node (lf 1368201) (lf 783705505637187600) (lf 1368201) (lf 1368201)) (node (lf 8634058123378647646346) (lf 981890277923520576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68726792478797) (lf 1564776) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 3506559) (lf 1062952873400696888) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 864793387331960856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076883) (lf 131949717749844) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676543674628493180980) (lf 7453376393276635529224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46730922074131) (lf 981880387217866798) (lf 134153572876356) (lf 46730922074131)) (node (lf 7010609527555859234970) (lf 7379562416274619760686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 14966489108) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 7748515293456293724172) (lf 2056383) (lf 2056383))) (node (node (lf 14832607393) (lf 1080969474624847936) (lf 14832607393) (lf 14832607393)) (node (lf 56630687948871) (lf 1080962874132299828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 129755190755384) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 108861583835156) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 9002893906963499352106) (lf 4630683653)) (node (lf 499755) (lf 7379562399781945344016) (lf 499755) (lf 499755)) (node (lf 12249124504285601103884) (lf 8265069196502723313736) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 990910678095855704) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 900827137522073616) (lf 972888576092618808) (lf 1171471)) (node (lf 64325255864341) (lf 918844280247222296) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327672045637) (lf 909832137216704520) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 1062924286098735112) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 981883685752750132) (lf 120959567364166) (lf 5838659591)) (node (lf 12953559227) (lf 8265105211006091182126) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 1062972118746890278) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 9396092940) (lf 2105537) (lf 2105537))) (node (node (lf 221199) (lf 113262784577614) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 864791189650931766) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 1062954528037240892) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 8707836061681529323540) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11945836594) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 1008885487811330064) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097415308) (lf 1080973870054113352) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946281) (lf 6272559592575707807752) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 107214061027352) (lf 1062970465587003448) (lf 1187857)) (node (lf 65424633258007) (lf 113258019799064) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 105012756152332) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 8707610877302113878028) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846089) (lf 963870386754863158) (lf 120960372670546) (lf 48932092846089)) (node (lf 11806492703664705601568) (lf 8264979113515059462196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15101305051) (lf 1004423674591936554) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 6567806583544469602324) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 131952334995540) (lf 1564823) (lf 1564823)) (node (lf 12101532535098123534344) (lf 100063880314934) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7986815079) (lf 1099000917779185732) (lf 7986815079) (lf 7986815079)) (node (lf 3195205) (lf 11140530214) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205143287027277830) (lf 3342709) (lf 115460666966066) (lf 9740205143287027277830)) (node (lf 1974417) (lf 900818886352863256) (lf 1974417) (lf 1974417)) (node (lf 63228026200147) (lf 1080977167783460942) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 97865662087176) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 13087244312) (lf 8707809062073997606972) (lf 1204243)) (node (lf 35737953542169) (lf 7527082325669036064814) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 105012756545548) (lf 53332287348761) (lf 53332287348761)) (node (lf 1056879) (lf 8707664920497642422284) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 9003002015344788996178) (lf 12550627475)) (node (lf 55531042054213) (lf 8265042163909842763828) (lf 55531042054213) (lf 55531042054213)) (node (lf 106390194929471084095537184) (lf 1062954527366152242) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490073) (lf 9932570644) (lf 3490073) (lf 3490073))) (node (node (lf 1368227) (lf 783705503086870544) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 7600959383852160712768) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 13556768842) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 8707755006783841157158) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 129753513033766) (lf 155655)) (node (lf 1368103) (lf 900799095143333904) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 7600977398250670227520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 1062960575552520266) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3219847) (lf 134152364916786) (lf 13490004101)) (node (lf 11289920813158069854226) (lf 981883680853491736) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102157552558725185994768402) (lf 8855446074954330406990) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 1062924286098341896) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 837765199141748782) (lf 1062952873401057340) (lf 10403094675)) (node (lf 33539064487979) (lf 7527091332868290822190) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332287234073) (lf 1004393986301149204) (lf 53332287234073) (lf 53332287234073)) (node (lf 974959) (lf 972854491232010252) (lf 974959) (lf 974959))) (node (node (lf 10403094669) (lf 900827140743299136) (lf 1099008059235991656) (lf 10403094669)) (node (lf 97926681115941660810297348) (lf 8043699249423435006004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942040) (lf 122608834625592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522847) (lf 1098959680723943444) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3211609) (lf 990885382684344362) (lf 1597587)) (node (lf 32438747488267) (lf 7527082309176361648144) (lf 32438747488267) (lf 32438747488267)) (node (lf 42336231399437) (lf 963875881695756352) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 15838576735) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140957195) (lf 107212047581200) (lf 945863679390810168) (lf 1140957195)) (node (lf 3825639475) (lf 1080966172666970136) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045651) (lf 1008926171620704346) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 8707754990291166740488) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645284720658) (lf 1080971124630487086) (lf 9002956971651933814852) (lf 10182981059645284720658)) (node (lf 1548349) (lf 7527172397661583638574) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 1098983322371915796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 9002893890470824935436) (lf 1958079) (lf 1958079))) (node (node (lf 846764701211852940) (lf 918844288233209928) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217821732469624815622) (lf 8855419039062914973748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 891816086688284732) (lf 1925351) (lf 1925351)) (node (lf 3408175) (lf 118757188632596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 115460130095146) (lf 10000375941)) (node (lf 7315218445) (lf 864770301614358544) (lf 7315218445) (lf 7315218445)) (node (lf 121509793849485) (lf 1008916274136907848) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 1099008064269221996) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239495) (lf 107212048072720) (lf 14764703800) (lf 3154239495)) (node (lf 134702859460787) (lf 1080973869248479256) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974708232082422267924) (lf 972882532000006152) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17181884660) (lf 7453151215494289850380) (lf 17181884660) (lf 17181884660))) (node (node (lf 14429642887) (lf 1080971125033140276) (lf 8707809067571555745862) (lf 14429642887)) (node (lf 516155) (lf 6863008549512073887796) (lf 516155) (lf 516155)) (node (lf 68725718605909) (lf 882810541734133802) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 9002956940865608237068) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 1008919579315667022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48933166964805) (lf 7600959378354602573878) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 13154902084) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 1062930883168501780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 7231970451485188653106) (lf 13355901063)) (node (lf 16040452263) (lf 1008885489690476560) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 1080976068271833164) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 6272640657369000624136) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 107215269134360) (lf 107764756545596) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 1008923970718318616) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 891817738975625228) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558109) (lf 93467883945996) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84628054252200188107210760) (lf 100066497888310) (lf 14496366680) (lf 84628054252200188107210760)) (node (lf 1597507) (lf 7600923348458071916596) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 105015306289202) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 8117333085738890510356) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 117660831416406) (lf 2214797329) (lf 2214797329)) (node (lf 119310502109321) (lf 900822185693216826) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 14966898758) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 7969840207837843128358) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 972868785957175334) (lf 1138821)) (node (lf 12282355879) (lf 981863889643962384) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 8265060184905422045248) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 14093639762) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3441021) (lf 8707836078174203740210) (lf 5033517067)) (node (lf 133602945179827) (lf 837769590141796376) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410953375891) (lf 1080981565829988436) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 103363220307976) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 111063828348996) (lf 14161207443)) (node (lf 103916399648939) (lf 819750798014988334) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210304249880) (lf 882810540257738772) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105591) (lf 103363488743436) (lf 2105591) (lf 2105591))) (node (node (lf 14832328845) (lf 105564055699520) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878649893058) (lf 927840484922605620) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564909216) (lf 778296) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260709) (lf 107762072190996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 7969840210036866383914) (lf 1409359877)) (node (lf 129204361715851) (lf 8855247882485865283600) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468997) (lf 1080969472007602240) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 16376389748) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731940491) (lf 878300893047848976) (lf 1062957271447273528) (lf 9731940491)) (node (lf 3557187605) (lf 927847081589604376) (lf 3557187605) (lf 3557187605)) (node (lf 64327135158293) (lf 860268901815189512) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023667) (lf 120955406614536) (lf 2023667) (lf 2023667))) (node (node (lf 12147925139) (lf 878304193998700596) (lf 9003002007648207601732) (lf 12147925139)) (node (lf 68723570860085) (lf 918829987132964910) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003542139083) (lf 1004410480183771174) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 891789699013197836) (lf 8658067553) (lf 8658067553))) (node (node (lf 990895282450497676) (lf 981894683016511560) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 113812943986823) (lf 1080962874937835572) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 12617244732) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 134150351650836) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3162467) (lf 129753781469226) (lf 1105927)) (node (lf 7315365901) (lf 900799098633388048) (lf 7315365901) (lf 7315365901)) (node (lf 130305886822541) (lf 8855401035659521736776) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 6936606350433440595976) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 972892974139195448) (lf 13892722831)) (node (lf 134153036538034) (lf 963882476215304216) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106488855) (lf 1062954524547579912) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181868248) (lf 8117234002149041668108) (lf 17181868248) (lf 17181868248))) (node (node (lf 48929945346069) (lf 837769597188259894) (lf 120959835799626) (lf 48929945346069)) (node (lf 1564859) (lf 819754093865517108) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 1004413778987139114) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293443) (lf 9003001976861882023948) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 113262784905294) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 918834385179476022) (lf 48933166964745) (lf 48933166964745)) (node (lf 827461) (lf 1004418178778546244) (lf 827461) (lf 827461)) (node (lf 3408193) (lf 7231889380094826070054) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 8707709977384637136946) (lf 13745036271623)) (node (lf 131403384938639) (lf 900815587817930776) (lf 131403384938639) (lf 131403384938639)) (node (lf 999912930287337614) (lf 981896877275037772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 6936741458422261956616) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956877) (lf 113262784528408) (lf 108864268189756) (lf 9731956877)) (node (lf 1107989974220161190) (lf 1080983764853276696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061472918) (lf 12818939916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 9002776796880513089548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127827) (lf 900827140340645946) (lf 129757136912476) (lf 6107127827)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 1843423) (lf 882810542271004722) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 7305712375291212873748) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 119857707188314) (lf 6509830161) (lf 6509830161)) (node (lf 972888033719779464) (lf 963872580610719802) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720617126) (lf 990900782491205702) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3293511) (lf 107763280150566) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 7231925411090868355114) (lf 1138823)) (node (lf 15503646887) (lf 6641611572038928285712) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456770) (lf 8265069192104676802624) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1941613) (lf 14967046232) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3359103) (lf 945859281344233528) (lf 13624254603)) (node (lf 133602945163411) (lf 963870381587218456) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 119855089664084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798452) (lf 107761266884616) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 95668451049518) (lf 120959433146436) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 8264979110216524578862) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272265) (lf 9932627988) (lf 15101272265) (lf 15101272265)) (node (lf 2056439) (lf 9002857861673805905932) (lf 2056439) (lf 2056439))) (node (node (lf 14832378005) (lf 981891934036115520) (lf 14832378005) (lf 14832378005)) (node (lf 1026932878448541828) (lf 927840487606960180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 120959097602104) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 882786897804951572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106501) (lf 3178845) (lf 7969876238833885413418) (lf 106501)) (node (lf 1053937981793255562) (lf 7527091316375616405520) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601153092) (lf 8265060189303468556360) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 131957302051020) (lf 1062964973599031378) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 13758505101) (lf 878304191582781456) (lf 972886377069330488) (lf 13758505101)) (node (lf 33538930286613) (lf 1008911876090232856) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 882810539452432392) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 7969939270536971042824) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 918841538447507508) (lf 111063962566726) (lf 3691192343)) (node (lf 8389140541) (lf 1008901980485746734) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956933029675162) (lf 14966636582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 115458116829196) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 109964250021960) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 8264979114614571089974) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 990895278490615868) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 8707809040083765051412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 1062942977796407338) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 8043708236831480463376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062962225558880396) (lf 981894678251782216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040714415) (lf 7748263089678137262088) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 89619862355984) (lf 990910671452045368) (lf 13892706439)) (node (lf 134153036538004) (lf 112158508154904) (lf 134153036538004) (lf 134153036538004)) (node (lf 103367511432038939215052822) (lf 860280996711710732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 6936723446222775697420) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 927848737836482614) (lf 9002983996548232970314) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 7084387492795500675124) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12839492374438441861196) (lf 945860936517435434) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761))) (node (node (lf 1564827) (lf 123156241842260) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 963870381587464246) (lf 57729259970569) (lf 57729259970569)) (node (lf 134156258156740) (lf 1062957277017636932) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522881) (lf 6936777503711955402790) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 3195253) (lf 108863597101106) (lf 9739988966106397196292)) (node (lf 1974447) (lf 1080959575597105176) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 963883575726997582) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 7969759126551875895304) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 123158389325848) (lf 129754989428796) (lf 10805715085)) (node (lf 35737953558581) (lf 131949717749784) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 972882532268441612) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672121417788) (lf 7748434228663000907788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269899) (lf 102265520816186) (lf 134156257230956) (lf 1269899)) (node (lf 1728707) (lf 7600959377255090946100) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 11946156082) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 8707664924895688933396) (lf 3375385) (lf 3375385))) (node (node (lf 1843361) (lf 123158389555296) (lf 1843361) (lf 1843361)) (node (lf 50033081294923) (lf 8855419042361449857082) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621353597059760200) (lf 1098987173548294214) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162443) (lf 9002893904764476096550) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 846770192461004842) (lf 1204363)) (node (lf 1360008) (lf 6715425569931664982032) (lf 1360008) (lf 1360008)) (node (lf 8634058124478159274122) (lf 1008911876090396736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742797) (lf 852063) (lf 7315742797) (lf 7315742797))) (node (node (lf 13624369291) (lf 3539327) (lf 1098981670956531768) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 900822184887795736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 8265123247394833252438) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101521842143284) (lf 108860778528776) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46730922074117) (lf 981891932828155950) (lf 7969939303522319876164) (lf 46730922074117)) (node (lf 9224227824150620029098) (lf 7527136368864564609070) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978123) (lf 1004418175557320724) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 7969876222341210996748) (lf 2023663) (lf 2023663))) (node (node (lf 12684796045) (lf 1080971125838446656) (lf 12684796045) (lf 12684796045)) (node (lf 47834057990151) (lf 98964368687156) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925349) (lf 129757338239032) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 111060607123476) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3318163) (lf 108863060230186) (lf 565253)) (node (lf 352269) (lf 7527136352371890192400) (lf 352269) (lf 352269)) (node (lf 121509793849541) (lf 8855365006862502707272) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211051) (lf 120959097700444) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 918823943845543952) (lf 990902974870536248) (lf 1140973579)) (node (lf 4094074901) (lf 927851479636181016) (lf 4094074901) (lf 4094074901)) (node (lf 51132995510293) (lf 12818907144) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 9003074032256896827400) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 981891933230809140) (lf 13288407110) (lf 5838921751)) (node (lf 12685107381) (lf 8855401021365870575662) (lf 12685107381) (lf 12685107381)) (node (lf 53332555817045) (lf 1099000915765919782) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248952545) (lf 129751768203276) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 8265006136212335362102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 1099000917242314812) (lf 7852597349) (lf 7852597349)) (node (lf 3309881) (lf 9002983966861419020308) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 972875381952938034) (lf 13355786375)) (node (lf 11745452199) (lf 1080943082922999824) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 927853679062138956) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 666607515399782408) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9346855575561) (lf 100066497314840) (lf 1098999263142838328) (lf 9346855575561)) (node (lf 65424633159703) (lf 119852807913496) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 122604942196748) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 765688906225369100) (lf 16846250171) (lf 16846250171))) (node (node (lf 84626873552489231146975240) (lf 963877534855512118) (lf 14093713490) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 8855274923874838855732) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 14832853197) (lf 105014769811498) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 765693304271880212) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 131954482479188) (lf 1826967) (lf 1826967)) (node (lf 12101532535098123517960) (lf 1008906380411404342) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274567) (lf 909835989198389318) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 1062940778772758566) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 118759201898546) (lf 9740205143287027277828)) (node (lf 131954281660560) (lf 918833285130780696) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033483997203) (lf 113258019848270) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662547) (lf 7969795155348894924808) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 810743601377476654) (lf 8707836083671761879100) (lf 3422724115)) (node (lf 1405158271937331252) (lf 810743596075876398) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 48934106505241) (lf 122604942589964) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056863) (lf 846753699786588172) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 1008913531397734458) (lf 1062964968028962898) (lf 14698111123)) (node (lf 46734143692805) (lf 8855337974269622157364) (lf 46734143692805) (lf 46734143692805)) (node (lf 12987084341976450695200) (lf 105015977410616) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 945837291111645204) (lf 3359007) (lf 3359007))) (node (node (lf 1400995) (lf 810727101253746704) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 900825484228100160) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 14966931530) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 8707773021182350671910) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p35923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a2940c1ef246d47fe39b91fea43f0dd490f522186ea4882916c68b2459482e1ba920aa3bf0da48ef51fb868e47ea908c375242147ce1b591f2a3bb01248ee51cd869e4732138c35304e111d62ba8474846707fc119423783fe08da11ac1ff0469462e1ba918a87270dc41c945338ae214ca1c7c371071d107e1ba841e88330dd420c441786ea105a237c57508dd11b62ba846c88e715d423942ef86a20bba179c35105e50bd61a882f489270ddc2494325869e0c9218fc34f063d0c761a7831c843707f410d423983fe08e28cec09923390a6e100829a853f080414f449b86ee126a24ac37709290f061b983c089e315cc27844ef8ae613ba276c57309d90bb61a882ec85e30d4417842a384020a8a14ec20105390a8610082a0847707fc11d43c386e60f0a1dfc373077d0eee1b983ba877b0dcc1de441b86ea106a20ec375083912661bb849889d315cc27444eb8ae613aa1b2c34d06c9162e2b7858aa4ff19348d1453b8ae214ea29bc5710a6d14d62b885348a7315c429c519586ea46522c4c56f0b11161e2b785868b1b15bc2c6527586e649d2933c37724cd495e0ff9256a3ab15cc8ea51f7840247da8f0c35123c149f602587fea4f7058c93cc8450ef3220c3bc47818f02071a7adc54d24d9208e42588228f6f220c3db4f559eaa3d6a93bc261013208da43dc77310f517ae2f586c690b7174c42d426f8e5209bc0f1527580d217b41e1527381aa0344014438786d20e1a7f8c5670e6e15f27acd17d0cd5125e1bb84969eab3d547ac84c31fe13d5625784ab1ea944862579120a4e3130c2579122a4db07c4936526f82e61b5c23c85248b03159c2c04395808a0e528bec64b0c9216e2897c25f046940367e2912f095a45f27fbc369007a04a49268386892f1a2c24b4f5b9eb640342568ff6892f045424b526d8ace1cdc2be9201234149ae1ba86130b71476e02491da86430d3c1904397887e0e5a934c10b0931499e2b88573092549962f585e70e51498e1bb810b092d49861bb8496a4bf177c02a85f724bb01ec8e1c85f0eb720fc3ad51938e461c848c947a5a3861e9292dc0c304b50c8e1a78322a4b305e40d652578c26028411c52558b8217da812c6550ca216e21c1c3690705163e39f858e9ebf0f5c2e083869cdb39b47af81572049494e38b870d0d99494601c924f8b8e0e223f1c83f0fc51dce41f8772a49b1f943bac7cb0ee9492e2d385a90dc5492638c871b075611b2238c56f019e11c2923c34d0e8607ec1b252458e861632921c6450696030c12c52418e5a1b4c31185490dee48fe330923d91162234434435d8e5e0d140f8833706b948ee32286250cc148e6398835aa46f159c399857e8f3b1e743c4523586e615d42b983c2a4631d0c91847b1910a1ec2919c6250c4e31ca918c56f03f6163a917c0cf01f548b608a849a85c30d24170522b8d9e1f72914c4f509fa2b328ffc34523fd489e0198384a44b0dcc03180d90785488e27a84fd15c90a5e01491a9052e0bc2910c0970831487e0bd8177083148762478c78a43715cc31d802902ea078a90cc7cd242f22643d25215a386201a909c60b0cb1484604b841aa41b483c88d920d221d483e9078427084a3cfa907d15308663cd2906c42d084a3c6a8e4c57501b24722905c09708394826904911b08623cfa904c42f086a3c6a903cf3b22de10cc88b52058c0e18d2901c56703e247fc2bf92018faa21264258848a3ff07c41af51fd808e46e401451fb8dae05cc18551f98ae20d3c3708728a3ef1a2c08a829e836319ec35885b8835f06bc0e481b0a3eb170c10251f38bc6015c1d351f180f21d663c586cf910e1d62365c6cf0e1e1b2a8f7c81b11321dda8f6c7470fb547ae37484c10d3947a602080f50175479e0c3819303c5479618a81e290c721fc43151e385821bac34e51e18d7e052417847f78fee22143ed51df8b9600f42618388a3bb16d42d091db889a0e5a8ecc4af23af040409551d58d7e052427651d38f1e1dc64328770a3a315bc2c751cf86ea184c050841aa39b1b7c18f51cb800647128dfc09504be08da8dcc107020a078a3cac5e1237e17dc8dc8794a393195c23851c78aea195c23a439186e20e428ccc201059246628e2c675050d1e6e2ba84708eab1d543cd47ef907e1fba8e1c89910cd470644287f68fcf0dc41cb47478e8e1f9a8dfc001237b178410551bb8fce46e644288588fff0dc43ff479d910a1e7240ac7e90ff11d363a68814a36f177c1d2485b88960e5a3a5c74b10b51a562fb85970d291fa63a587e8a36b0dc41ca47978f2e221c3d951b3910e1e5a3ffc5d5072d1d463a887fea36322143ca51af8bc217da8d6c0eb2357211c3b4c86f0ed118ee0a18147005118de31d859f0c6d46a60a281410051469e06180e8a34b18a4055843aa34715c420484708387070c0de86d5061a1bdc3e08899111146861a2835ca33f02040428028a33b07f41348232a337466c24e84b1214d466e85484a5219d46660848681053d465e0e581d3035946560bb817b0839464e0c5819703c546460e681d50359427e25e84a521a941c68c89071213d463e8c782b5054e41a2838c2bb054e41c28c8c2b52321427e84f919185820ab4832509fa0b60ac484f518fa0ba0ab484a518d80c201940f1518b8092462a725c031007600dc725518b88860e5a8c4c1f106b5) (ReplayFast.packedGroup 6 0x4dcc186537b8446490a170c6ab05c14de620881830a714cee32187630ed6201c438933aa6eb10249ba5377a50e03a29bac70d0e2214e40ea879aa6e71f0c3d352a38c4a4a8a9b8c1d50a714dbe2fb936d8e961f72989c1f726254b9e973835ea6d7012442d5369a48a15f29b3c04507214d963bc87d106bd4d8e309879aa6c304249afc04302654d7613e8636a6b7207c4225317a62e118a9acc3af08e54d5e1d583e8a6ab08841915353889218da9a8c4510b1920be4178842a69f07dc2b09312a69b0314073534ba5e20e1a9a4c643018a478a9a3c62326314d16424857ea68702d490d53418f4a198299fc17502ee00a299ec13702cd4cee23283cd0cc54ce629284a10de14cde33f9262a66b078c17382708f071da43c15333840e0bca998c8670cc14c962c0927902d11db632280c3101e201c3b687af10ce4c92997c6450186210442392170ed221b4992d243264a039a996c731066e4c12995c6b70e514ca632384628d0b1a1439453278c8e0962992c2470cc14c8e2fb93218e961e2a98fc675109d4c763ea88490b014c6e308823aa633030c32291e2a62f4a1c07353158186039a989c73f0b194c463048234a61f0dec887530d8baa46d2985c7312613468437b930790ca1f3a982c1ed01564b52981c22306194c0603a80e8a56705ec95952ff811248ba97ec1f125394a469488660a5f707bc03a850725f3160493c8166a5ef0fd423152f580920e42979c20525e31e4c3f252ef80ea141c07592eda3561602975c0c30446039c92192170ec54ba61ad92e78efa059a972d1a905e54b8e0648464a5c318948f152df8dc214ea96ec6ab25b704fc26b52998c864a6296cc0c508ca0f4433152d781864b568d092a101cd0a6636d817d05320c92969c8730cc14b46052824d047e116492b904ea59f093477352cd82e61b5c18652cb9dd2093482952c9852a0bb2963c4090a694b1611b8324a5871cbc2a78629249f493c2bf52c18ba60e3a95fc1f70ac2163295ec17b0a714aee3218462a57317b41e052b783aa03ea95ac7cb11254ace2048538a56307e42c652af881a028a956c40923914aae0f780c50c86198443888490ed620342c080e908ca13cc036839907d54a8e39692a325014a3636a8f5f0c8a088c43392170f824a3412c41c38daa1bdc0e18889242e0962954c409254f061437085388ccb0eac237465f8cca1bf432f52a39086211c432886d25454a9639a91a0a5471bdc3818660a5431dac3ea529f8e6e468294ec73723424a6e900857ea533031423152978ed203a294ac86d0cc54a4e321839b08c921ce3eb8872a5234a242c0477d8efa1f52947c1a50b194a360de830ca51715fc944c84910e14a1e4038762a4df191c12d525f8e9a1f8292dc6d30a4948f691e86f6a4a315f4927c6f7248b2194421523ba50248e68d580e8a44f02dc0d45209813202843cd51ad83de02ac8d6857ea40f016402d81e2a4071d3c3c251eba35a4a028f1c0e70cc21db443951bf8c9a19aa8dbc3ab09dd469e06280e8a313045434582a084df0d4c137429786a20a5a34ac5bf0d2944be1e8925e9ebf1cb491d489f8b8a47aa44ec5cd23c5226e1a292029133482490348978ad249ba446c43324a1222e0198f5e910f07f4897439786ea0e5a442c34b24b5220e2b7924491030d1491c487f86d2493a437c369244d212e1b591b6907f07fc8df435f868a0d7a12cc34b04b1101e1b68406906707b48d3457f8ace15fa1d0c36b07410e9e1b583a685c70d24171425b8696096a12ac34b04a9100e1b6840285cb0d241724309868e0c2212ec34b04b9095e1a582568fb30d148c4435b868a0d6a1acc34506b10d5e1a28356870b0da41c2438186d20e021c4c369071112261b7848887470dac1d143a586d60e921d4c36b075112161b78484890f0dbc24345278ad2149a231c56d08c51dfe3ec877e8faf1f643eb47af8fb21eba3b6c7d90ed9071e42581c6900b212c402480d909620323e5c84b10651dae425876a8efb212c3be400b8f96002a3c9c7cb0f251d863e587608ebb1f2c3ae474f907e1d3a41ec83f107920ae41f882a8ebf20fc3af486d90de21b2405c86f10151fd643787f48f5721bc3d547a390de1e8a40cc8831031207e441881e8fe7220c3f94865911a222a417c88d105d205e44688169007223440147c3911a1f0a3d0c88d0f41214e44c88528ea722643a9482d913220b240dc8991035201e44c88068f8322643e046ad90ca1ab243cc86510f120ee432883a9053219441447bd90ca1ef241cc87f10711fee43f87fa904f221c41347bb910e1eea427c885109d1d16442874490232214408470b91361c2a42bc89f0e15215644e870a90a7225c38546ad91021ab22cdc8530b352146428859a909f213c2cd478790ae166a3c2c8550b35071e3c281c68f071e0c0e3477f8f0e071a3a9c77f038d002e3a9800a8e9f1d3c00547498e92002a3a2c74500154a1622e841ca507012c3f3430b868e0c2a186c347061914962b4852489a315ac26844d58ad6135226cc56b09b1134e2b584d289af15ac26b44618ada1182232c56d08c910061b68400880b0db420243ff86da0ffa245c36f091515f62b3857c8af3159c2bc457b8ace15ea93bc1ff24ed216e1b8885a9fe307c47f8439586e20e522c7c56f0b1d476e1b891daa4d707fc935526986ee)) (q (ReplayFast.packedGroup 6 0x25411d4cbd9a9a09046af4823904632f2667c21d196d32f665e8cc7843a333a65ed48b198e087465e4cc79a9a0874663548b87ea1c72a44d47706a20d4c2ec85df0436017465c471d8e3a0d3c393835106a652142d386150436005c1195487843a32e2a42c34f06a6090411a8cb3843a32ca411c82328f351dc6f153178b4e086a32ec03307a21e443f1886f0866109432e48239b8e381c1e8882310dd381e01885df07a201541a9834d0fca1f743ae874b00f217d406e865b04fd208e01888231c4a10cc212865d23ea0abc15682411a1235140cf8cd68cbb177c1e880550f121e443c587470eb61d2c425807b00f217d40f380c50cba4c5a6b0d1f5047e0abc1568d011a4a067c6de482390463534703842728a234026a6c34f06a6184c050823a904710cc2128823012a02846754823869e0d4c11945ff904621521d3cd3328ee0d3c1a88353074e16742dd859f0b4217542e9821b009e005c00c805d047651e4a4285ff1c8e09046b145ff869e0d441518353047617fc6a082411af917fe6f18e1d06d619d41e2834f06a608ec2ef94870e8e213c2ff884b1ac2117c2fe841b1a99521e3c48031056247d22ffc5df06d617faa42cd33074e0d4c1a8859d043600341c8547ba83e227a2ffc747109e212c30085ff08be106c7035479999e331e1208cb2995f4c842fa43a79a660e9ca3c8cc70e4651dc0ee84f309de0d441a987e7001a00440258045043632bc65c85a924c2331426584a318c1331ea3c8d33198e0e3c1f38cbe998f087466354799a6651dc39381e106a20d4c23994790fce0034007821b0b4e106aa3ccd3328ee5214264806d069e0d441a987e7001a003c008802b0096012410d85a70b52176411d82a324c251e4a3d808d06da378c02a8d191c3a38346a88d750202002c2e186010cf21e1aa42d483074e0e3c28a8351069a302c5e88acf05f63632a41c7150e461b321d3c3a71a6552063a687eca8ff170c991d32323e951f62b680c9038d35e61198d408eaf08d46a043a7a8ee0d3c39381e106a20d4c3f3838f001a003c008802b00960114024821b0b4e16a42ec823b074e11cc20d43a7869e0d44151947928f60db40468d19197e378c1e28055069e0d4415187570e8e1d141d3810101fe13249308d788eaf1d5c0558078a8f708fc6a6547999fa334c6738cd919d632ac66b836b055e03fc02a808f23ea1d3c3c8547786a20d4ca3ac5ed00d2086aa21c03b05720554a2154738b4e005c10d54718c0e482aa37c3e3072951b69798388a8d71e4c102546982ba01ea1d0c5df0741519e26d946580be0f02a31c08f0c021012a30c4bb0d35517e2ea91daa8bb1e3c43c8696a8b7113c3f35459869e0d44a2bc1150d160a8a1c9c0450725515602487e6a8a7113c1c95451869e0d4ca22544f869e0d4c988544d825221ec34d544b8d020a72a24c67f0d49511e1a7834d0685511604a8232a88704a48e991f4a883174c225838ea87f0f442ef943d80aa0e9aa1dc5d5072950e601d812923a60812a1bc3c9286b177c92a54338cd650c61a9834d04fd50be26d9262a85b19e40818488a857010ca14c10b02652a1e54385431519509e2ea942587ce0e525a5cb4b14fa0bec5b15423808617541f391b4a8431a6ca0fc8790f1d507633a869aa83719fc93454198c8a1982a0bc335110150561a386d510a5504e39a941183da4b52248c49109e11a163448684a81f1b5437b540d9efa0b0c866540b8c8a198a994c0c92651502609c84d6a71b07bc062938d0b01501e05b81f3035950161e99254a80700c42e682bb280301ec3ac8204a7ff06143708536a6ff1cbc9bf532583d601d499253fd8196033401453fb8e76161a9fcd2a106bd4fde36a830a910707ec44153f58e5e150c2bf53f387ee453a9f8c1f923a14fbe39b880f100e1f5c42091ff02ba16029f6c73727d14fae0f7934ca7d307bc2c053e78d5604fc17147c58f6e1f129f2c5cf070d48ce8d48029051a0bc28fec6430cc132a604a81ff23f931c69198ca90c5231c29f1c6250df14f860a484f0a5f307ac97c53df8da6493a0bac175034d4f76089810f03c54f6e3138af6a7b304dc09c8bd097ef1b543698bf6a7af05e419f81a6a7ab07a419a873105fa0d6a9e9c7310da6152498453d1869e05e40f153cf8aba16329acc0d70c9a4d629e6c1790645103e0bd840f0a714f2e03a933ca7931534281926ca78f083c1385363846e193c9b153c58cae036423953c382ee4abe06992ae85c304fc17053c186524efe11192cca77b02cc2068454a77706548dc53b9809604ca9dbc30d276b4ec48d0529f83e2088c19486d702e64a7c9d9c30d27631f0c3e753af812a4eaa9d6d36f07094eae3048236a75307c494f53a78f820c323cfc223065209443cf87a3242e1f4c12c86fd23414e963e6835ea7471b5c9b9533190a64cc29d0d1ab01cd4d2639981ef26914e7e3c180e6829f07bc2b380e90ec61da43a98847029e16029c9d39302fe0a6a9cec05304194e6e03a8166a72747dc9c9829ca733184411c53978da61bda9cac7170d721afc9318536a7271a2429b53918086022a9c7c14105d94e36231938b9016211a9c4c28323f54e062a681eb27014e1e084829aa70b052427753838a9a4a8a9c0c50326ff15f492286f48387088c0e1524f8e5e493a9bec37706ea14d29b9c2232486) (q (ReplayFast.packedGroup 6 0xf940454b47a8a2342425f81a51ab51dc6a288d511aea1dc45a38d270ee20e9c5d982db1b41349e2e7803f040a19d4a104d258b9e00fc9794b4785620abc6934771968e1dc468583a717660b6c68647718b9e00fc1d38d25055e03fc5d982db034a04ac6cb877108461f841c44bb3869e0d441a98bb304462c22692c5cf007e0d3c1a68343054a06946bd842328d92d1e6fd8241168e34946be80ff055e173c01f8d8c9aaf040c33c848a860f0c1c6d64d478ba21a92183c1cf03ae069c0948307047a51446a34d4d82ae01ea183c2cd060d2d1e2e884490e3b181c31c4307869e1c745a38d0b055a2d6c1838d4c968f0d3c1a682bf16b60ca45b4471d9aea0e9c1a78351069a0ab411e8d4d095a130c38e82db168d1c7638e824b1b391c7638e8d631aae366e2e894489a9b51446844b49885e21fa5a3cb4706522d2267ec2090b2e0a1a662c7450edd32fe43a8696913b05541eb8ff682530a0409485cf0b9a17246718d9b1bb6375c163871d1c8904a6a2c834f06a232fc44e8dc7007e33f46628cf519a604042568da51a0a1a041518cdd1a9a004400c82050f221dcc3f18129070e05541e2808b195536966e3889d197e33f46628cd328b233d401f8da4998b33146914db38022364e00f80ba998b516466284ad1c19331601f94591b660b0c10287910ee61f8c8ef838708420f148ec812d1b2605546628df38082022c6f8c017017536ce01f8df11a9a363610287910ee604aa6a6c34f06a20a9415c829d0d02368267ec89d1a320e9c6c680dd1b8e00fc65f9459057208143c8875b1a9a33f46d984ad01ea33126d9c3a7007e037415c82050f221d6c6a687731b6537c607e94729b670ae401f80f528b2475c6624da5858608146b0c673095e50826a6c05302aa01da44ec34f06a237cc9c385af058a22746718da51a9a08f46a3489d86a20d3c9c382a5007e2274a35887c913b00fc1a8834f270e0b141528df30b4216bc336919928b2358467a8d0519c212ac44e82051a021e443f18389084218e26afc5a11abd35361a783531a9935861a8834f270e0b141528df30b4216bc336919928b235846f884ab097a1a5c6d98e330dd638dc22886389be3358471d84a50342390a6b0c69b1c553526029807a997f51641a783511b8e00fc65f91991be64e1c33682a523ea1e3c43c8e0d1c5612ac34d4cbf997e3462699c3a7040e331e036821e997f371c65f8cc6999f19cc34d4cc7807e47d4a2c8e0d0f221dcc08084ad025532fe1a78351054a0b0c14e86811c5532e622494708e3b0d3c1a986091a99197628e8404874f34cc1d3803f00621c7466743a79a66391c65c865d1c3a170c1d384211c4a35d46a88df1047e0a9467791f5089e08743c88dc7197e1f8c1eb8384997334cc1208e471aa119766998e470cba33bc659c23f1aa1197632e8d331c8e0e9c2278e250482354238ec3a71a6632cca48844f08861c746634cb39a66391c11f8cb28cbb34cc10e948f1b8e34cc70e85c3074e1084a3b8cb9070a32fc3f287931a66391ca478e1d0b8651dc70391f51a9219741208d60a92334cc10e8caaa91f34cc10e8031197d52360ac8128a8671c9c38a9432a917177c2fa54898cfe4982a43c019001a0b2c0995485840a4bc41c254798cfe16e2a39c101069e0d44a2c82a30d0238eaa23c2bb040950060198387245601e29a5c7dd0e96495265cc3c907ae32e298bc5a70c71391e1a7835106a6375611a9473046518763ad8d10874f0e9c30e8d798b86173c6ea461d9c3a34cc1d3861d0cba51dc38a83510e460d4c36385d11af237049a58e4707a2169c65b805d043535e601f82050eae1e2c3a58d7907ae4c5c2fd4d79a8ee0d441a99489197217cc02e865b1af1202e40588209c8f51dc6e085df1c8e18c43c5865b0e9617ca9a5cd3328ee0e9c6e085df1c8e1e2c3a585f5262f196c31b4e4786a20d4c1028031196e18e402e93169c8b351c11e8da49bef040c3a24d718b3a35c26f9c34f06a237a608482a29aff50643d288849af3086c6b8c5a70c6135ae30392109abf16bc31c4d418a52124a688c05500f5334638a87230d8d332e01d815528011976152865d055a0a9ca238d7e997b003400c81328cbb37c41a7834d289e350411e83431ad5187632e861d054a37c415882bb1acd1876a3b861d1b8237542ef821d196e0f440189322996b4c842f9461d8c3a51e43ab8cbc8c3b197470e836928ee1d5c6b88df3007e51646f48673095608143c487910f1e1f8c43c888b10fe1a74a44861d109d208e9a582048eaf00fc102878b0e9650da32ed477069e0d444118e1d19961d5c1528cb51a22006402e82a30d02376c6fb8cd11c8e00cc32e82049a231d5c1528cb51abe0d3c1a88353043616a4151810928b20a94a3b94851af237a47228d10a90b38dc6928e45807e47d4256934a9af30d441a9821b0b4e0a9401f91f50cba521265ad4771ade35c46be803f196a47d23abc34f06a637c46be8d790b4e09043ab4cb58cba087465a4d79869e0d441a9821b002e09046bc4df1869e0d441a9829d053616a400c821a9b370d3c1a88ddb289635ba6afc34f06a2376c6eb8d6f04961a0414e82c71b49332ea3b8ccb1b820f446674ccba8ee0f241eb94869047208c6ea8cbd9c8a087466594771be20f2c01f8cbd1c0a109443787e50f2608141538d9a9a9b) (ReplayFast.packedGroup 6 0xfc4114d81812a08da6b6d22d1b2a0ad40cf8db499b7336c6568d1d1aaa52d402382a50266067c0848d699ad20a9c15a8d6c9ad336041568d6899b732b468e8d550096528466d4d838eba1fc266dc2a519be04cc153810919b532e625284231b0532b671085c31a3a48b46aa8571296600fc656820519721e443f18385070e10847228e35094a386aa59cd1d1aaa52dca598ce4a96f52846e54e359c6a108c70054b5995a3392a59cd1d1aaa528467954538ba60124a2954b18ae215d404b841ea95f01248da54058ae215d4221922087034d2c1c051eb83de47aa1adc2fd02c61df41ad4d5d87a650149b683849a7b15cc2ba85e10bbe34f26aacd5d292a08fc6aa54ad8ba251426fac3d710dd34f66fa92751a79357668e8d5d0492068c6d8548f8bc217d2a0bc1a31b7d4bb630482389c830f1428c4d1383e21cdc1af92011fe11e0e3c180e889071d14241884e9a0f15cc2ba85e10bbe341c93a8d129abb35746f0c7130e421b1a698c5730aea17842ef8d3124ea37826fcd22d1c2137b62b98575282d371606281ef1b874bb40744d2f8ae615d42f085df1a5e49d46e14d3b8ae615d469d92751bd934fe2b985751a7e49d46fc4d9382120a826aec0a51a3a523c6c98455049a08fc7208d5d0ba235f26c9cdc51c7a1c6ca5694af1c2212946c954af885638f438d856f0ae2373c28e8d9318da153463754ad814a1152a55c6090c65380e94486609b8b38f40528e011c06371421884a508aa15bc2b88c6318ca150c634548fa95637fc70d8e3d1c22523c24e8e16a91f14742b78571192615cc6458e1709fa523aa55c0a503a2509c2ea81df03b21c840d682cb047e1a946aa85a90d02087c178948704be086a6abc51d1aad52a6340810905920a8243dc67310f64762a2dc0490ba6516aa53c56f0ae60f9c28c54a5a4f615f2a51c05f2469527e2b98575293d4c5e2ce9316a943113c93e549f80be0f8c1de549d8896526e2e99282a933109c1c4549780221252a4ac5710aea524e0508613083d524634082a0a91f15bc2b88aed09ea2b7aa39c5710aea106420b800f0b3e1f9aa38c8650de551b698386f2a8d70c3c1a14ced8ae615c4676546188620e22a2cc109026521ee43d869ca5ab07bc06292d4a8a31a04352532781924c9aa0bc3e51c854f862b985710a8615346454ca18ae615c4648853f194149369268124a73b142c9c3c8270fb94a5639a864303da4a541af53098e664a049448662a5e70cdc7195295a52a1f4a95cc1f10e6e1b4c2a18335282e4c1c37a4cff8216126a656ccad19fd48b62b9857119f538f633f926699f7042c24a4ced86ee48b2656cced195933a61618204995b32b401f85c1070a1f743a58e3c99ab33a493a8cd499db108495b8ced1c8a33ea95bc5710aea475e30384169c8b15bc2b88562995b15cc2ba83c507ae0f246568ce91c87017c1de4e3d8b8215cc2ba943719d249d466a85e10bee0f141eb83bd00be32b2676c423086233b271dc6330c0e115237cc72f0df138de3708185064538ce39886d3261138ae03492b89c0f1ce43664dfba6da17d26edd3dd24c1375e0e492b69ba71cec9584dd18b7e51826e6c05704151976046842b0cb9370611f8e789b5b16642454da5861e495a6d0c7390d8a367638f866a9b2711dc29e8d929b2f145c2c74d938a6614742158c629b0714746314d7d8c1218e26bdc25f275535d6303841a9a4f184c20e4d058092012c2ea85d31a0a349c6ba84af1e8135d669384af19e935be69987390e51358e0bd85629ab7158c6a8c17b0a7534ce35985189a0b3414693cd0f1d91348e2f080530415343e1268fac9a1b0c3c1504d0b85623dc2682c02b1a0a33e2684c24d1d650e962ef83d100aa0e92682c5bb0ce60b0ca10820499fb17849ce4cf999ea3d0267bc5df07a217da67ac24d22ed1d268d9874899d710cc1c24ce78d7e4f82671c3bb0786017c1f94cdd806e00c47284cd9a4be0e2266bc205041a334e8d9878a996f19fc5a3c52924d11dc62e78307807e0812113c0b70c6d04a60948307044e35bc6718d0f00760abc07f87711ba22d1c65b87891af2081265bc3a703c20d4c1a691b10f620a1c2cb866d0cf208346e6804f00a6015c65b8dc1008203d41f284db04fe124c93083bd24fe364a664c5cd0cea08141438cab8f621e225d9cbb30f1208142c98591050e1e5c1044bb3a3621ec467e4b47825235bc1d382db1b051dc667181291ade1dc468784b5034a374a3b8cd0f074e0d446c182db1765089e1838129074e0d4401f85cf0ee2336466982af01fe089c66b8cdd05b608143c491b10f620a1c2cb866d0cf2083467a804f00a6015c6558ce7168e33dc25c8bb382b22a525a3c34f06a60f9426d83c124c2169c00f823a844f089c66e83a705b62eca142c7530f99089e07f82af0b9e00fc25684bf0972130c67a8cf919ee341433f8cdd074e0b6c102878923621ec48e08287050a16642cb8209041a089c027805300ae32ac67383e509b60ef4249845f0a3614a42038cea8ee31dc45a38d0b097e06946bd4b478ee22d1c6648d09097e348a684c771168e33240d28e3e999333241d385e10b9e00fc68682db054e08143c491b10f620824106800704460a12664c5cf007e0abc25f84b9040a1e248d881a51c7a0e9c2f08d971a660b6c664820d0082013c02b8def01ea)))) (q (q (ReplayFast.packedGroup 6 0x24c04b8e2f29ee11baa8dc18502fa1262a8cc85923623732a8bc14905e5545628986ccaa27006404555119d6645cc1e89140a0830f2c82051498a0e4fa275ecebd22620f2c8a440e3a356038a6e6c5e31b99543e0e584eeaa1b40d481f83cb1ce953d61e7913ea2b345647a88427226106d608894f482d30c3c169416582d206d40b2550b98062f2c17d8ac69a1b0b1c6864e87a1c23a1c1eb90aea5d307a49745509889a0e42a83c33d1b195416022808aaa07016c278550198ce189463454ff8c4a304aa7ec6250c4e30eaa7dc185064953e6915807ea9ef019c27183c0a9eb0c4415054f3861e363297cc50725f11fbe3cc87ef23e553c62168462a9d307c4a7454d9801e5362a77c7110e3e1a8c363527ba4f61602a76c39b09ad53ae084829ea21b0f441eb910ca9d31cdc98e87d8a9cf470c03c54e5841e0bcaa71d22b10dd53860bc8320a9bf111c90854dd812a02eaa6dccc50255536600b808aa9af010405d54d583e6069aa69c05f077d0a2633a80ff051137ee6fd8384a9a3027411b4d5d8b8235726edce3d1bb54bbe0f392eea50b182c94242978b6a0a5a9f7c5bf0d354dbe0f6936e904717044114cc9856233229efc54327bd4f8e0f493eea64b141c9924d7f8c8a35fa665c2b919954f2e39693e2a7031cbc9c052d783ce4f2a946c33125194a3e0fb928e9fef07b496b4e459fee39126d6c1ef1b59366601d8d98a93317443195461807252629f0c03928c132869f08ca0a8fb0d2ca3e548d83da4c5294ec1ef253933762e794d0828b0514a4646b7807e3372248c6b709214f3e0fb93ce881f157c20752b38abe4aca446c3691119222e1b4888a8fb31cdc3ec54d1807e0e12a67c5df0bc23fe2a66c20103fe532e1a194c982f20c926fac5c11be921ee257887aa98f0f5425c8386a98b14a420e54c3881a034c23754c1808617541f191b4a97f170418353858d7e4e12a5ec55d262552ee0bd8536891b1b6424654b980ce0ef2a5bc1d3039606a2246c17b091a157c29b54b58c16107aa59c5e5077d528e03181e2a91b08541794461818a1182a11d4231896140c56454238a02141c572536f86ae48644425323826606a296cc1f3019a078a74ace9525b23fdc1e89118a5b3391474b4e95a5b2391474a52d99fee4422926d143079245d291acd091ca948b607f8cda9a17342c15782c3210d342e6858fae9fef0f5c1e5913e9c8b3ac41e48e9e9c631a141504e2f8aea033c0f148f583d2058a479c8f311ea16e2705c643018a1f543e9876b101a21b496c80e89bd7193c2dc4db98ab610249ba858d0392073429c87190f3536b606193a12501226e39b889a9b53189439686609b3f031432184648b1707ec3a1858a9b1b025411c4d8783e602dc9174d6583ea0d9243dc03b058621ea698ce0b292a3592656c5d528a91d5e3ab8cac9a5f0c9c0d34cdf820250e266dc03b1b191d5e3ab8dcb1a5e337c1e88cdb1a6234b46c84cdb9a5e337c1e88cdb1c5234746aa8cf30496067c6d84cdfa84e330a3abccdf0eae350c69783c90b8234c401e83870fca1e4c6cc4d439aaa33ca66fc7571a5e0f242e0889d007e337c6aa8d31070e1f743a5824d047e17d46cf8d430cb636162e894aa8eaf34bc1e485c11b0a1d5c698803d070e1f943c98d871b330ae41024d879b0a35b671e8d948eaf170468e8d6d0ead36166978d850792170444e803f26de0e1a6c2cd2f1a62129468e8d3f0342366415a819f1b7134fe2e087568cbb14746d6865c9a6334c46f08d3f0572361471e84ad1b2934fe2e18d2f0eae34c46e54d3d87da1462698cd310b42499c2ea8e11095e38ba698cd31284a385c25d84a31c2238f47174d319a5e34c48ed8cc30232392c1e885c3225e170c44e8121264534c669e8d311c3534f671e8e1b1a7713047174d39874a1fbc3c84d37896a12a47184d3189523842697c5750ae634dc93a8de69a5b170c15c9443000e332a674ccaf0409335601d8ce899770404251948c996312bc34d489d8bb217842ef8cb11976528c44e8cd51a5922762f085df113a0ae46964cb1996234ae2798cac99db006414f4cb18bbe178444e81df0ae61c842ba8d2d19da34fc6588d1d054e335493a82f3233234aa658c5df0bc234b40aa85df0bc233b469f8d3b196234bc1eb80330b2238f469884ad0202341e9268386996322742ef85e10bb232c469682b919ab22742ef85e11aaa347466a82b5033e36a2676c2bb113932c62b9857507c20eea431c7df0c57218c3154823807e0f4c411489d913a32b639087130d9922762f085df1a5a16442b78573196233b46838cbb195a34c428c8d87020212b444e4d318ae615d469c92751bd532b66568d1c9a0f32c467685df1bda37ac6568d071a6200ec2c8856f0ae6529c6978d3d0f221f8c72083869a7b00ec2c882049a63177c2f084ad095e34bca138d3e996317842ef8d2d195a341c65885df1bcd32c62f085910bb215cc2b8857524ea0eec91a8ded1a5632c41e283e1003203fc0aa8d2f1fee12b424a8d38997715cc2ba8cbb24ea32c2656c5e10bbe04646aa8cd50ade15cc6f08519078a32b469e8d31007e00c469783e1284632ea698c3c50bbe164410287910fc634c46c3cd2f07c2379a698c5910ae215d41c28421084a48846984d2d8ae615d46c392751a5933562b9857519a938d602381329b6b) (ReplayFast.packedGroup 6 0x567cb2ac5e90e51594e22c84552ca3174c8da564f83fa09c2b26d1c924ae09c2b25c1ed1cb1592603183bcac8f4de493456458ac24d3c441827eac8707b48d0564183da1cd470591a08f4b191433087a504b558fe9fc80e6ac4f589c7d5512b807608148e98122a24744ac2549122ac7b0dd41b885b10b4618cc229562bac5611b2b1dc67f09253f267e49132ac7315849fd5637ac6e2d8c19b8b80ac6f0ccc19c8c04ac6b190c72c5633818a504ab18c6d50f8558be2ce85a70c6558b61dd962b8782018c3cd4cd785fa0bec66b562980960e4220bc60f082d4ede30286328f870ca411187350c8a1f0c12c81b7037a4eda3e1c7a7242e1f0c3e6830d03664a92969d327265220343d647578eae388266fc73b23a10d6639a92d306b104b62e784ad19bd049e0968003024d589e7c783c91f39531e01794c690f7173443d428f8d720a3aab8c6b52ae14b8e32392e2ac4b00c48fa557b8e7655eaa70c6db29c1545e35f95168923050c248440f8dba103a241c36f09054cd61a99334aa07017ca81527983d649e2b11cf03047e408ab08d2cf2c2208fc79f4ee3849a090477149ed93ca27b423c89de9dc3092c7704e5b9cb63d42770c24d04823b82b10d62122120f3488c562187a60f1c89f54b380be52cab0fcf39229a109c88a561d9e7208fc824561b87564e12a93d5271931586692b845490b7011442d47df90721f7ab0bc4231e69521611f902ca303173c01f94849e3b12bc78e4fc9a30212b47e45615847a09247715609825600240565213a4265822b09d15f22720f447555611a59e413aa96c1f9245d380e3998e032a59549ea938ae32c1f13d457455278a06549a945c73325161982439c8732be54b3e12092ceac1b170c1e8805523e1582e784823f2051415e1269056ac13414c11f8f4aac0f10fcacd4e5990e64a92729ce5307923962439c8732ba93dfe788823f205d393611e8e4c9ef73dec7c384ab1efd58162e185c90b9e44c286ad605098612b486a5605a16212bc85354f98ce61a72626cc4d09f22b129b4d0a51d020f5c86452cba6d239d282bc2411c99396e11f90569b83370472d521384824b2a135c26b2b3147c601891f10409119e233921290df21bc01994f8ac0708f487f55bf82aa3d82345c68b2b7d58062e48204abff170c665502184824082afec2231082485c99353c18c4e57523e3d3c104461f1c3d593269e27093478955fbabf2093478755f99e7e43dc121904eabef11e48b055f5a7ba12527d9c223264d3e567d984ab1f2957ce39a835ea5134a2432f55f183d20582af7d31d23fd57b61118256abd70f2c79755e983fa087aaf3c733252157960f895e38e6e160490093a8abc3114407d55df8bc251faaeec40908dd576e43992a4abb3072c0ed80faabaf12dc41155d58e6a19821f5c37306e20faa392c71902fa1c9419255d3887657464018842ab9f109c85d55cd8a9e15fa263c477098d572e02b820cab93188ca0755c78aba4af2ae2c2bf1f5d570e0f88580ab83219437855bf822a1262aded11d22860f2c75a559185165644190550faa1e4742addc041011556e60fb91d0ab433ab4ad090c484bb032412e55b78792522aadad0b721b20f2485447258e4e1c94086951eab6717941e155b1884e3e62ad7c681053d56b6067846eab57172466555a99d5a44ec1e89166ab4f05149194b7b97022df42a18b7aab4b3ab488a83cb2275568e756911507ae459aad0c1551f4d567e2f283ba80d7006c00b800d042a46a4035559d9f3e3eb42128f8e979304e409b8bc8852f051414b5563aada558a8b2d14d222a456c65c9164aafb16acabe55938e4e1c6439287112b25566e305841a8127024c04881e2a3cb1c9c392958b2ab64792accc60d046d565e14182e0ab2b02740f15593a4ca086aac8c1d305e1563e0ff8201132a53ec4b553818daa0cc49c0558d826a0bd2ac5c60d046956261fb9152ab0f18943138b8cab0b0f9c22954e1867e0a4ca70558399c60fa2a52c72f29490f6e1ed84ad09a556061cd858127164b8aabfc5a90b5e1962a68c31f29a20c82abec5b10cb155ee28b93f0a94b07ac28181210a9a5292abcc6030c65202e4059292aaef05e419f828b064155d60fe820105dd37ae3298deaa4f349e40b055738ac24ac2147c20f051d55c61079516851f0a3c177556f8e221c7c35086c6aadb0ddc1b984e8aad708041bb868b0b7155a6388871f2acf14543665565901a4a4aab1c63b09dd558623c9138aabf003410d555d82f61262a9dc4ef2a7613a2aadc099046d5566930853aaaaf459c88a83c922753f2e3498fca8f031f0c3c055558daa0c22aa9d0c921660f2485255518202336a94dc73703d2153c94d93d4aa9f05ec2af8538aa9b0c3c11a554b803e006406d5549851647829b4d04d07ae40d237cd3690df1551e09f84d49b07360c03c554586760a8c16955439caa3cf41eb8f1aaa831c4438f86c6aa7f1fbc6e6553d88f213528f7d1ef02cd0f7e1bd83deaa77050c24c5323803e05dc9915539a07e0f2481a524da49a4472a9bc5390a6605fc9305535866653a2a99c73725361f62a98c77d11e954be3998580aa5b1ccc2bc552ba4ea0fb2171c7b705c54c1e4409307272d54a62ef947eaa4f13f46475525807e0e22a91c05529ce522aa90d1b902954be639b92f8aa3f04440f1551d819e)) (q (ReplayFast.packedGroup 6 0x40c6bc09105048240c2bc0c23d049641529bec17b26f95dfe38c8474aefb1934236577ba69e58f2bbac37306ee04dc09c9774a38f03648e357798a86226abbbc28b1e495dd64ad8ce713a15dce13b8236aee34bd4b1481a8aedf188c945576d82d20b5abb5d0cd056a43e2184c6d506115cf639485312e795da6222879aaecf1a8c36546bf85e617a435f9464aecb44548b584c31f4d5d8e7d784ad22c55d86195940eaebf17a43599464aebb1934a59575b83f2337a8f7c2fb23dd51e61b983b128f213b2bacc6030c0a1ca27dfcfbf05623dcababc70d0d195d5687990e708623c3a96dc1a127f547be355813923de4b6a5e0c73b2b712d4e5a98bc105f60be45b84ca38a06328aba9c2b9097236d2ba8c14309d95d3e33f8498ae9b1c7c38886cc882b034c20a574b8e7a5c4a5e0ca8b05ee2ae25a9cb5315360bf45e057498bd21acc1e15705ae0a3cf2276c6b309d935ae2248d6aae8f00f41c25745819e032c20d55b38b8217846fd514da29a109c79c4ab195462ac220ac4150f3536d62e78db4a7171934ad94d05872234141c75389818a13ec949938b2cc94d2e39d851327e137d61eb934b1be91f161d596d4865f0cbc14193890f8a0b82a34c05328d15d0e2f691e104355d06307852f08395cfe0508613046d5cf63418498ae7714bc20b57398baa1a9230ec61d0f215cde33f97358a521262b99d2a101c95cc62cf85af0d494cf617d933cae5f0f141c7572d96c20ca45b9572b81fa1262b94c4bd27c14bde3ea880d0c86031497b80c50faa1f4c3b5886d01ce47f4052861708b1416e141905aa65715cc99557278a9e493ab92c68505455136339810128995c8e8dc813286230c44151569380865a4ab90c3e32875039607281b701d54dde0e98320905f07b406293771b3d149e2bf882f0a4d5c6628b9230ab931cb4ae44aa395465c62b8fc59d0b521a92b8ec33925452a8e572873d03ea0d9419e8aa304e64a34539571b814a4d22944d28925015c6613d8ae2ae2f1cf46b257158e664d12b59c4492d65565611980992b295c4e35a86ccae23141c2c0570f8e664cbcb32570d8a56124ab85cf85095a42ba7bdd0d51ef55c26329946491db0f9c9b348eb91da23ac014570782ca4d960f49364ad1b040cb465705a23210cc8b957038c0e1072b80caad17760be45b25521aa42078ab7fc5b30b4a18e2ae7cf032b9e4292b7ec4552cb21172b7dd0a9219e12b47c056f98c4e18a464e564f8b62168c318551f83fe593a81dc3510282547c792c6b505e10a3614682ec9dc74cfc0d3477d9dc640ec11f8f248e931d2410541638efa058ab7bc0f52b755bd60f481ed14210a1e2f082db0bee21648d887b1041a001c14356758e621894b3a83588df31cbc37c56f3820212bc245c673091548162e99204a403599490095f2912f151c44b44e98d6613a2b78c2c723c1060e2ae93fa82ff060c0bf56a780825a9a44ac8950de51f7e3ef8554addf1b64b6385388b1307e42c456ed87c25b82b75c5d10c615ba633e867f29755b9e3f3920cadcb06143708320912b22543eb91a0a36f1acc28a91b6ad930fa4b6483f0adc7174433556e18baa0e3ab6fc653076a11cab63c3750ba25b1ab36c7110e1e59b20bfc17f00515b760ea84690a7513ae27584e903b61c7c239522f83e648bab6dc46d08de1c7c0ed84f0a6e311b4237871926e15b6605b8454a5bf061496f46d98db21b742dc56d78c9a1e6ab6ac0cf08e55b4e02591b4ada309ec60e56cf89b614a4a6285af09255b3602f95baad9720ec2aa56c9808a1f9ab63c6070b715b1601c969d0fee0e12b61c6670e51519e1f294668c0315b42b4808f0c02101ab60c56d0ad215ac2b38c9f07563202b4ac3ff2d2a154ab5fc64d2d7b1ce433556bb8d661b12b5cc09723d15ade2b485670abe158462956b587ca4e42b59c097008e02eab58c4492d5f025c05d56ad85865892b4ec56d0ad25a722a9c5690ace154ab55c5690ad619cc24256a981e638bab53c09700515a9600c926090ff15a42b584ab0ce65a9443f45538dd2154ab52d25f09095a8e2b5856702ae128c285969910222092b50c8290fd95a7e04880970f350ffe2b685690bfa0ffa1d0c56d0ad60e82b4ec08d08015a6e92f96998ad215ac0808486ad2f1004b4ad1c1106d5a4e0858028ad231cfc8df43a380aa0e8ab47c04b0ba611043f3568d8cf20a1ab45c3d90bf55a262fe8404a6b754bc9ad84d6a413193490493aaaa6707c4a99518d86a21ad43944d278142349a820c0692d1140e635986c6a067004c01080ba9e93463410d4f2d87ae4102738d03320720f447384f1f9e3e3cb41e48f48ad1317b41df5399862e4e62341c6870d061ca2b43c67d0cf61ca2b42c6d30a8e1bc2b41c1ed2d030cdc8d053b1825e04c49394309a7620c22b3fc1ed06524682937c0c924dd59e639b9678acfb1f5442493e8acf71cd4b3cc1f12bdd59de35886af0b714b5e0f682fb26ca4b5ab3ac7030de534ce69986c6ace718246c656718e7a59a29fcc1ed27f159be359966d875646dc0ed8472a7f34fe4074566b8fa247fab26c27f01b2195cb265669868235929cdc1e72735599e3be95f2accb1ccc9f4566387564f12b30c4e700ce0f0203fc6b309dd01f603f800100f9597e19f93ccacbb1cec28b8586acb704c405c81aeacb3181c20f56578776) (q (ReplayFast.packedGroup 6 0x15ee15782a5004e0054099857a933f0dc41ba83772152433c85e90d72336267a2bdc37106ea0ddc7c98fa11f623eec28e84a50af532ae01380151d09267e2118cd91aad0c1e153899f07d632ac7f9821d060d3fce655899f1fe61e243b84ff386e60ddc8d887b113265a348a24cab87d60b6c10e8ff3201d0c1e1bb900b0b9e5a346558306933f0fac1b88ffb05b6267a7fdc37106ee447c1b9910b07d65a343d991b31326267a177c6b505dd3efe16d8fbf2d193fce1b883731fe634fc7fd4fbf8f6646cc4c94f8b82f20c727b9d2bb2cc93ade080912a93ab002c40084068af74df44ea40e383de038c2bd4e8582663e2a4d1c8891271267e10e8ff287d70dc41b995a506e6267c15283eb1d5a44ec2e791810842008c00a837500aa47c406e89a29cff0a2c17782ed0e2e4dda4d1c0bb22990fae1b8899f21520ddc1b8911f06ea44441f580230b62268c1b38579121e09ec13c8237136622f481b82232f2225bc28e833b248e43a44d882431b59268e1f58e7f05f6268c4aa4e7f87d623a24d1c5a30b620dc435a8e07136e18cc4d986252251267e1f58935134639fc1b8899f215139fe1f583670af209ec13c8e7f1179380e35a8e0693470fac49a89a304ee09ec13e890f0af222f41998e851c06191cbca89a89d0b09ec2bc827d117a07b44cf83569c07030c2bc87d50f9a1dac90b8259047e52324d1c3eb126a26cc4d1978106ce09d44d48333117a267cb198643049a0d624d1c3eb1366268c1b983771c06339c4d689350b9e243c3228e7f117a09e42bc88e906661cd40f4813905fa0d5c1ad87cd0242485ca00805300a2096a73fc3eb121e26cc06e827f11d2079cb8792311361380e2da8027002a0a7c701813306ee42247b984ad1355380e2da8027053e24d42d182af1c061a947df4e0392aa24d41419791055a0ac41ba837713ce44048ab91790a3a068c8c249e78b6a168c35249a39d0a0ddc75b83eb126a16d40138373054e39fc14f82a119ce0c144d6979108f226aa4cfc2fd11d1266ea71807a9327178cae5499183de1cdc2c0884d0fae211c3b48841242e264403689932f2a1cdc01185b106e20dcc13b82372c86266c48a89a9133e52324cdc0230b6208dc1b8837327d6266c4cfc2432a19266e4878243264d265e4b48ce713cd264e0f7837306e20fb4036899190665e5413b91a7122926268d389ce921b14f42a1978a91cf09ec2bc48bb84f215e2444c37306ea56b22bcc579134521a60f780e68af315e4473899b0a7a150c955457991ce266c3978367121a21a445d80c303de15fc42387690af202940734869911215e62bc861706e20dd422b8868911315e405b88698c5226222bcc99111ce266c701937d132e150cbcb872f0ace5e0c1b3890d069621a442a885310921f2c444857f0af21bc40d984a10a4921a6473899b1c064df44cb854310d2267c39797830d4e264c2bc884310ca1bc4347956c9c075e5c434899f11ce266c39785672f060d9c486834b0a7a380c378868f26722104429956d8d4e4e8639c86c6a67314f4bc188e713361cbc70186f113220dc41bb8579096e12848894e03932214f4bcb88e713361cbc2b3978306ce24341a588931112212442985790d4e264e27984f52ada264a4c6c1ef130f4e842bf496d8662070a434c8e713360d9c486837306ea0ddc32d96d90a7a261cad6898d10d22624b279589132e4b7c946896c90d3239c4cd96d90a7a0d9c48686450e5e5e0c2af8997132219849458e0310e221a40d987cb10ca4ce2b6cc65b11ce266c9be89970a86261c1b8837522de5b64b27498786ce243432297931175239e47385612ef5239e473847b132e26244c3899f2c9e188cbcc899f0e5a0d9c486837106e60dd490695ad014a4d1c45d5799ac9e26241ba95891319261e4c8898908f6265c0fb898691cf11ec4cb81f711ce26244c89799130f5e544c683f71b2e261abccc8e71322262423d899706e60dd41bb899f2c9e188cac4898d2db657dc4c948e786e20dd42b088e703ce5b6445d578386ea0ddc36a9782af2f0d9c486837306ea18f4323846d13195e561b983752ef94c3e04483ec930f26241b88375261e261a1b3c27506cd5e4e0f7928aaf230dd41bb896f25be26babc7c37306ee04dc09c896319ce278a464c8b319ce2322bc6c8c70a7e5e2e9be88cc9c9f10948a7436784e60d9a726ce4d1c9d5e2632195e6af0b14549c4c6b32ad94aee423876927d54aae9be8996873b093c9f5436784ee0e741b389892f0226344cf864311765e2495588710c4e1982955c0c5101a4aec1fb899708f715749be439d86ce262445d9781131a267c1b8899b0e660e7431392aa873b22ec4c3938913261ccc321801d06e20054359956d0116239c279807525de4e342138e9686cf267cbc0898d11765e14bc6978b13361ccc0f7806d0842190c1b3837106ea0f141f584f30a2a1604948938d1326239c4c888451082211c30b806f00e62064403876910da367c9f58663073a029404685bd0bee37d422d88590a7a1d1408e847b09895e36036978b0a2e0faabc5c98700ea239abc4c72d13455e16bc0898d133e190c45d80c52f0a268abc3c6b30a2655b2bc2d78501d21dac4388da8af0b079c47357818cae5e02bc1c96d0da64b7c4cb578186e60dd406c8474a2f745ec2568fc0a20b0dcc1ba864d08e9) (ReplayFast.packedGroup 6 0x25bc45e890f135a24040f380c30ad61e0e09c8782920b0dcc1b8801d002a22ae0458e949013415c6e047bb8f761e2a0adc15b115601d4487415b803a0054045815b00ea008c13585b1047622dc111837106e63cb4738415b9012081c0a8815b06e60ddc23a8ce704d6442c4e8801d002a022c1f5896f117a26b4061856b1202071c3d6822304a924060b989af08f61462404c01d002a148e045821e8a1f1cf439c827e88eb008c13585b10476007400a808b0b6a009c1b885ab06e60a8c10d84750af2143c40488b7117a22ac111852312020b6c7e783cb1fa124061b8837320320f2c80b480984d611d42bc850f05f2202446cd6711201202613584750af2143c17c801d0b56086c01385b505460054045880900ea20c6b38893490131cf401185b10476148cb348223125d148e73582db1ccd143e00e80230b6208ec00a808b12a2447c48285a30b6225a413d863312ca088c3128e7888eb09ac88582fb12a2447c459890529c620cc1bfc1e913a21d8c3b4884727da258cbc3895f0ad604e43a9817308f62582135d48d05f611d4135837f12c50fee8d5883286ff0ddc1ba92df12c227444ad853f24da0cdc4b4426b84d60df628b8caa84d7523417d84752f0e257c287880904d60ddc1ba92df12c20fec00e85ab04360dc400a837312aa022c4ad84791cd23a8474c80570bc60dfc1be8cd687f75e044ab83fb04ee25921fdc8b313a21cd4321852312c64fa49c688451082211c42683f71032201c3b4886d0fae0fec4ad45239166190c39a856903d20d14bc3895f0272202441780e907361d8c4aa88070ea6243423186a70a46214a404c9d100da447c28b83ea8a1f523417d847506ee0dd496f896104d609d4482850f04fa2592287c88912ae07a44e8850f12c65e1cabd895f12aa04e41cd92931012207c41884d28a1f1cd432392912a5e210442692170fae4c9c12292a488eb523417e850f08ea22bc44488af04ea24e41b9837719ce24ec45781e913a2240446c89430e6e3fcc8c2893491b324e41b9837719ce24ec1ba92df115e1ad4486893507361cec49f837306ea55cc49b83f7226d11d614582ef041e11d241ac68f26fd143e135948d05fa07a441a850f01ba1ad44e8801d002a09dc4a3873511b201b404580e9121a1da44a1884727d12366107821e906b523417e883511b1243639d85170d99236635a894d13a22364805894291b31cec4f386c6906b0a2c23ad77703a6008c2d8930884d7523417e81e905f609acbc08475018a255c287893888eb523417d81e905fa09ac23a8275116520c623c895a8f570cfc0f980b724b111d6a4682fb03d20bf413584750a1f0a2c10782ee88eb523417d81e905fa09ac13a88ae84d7538c13580bd004616c41b983750186031448089152eee0a2c23a426ba9c602f4135850f220a09f445580c91185143ea7180bd004616c41b983750a1e20c445588af11aa45e4bbb828b0f5611d60e984750e324b12418d4e306ee0dd496f8373111227ac3d589151246247c48d957b121e24641cd95608f571cc40de837706ea4b7c064893913863eecbbb828b03a60bbc4de82070a8e11e492d8831106a1eac3eb825723420884193831c84d7008c495894d11b20324bbb828b139e074c13582ee8a1f538c011890d1346251c4939777051603240e982ef139609ae287871904d60c92486c6b5017a27441b98375115622bc486926d01920c9c461977f2b21268ea7181bd06ee0dd496f89d11346247c48d85431fe22104416925b08f224624d1c0c9134619141bb837525be2744bbb828b03a60bbc10388891386150c7f8926d10820c9c90b831d0442095aa71c37306ea241406180c9116656b44ab548d8af24e2639e9338a70f1ad417953778e5e15f299cc33d1ac94c7635a86c6933700cc4cd530f84fa26ca984c33f046e0c7295dc37306ee25e46738950a55702ec90651bbaec249147f85157864e491a4f5d15713d62452894cf1b22523cda8c2c37106e64c3a8bcc6430c8a230cbc088aaa2af190c32389269e433c847a184ab1e9d37d68dd8cf687f707c429f95f32baa4fac0628d9f271a4c2407485df07f60ff42de802d07a201542fb912f1bea21640aa84830989453639783371fe249149cb514586ee3e92894c4ab1e81447e4aa8075116544460f5927a8a1f0dcc1ba850ea2170d1c1a58908a203191432188dd21d35e0447750bd92de01d445b5089867a3e2a81bc1ef2e1d403e0f79238a0171cbcb3e96829ff707c4397931d06b93fce32395809d0b03140618e849f770dcc1bb895719ce26fa464c37306ee23224cbc37306ee04e409b899692370dcc1bb890519ce246a7d8c1c906453e86ae088429f275c544384f818e6e1cc44fb450f819e11d21c1c50f270e0e0a783c73127f13a164e39781124527464e88e851e0e23a427b88f09e0f13e427f89aa9d0b13cc65549d189e64e244e884f30b6a168c2d885ab11e6141465589ac9aaf13cc5e04cd9817a11ba655c37106e60fa2475c027003a008c00a856111d527ae32289ca933f40ac11f8f0a8af71b4c39886f4860f0dc4183857b2152173c01f899e82cb04dc0b297070eee1bec39b881b13d654f44f1457b860e15ec65581a3213132ae12481a11e0d15ee183837706e215ecb7d837121520dccada8db48af70c1c15282ad055e32ac2bd81a31f01))))) (q (q (q (ReplayFast.packedGroup 6 0x16d401385a3002a156c09988e9135626dc352964f134e04843118fca860f07bc98c42458e6a4b5a0b1c24502c603ac4e885a3004616c41b8801506e60dd4aa989b3060e22f413d8579201626c49a786392556269a183c16301d60dcc1b89553261d09160b180eb06e20dccaa989b682c7091407589d10b6a009c0b1830710160a7c82f480b93a203ac1b88373054a059685490b71a7e43620b1d785048a03ac4e88027003a008c1b8837306ee145c0a5816313e6258c47b89db230a234440582772f2a0fb406d806d11561b047bd90d502ca464c9be480b8a2e058c47389f282c7058c405888111cd202e07589d113be59c42bc8d130a9a27ea0b1c5172f0a0914075816312ca27944ef89f311f2251c09f94a513f5058e28b9785048a03ac4e8918504f615e4440896313c623dcb7a89db128604fc405812102c522068c280eb13a2344c29e88812f19230e0758e80917703ac4e89678916711e48a2480b81d647fc1ab8333128509ae075837321650916405826b048a09f400e8015116622ec46888c30a2e022a461c37306e21e0c74a88bc917703ac4e88d13116f14f4bc648b38d6a09dc07589d103da22ac459837301d6008c1b8801506ea1e0caa989b1269e02ecae789a6915707b407589d1003a0054036808b121a5e5444088f71d0a248c4e3978f02ce1ddc3bd8779242e1da43e8932701c2090c1ab488193a22642122c80b0d6a0dcc1bb8ce701d6274400e801511f227940f48139048a01b444088aa848b202c47c81e901d6274412289f311671cdcaf7488193ca04e4075837306ee01b404489b3116627cc44489cb0736220485a48b381d64be2455c08b02ce24343bc966b13e50916135837306ee339c28b89b3048a220623d89ec901715e439e86b50d8e15e42da85a32ce21a92135c26b2e9615e2135ce0311f20dcc1bb8ce713ca04e44e883eb00da03ac0f481670ef209ac3e88983065222044fd426b9c060dcc1bb8ce713a203ac867837525be27b2122c0eb06e20dcc1bb90b5214e0f2c74140eb848a09ac07585ab93a223dc7fd88fc848b09141e2801d06e200541b988ab2f0e09ac12280eb0b6a168c2d885ab111223bc47988fd066e09f447c86430c4a36a472c8871036e559237dc5790e7a0d9c99c88b284d7239c07588f906ce2374a4688e3251a23f2122c245230a03ac474424581d623a41b8837307da03ac1be88f700da03ac453824511f207bc4e8979511de1bec39b88e6848b07bc4e8837306ea1cccb3288470df61da44778cd901d103ae07588bb116e0914abd837106e609f474a89b2848b03ac13c857905f622ec444957b0e7615bc135865b048a25bc4aa82752afa243c8c686d10f85091607582750cb603ac13c857905f622ec44497870e7615bc4e8957d048a1c04368918d12be255ca718139101653b2122c0eb04f215e4444826b118603ac13582790af207a417d88890cb627ac39a88c901921f0c95d9293101e201c3d787d710ce4c9c95282450cc12326444865b13d624241948e590c4a24aa461c9750f86245245dc9d101d609ac46488bb03d609e42bc82fb11862542464c8c913a222dc1f5837306ee339c28c48bb81d6258c17d88ba919322dc3c148c38652578a45bc0eb04d6008c2d880f504ea09f411d882f8b4616c423ac6332c210dfe81c815b8a321b2a075c82f043a03ac13585b5004e056c2bc82fb03d20bf423a82ef06fe0a8223ac5790b6a009c1518951065222dc28b8474916f27441b88373060e41d48468d3f20f10dfe01185b1047208749c382ef03a6072c0ef81db06fe1c4499a850e86ff1ad4486828100da0dcc1ba86c729520b1c23781e91f0222dc01185b10472274419488c304ee578c7c081e9065246843e687c113ee0dfcaaa48c393a2168c2d886332c2206ac052853d24da2344742941313e522de4e888b712fe1bec4ba415b905e09ac01185b1047209ec39e85a3004616c43198d6502b647a4b0848b392fe248c4f9928d13ed20be075878386e60dc41f646fb818a370a23ac9d12bc6258a1bfc1e913a20ca411195e31245056e1b8837502a3114c0d2845681d709ac01185b106e60dd41bb815b06ce0bec0758151223e339c1078277270e0bbc0e981db050208e413887190a7642f41b381e913a2007400a808b07d60dfc46a8735065223349da91fa86ff0d9c0f483452f0201d44d489b3120215b40628735038e1f54b3f40eb86ce07a41a2978106e60ddc23a80eb11921bec95d8fbb19ce0dfa37dc3672f0225e44df827713ca1cd4705967e81d711d41b3978101d622dc4ba8277073620bc4c140eb88ea0d9c0f483452f0203ac4ab88b306ff03141bf80e881d75e0400e80150116083c13b938705de074c0e5828101d60dcc461839b1d3d03ae09c836703d25e044e88783100e206c07587690fa6247c49391a1254a1beca7689ca924f0cac4e7929313f5247e0628927139503ae3c187c106ce07a4bc089d101d203ac06289cb123e05843bc87d1124f4a9419589ce923f02940de836703d25e0408c81a7064e0c2c36a89888f070d9c0f4978113a21ddc3b187cd02c203a40758119018a02944e58d2f254911d61b381e9068a5e044e8801d002a022c1f5837306ee25bc4aa88bd1352339c2b680c5135a24043c1415b93a2007400a808b07d609ac1b98377221611d4673815b120a) (ReplayFast.packedGroup 6 0x2222469d717040207fc4d088d306522362469c225040207fc469822311b33e2c4c248d3840207f40ff8fcd202a407c16d85b112cd23362d8894e91931b4436986d52b1d23069d49643119d22063e692170faa0d2c06181ed110a0b7c0e3486383ee15842bdc73b0b1911ee353958c88eb14fc4f042258af6089423a827504e622e413b88d308f622d4011886311960c9c97e854311ad11ee23d88c10c8607c41948e590c4a235a23ac4750af6089423d827704e622044c548c7848240b2440c99d0b4a16cc0ff863313425844312971a88eb15ec11288c7110223340f7873708f64bf49d495e309e623243e9886d08ea02f4a8f863d1b52273223ac65b0b4a16cc0ff84752825233619488c691030c141aa88cd04ee220406287370b4a16cc0ff941108eb029423a48d5804a004c09948c78af6089446388d5064e218c13b898091ab08942bd88c7119a031439b9411014a09dc468c5a50b6607fc23a48cd88f609dc4e448c78e6e07bc23d88c725fa4ea4af184f3119225cc01189c10a862732464c7d5101a1dac29e96332c8258d497b91a71b3e10d4036839907e22692463c47b064e218c4b9824904964d222bdc57b044a11ec4e2827713e209cc13a8999119e231c193832910c625f2463c1ed0c8658cc1268e58918745bc120904a917b22ac2bf48bb8a9a231245bd7611c661942459c7312d0522be06293f8915715344c748a9a5fa15344ee48a7840207fca6448a183da57ca444c9a1066225aa440c99d065226022bdc73b257e15ea431c20103fe0c7418f81d50e32547a417c3e7043d16d62d98021083616942da46fb83da58d2328c8cb004622d231ac32b2c8516d600996e68af7089413a8225206609dc2d285b303fe18d4b08447b81b2195ca8f4225905e24a42bd86fb034a067c0c6847b0b6a09fc32889211222249431385b30b4a18d4450820103fa07fc07a928f0e1a533419282a5120e3acc8b79085209e401c7d680530aa200c411280ff29b5194623d890b0af6244432892fd0a96245a2dac5b5105f15ec0ff8783adfe58422dac57b04fa40ca2bdc9290ca211ec485857b1242245c9e488da8af724a42bd882f123915ee494857b0a8e245a2bdc92908f6242c39886510f0646843e788650faa1f2c37d8e330af61894492934f124249b44318907067e16d447f4863925205cc92d84a1122d20be3c1865108f6242c9a78db9124a244c31296348f0711ec48581e911b51bee3c186fb0b4a16cc41780b704fa18d2417c65103fe521441748318c8607c472c482f8ca23c3a3c1c65103fe1e0c405d4851e1d1e0e23d890b12521cc445496830faa1dac13f86fb2dfe4d3c49086670ca2029422493eb12261e6c05e94108df7194437d824121ed1bee0ff902d0ca311ec4858337125116d634989168b4716dc2d286a488f71cf46b2827b0b62240c23d89072ce223fc14185a28b6308040fe82ee8b571cb431286f28b4724942d185a50b6616ac15c85b50c6616c22dac625125116c610081ff1eee406c11f819f1df916ae10085b303fe419480994990482418a2d1c5a311fe24a423d8907040216942d981fd05de240c141827b124a18cc31282bb20c5168e347820106820b3a2bcc20105623daa23dc20103fe4222011c18500451196328827087f707ac281858087d70e6c403881b08ca1c1ca76437d87f64fb21bbc0151bae02d499f43758cae566a1b9c4db1c550dc6190831d06cf18446c0435b802a1ce47ac426b8d821b0c39441c38b2a218a0b2c4bf095a43420b1c5e10b8617da075c03d1a0d009e35885ee804708040ff86e10649007600e8e8b07a243aa00ec3cb07923a4200ac0150af2008c013801d2ce222ba00ec0150af20d9c013816313a2007481b88d8803b059400e8517002a0d6a00ec0150af2009c418802312090056011816301d6007400a81c311760dcc0f4808b2be61f443e7877910ca09ac0b1873501d627441b8837713625e1c4d689ab027223d486a868f136e11ec3129685135d0dce0e188e90046058c39a83550cb603ac45381ed2be609fc70590e88387059428b85ab02ca145c0b1873506aa008c32d80eb03d257cc3e9886d038609fcbc089c713ee18948fe41c382c603ac4e88d13240222da011c0230f06008c13a82790af2058c32d80eb0b4616c41b883730c66070c74a83748387058c32d888913d61cd41b883731d2a58f4474890f136e14f40f48625066e070c719979086eb53f48654023804616c413a823702c6196c07a882e86b3172c1c3416593a2009c075837106e60592013c02706b223dc4e880eb2a6a15e40b1836711ba40dc13c88a686b3009c0b189d106b20d9c2bc837503d654bc423886d0e660df409b813912363d7c4cb437d93a2058c0f5952f01d649ec090827902c6231c997891886eb009c1ac835b82c6196c37d435982c603ac4e887352a6a0ccc0f4978f06b604844ed402786fa007400a83590116005401382a5026609ac474880b135509ae13588c286b3005401382a507d604cc39d816301d60dd4958826b04f215e419988810b6a048488088eb0c4e0d62440c1630e6a03ac4e888f12eea4ba21f5c9d1003a00541f5975b01150dd61528027002a1cecbc38517256226b447489ab02660dd409088b3135d09ae075837104d60f2c852480b824216d60758f7c86eb146415281630cb6)) (q (ReplayFast.packedGroup 6 0x168e26785a28b6b133c2da85a3844a088c15d85a28eab239417b88de8b6b0894129888904fe0d8c99c88e08b4708040ff82a7203915e60cf88888a47133c2918889040208fc15882c31de2067c2bc4523840207fc80982b12055006e2d888b10036008c45a8283044a08040ff88a505f216d200dc5a30b6222c426782a50b6e00942d281fd0026229417c801b0a2a087c24d88c5026650947bd401b803607f400985228bf34ce413f45b58446404a2d1c4cf0d9513be444832713424f7c4ca44cf854a168a23dc889064e233c13d89f51332244439888b30da251b21e7c2011ef20a9c7c342f591721cc4444832723421f3c43288b70c2e19aa16fc2250eaa11ec3d382df03de1ccc3b642df8eaa16d43d389cd2532367c1e7847b0f4e07bc3aa87330ace089481b932f0afe147c29084cf049a13cc1cc82250c8a0d2c10081fd1afe198499888710d4e1334a3e813505be0bd4277895c899f07bc11280c30e66159c322834b27d64e7c3b1933b099e485c429825b05be17e21e7c7a70eaa16d44e68d9f253211ec11280c30e6619141e787ad10e2490c12d94190cc617842de87e928c61fe481b874b102b0f342fb47e9885210b46d643cf844a27340f780c30ed6039c0748733109215fcb3292991b3e023421583cf0fd213d42ac883723825a24a3188d28fd3030c32287e910ce485c921825b28c620548f947e98c8a50643319689102a50fa3d3c8d70b6b1d5423d8889064e16d43d388bb25f91e9e3d388b88b6b11ec0f787550e6608943129319014a196c468447b88f61d542da8889044a27d419e89b68b6b1d5432d88890b4a16cc19e8633136640cc2da822513724a344b847a79112089419e89bc8eab11ec13d87a688f726fc444832708f6233c45c92fd1176235a23dc755134227d44e6822511120c9c39b8ff727521f543b58833005a1f3490b880d25fa5794323932925c64c9c937842b011a11ec28f87e888f70f3c02a836d11120c9c9d487d70e6e07bc2b3822501860d2c42b84cd23e61fc43f5800b0ff6518c0b7853f08f622044ac4755914e22a446e8889064e4ea497e87d50f9a153c2a68543101a485c4dd822526524b8c993926f28c620043aa899291532224193822513321cc4b2187d50ed620cc0fe8cc6914f22241938225069622a44cc89c50e6215b43238ff72c861f543e687cf101a485c4329329264e22f44be88a700461b444f4824710a64e5c2908880917b088c11248a9844a2224193872f115257949d492fd1fee1f543e6854f0a9a150c3b5880d242e20cc01689bb0fd34ca4971932724de0f3ca3188010ff21d743f48d1109fa47ca454c1ef11120c9c112898b115225ac011899527ea4f7c4208847242e1da4993824727d522a639781ef117a57f411247a7937e08944e489f111120c9c4fc872f1152267419e83411302251436a8223264e1e9c432892b13b922a64f889f911120c9c45449c1878e3cba4dfc1ff137e1e0e8198782937f08941299644937b4a3445a49b7a51a25f24d9c743257d26ae2af817b135526c603394a2935f54b423889af2b5a1c441f293f0935f033ca9684712e1211ba0c2c1850dc24ffc24b8320935b258c0d449ab83e6489a4d4c6430c4e39624d3d015048241ba4d2c0d70051268e0df8166932f02d4a6a49918e6218a419b9306931f07bc91d425d8c8e09724c4d3ff29be4b7a4c1c72d0c464e5a4bfc12105fa13e409c953106ad25ee27a95e492f302c407d47ef8a9e5dba2fdc04b285117e63f789928b2317ec2c885f892ef00bc6a649758bca595200ac0152d2525ce00a96ee92df0054b5346d9802a1b620bfc01502fd25a600a8ee292cb00549a14963802a4cfa4b0c0152ced257e00a93b092b70054972406b802a01aa4abc0152b4d255600a8dea92a300549fe494f802a48ca4a6c0151951251e00a9024928700548be493f802a486a0d8c015036124ee00a91a88c77005431d4939802a467a014c015005116e600a85b8926f15742c549358c8e4dba497c42d08663fb2495c6930a9a1bd2494c241049a3b52493cfd5047e3b72479c8f308ad249635985151c0d248e39891ba92431cb49a346358e6218d248fc7312ec124760679768923707acb88491980d25d0a48bc4272d8924562e1944692271454b3748f984c623e214bc5b7052d2446a668888921f1cdcae1490b8d0e5c32188c111062124262e59728920f170c6cc490583e25bd2146c1410519240e2209204920302549cc44158c9e105247fc01504a6089493948fd806a582247cc60d23c90a5e35c829691ef19fc6ed48f388ba157c20f48f1844a088c49648ef82e64e8a475c7371fed23a611e904e91cf033c3cd48e38156189c8f143078e660c1a46ec5b112a5236e9d4921904b511ee2b38225069608040fe873727521f543e681c708f6214a46cc22504a609fa469c6450e664d049214889844a07fc44488db11ba236446988e312e215444bb48e391b2234c46e85a50b66239c471863291cf0894b8b88d911a62374444825303fe57ec05b827f11c74d3c4be854d12ed237646c888911a65c5c46e896b11c61894314898112e24d3c97e897c91c7222447196ff21ed238eb8b88d911ba25ac44488d321e615842af897d12f607c471948dd911208940ff88db844640b246cc20103fe3e2a444c8d32e2e08040ff83371f16) (q (ReplayFast.packedGroup 6 0x147c2908c9b027604f419e8b9f18fe29845fa82af06161f243b593ea827b2da416182b91ada368a09dc3270e6e04ec5c792d5145504ee19382b90fb21f543b58c7f27d62982092c86900760db4142857d0a7a07640e887e9035202dc05c80b30e3615bc2b985650ae215d44518a5d173631ec6498c8d057214741fe8521052e307c3cf8139027a04ec6628124852f15cc2b78c8d0ae2324c19e8bf1065e2f6414b92671b29228e2be853d03b207443f481a9016e029438d83270ae215d42a1872f18f2296c06281ef11363254a0896d09137031432192e0910315c464b48698fd23472142c7e91bc238f443482851a6e348424e8d1e850b1c6c0e883410afa14f40ec87e9035202dc2b785730ae222041428c931916307456f878309fa402a440c71b06820c9c2b785731936308c64892232bc90a166f0871b03be074439082c705e20cfc1a0857d0a7a07643f481a9016e0c9c2b785730aca15d42a18a5d183e2fc463d8c8d17b22b840f383450e62590c0b980c5027e0a12434c7e9054a15bc2b98e211a3a22747208853807651fa3fcc7e91a763472389c7130e421b223f4c71b0f5b067c08c8d428f4f003c00f81328f3f0d1406288b303da0a1238dc1d90a7a07440d681ab0afa02e43cf8ca11b620294a0385710aea1e9c2a6853f09ea32143c181ef018a1c6c3f487ad0b011fa639b967118551c6e38d81d90ae22ea419687f917f11e9e0ec853d0afa1e7c6508db1280e1e9c2a187e914c11fe6a2c83208fd315d463f80c503b207440d680a50e26488c6b28c23121e1eb6423876910d11e9e3898571192e0ce419b8b992cd230723cfcdb10f5a1e7c38d856f06720cdc19887e90a3a151c3d38b9b17e25254b2f47e98e2615bc2b88ba52cd230a23d6c53d03a207646fc81aa8f4f15bc3898dab06620cdc5f89339183d1e7e2b785730ae23294653847919351e0e52d854d14c91e0617d8bd28edb36ac6b9819f055e34523aac27b06851d063c093028afb15f42b785710def16d437b8c6c8dfb48a4567850318c11bde639854718c916d62da854d0a7e31ba328c139222116d6634854318c515f62be8dff0846372c2da857d1bfe10aca2d8cf28afb4adc2be45b7801a37c22dac57d1c5210a46ff457d8ae215d491094730afa376421a8ce48afb10bc2188d028a47153c44d44cf8e3e1c44329864f04b21b22244c72f25f511ee3559546879f14042828ad285bf19a4b6142bd8c5a18bc2dc42598d461a842dc41c782120b2409941719bea50fa0b6c2bd02aa5132070c101095a1222011c2a3053e0b1c71b401b8046235c011801b1292008c44480e103da0d044d040e180462224070833f13090386011801b044a030c16f88890446071c0b5817102e605b44f783411342236407087630ed2485c3e982590dfa59fa070c8890682268411282231146030c19394bd13ea4ea43e6921704aa11ec3cf80e10062014c1e7447b8b6e009400980a5015626e420492b30abe16d4b2941c7844a088c06181ff099e354c112834b040207f40e3813508f60bb44b344cf844a088c44483270f5a1f2412c8703260511ee09b88fa8047008c23d8225003622b44448253068209fa23dc2df08f6133c23d88bf04f622e43988889064e233c460854f03e21f3c4328629116d11ee13d88b905be16dc009847b014a4d3c29188cb081249fc0ea81cd0abe4acc0d485352ca64924931452391120c9c39888c10f9e219446781f10a86093445b447b88f64d3c467447b84f622e416f8889064e0894397835d03e21f3c3d088650e7246fc30b8251116e088c2a18650804711ec00d82df11120c9c112802304f60d0419e8945125a23c431288ef11a624f46dc894080472364291857d004516d62da85348afb15f439881ed11120c9c8d087d50ed6089406181fd198e03a22bec8ab1331008e46c852308f6006c16f8889044a07fc2be80230abe102495983430da21bdc4b5822320951bde23d8889064e08040f6873123424c2c3e7861710ca116437a857909dd16d692492608afb089444483270afa16d449888c91332265419f872f12d605cc98186c5a68a1f222bec889064e15f497e89e88afb07b43988889064e38cc4448327044a09347fb4523a69e11ea277c68f05a5133eb7f969088f707fc3c144758c5207bcb9343cf8e9e1e44b00401b879e006c13d84750b621d5223ac2f905fa237217ac54f25f9006e1e7827b054a0f3c23a801b05ea40cc26785231e150bd62be82a5079e11d416f864d269e19ac30b82f513ea11ec34989d685eb0f3c152847505be193433582f50c2e008c00d81ef11120c9c11288eb09dd15f61528343111111d63a0876c80370f3c13d801b014a07fcb08401b80360f3c1528889064e185cb7f891106864d3c38b86d1004611d44cc89f513d207b4985854713ad11d630b84cf11120c9c0f78475132a268439785430dee224c424857d09e61b1223ac1ef11120c9c1ab87cf10ca1cdc23a89ef1256274a23ac1ef11120c9c1ab87d51092222419393f508ea54ca17ac2a5079e1db445c888911ae5bfc1a1934f0046233c46581f105e91db6386891085eb0b7c1e7864d0a860bd22d1cf0b05623bc21e7c5a3099e08043b690650f4e0abc2bc83ce8f4f07fc4cf476d8b46148a2dac1e711c9168e10081fd05de22242da82f905fa254c2d1833d1199) (ReplayFast.packedGroup 6 0x3092686c5471851341e6008075156d30ae29f854d18551e0e3c1853f0a862982681c1eb140933ce2a6924e99cf1b7c2dc429985320c94370849293cb279473281591d75339625684c31e8d33663418cd78fb2498266acec51da612ac7654cc5ab623e8a661cec51da210947634cbb8c524f6a655d3c5292532a66108ae305f62f6a35ece8121920f4485946b98d7a1ae42dc4ca18db2322e0bf8538990b138493a4c7f8b5e0a8a637cdb30176052c0494c6d8c1e1982626c7ff0d95310e93c891a97f30abc8314bd384b20b4a0b4c61324ae09640b44bb39e523c6c1e48f3c95db18242dc4ac1803e052a4c0c0151301272e43481950312272a532c31503c528062708660930b26140f149fb917a18ca4fcc93912a2028a4fbd09307a642624fac039137527ce4f990eb079a43924f9c3c707a643c24f8d0e721ea0f2487749efaa7241324f6cebd221a3a6c1e48ea693d71ce412c89c792c21b1a00ec01d138e43924f3c79b20823a521b8c09506e208ca4f2c15d02aa3ef24f1d0db1f0a12d486e49e19cee05547b249df840e0e9c34282e9117a16e24edc0970836169c90f89d7840e0e9c0f1893b1145274e0ea81cd0355274638b870d0d8d273e0cd818f03c503ae25c8157298e03ac3f280070eba25da4c4c0950c26495c4c4841e939b0f44a9149cb8296078a4e4c5d10c71271e87883d71d19271626182c31b69270e9908590937f177c4dd497192e243e24dec049089e02ea4ddc5c11bf526e604980ba936f381c36585d112c126c608480288e0303dc07781e289a32114420881f105a13442698701037614924d0c5d52891267e0ea81db022d08c614a82310051267631d84f0933305fc29b4995814600a24c5c0ff05b62eca4c2c10d02952606a2b82d28ddb1bbc376917692fb173466a4975ad4214224b8c2c31f1125ae79c8967849a45a24aec685053d25664ac8f31047e410a4acc241049a3b92428c60f083d1dbe36c85388a43040401a85210ede04aa142c5c50bfa0db428e867310a2166c3fd874d0509254e125894d84923d2a4a4c94905720a9c7b849499efa0abc82e4945855e41fa0c0c18102fa00a2364c6c90d5e0a7a04fc09f0839250685281591f1d24f6b1095569263141cb3c492d8c8a57b2495ce370d1524460f987f8921f0be482d48ffa4d6182422b48fba72e4ad492d48f187c20dca475c5cf2a4923964a388e191fe09c246fc25f2e7d2376155851e91b3019403081e291af0f5c6da40e18ce60382469c5bf235d1d5e02d80590ead234607c81e2919f545c24b48cd830e078a465c8cb119a3ee425e8f90919b12942538f9a91973e547e248c9813a078a462d4fd187218a462e44198836106430785368cf717446a397310cf619f416f863291831accab34125824a26c245fc12512e90b7e09282de84d7049413548bd824a5d6245dc1252e7922e60929520916f0494b9148b5824a5652458c1252e4922b6092903a91570494afa48a9824a38c2049c12501251a0e0928682914f0494b4348a5824a595a451c1251e912276092918c9103049496c487b824a35ba342c1250d0921a609293ba8ff304949e847e9824a25323ecc12527b91eb6092920684df04941374757824a479a394c12524c91c4e09291b88cc3049439441e3824a078a32ecab709ea2aca2b9d1c926c515be39d85132d750e5e30482352e7e4a9a0efc6811a1904966958e170ade38846f68de7024a077c69f4125824a372ca53856e824b1c4c6e58e3d0ade509c7088e170ade527c6f3856f024a386ca2f80450baa0e5c8da8cf31aaa04041b780350eae0f140ef829700ae1fc40058775011a32ec6c4456f998637842b781190f5a350a2b7c65d0ade077c7108d1d113a214a2b7c56f0ae60f1428c8e168cbb19846c8815d0cb91eb609281a11c351e7e018947e8edb3134390c4f50a062b0a38dcc47188613f4560466187b2388232ec1df1c421d5c32e96248afb00c49f2922b0af919763ac857d806235222bac01f0471077e0ef8d908ae3280417b8a0483bf077c2b882bb056a1eb46df41df8eae077c15c8d1c8ae30ae415d8d2883bf1c840ef820705e6049470d857105760ad4a0b4571824a386c8cc81a31ad115965b68b6f0a862dca290d1c11022197228fc2db2d190ff62658297290250b20ecc5cf05720762185c2f9177d0a5e26591f2850b5a24004848a83b33494a9241d18b8200f41c4413d8ee2173c97895248277190c3999299242a1982092c1251bfe04ec3fc812510d215f429e81d903a21fa40d484210aea52546b594b1280a16bc933813d050a04046ac82411c710a1601e85cf2a4a1f943ba812b058634c41208e48827b37746e78dd90dd221ea09dc12510d214f40ec81d10fd206a471e813b095212fc70094051b9d04ee29e81d903a21fa40d481250afa04ec2248dfe827714f40ec81d10fd206a438d812510d20a142be80b7014a15d409e8297027638a41209731184652c4a838d4e852f15bc64d413d8a7a07640e887e903521c6c0928285064e15bcb9894b11c12228c1208b9b1a9e53cc3b6412590d20a142b78571024a04f42a68547174a0484576413d90d20494142856f027a2eb40908af4827b049429f8869050a15c45d481210ae22bc2092c1251102049443482850afa14f40ec81d10fd206a405b80a50e360c9c2b785750a3a)))) (q (q (ReplayFast.packedGroup 6 0x19ac8df959aa05b170c674c5e119d13e867d090752059428627a850315d5329665284f915e92f5e09b8bd6a1333cf412691729c4318949cb4e1b9c42093470d4ee19dc257e2846d38b0cd534be69786fd18d613e45694c919936488c6484cc98e661cb464d4103820600dc6645089a49622fa83ccd27239141d62189616a0df0eb420585b89c53074c7145065a39249d2831c19d0322078a82fc17f0a75416e36589a109d1415e0cc818d03c54076b2f82a29f0b0a84abf88a89a3f04347c24d1d857a192e32585ee9197347446584c11a3d3e3639d971299870ae46614cc5a03a56d2661ccc3198a10b42198f8c9947328ca935053a98a16bcb9a504fab5e1a04729c111021a394c14e504398da10722adc55b1ba531b63058c6ca077123c2764d139736344c5b450338a521252816cf1b0856443a80bd119202e4542815ce4328ca194c4735029ae625baa812c4fb186d407e1a886b51179405680a973ea03b407485683c7217140761e683d321413b1601f8ec4a0331c0c985499592c6265280bc4271e793dfeba08660929f1ad44a748ff8b4e167c2d788fe9ecb13ec7b28ad2879f0f3c7bf850718c940569e291ce9947328cb078af2994713e46514ec5806e00ec762468d8e3e1c643468954a02729046898a5ca01b1684319500bad8e11527fdc95508e53e0638c84729c53072c0d340eb87aa03aa118c1ff0461194627e865082db12bc0b649918a9226424b4c88912d134de1e88e2884d309a469b49838a92260a011c681004525e606589788db71b6c7c04ff7809254227f9c14125913fc601f93e4857b0af413e801a9fdb14a421f859f083a007c2d084989fab021c0418089003600a2394c2070e5127561b689d49fa351e403f4fcf866e59d24a7d575129d214e2f088529f9b250c2f74fcba88a5cfc3fc819b08a53f166ec940c9f7742947be84c321993ee609e91149f470b4c18882d68e4314043904dc385e255d449d42ed9b8607f41764437886e57442bf4fa1a29e3cec21391169a3f12a468f912684bb485c403825d265208841fa86149f37498c29d495baaea256a185c30b15333e6c54482f715313e6e17d82fd16a13e565a582f705fa2a423c0c78115a53e4617d8bd897bb2b9417d8bdc9f0f109485f4f858222078a7c0c293063d3dfe1e78acc9ef30a4418e4f6b99362fc41958c1e9ecb13fc6354f5983d62ab204ec09d047534768068d1d2242232a7a5c72f1f4215fa6fcceaf222e0f5c8b644fb9bf213ec2838ace9bf337e455e4f499d5e05547d44f31815e02d4014491192220d0a797c39925c53cb6097813100513bf609c92e681f707cc05b80fa9de3501c05b8dd69ddb1cc434788948c93192432582592a813ba69ff84971afd1ca61d387289dcb06343804d4d917e3532771c52f0ac53b7e220871c92ff07a44bf4ed58e1a1c643354ed3911206b40d7804312c532861d883b319413b1e0bf85349cdf08fc73745218952148275ec31b26213aee0e980a312753516a278d449d4f258c45c437791120ddc0d54ea19dfe08fc80f4e999efe092411e8ee89d270f940134d4599c208fc6a242d585aa4f5c1514e918e5e4942746c0b71d17375c6a44e85996a47d2741cadf15c2150c5724e79a09a08fc79e49858622261273bcf1b047e40d2738c503186539ae60495e518c939a611f904a9ccf005c1e146bb8d7617ba72ecf41047e4142729c34f03c53946120824b1f9938467088e789c930904125902c9c8f407c120909c9b3b1c3c6ce4e418b4e0f0a71fc03f2b6538f6120824d1dd938e636394270d9938a62e18e289c6309041258e6e9c5300c4a914e219e7e092487b495392a63c4270dc24b1e1d385e8a0911b079245ca0b6c02f02d9384611e8e929c170aec6da4e09ac06414a702d04f047a43da4edc1fd0886276a700d029047a42726ffcfd5047a3faa6fdc2411ce937e627e8c349beb09347944df19712344c5b2494d929a43fa6f7c2491e1137b6125824d1dfd37ae7818de7849a432a452c9d1207222926f0d09d1dfe10cc8494ddfac1609341208ede9bbb3774602833117c5377619b832917d5376e3028638852b1acc0a540f3852a0d0a076c0f301d9376615c82bb1f5d373e0ac815d1cb9372e303879a9b871ae41784dc1834611526dfc04b2ca136e600f82329b6313943304939813a08e2076c0ed0e2624e2673c3250db6339a6d6c155025936ae0aa8fac94cb299445a4da39c7e108c7024d959bde108c6ef4d919efa430c78190bb0a42431a070cf7d2186433485291df24be03826c4c5d113f517ae2f586c70d6a086a4b2c0af12c90c5e30883169aff1b84a7d4d73812a0cf41194c6f833231ba6b7c73d118116ce2d985a50c652b0600b8ac0862f0c5c11a4d6d8d0649826b4c40d0f35356698b83be9aab1cf498e4d4f8e7a17aa6a6c125078133b667683be9a9307cc0d44d438e52228a69bce47039a34da69dd537092534deaad85a7114534c612c86c69a5f1bf46324d219a42394c1eb95ea9a5704941de4d29861e47825fccbf91f09348678c8f2307a2394268fc4bf1195347646584c320190c2e5b7830b156d28e65208a0b05f628e268ac6050db616e260dc5432299290e5238a4327be291250fca2313fe0bec50f49c193823c641e68f2293830f4c4e0465d8cba2ac460d84fd183d197632e850309f2) (ReplayFast.packedGroup 6 0x27e604289f8914b3344452437783e60dda621c507188534c635a8d3093af07f44eb4285894e0a124efc20113bd3f4628a8fd092e717444b9429982260a62854d0a9173548e688693189ad348e46b44a6394c61684931534792e25164838534592e253ac8385239875e4aea7a7d1811e353d0e8c091169d9f074c0ed923885273b3c7a784af1e850a461498290925724ac304956aa687092478d5341a302439a99fc21304e12f96a7281db278d0cb68868660853b0ccc196833917c9044614f811105394ceea55880aa163427c85853358ac206ba16acebb05e105d60ba82d4a6330c6c3304fc982b205747314ac1813e2b04b814f87841e09fa405d31910153c066da8f0084db09b4aad409f813e3e1cb814b87970e3f245cd5321808e36cc0994afd95fa2e245c59037144d4c66124823d1dcd4c3e4c99108a6130874a955227a44e4332983c1ef1445449e89382bb2ed5449e893976a9a2b174c1f943239a2a0c8a981d55f043d4bee1f692f9a8ea087a97bc517178142d6236846f0e2242d2912d22524ea09c2978c1e10e4e1e6a973c3d122794b961d6865308d905de0bb80a29dff3bfc8c44cfb99f613042538fa4a5c325543cd41b5836a06a296cc03b006e3b22939ccfb22ba12bc7d44cfb9f5e458c254917094c733ec0bd92728f071e0c53152d5832a06243d651dfa3be589a964c0112a254b160fb856103510e062e08380a577269423952b782123f52734ce691e754ad61a7829a9ad300a44d28d68a55704f487352938bca5192717c1cd23a134ae7178d2aa5230494914527ba4f606ba85ac1cd0b193dc64af8c1c855b42d415f82ad1ee149fe381928a94c72974533854714c53a9e0988ea69b631a0c6d8423b8ff208ea04ec1ad24b202727bfc5831efd419683283eca4f704cc08381ac8d0f1a1c62552799c564754a3a5273a4c633ec2d4876ea4e3136c24b4c7989b649d260ec1d5039a069a52dcc7914b6307437d8c9497ff53a45ff5267ab46499c1e983d91d2d499e88c83d51d61269606989a4a4cb507c2c9525f80c211ca92ed175223a0f5c75a525b83de5e22928c9711b2641c2924c47301a65c0a91dcd1f11611aee1da86ba832f140c53f418b832e062c0f14db1a4d214ac6d89210a473028c31d5233a232457c2559174a4571e0c51646898d124f32899c5cf0b9a170c89952298a2e144c1de52118d06498a854cb9f0a862e627e4cb990a822e0a29fc53f0a9a2ea25c3cfc9170e14fc5c446878a86311218fcc6918120cac5f6431d9c6e1a2c18f831d0d0e546a686c17b0a6923966868c2c85230a444724fc98a9615145d2409f8c0e027a729ce53053d0cbe1978c9a925724aca2b4971a15225c2197cbd9191a2fc41978c929aeb35d47d0460f8c1e484278ec1931371184619595e48aeb3f249388fb509563e5a18dc611063615d44584ce58db214ea66accd519ca3c7479350a380a617848515227a14a12ac8615223a91214ea246c40f091a16e234ec6290d39488602a95aa91930264464521ba302371a3c6c2411ec118ae315878ca433556c53252158d6654520b6c5bf02d915c62b88a1e97eb2cec1118bf49ccf10547335207a2c212b47d6520588ae4806b9f96109177137445d4a99abca2a628bec01901b6347a4f6c9ed048254327cac6b122f92d2e5a58f9515560be45dc4d67855a359a8ffc2db1de947ce1d683b50a3131be05d801718dd479e3cd90d501ae0f028f2c337279146fe03a81ef237748e448d4bd598262f5417d8ad68f031e046075193980a2b2417d8bcc912b1cc444a4e318636464a708ce311c21430604d841ca15f432471f8fdc9d77076c75d4f878136078a20bd3cd1c6e105a744d0af1d1210bc7c350afa15e437421190c083870e140e189baa0435c2c8694e47a04242ba700ce010496391a54bc2f7152d2aa65548abb06622a728dccacb25c629c2851d25d0be93a2685584292145397e74482c31cbd46ae34184929bd30b3c6f482d6a35301a44ad476d801a0f0238dc76d0e35467e74087bb82ae3df2181c3030f7608128cec5df0f3d464e30886e2a31b41048c65107a20e4172117c22f04e11ae635c82f2a31b545c1dd94b90bd20bca8c2c51b2e5545e632b9178a2fb1acc1e0502fa2d209048244e099c12092c120902ea2f303641384aa9866e0ca45544fb18c121cf41b2901f1f6222c277fd2a70d1537be56a862515ad233e46794569bdb37b46f78efea29b2b1c3128ac89bab53fc608469f86c60d8418b8dd52b16467433082eb14c91a6668f82a289ef13dc57045938d3e164c34c5145a3fa48546cf50e98fa621b4874512785824252890d00d1a8d447e04a910d84c656627c9cf930cbd442e81182412195441e15890cca20b2554473491185ce2442880c70328e143c6199926c841700c40b180530bc2216442f91b10eb6082c81b8078a1d71acc703435d8fae0d72872c33921ca36a2874c6250cbd439638185aaa1b71914af3411182220c8a86ccd1f05413bfe77f824d2139409639e83649ecb3d9481250d592aa11b2867cf3d07923ca2712c4331c493d961e28f64a17f1e54aef50bd866a326a85cc2491ea142de83b90730792420a789cf13220d40362d7900ca11342241e049538a7e153462b494d929a09344a950b5a0d20abc7c44e9186623a42856c72f1b8942a616095c4a0eb)) (q (ReplayFast.packedGroup 6 0x4cac32b89189b7719fc7184da39c5645e4b2494129b2b18bc7e682bc9af31c64a5d94b49acf1ce42f54b5796ae42c486f4b5796ae434425590aa96af427c25390a68e4f1c5c38f826a86a33344a4183a7040e1c9c10f80892862196c1e283512332509c1f28dc7286600fc0cf96b316ae0a946b393211b761084ad94b579af2371c3b8921b0f161d2c0d08da32b6e3652393c3a7040e1c9c391804716ae384c10f80f50af24b24a18808b0266017c2db85ef269e1464a8186a3091a506a5abc4f329050a7614e972d06620cdc5ab539382f2597ca92409981324e4a364d1990d9109b6236826d08dd549e12f821eaa4b413c19255239c7a25641e4877c9dbb2cec64d8c9d206e29820ebc1d303ae299210ac08907e5024e68f8699042a0b9c0494ed79dba09341258ed69dbb3fac1248edc92db1914312896caa431544ae440d18b72251c0684e938e323a4c9294cb18ce632c2a8fc9c90c06546e2e88ddb04d5545649e94d324cd544e71593c51f71492692491d6aa1f1104960550d800e01bc8955509803e003c11588e0aa0f1754a575501923238aa6d6c2b91b5953f6483815529f953fe1ea8db4a88f17340189446a9fb1d6403e54fb808a017c1f1808aa9e7174ca1254f188a24d72a76c44b0c6d474e8e9812691a303c446854e9ae662282332c9a50cc90856014821505452416482835ea9cf06d46d982a0836b06d40d7476d871e0e442ce876ca9c7084413f54df84fe536e132821e9403471c8bc8657140238aaa52ca2b15fe2e645ce88ef16b5517671881e2a7274e641368660a64b173415d945d04094a5e39c866a98ff519463f493983aa05e449c4e7fa3ee4ffc9c94e2fad920e3a36fd4a51c5d0a5644e829487ef0fdc94c44899cfe564436f82170e1a34c20a7c72f0912053c99241c1908e06fc94b414f837e06ec0e0814ea56304e427f939a88e31cec44e83512af611c495896d50a5e38ac8448e7f06260bba335c6c70cd61abc35882bca9ab1cb431191fc9c5f14441d5966d1c5e11ca1f5c0c5234e0fac3b1487390e61f543b5880d29e2039aa52c3ab0e221c7c288950e9e9f4d041248f4e879f0f3c6195347831222e2932c4cf08e50cb69cc832c9da309f40d1845508ba3b063039498952f3b041208ed0950b2a5c5424f599eb2303c0f48ad29eb307c47ac525f981e2b4c17e8b88a3370a949a3499d8d662672887d26512f92d3617d82fd1699435e88d910f0852445a727c42f1c9d1d068cd90ab21a2127c86b4587868e030c3a042b38aba161a04fc46d08e6076c04f428985660a22033c4e300cd3ee6a3a925f043539bebb28fb89773016406d434986920d145dc4e4d9c9a09247374dd59baa18a4a52407f83a601faa66c1b70f4953262138ff480f301e48e18cf68e1f1c3cbab4def9bde2a240f48b6ea98f191472c5363812a4d8a191d62f29560c8aa5cc3bf0a220f0a673d20108b11796b1785d30b6652ac67344678bca119a939ceb522ea0f448a14cfb99f649ca0a5c5af2415019e033814aa9635be4a8054a7a2de093479d54a58c4e30ba7a8c3d11e5137be0f581f114f532ee13e8cbb04fa37ba3b7d62f0edd390606680cf1c825d12718c4df19ad2f263428e310cc12b0e76e85e11ea12a465e48ac3027e2a42a51d1b1041b1784106549fa9ce17daa4ac24d200d52365c493b125fa2d92a42c253044a009c0688258927324e413854818d4a1b2aa3ec8bf078151e6046968897ff2ffc62354739efa429425690c2a8e3129c8af546daa8a0b5aa26c1fd00d200a286ed02704824372a24d1411d6658348b9543f84824142a16d56f29de2552a0fc5d52da50c8e44483229f0742ac0b28f82a833300caf28c589a43316caf28c0497cf20243be83d71c79090e5948be718924a34625401d803a54341218d20a39b2dc49368baa8db7473436d541790121df41e58958a82738ac13891792b3d504613a973ea81b1c5c3868d889cb738f440483d112b131fe715821e8dbb0c3c63f954c8a674ffc92b82390dba14ca36dc6db0b7138f671e8e5aa80f45cc120904c9a0724146815405920a50140f38a449ddf09047775405920a340c55b45818e5e16029fec19b13714fb61d590d483cb07940d451339e820b0c7644ce9a26633a2681c1ef1a054ad619b930a92bb4ad44ae53e9993615246494f1d808e3c729f2c4190a692906520967914b93a4636a8e9099d315d46748f54a7bb2e8c27e8baca7b712a485353d19d9e01fa9e4c72904354f0e1f0846e85ab1ad416a53bb8bc23572983d30716dd10de0f78436a76b19842f786d89247232c49193b1a7622e6c5d6855117114ec69d88b830a9a2e329d8c54b0a9e2e7a491c92317354e8e4b093a0a6fb1ccc328499f84e2267c47051cf820212a466d50a98eb6001c03d4ca7843a0fca4cac1af232204bc4ca4c97add61b0c36088bc8a7f42a429f8bad0a8e2e922a0c5410a9e325a2a2c54b0a8a15446534923973e2d6c4918b689a6316c46984881910216da142c4290509226e396889a9ee322247b84417a39e105a6b3c2b51acd0a6624b8298a6df02cc9e146bb8ca61aea90ac73b242908be398968081a30344117503b828640ea134c1d504d109b6306826c936308044d84aed83fe2bb24eec01b04fa27727e5d3af1f9505a60ff81689f371b647cd49db8092276a4f3c3c513cd) (q (ReplayFast.packedGroup 6 0x3f248cf4cd1897e3342727c2a705723dd47b683c91edd38960948f85003e45f270ec1e72601384e1e997529c1b07a499e487383da190c0628873114137de7e495a09bc704a465e80db116d371e0948e072a364e82549ca7f05ee2a4a5a6cb4d2e0136f67e2944b129123de92286f28a7304a426d88f6822f045c29c963a9abb41bc9704d19893e36d2680d47523aa49d2211ce4f22a6108c8b7426da78a5cfc1364cef88865aba668c4bd1f5d30aea8c8c2a89131ad42444cb38096011c22e4c9783ce599c9cd4723849a43fa38ac3d722e50e9e64b8129874e081c10f81290e461c5471c49cf920e1e3c43c82b9098223d6374859291935b4c2d0942e86a74d9447a434d8b9a0b0c6fb41dd887e273a0e7c05f272104a670e812903ba073c1a98cef069a2324659434d9b8e0d341528cef00720e9c2f08e251aba384c0949181027a0f141e48cd10596346468085189a330d3409483a7040e087c6e382a519de38948c08cd1059604f41e483c50d42485438a81cf1a32378c2c684ad28ca390c7068d41034d340668c8de3095a136c706434f8b824eb21a6c34d02520d3c1a141298252185c6808cee9a8b07a4a634d01814a3512670c4210c6d0d4602980330b8217841eb949e825304a4052824d1a8904a6094835119c2092c6804cefa0b233ba091c0ff024535161248d451b79422633f942ea0b30d4409449438ba226dc4a1826aa0a7136ca444025804a006409789aca067092c11e8f68a05714541f84fb1934a11ba7bcc3d912ed10762d7841c9e9f136c7a74d278a52349a7b2c3870fba1d2c3f088790d36165c92a4f4fa066007cb6747758eea1d84091800b00de02b25ebc13917ad01e61e8805500f1063e0c7870127f932ae92b973f2dca32aa3c6c78d1f590b8e17187a88b6b15042da4f479b521894396923c9e3b02bc0c3893b0e0120562ef881498eb50942ce9466939f3fb43f3800f0022414a44fc5c9102221d44e743a98f121e3c3a388790752165c44f469d8d3a31d276fc2c7292139d62e48ccb219137de01d897d287242a43c8469d8d3a092c0d290f4939f18a4a7c469da2a210a48b6419b833638c44e744af8586171433984af2de6204443a869c9a07108465d4c75a0b23cf2076c35101d9253e2d8894e83a312fc0e840d1804203420f0c36f1bed02660f0809883af07540eb4c2b8b8256da608c3511e3915062a5854086371c3418d4bd1811240aa3abc3510ead1fa61a887e88477153411d417d82fa3de25ddd4050aee340a4bcc08912f12c7e3049276813b09f404e48cd83260d444664b078c0a3ec2529c37923bd070e2de81c2852325548f3420184020a4245dc8bb1ad9286e152925092d310cc903496583e62592472cc2b11c90c6e38c831a8eff210490b884d06961dfc12d81352665255e8c69384929f1ad44ab4397840e0e9c45188d9129d0a4e1fa92bc847707ac281937681c30a4c0708faf09523d1a070c4a709823b2a066d67324ae286c976409d813a361436540cbace6586204ec27503e618249d780cb019a027431b860924ee5782066c0cb275e07cc30481ff0c6e4eaca2793112ab6003c00b833f2bc222dc4d640cb84760224b2880cb019a18dc9d58561277a42aa066c55d072d032e044823b03e6182428c80cd01c24eac065823501420d3c3fc92df201a38c211dc00f275503360f98017019a051c11d40e1811214649d781f31b0a038426f868b119225a4167942891931824a27921881c3022413c96510a3213240f984f31b0a182430b8a53064e18dcaa693ab289e1084988973f2ab6232419f84e3029222dcb6d80e11a160c2c5a98a991bde5e245b34a53811207fc4b196510a324ebc0f98d850c1202742b1842124ee513c0f1919b09c6294c7a7912914ab09244f84a53a55604f49a14a3783e63b4a50dc00f2ca525b615a91808ecf1cb44b6473f8c06196235cd7672369194e02283e7011517fe2e98ede8b5b395411f8e74877350fc8bb41d188460742122c0310076398a0d3c65308da0ee497288e7048a17a4978859d2c5e19a416f8ddb257e56ec0d343b58b86173c88c41a78ca611b41da83b90cd24b9447394310f3607340ea92f10b52169c2ce81a70c7211542af81a321124f5c8f99480848b194c23683b911ce4b94add92e50b3a194c473846d07721e6c0e69433072648342f685a703b616b435c806d076a17a497891c90b524b241228f650ca611b41da879b0b5247cc93092532dba356c8b242458732337c39d873f09e6198436386d10d4a59a412243db965e319c634928d17d9091612287670bfe0f6c55e8bfb178a30d40f391ee8bff28fc50d8a53146e29541a285fe8ecf1d9c39a873118e91d9e608872d18250f6e1ed8c11163e302c5dd834b0bfd0f6e1a283db15aa2b3c5388a930bff15ac35586450bfe4b721edd3d925ae2f4458388330ece1de43f9881f07b657c2122cc0918662f3c6338a51048a2b32a19c59d072a115a0d3d391034d42369c882d68e7f1cfc84654318b3a51baa0dd2532e9a1852a09c04101ea5ac2995c51b2d11470e1ec91af238651a290dc05f04fa56ea868c0412d5d42c615390869ea339547a88f3ca0b310b48a84f53a0b208fc7a950aba926025422a50a783aa07340d4509fa3c2277ca8b4fcd8ba201a42f683c109c20efca3b81fd0d8622f42dc867d0d02) (ReplayFast.packedGroup 6 0x6e40e286ff166218dc22491c9165e295c8f18c82966309dc9d74b2face61b84ae34b298b8e33aa590c42507fd028e6eb80a2962b033c4b2922e9613157424948858ace303c2b58c0b0ad2303439d851305650b8e171888495ff24946974a738e7655ca50ecc712bca375249bd587171618a45d749318d3a45ca418c179067a06aa3bdc4a51f6d1bd674a86f1292e0e42378ce951a0a584a328ccb5122919260f6963e8b17068c923435784a6156a149d0e911650a0e1498b2106ae2ce439a8a730ab628740f38b3b066e22cc31282830f9e3964347910085070a0c539829316420bec58486b50d8e1b2c39d84f32bca2cda1abc293164229cc14182fd15fe0bec5848b3b0e621ce41128649113a1b4435a93a10d1e156c50e833711661f3c43286f30c2e3b52149c73d050629cc2ad8a1d167609ec59c96711aca4ce457f8327162a0be436a8b090d6a0a4c59b890d165201d41ab80ab0b150d5e072876510ca0aec2d54293967609ec59c873d1aca189499c8b150daa0c9c0fa96710ab6287453981e725464f7c961853d166a2cbc0bd829323124b1c712429385062cec13d8b392ce22bfc39e8d65064e4ce458a86d50ab6287453981e70c4a4f7c59a817b25862cbc951853d05f22c240fa8f252e9635540ed84f31b765e2429a840916610a0e1ab8b3705262c842ad8a1d14e60a0c594850702ce5994418416780ea079c42288470ef21da40b381bf1c390a0e1ab8b3705262c84141851509e659c457f8a731666156c50e81e716761cbc2c086511086211c432886d04f62ce416190e485070a4c59097170de20d5c59b829316422cec2a18b35067a2c5429e967115fe5d2c5848e7f05064172378c357166e1bc41498b210ab6287453981e70afe210c432877b064e0cf458a8b3b25461b54a078b390dea185c3478da08ef70a4cb8b8b208de31cbc59d46d3823238a21abc29316421cf41ab858ba57e2cba1abca730ab628741498b212e322ca403a858b0a260d5a2c5c55b143a0a4c5909719165229cc03a81fb0b1e2ce459d858b06af2ccc958877b0ed20d5a2c5c62305262c842c5853d126e2cd436989310e5a224c378868f0add24c62ad8a1d14e601d43b5835781560392149c55b143a29cc0f3924506ae1f443e7877910ca0a4c39d8b4f16524ac459985131b2e2cbc0fb82b30b1e24c459d4d978a2658e25a7c2930ab6287453981e7248a0d5c3e788650a2e1cec0fb88630566365c59d8b2f12632cd44c18b38852729cc59b8293169e2cca149ca730ab6287459b89311652079c92283570faa2034359851525fa0a4c59891b70756076c59d82f50a862cbcaee8b34852714f42ad8a1d1676381c929854316722cd414992989b0719344894b4f89fa59e254acf8507dd20c613d8b388ab709d42ad42f790622a5417b8a82932f07cc796899705a226a668f802890630bf417d8b4e8f8b3e44570455b9b0609f459c873514e607a492887c5254a2cdc3e7886510622cbc6e9855b0a7a2cd47108b3a9063360c53981e904fa2ce495287d310da1f4440f873b0c4e26a4aea8b310e0e18f406793f108e64d2c279839928122cca3e2ca731b0620c459795e50f8a141c5945251a48a360a3e2c27d1672189c6c18a7303d226a4af28e59166213f431e87c5166520c69288831165149465398d830a0e5794922c337167520c613e8b391b06022459d8625066e20c46c38b30a47b0cdc72c523b8c4a4a2a6c1c27904ea2c821d2c3a500aa360a91cc26704fd486692b84589f7b093454b4ecd9f7a0934766465584fe195499f461dac4a00c430e521194562e745b49633171d481e0d394652ef93c7676c8433200d04a60948f1c831f04a40c749438252250a0cdc12903351a6609486989b7704a46dd472782521c9a753c1291d4d024e0948092a3df04a496a51e782524d1a8efc1292521234609488d0a35704a4a8f519f8252546a34fc1290d3d28060948a00865b04a4196409f8252027a8cdc12928f938c60948e30979304a45e44c6f825231ba8bec129276943fe0949238958304a456050d982524c62695c1291a5542ae09492109eff04a47bf4db1825236c20c5c129031542a6094923a917704a445d506f825246aa4dcc12913710c6e094831a9adb04a46b6506382524362583c129160d410e09490429a3f04a468f50598252418a4fdc12913f525960948964a0af04a4a064cd78252335a809c12920ad31b60948c6c9b1304a46c44a65825229924c2c129130935360948d4c9dcb04a477249cb8252272a6a1c1291a85236609488d88e0304a4380467b825219ea45fc129117d0b7e09482de84d704a413548bd825222f245cc129117122de09488b6916b04a445a48b1825222c27e5c1292d5122ae09488aa915304a4454468382521a0a453c129114d228e09488a295cf04a4a8e487b825221ea342c1290d0921a609488688fb304a43ec47ad82521eb249fc129127d1c4e09487128cc304a433041e38252078a27bc71b09ee141427f8c8c89ef13dc5734cd9825233627e4c3d929e92206094945c824b04a40c38f2d03260492134c129012a549c10f8d810466169cb988f750912086c0328179110204a4a938095046644341b3826b1b02169cb98859f043e3dd424494751f0a086c03282691f953e161f894ae9eeb025419f82329edf28e48094f6dab42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37f422b891718d60f142c185851a9910d667880ad00720f24300442b9c3e109c70780ad06f233c42b485670b8210ac5988e19097e1f7c9f0442b815a17041608cf1085637f448b83c507a60f241eb8e151bca3304361805f09b6242c8cd442b888a181ca62801f2e6d109e67880ad058212b4b4c88130e9a1fec41c87e1111a389c21588eb084e37f430389c8885715a42b384212d3a37f422285551c3102b667882c1015a0f146e4941f0baa10d468d8e1f287646d4660842b00220f4470a8de520a6383c2488e192882295a248c4a9121237f42208a56886b0b046e485d52e5e02b2215ccc107b2387a212c24d19e10e96abc826a86b315740bd81f7035102b62128dc90582175468d856d0ace02b41ac87ff0a1a5b840088013008a385466081572d46383c33f81dd2e9e52240c193ed15b10d6616085d50ada15a42b585672d6e10fc2af8561071a27a46408c9f2d82199424893ec815b0d641528cf11a3600d41608e19035e0c9c163833f068235dc07f83a5085610d43fe8441100237f43b0836d011a242400580ad0eea12d402780dd1982194c70a4435a5a233c2215c1b90dfe22148d087cf10ca295c160868f0e0a1bfc2b386170c6e1bcc9898c72874b10ac21a8dfd0bfe389a1acccf11a3600d4160856d09d63854a138cc10aa638642ab96ed1bca387c1ac87ed074a20ec05584ae8aaf10842b784af858215a42b38555095212ba2a9c2c10a1a5adc21f855f07c226842b0856d0ad215ac2b38c812db6327a286c2c1284e330468d96ed1c3e37942e180551996363a275cd1b058213cc2868e1909d63304b5184ae89d70b042ea856d0ad215ac2b3804528de1ffcb1c855f1902327c4d084ea8a1b346c2868cc11c3e154c3c489071b1d154e160874707425c846f2450d89e614f49fd8d1b096a159c0ab8ae0884b33c416084251b9249f4a0f94c108420f846608e1f1c2a00b42ab8e190a1a154c2b7c83723821ff452b450d8ad6159c15291f51b1e1e440ae882b0a19155ea4e8a56884b3794160856b1b9249f42108e1f07421fb43f5883b0ff61ff4b4e8e271bfa16f421f8e19084a36bc16585531c2a509c0b88cc08aa70b042b485670aaa1274257c9a11c1d10962b485670dde155a1acc3a106b233321d4c2b50ee10e8e1e985c1070d0e263fd83fe86b315b42b583a285832ca47168cf107520b041ac8dc909862cca1acce2d165233c41d482c1009211341c88e1f06b22ce468d43598ada12ec70a88ed07c233046f28d392d590b061d48b2919e20d647138e2d058237241c48e0f089a15a44de84af16650e261d48b2919e20b046e4844d009215b42b4856b0ace07743f383910b4a0e2463d8c93191a123c3324389858237241d48b2919e215b42b583890ade31da1c4d1dd089a01241c886df16110b061d48e2d06b2389c2e28b2919e215a401f82c11c1e10941c487db23822c846fe844712e910961608e0f084210946fe8d270482354a160c03f0ad25aac43f84af113e346c1608b36875338b41ac8e271c322cec1d48dc9085e154c3f8c83b0fc223aa1d4ce1916760d647138e2d0dd22ca4678856d0ad6012459c8d1b10ee0e441618e1f0fe2385447683e119823794b56805507511fc63f888271bca0f8c66048778842110cb4a8dfc904f15ac2b383d90a1220a4413885d10ee1a5259cc3591c4e2ca459c8cf096770d647138e2d165233c42608d1b1673092c59bc19f1b5d23261f088c896530d6452bc24d1c4d26f62b6856b0ace341462f8c650dbe31824bac52918c52426046856d0ad210acb4b8b388fe315ac2b383cd12ea0e82300ca5716510d6671689bd121218046e48cf1078a172c48b83591bf9180648483c5137a38b430083e707c233c470f8cc11bca0e843f887eb0f261fec3fe949b2d5a346a3fec42108825a746fe4601937a38b42b4856719e2385430084210882112c6fe8e192d3a12ccb6587fc8c0338542e989091c5a17fc6fe8b37078a15ac2b38509104a47043008d7d1aa52cde25d949b1a35296634190ab24d213742958660921329646e489091c5a172c5a387f7097a386459b8d1b12122d1c71685cb0fee12ac48b8b3b1c1e302c5a7900d285d30361e48e1e981719a43338db1169f387c1e48de4968f26f46784b3b921229644de8e2d19e2372470a85cb096e1fda484c9091bf92cde52c8909137a2cdc7164b398ad2159c2158554966f33c46fe8dc90b96130c3fb4a59921226f471685d319e237f452c94411c3129662b4856708565a743fe883b2da6346c2608554921326f47168cf106b2543c6e443599c3e242470c84451abe0d6426184ab1a362d1c707435980720d646f28b370f1e296259bc56b0ace1d3441496ab1c1e3d3c70a83d30a11242601c89090fca1e4c52c47f7884e5a743fb9460966b172c7b24b3199e238642188dc886b30f241ac8a57a3da0e824dece2d137a295c5984b338342346a598c63708421124228844f1aa637f46e48e190c0212f48e087db11d52cbe1e483a094af516c52b4a59922a363a52bc2771b9219a432d8d8f007e38b470f85bf0576194469f85e11bca34d403485ea937b4ebc13b8e2d0c2e029404e8a5714b202544de86091b9249dc2b994132d66330468d84c31c3e0b0c46b4a598e1215b40dc81c50dfe159c52c91e3190d295e9d7809d014a185c384856d0ad2) (ReplayFast.packedGroup 6 0x427a385cbc305f22aea384c5810e5e23da375d16f0dd645c2382cfd52a4d1bfe09c953c82833b940a08f308de7153456646ef8d6a371a36fc5e10ca119ae3818e588ccb189495a4653892e545c8fb462b80760b0c4be947f0f1e165c43c8dd0894f129c66746018732471a137c5a90cfa09bc10d45f58a6e5c7c36c45c78d020b24b9c458780b2016c0c54579802e46a22b7ca7f0c4e2a2a2b6cb810c4a2dfa2b5c89d2792087a2b4c4e90cfe54ea20cd21f0831159e1f785d51529155e1268f388aa717244be86e90c5514be1538fbe8a1b0b4c19f88b08a1700ec4be87910ee60b0c8ec4509ab7613d60c681990f59108e21190d689d73e6c67f4427884e22a400f84911a3d139e7288dfe895f234410f449ba2c2432c7d6911b1b5a3aca248c2610465043e5c3810e891f03bc4b244878ffe0044a4444858cba0c2c17e82f709ea2a12112c253044a251a21ac00f2645109e131958a884b40cc7c4403d807a1dfa1ffc03d0b0d0e8601e9330871300f4a0a431d807a4e7a160c03d0ea50a5601e870a852300f442b41b9807a21520cbc3e72c51051e02d9390821f37c45c481971705038e86f82b120c102f627986ca813f181c14a809f04fa051c868866700360f94924817b017a4d642098473039a06a400a8f2d27fe1d5205ec60704fa199c20d814707ca492404f801f002e003c4e4801b0cd222ec4e88998813f199c0a382c107ca067404f8529297a068c27982910a7a09f42ff860713920f14334827b113a06e4152833f05a642a405e831d1ede0c7413e90d101c6043c780431d84fa43440878cd481c709ec13e90d101c6043c66a87c5183d038e036810f01c506e613e90d1064e0c74185926d2e023f145b481b9143d0c767bd8fc51a250b06303829593921b2a148c1470c0e199c386852f2e76430423983e52b72158a0a3c5ff0c0e27241f6821f00d2051a0dcc0ab19a9051e13b8d66813f027c8eb410fa02a09f486896110cb60fd401b8e77047e40fc82689ef043a043c7e988591856015c3a392d31095043e10e83b50c0e196ca6785f52aa619444e4924c80c7018c2e8827d0036043c7039253136e5d3435786b10d66181c3168db3028e126c0dc945b052a5a7c14891e907e50a565e095832a2a1c6c8b241b9821e381c35986af04fa006c4db862d1b66018c9298607028e126c5e08d5a828f05ec911410f80c6174439c827d00361b0445e945b0c72112408782bd128609dc9d78147037208742f6821925f65df414a934f0a310a5605c801b016600a406d863b133a123c809831d249506e613e801b0e72018c36088bd12860af410f8d951d265b320a3c2bd04fa006c10b9517043e365474992071c85043e03186c10cfa0b7a031d45b0cce1ce413e8277275e043c031866b0d0a36cc36389d10d6a407414f410f84ee1ce413e85eb0cd616da031c9d104ee4ebc333827b0e7209f416f86af0d620af403180adad3e47a410f40639b6616dc35986af113a185c00d8d6b0d96087c279804123d2258ca6c9559064a145c249829518de356c60882cf20e2248a01ec3891bca018c01e8e151c3e363c0568dc907ae043c1608e0f028e12940dc8d1a858300f470a80ad1b920b0484490531a3603f425f9442821f387c031803d1c2a02b46e485c31b1e0b040878e0f09b6422482984971a3603f44a481c582aa44aa087c147084e346a056c0ad05820124076c3e12619018e6c78cc1007a385405680411c3e018c1c482c11bca0f9402f80ed1a36241c3c48811084a383c26d90531c86043c0898fcb011503b605693910af202bc07640638582018c66094271b91051e256969b1115018e70a803d80c6387c0e28063028e12e401e856b0ace0f4c9ce83a2838b05646c74147871237946e48063015a0b042b5856728be17540248e19096a0e841e283e31982055c28588250fce516c8c591c10842389c1ff8dfc80c7346c03181930159018e03180ad0582051c059927d1b91051e0a380ad008e067c0c381a111120494a148dc9015a0b042ea941f231615ec29a96c0828f0e246f24063838a346c05680630326051a031c0ad058219fc93184350036042c0238389012200a40318de4828f02b40a381d31199051e05682c10cfe498c1c481e3028e139c3f4819f1a9608f46d344358216011c2bc818703263cc44a8814703c507160e28e1e88571d5c9c841c587a615ac2b38e0f093e3fc43f088290a1106e62e08033070e1f743a587e110761f6c40880ad014a1c242b481b9038a1bfc2b585671c1e121c24280070b2e50040cf81a10bea238c8f18555049636da1c4c3891b923034215874710b20e246e494351c3d10ae1c48dc9165e387a1c4c38907430b042ea94af01590e260568049058217541e28e1f0742516c3ff918b0fd6389c21083891bf9109e05681a11c3110962569698815b109c056842b0346346a056c4251c3202b41bc8b310ad2159c3f88554884b10947138e19084e346c05682c1094a383c33f842b0596351a215cdaf049233c2213ccf1015a00e42b485670856389c21984271c3212fc3ef8b48884f02b42158e270b8e0b042138e0f0cfe33c42b685691c3e10d46f284911c2a12e41e987f71bfa5cdc6a08529243a0eac62244918856389c70f84351bca0b042138e0f19e202b421985c70cfe0de42b5856720a6136c0898d411216)) (q (ReplayFast.packedGroup 6 0x9e20992d9011606c404483e707ca00ac00d8133039e042408584710bae11b4044801b0816271c387802688e3022c0d8808907ce0f940e7846d202a5842209d2d9011606c41f2808907ce00ac00d8133039e007c9e286c304d65cc4453971f0b72351cb7184130dc211be98d9610882702241f293c50bf21b8a0e7d2d90056006c099810b0032145c38c864d0c9e5504a4c81cf08d6417c90684570dee356c47b41cf8e3204140858107003e11bc0c58537250904ce48b813283631b2c04580830112006c96c802b039e104ca14945902662f044b19751043a5d34929867b2d7a11c40d1886901b249dc28786cd0362175422e88991a5e484a238d71706425932209c1cf0116022400d976704b2133c4b083ad043a17ba0e7c08b0106022400d92d9082a3cb4b98408ba5b200ac2388413039e32f404541cf839e035c9c841cf8036073c932441388e24b64015975b019e249c484974d0d96017c3cd82cb11123cb40f98413081a158c7694471a5b200ac49180cf08e2249e0f988b688e3248c06792d91212017cbaf84710d8e1cec28c84e3124e06244684927831628da238c0cf0d861a8435182cb111225548828c6d04b25b7c8f981f908e23a9a484c0cf12121a8435182cb11123fea491d2d90056006c04592c900be32f448bd42d25752426aa096d491ef00dc79d48cd8cfe34ea013c5b9043a009a463c5df069d038e3fb80e2917b018c9a948a9877e14541e1489f8d6a256a446cb75157a0be45e248858a0e059c8a4468d817201322ddc46d1f620424346449d910a12742dd83e3043a516c78783c521ea43bc84a8fe3006e215caef90f90b8e463a24ec49d1e1e22143ab90f7008a231c1b8c889012a061c0c989b100520dc41308712911708747f5449d814a386a1fec49d07f922167c485bb07c60f1487a90ef212a0ae401d95288ca7102c86a45bb808a594487b85bb1fee22122ddc88b1f1250ec4b882d721f2194c88185bb2135194e37484c1173d16ee4458f89007650ec02291b50b7643e416b897123ea273c440878921f608747f4865310fe41b2445c0450722221405b842a910b0114b288e1a910335844be487f8f6246c416d91c5000e083242acf13049642e2372c2c728a11a563c7878b10f21d2c34a85910bee1b9c372885490ef173415d9421288d215e15d952890ab176c2ee83a0909731e426d94751a82472241dcfd507d91cfe2f3873e87470f4c8d7936d07450a8600f9509054120e61f6906528e90fbe28a905b07dd20de53d8a8d066e29ec50f8737151a371417a926d150229fc29e92a9150d05967c1816527b520c63fb8b56905706240ca81e290271cdc97743eb84ea09cc517957117422a2c09c8b7103d2083c5d786b505de4e1c398822f102604343ea8b7f109201d427f914907d62eac5ca873b0cae45e444e8bc90dc222a2409ca8b04e62dc435a890d17562e748f28bae8d133ef454b823f1ed116d6a3d897c86af3cb40d442e7815e24ec809418f9d5e4b9c8b6411382265572048c2e700921ffc04888ed06ad024e7d4955122b9024689380490eda0b5c167949b2506065cb1481a1032616840c783c50a221a24a6e90310b6a1c0405d809101251c068a09173233a3aca049c88918e2087c049858d0e1a4f32344c2d7030e222407780af0e02265c032821e8a2336749d0429b85361a2414f42e78092067c0cc881303b6515447687ff0b420d5c19f82d31a3e0a8c16982e7043d0dde7d490c722ba3abc8b6816d22e10c4e330831311510d5e0248357032638d445b810501de30421abc18f28aa16840cd804906ae144424c801f00320ddc05d4511831e51542cf920b25ea066c1ab89d3278625c467d8b8317322e3c28893f286af063ca2a859f0b42516c0cd8049031a066440981db110233ec1ab8fc5118614465cc8b830a922e7a1abd4dd06ae36020cdd2f5031e145c2b1418f80921db428887ff23b64dac8ee859f034206940c780dd04fa03bc0cd882b25be0b5c50d8937289120ae057841b2a8211ca0c7c511009220ac0ed818e90571fb428881a5034201243ff91dd29ba38dc16b819b26d6354450d8ed5126e38122d2c93721ed144628892830b4a16843b68193105601244dc87ed0b6e076c7188ec68a234bd40bd80490eda51543ff85a10b4a20ac3f680bb0b6e36cc9538ec7012249844408511033207d450d82d7053a4ec4879482b82f603bc07b80af110252ec7c093e490533fec9f2482787a23eaa412d14722fe0f4475c48139dca06644dc476d87c24b043b6881322c20f84682476d87c2136c3b6481387c24bd4682838f0b3a0e4400683c109b6093479b47fd9d7239942858ebe8fef0aec858458f8c6e58bc806900a8b13162431b81f70b1d16262c4801b0fee1fee31689b68fef59742c4923108960fa4222827f2c5e472490a8ce28b1302241f9858908964d723f8d27509ca34023f6c04919dd17162e285930d361ba4339915c8fd700c475947e1a1ee1ba4879406ba31a01aa37ac54f0aa22b82296c6f51d2a1bc41c8838f1fda14b400885a12ab11f7e06180e9250e4ca23d7c929124d0a463d782908eff0a9433d477584e64f223b0c1f5106112461878d8d012a16bc248819920c51d566ec8e5e8ea7202c04e8e1a8e9b110c024809700d217b40fe80bb091e258c07b8e4104ea275a38dd517042e) (q (ReplayFast.packedGroup 6 0x284c50a8a030ece27f2548c1bd27ed2a1604a832c950302441f64a7f8b4e399a3f0c7e121f129c6aa09296819b033490c4a5794c6343229bc537048209347754a37896612848ae4a1b936e448243fcc9918f64a5460f47238e463c4204dc08901351bfe155887e833711340cd44f989f21bfa012c011004928262df8cf68d3f097c34f4947801e251a3f8cc850fe115e6006857883af07240eb44dd83b613724f4c2f90735265644489949393180c58349c7878a54524e0c2a5268926f60ed8dba89bb072c718409b858a0b2c152819f043a006ca798043025e47bc0d1939100520f1428a851713a20bbc4e5809b1f42115464586f71e85126633486670d06126426e8d6c934325741748312933b170c1814997932e3f047cb84a51f69265e89184bf22f525ee65789068a57415c13544dd8a56137416f49758f361c6495e47f7914e5b1a2d1c7f70b4523de3118551104b406472c480fa50e4faa379c72f2b99163603a8f07037e325a1cdc58d15a62b5c379882511ee16344078f5915a60e6c56a928b0c8a09d453848f795ae0e6c3128ad4904b0e6c4078aad0b1a2b4c56b8ad514120cdc9c18acc901f16345698ad70de616345698ad707362b5413c8a092e3a59c453f458d95ae0e6c56a858d04e6491c538928d067a2a822c6caad03ee2b5c19b839b15aa1894566872d0e7616348e893cf0a7a144c5688acf08f21dd671981b311f501c603880c127f113ee6c994e6873709ec27d839b15a62ab45668aff15ae153419b926c89f70e6c569877509e643ac27d477587362b4c55695e5066e2b5a1cdc39b0e023674486439ba42a2b3c55e877515960e6c13e8a09155a09dc8dc8825101d1dd63ba9690904b1f5c4598ad68eeb018c4ad8abd04fa282413b827b14e22ab43ba806d10661da456b87d311651dd6aa18e95047e4b2c90493ab002e3562394c23f25951c0628b858888df0154a01410f9012377c0aa868881c31ca4070846f0d960f9c1e2810f12b60a943b687012a825af428b809109e659c43ba81a31c351dd616b832714391ca6070846f0d96145c28a876d012213cc4e8810f054a0f143ba85a1104a1bdca5d967124c61ca2412d16d11ee54a489e472985a60b5c24b83270e511dd623780e10d96145c28a84f3021e4a0c16982d7092e0c9cb38872999f639aa237c10f12b6175493e87ff0d425154009804506b659c42378e8b04fe549cb08446f81c24bdc08796710ffe011410f80130022003c93e85d528aa256c2b18d630eea145436086c32912205c12c85e704261ca48fc846e902f169c6368ce48eeb14f47b68ad315ae2ab4262c33725f9043e070810f07ce0114626410f81c21314279810f2e321dd46aa827b0baa49f413c827328a2252457e477581c21314279810f2e3209e4139827b043e1dd40068cbd0ffe3f1457e47758e7a17ac2c2d71f04351316087873d0d96494cba6974b24fa229c4cb829f00321dd2087c95b098a02446f5810f098a038428b809109e649f42ea85ef24be51444a48f2516ca57941938e28898b043c4d0895b2e9a5af493e80e1078a131486291671f4e17bc01d82b91f1a475453f8b8517122e2ca94947f1eb205342ee935a898b13142f78f8d23aa34ba262c10f24fa17540708f7d2186128c5668f6d07c65b22087c4c50bf6012c07086cb13a213cc28b93b928b2041479285ef220e37c4087853d297513167e28b6514fe3f1407084c50d96161404892d88b0b0f14365876d07ce135674f95291d611316070895b00da3db404885150a2e2e0c5c28b8912f60c9c70d40e192ea23b407041759aaa51b2070c9752dc2038404896290eda256c1c783910b3e1684007801102ea131439e84d512e20b5c5c68b8914fe2d948f28b8289ab0c9c26a8fc52919135616984d5051608e472d44d585a60a8cbb68e5a898b40e493086f082eb13cc61b8c33098a2dd40ba8970898b30cc61b84f305ae05d61938d330e7a30ec7ad8bfa81c325d4b7096290eda024427983790a261cec9b3838f1a0a0e4436385a12a82274400886a70d6a038429e85850a5a2af45488c351866135440e8817098a04845ba850d02e903864ba8513072200441c785a124c25b846829367012258a496c876d12b603848c1917f21a6209442b914681c309347828f2b1e8a395c0708ecb07a234b24cbcf6d129229fa4bad6e10d951dd63ba821e92cb19a43338277043a174c6ed87e7001a15aa4adc6370cd2199c2e982770fce00340228951843e18e498b8605113a086a413d4cb1015028e4138f9c8043008400f800f12a202240514947803e025447049439c92381249dc5cd0b9245da494d0c509723df2491cf7d057e427248bc2b9056a3e22484c041033e1d5c1b843a38b820e8a36dd62f29561b6a387c9c11e3d1b8e9878fee8c9f153497e464b83ee158492c45f983da079c55c45efae022d3454945379e9a08fc82a44cf97c62a7c17d8bb088e3229c6a344138e764c721e0c5a90781080e3fb9106839f00fc01b8f1a83631ac4325413380d222a2013c0270062022e01b8e54804f022c0d883e5011200ac96c801b026604bc04581b107ca02241f3802b25b2006c09981cf08e6073423681090216041c00f93c50a2e104c4e8802727560c94101929704f6027c14e80371e1d080e01586370812111493d8327040614fca5280371e41) (ReplayFast.packedGroup 6 0xca4654815923c25bc419b82c91f110ca61de921519322b8c10a83ef193a0ca4230c52303d50ca628a89dd2ef23254194838d0262021c34643ef993a1a3c4ee8b9d2e3e4a6c17e81eb2572123464a421595c6145464e83bd0d1e494c90a8c992ad25d9c2ea8b9d27aa4a6c19a82fd0faa07ac95c9533101a244c10a8c950a7a31f452f903b2a9e4de41fa8fd508c20e641f743298abe103c7e8863b24a64de212ac55b04f230845288ae305fa2e740f4832517e632741948223045e1f3490b87c104aa5554103828105dd2946571827918420bf45ce81e90ab606f41928bf3193a0ca411186d5276608ba184c1ed01ba0d546548ae305fa2e7413f86b5041e0a3ca7282ef03b60a041458bf3065208949e38c9d04420c241174225a9de08924f4d1750a16457a26bd4530ba6510426b43bb89b60eea486d1191fde348c74b46fd9d9208fc7b046d38bc20d3a354c05f2335178e5df86ab1849135eb6981ae87b7092472a43cf8d52178c26b437d81c213cc9ab80e109e60fcc1f4808327162bfc38096bc863f2a041f841eb83d60c7ca588637219507ae18f827b181209dc141827d14a207b41be8c5f03d652f4989969118d2318c29e861725e507ae60481eb18663194b3c8d830df90df60f58c3325ee0e6c13e8a51018630240f58c3318ca1cdcb3c93f90dfa01b49f18f2f20550c7e18f8c0906fa09ec633437d863e302413c8a5106fa2f3c4f4967117050df60f58c3304e61ad4ba58283121a13cc81b8c64863f0c7c633835503d630cc1cd82fb18d22f3c19b8e0309e6145c735431f86aa07ac619865b07360bf417d8c6917062f3c19b86b5064a24341ed8c651cd655c437e41eb87360f3c528807514aa319c1be8c090e6a31a436981eb25ae2f3c35a832517da0c7c31a86d52c821f543e68c5f0ed61f0470e8833037a0a0c186865704422f920f5cd5703d51b4e0f58c69079e294452a8c6706fa30245c182fd0b1a13fc90a8c60879f0df4604839b03d22954633855b0c8a31a4a58923c86fb0df413c8a5086fb0e6c1398283018629546338e1d0ed621c47af8c6883d729546338c650e660e6c48d88470ed207ac1be8a511c3a030c549437d84f207ae52a8c6718ca0e6c0f583c5079e0df4528855b2962436a1beca5518ce31941cd8c09078a294c17d8bcf0d6a0f3c73583270e66246c4238769108a1de40f5807525de38741be80a5037e0a0c0b086d329c9295613d8c0904fa29441cd81e700ea09dc14188330ed21f4c1178c6894a731941e7967893fb1cf44fe49f18d264e022c3c5872721257610e8e94906f167c2d7860721a90c6e18d827710270c6c5508e95078a2574a6c93ab221a5af2190c4211ae90c6e18d8837154209fa18dce95043a25741298201154224f474a83c504c6554c190831b076a073c4f782050f1246c44f8913f1ff246f4027939129b2204c1268e1690274bb4295976c863724f4aa9895d04c6094c1da89ef14a6589c6cc82b90f12204c8d88dcd227e533c10482d905b642dc18d91f704d644e4440924c94a72a8474a83c5151e29524f8cdcd200a0f247f749ef84022eca4aec201152d21ee3218733271920deaa9883706432a8474a83c5056a0ae419089f0906f0f145508e9525921cf4aa98355040259c410e83b5039e08143c787bd05fe0b6440982db216e56bcaa0895c902740147f78d3f1ff10c86547962684032a8474a83c50856589c49e83c515423a54a6c80411be6218c43d842b084202940369553043a0ed444f92c90a1200ec5568d9913e25c5c3c887730fc627bc0bc8201249a0b5c4e88a5323b20c848fb9112840309fc44f84f30d821b0c1008b53143e56bc18591eb2dca20dc40985648403227c16686a321fe08024f7c29d05ae0b3435082a290f7018c70b893d078a2a8474a94d91be64d3c76a824113de443443d4aad95423a541e28aad0a1227c255ed4cf0ca12ab615b955295433a5407a8aa1157a385caa98a97155a24f415d82b5249a27c436086c306592af65508e951c2e03d4aa9801f152e2ab415d82b5054e49344f881df216d2ab61269099155a3c6a550ce9501ea2a82556cd3f1e512a8604e8a9793de39dc11f90ce952b45dc1268eee951f47bc9c8494f8e7a40e23bbc2331a5251d21cbcbb5151e13f45db4021a6ba022401083bd072e174c10f8d8726110e5e044802113a209e49ae809d0eee0fb4225838d072e1e0e77894cb28b23a321cbc08926ba1ddc1f6844f1bae09f41c682752c5e1e0c0f98979072d1e0e044821e8eef09f42d9900d0c66181c882808900420ef4244d275043d008613e85b3201a58bc9ae8089013a174482b96c7224255e41358275042a0fc4227838d0042253c97c43bd8a2a1b2a1ddc3bb077a16a4b52438982124ee2192c33f0911041e0fb857a81c7157c954409b9aba3fea00aca97278a09b454a801b0c6e0fa41f68421298610242228083010e3f545508119002a08744d8810704fe4e3c4e89541064a11cc0e690250136143c44183ed00da0fa427983c50d8e230435380e30a7e1e0c4188aa305063b745eb8aad1992079c3228161206e1ddc1c48bf0955b326476e85431929038e0718f4295432a5454b83ed0c6e021c04184450892006caa08473039a26b254bd54108d915d62ba95df1ea92a562e989032af211b2549c273050527f64b086cc8ecf)))) (q (q (ReplayFast.packedGroup 6 0xa043e78865033e037a054c07117e2326c36a814f1ed6307c52e86350f9a1f04186822115c2002c3e88779004a046c08c80c90c4a0a0c37d8c7b22f23e1c3e280a91e05046e36a8c1f14ba18d43e687c127ee0a043e78865004a037e27785aa80172e6c038814f1ed62fc457080df0016067c71a8109020a243c7928bd88017053c60f8a5d00e22fc464d86d51ed600940f6811b001614f4332411b804a07ac31180ab068618dc78a400b95c22e6c0a78c1f05fa01c47b58c9b17e229740128343232e58c4005862505061bec63d91b7255a0cbc7c3964c81bf2e6c0a78c1f14ba01c45f88c9b1ed600941a186350f9e219436a8f89058616aa054c1ed068a2f643e281370582037c0af4071829e307c64d83370152326c19f8a5d029e307c0f68025254a1f3c43280710842260c3118c930dc255dc31b87c5213901c60a78a5d183e07b401292a5015201c40f5811b18f603140a78a5d183e07b401292a5015201c40b781eb023631ec37d8625193505be39a93048237297400d87cd242e1f443db833f03da046c110826d24860eb41d583af05063234115822d1e5a0964168828105162f643e282e082370cfcb2f817d19361b4438c8d690cca14f4b2d40a9829e09fc5cd814f183e42f40548025029e307c39a8a5d15c22e6c17e89050faa20343e681ed068a276408d8139048621fc63d864310e61becb1980c5115e367c231839f0b7a023401682c119ee21648e0874502de5a22121c0a900e2036432b93c70456083c0f9cff30e09046e0388c8d02361454b0d40a9829e307c5708b9b05fa01c40548c8d0666598c08dc025029e307c39a8a5d120a1f54406887f18f61bec4578d9f0b7a05c2054cae117b200940a78c1f0e6a2e6c17e89050fa621b43e788650fa21edc1708b9b19360ac48724071804a053c60f81f317362b84005ca5d03da0ccc95287d310da1f3c43287d50ed61f443bc8c470e6a276417e80751c3a01c4a7481bf017e02a40af811b1936002c87282931b5216fc34885f10c7e1e1a0f9cc47004a29740a78c1f0e6a2b840bc833f064a2f643e28c9b25ae189419b84f3213a5d9c191414f829e009439e827326720a0c51d928d14c1053e09a814f03e60094b8b833d06aa2ac41398d6f050640dc27e8c91251a2fba0f9c135004a1cf40f942158d1e16aa0a7c1350e7a00940a781f3993609cc99c8283251a2fc20a7c025026a33241aa8ab103ce1cf413993390506090c0618075237504d6012813514c22a4c0a780c304a60d54558873d1c3a1d8c90b924326722fd209ac73d257e04d401281eb06aa2ac40f380ab12422a4a09ac73d026a4ce451d4135826a00920b5d28d0505053eb8c8c4a826b4a3454940c9a6e62972012cae3193a053c6108731004a297c0f680c9189205ac64c8135123505ae0b58b9d004a053c61080c91892297c03a8c9d0e62485464784ff027207cc1928bf306560c2497441f38192312427f8025029e308452f8c9d0e624b5c5ed416b804a053c61080c91892297c64e873127aa0bf43e887d50ef221249589149191e485464c414f84aa2b8cb388b9d0e7a327439780c91892009452f891b00ea053c420884703820aa43e08769056e4ce470e8a9117e503260648ae2826b21343eb822e8193032464c873b026a30840648c99193a009452f81e7257e07ac19b94b127a64f3c64a413584aa0326064813518fa15dc0128a5f03ce09cc0b582830e7a327499c85812bfa2fca0b5cd6f194503260128c2114be15dc18496790192328a09ac02514be079c09a816b184207ac64e86f306ba21320b5c1f3026b085461081352ce22e7209ac215184209cc9c48283042a308464e8339026a05aa10ac3550716327410a9779192908562bb855f255208545f98ca30c210e2e0128c210612297a12acc99136607ca0b5cbf30daa07d40128a5f03de27741ff816b02e632542af82150812295c12a81a8826b2b8c09a8139236e323a0e0c1ef1236070462143598a9e46b212ac1f304aa0694b8b4255854a094ca228bf3004a297c4ee8255192a103c959840925ca343436c91890716114ca4c8d0a84ab1b5411181e70a8605cc7b39027029a0ffa0f9cae303d609cc0128a5f050602ac0f3931503d609cc64e802514be02ac14180c303ce06b464c91570e8652c43b287a104a2088c99c8bf2835b1cbc2a78986804b09e412a8c21035a326464e802508c106b6abd802503d632740d682791842148c64c934b035a2b8c13c8c21193a1cc46248c8f09fe04e41a9811903d200940f5852319321cec31b94b113220cdc84e8c95251e0d620d6c1ad04f230820d6c35504a9009613c81f3016e0fbc0bd855f035a26ac2ad8ae3184207a44ee8c9d045e1f3490b878317e60d0c7d98025026231f44d2840912e91e0e3ea880d0abe156c95492a718fa0fd499443ef992a3084571878307de31243e38bf30f5632745ce8a731932141c2a190f08f8f156c94f8a7319310fbe3c180b703e63254610855b011200844bc92ff07de31f43e38bf28f07308429e85611932131464e43ef816e3a2c22c8cb3083e214430987ab0f05095612a8ca88653081c10f4215875610249b840c98a2a327490a8c9918422b8c10a90c519520bf4b0d91e12a2e55c45ce8c7d0516081c1418bf30c8e032419588da842b2b8c64e921519320ef4610821507de) (ReplayFast.packedGroup 6 0xb6c0814287855616fc33a828705b61bfc1e287b92c520bfc4318a9888c301c41528461000200dc7818ed91dea3cf416d91cb0f2e0832230c5cd054a08143c5874b08c2420c7ec8ef511a60f146df824d2109118615285cd040a1e24230882f054a36fc6f584639b7e173410287890f6246c4231900505b623744c9915f119244fa231c5cd040a1e2437f94951db111868b390010dfe4312158c68f043e0f8c1f382b121890ff67ee90c52186431c82e83fd2165114e9ee8a8c856f175437240718802446c15b8071206a114c152846121ce124483982a72149118615a90a488a711840d2911908c2100488d9117033e3e3c229911d139e4292229c071206a09a42308071206a03d44848f8f012a535c0208401076a07fc27a8199034a00a488b845301fa5cfc66d826109521f6488944618802446c12590e6880344640389035076a118420089d120ae19f42e8865b00c62bb40e785d90be621843c9877f0409118633395410ba255e2200d119214a01c481a8b1f0c1202740ff84010a1e4ebc9d5973f0cc2073c00b879b12c25d242e891090636215c88e440180e240d40ff8401223a174413582a8880301c481a825f1fde094c852809d22320aec200967325da073c48a95df0f120f148d894d91219100634786cb214a0aec88c8071206a097c7f785e104a60ed4a848401222e11840e789152bbe19443c4878f0636196c8d888792c5e243425394672225118685282bb00e240d412f8fef04a6446458f80632c5e18dc224857308c22454aef8789078a0c6c8d894d312191186038903504be3fbc12983b5223200c43ca8e97078a534c18d4401880200ec0e781a11f1d100685282bb223201c481a825f1fde17841298b1f076a2454aef86510f120f1418d865b236258bc31b890d088a15cca6942b7849a3c6a038c2412236429488c83b50802447436582bb08c23e3c48388810f121e3c88991b10f7a0adc16c86b506024e84038962f28ce087437142b7856e429488c84611f1e241c3c788790f121ec41da8401223a0aec4409113047a439c8fb90730dfe0a24a0e8fef060a13041a1911703ea353c0c8827311450ade23190a5223211847c789070f1e1ef4200911d05760b641808071043a0ada231c23d21ce100423082d3214a0ed488e82bb1f1e2204889833f28ad0ade852911908c23e3c483878b0e96100415b821e88c308f48738221033e39da200c241223608f4873840108170b2c33d44018482446c11e90e70ba2100437290728803429488c8f8f120e1e3c3de878923620ae411e90e70442102c18084011ced102e7c780ff0502090488d90a52232241c3c5874b057217441da82db1fde102c82b957904d644544a0912a881707f432d86670cd216442f988a7078a0c6c2ec96c707df41048e49500856f44647f7911d0482446c85288d30636017c1da85e10be6196c1e283ef22260aec11e90e704424034b17946728ca0efcb3091152a2e45e415b90730dfe21d420542b7858a0c4415b84af04fd102e37f82db283a1ee4282830087df44642f08241214a0aec1da823d21ce22047c782c520e61bfc1f782db0f72216443a82ff060217cc25381e910491006852894100e2445407a821d0a123fbc1f282db261d0fbe33a86ff197d0f460529610874b415c2e883a4844f09f411343c185720a9c7bb43ad85c20eb4016808d0b9a08143c5874b1412256c22584210ba60f44b69965119f63e74006801109b60f0493043d18b9a08143c5874b14121e248e083c507c21e7c89e85950b2e10142a39324875b00b42e682050f161d2c2e98f7d2da60f848598cf721910b864ad8421011a0e7c01685cd040a1e2c3a5878f10f21e248e085d30c2e0eb49f785990b2e19bc33882e10be6164c20183c50e5a190cb698d1707410eb64ad83ad1f560eee22584410ba65b4c010801b14c6137c124823f21ea413458f882a875b0e7c01685cd040a1e3c43c895b089645b4253915e873f174ca12830c87170f841dd430d9d6a256c197844b061a398c2608eae861b256c1978755061a112c220838b073e398c75785211d550e7e730850b1d510e2e4ad844f065e1d542e6830d0896110421084f3071639849168e7b047e1a2c73992a70c12221c467438b9d5e398c0468e4b0eaa17341028791107a1d7c3b98789238223f49168e7d0d16146c20085590aaa1b9c6e2435d91e2087a197ce81061a174cb6983e1078a256c225844108423ad401b85cd057608143c4878f238221e41978ea51d463a74046947f0b2a165c20293ef0a8e1a5a197c03710ae3ac2186c95b089e3952184c9e91f550b862e1879f0b2e1a6a168c3d10c390ade16b82d30676515a158d13b20fe456c8b5900105563efa154c609136e52aa149d73114350a2e13190d884ab3ca48a0842d226d090e4a18d811c3508b66e789e084572024909815d1bbd05f6280802482df1c8427b41659fce3f8424f8fe482bf3824a22894c823716bc20593ec81bf05947be40c984da2622054cdab1d6501c674b81551f1d002e0388bf1004a053c60f8a5d19363dac36a86350faa1f3c4068865001606f40b98c93265a07ac10a89d12a9e4acc1fa929918f5002e005814f183e29740388bf1193618d43e788650f9a1f0436a8f6b004a4fdc14080a9019216ac34782ce8193297460f80250daa18d43e687c127ee)) (q (ReplayFast.packedGroup 6 0x86413d831708d211dcaf28c231576309c5238bc318322c9409c86ab0c8e49bc1718f490b5a1ea447281551032131c7634477985a2d145ef8a6719122bd417d893488d32eec44a8709183e2adc5df8c17184a2c8c2f1926f0f52207c27c847b185211dc686400d82de0034010801b0ff5003613b86690cce05bc2e98e2f0fce0f8c006895087df0fc43f8821e82df05bc4ad934f09d205bc333866907de509c986800f0d820cb410f8fcd04d61b4419394530d1e09ec279827d0c2e2eec2b98d210d7a3d4423485ad047e56fa2b9c8950e12291468385ac89d305bc13e801b0ff65b821f7c16f059a199c334847082df15cc00d944128a6174c1ca930d258200442208d8520ae4034abc826b1782087c1f78f6d00fe5d3c274961d1cd205bc741407f8ede01fca9b45738ba60e542b992c08b17165468582a50b1644822cac58b054a44848388379011a36fa2c5c2a50cce19a423882028b0319ec9d1457388960084a0f8e8c8ab758ac23691c91231155e47f88f28a5f012c29745559f8a14be7d4917122ba148e2e688808a4309f4b178637123a534a1c0c5bf058622021a8cdd91ef50d3e03884a5097a33448b1942f2b79047e906852117f601c408f8c310a460e6c61b8e712bc9047e5fd839b03d209f461c92a50fa621b43e692170faa20343e887790e6a190c3318275164e4b8c93785df023e30dcaf285030701047e0fc811f09e6337a08fc5df07362fec0f480dd26960d4461a81eb0272058408f834e8a4314849068deb06360e6c29792672e9a2f4447389570f02141c4b5452f8a4201c418d84f30a5e155438a8eb28aab09f450e452f97a203c407c84e304ea58445328e1a8a431484291d34b135d14860fc831b2eb64d2c8ef8e431bad13fe93f8f4a89ef00cc1c344f5abb6197a277c6271f25137e1108250894309f46ea82fb094112ce2818024895f0cfc92c44a98a9a0092250cbd50c4e2f82089c4df03c6044c2d7893888d32bd4af28aba88c70b4cbb68db90db911869468aa4883f32448508ca487fb167498143db8d3a45621d6c58b1105070603a81c085c309a4124c24928b6174c1d692828493174c1e2927d0b8e528417083e70cf61b0436186a113f60af42ec918f07b609243cf8f3c84d309a41fe83bb05c10ff61dd86ca84d312741fe8e1b128609a436543fda1ea12747478031078a0f8487795291c36250c1349126877743d41f090ef0bbe0f9c74783c521ea1e7c1528389231d0eb6538933a85c3174ca5088890552202a02ec3e3043e01742f692752392086a0a7c279029d012e0388103009659441708e1a865f087446742e180965944b69859f1286242441f821e850f087c4a189091c3509be4a194dd1c35078637686ea8313507c365410380e2040c04680cd833e5b4c2ce804b2c5206240ca88d9019a0e249dc88b7020a0994792821a819b012cb28833f019a5842046c07102060a5c143968f0042174c13783e103fa012c04685fb27721e9c2dd819510d209946f1408dad1e516c13783e7065e52741f083c503fa0a94162808d2d1e516c4ad949d0232078479e916d22a20b841dd947083c3173401882050f161d2c0f083ad141244da0f0ccf71e5102368a19175210e3d048aa80550bbe00c4b12808d0f1207843a39163287a1324531428780e2040c14b8287033e0a941f083e7078a0dbc84c879f24690dbe84c85df1bea4502158ceb522860b448ba4287871209bc1f38517277232f408288691e4a0a1c2ce94db04350a1e0cf81a30bf62744a5d928308b20a1c10182ab8a7e39a2137c04b0baa0b2c37287270d864ee40c487a7290e06540828dc304de1a9214bc10303fa0a5c36582cb05250a5e0388103011645a4045819f0aad017602e806907e1022e04583c5283e02f2085c2c528b1022e045821d09e602f4a0f83f124a60b2c2fd927d03465cc49dc94bb0f4e067c22c886908d2107a045c4f303fa022c14986ca81170b1416582a5293a185c10e83270556022c864908322da3ac433a84b310ed022e2df82c5054a527430b821d0216022c2fb879f10ba39f475788790cea12cc9f7410b8b7e362c74090c72c4a12cc34a408b854a0874085865b0b22516c045886082170a94a2d810b10fa022e3c9962501162452085c5df0b2e52742e9861703fa012c9f784b3052e526c89e810b201a4edc034964700510aae75a9175219a00c40ae879f2c4a170c18185db0f221e2c3ad874b00fa592c2c84297894228dca4e9160820701c408180bd059617eca0f83c50096071c155836f043e530415885c3235e21643a391b1033e0ff4aef82a7052d0ff6000803723fe0832158c2b1227d0a5e83e829720ed0dbe16585fb283e0f1402581c709e6068c1fe83e3043d0aae7ee804b038e3f64153927d0596218c2fd85d50312068c46a85f50a7e400a081c07102060aac0cf941f1b7e33e2066c1a301990ac68af852f21050aae417804b22ce4004862916b283e0b2c2fd81c722b641fc15382db1f7e5a3489d87b307c646cc67e8eac850f524c234826c820701c408182c50711040e0cf868f00e211842fd82030206420c7ec905d1dea41f42df85e1006e0dbc33995df264a194410283c50f1236fc42786192109040e2fd81031e060ac46df8de682071a3c36585fb064e0aac08182ef050e3b6401b82b108c5040e8028f3d22be) (q (ReplayFast.packedGroup 6 0x1c41c387e503461e4c8938770831f3c0c7948f3d10ae3d020b7c0270cd2199c10e816f004646ac45386c11a3905be01394f300e2028c7e28db51f8a009c10e86670cd209dca798063039e027c051827d0cb633a4341849909ba007caa593ab0765027e031802704fa028c989827b02de063c043801b0106258ca79807109e601b4011865b0cce08740d88fa124921c7404f8d5f0ba206bc8cb9755082e0a746f4939505e506c68c090af054a0e6c17e925f180e28fc8568c12831f53cc279806d29b20c8461b8c3114922fec39b8dc482df009ca79802304fa006c317862d043219a4333821d00c65364b7e896122f9028e0138023014653cc18d40a3804624f42e983c5072a009e01383c500463a54a208023057a56a405183c51d2a391402586bd031e05bc93981b102aa0e7a0d8c2d5014505be0d8816e857b3f2474f83cd1d6106c633486670d0a514c4ad81b10579028e1e28e450096028c73142d5857213048e9897c8363174c01186e504d60b540d84027804e0eec10c82df064e135a16fc3c309e60eec10c827b0cd209f423482df147a579495f8a4a88d34afc69042df87760864013866904f60f0c279846903ce11b427982190c5a174c13e801b0c2e4d3c4b08c0105be1b44538868f0e1111b613e83bb0432009c334827b078613cc23481e70c5a174c00d861712c20b7c3688eed14e111a655595e5257e2b121e1c3bb0c5a09f400d89b68777256c013c071043e19a4333802708424604152867b01e70a947e28203224e04244d0402780c6008c1f683b500e21adc333827b004e0a941dd83c301e63c0a1e1c6670046196c0798e81216634dc05589be8777199c86480f38dde2d2a013c023004e44fc79e8eb100aa460405591f0804f196c4e18770804703cc013802304320f9498b8133043d0df604f880a804703cc820821f01e6534c98b8a7101e6534c2f4802705be1b4413b859d284a4c5c72184db09c6169ca59805f04fa5ad4036837d00c653649648bb92ee6008c1d9d0591015008e079827b04fa009c9148bbb00c64b643478277231a185c22a96fd07ea008c16683272c460eec1d9899687770a0c51c83bb0fbe30521bec67b01e6009c1be821f07ca19a4452437d81e6009c08bc5ed026503ce08b821d004e045c1f2864d0cd20aac302837d01e60f0c31c409392920ed4049840b953215921e1c02707ca218c28c43bb912a2f721bec6bb0cd2009c3268117055609f4302871700361b1c12c847085570f9433084e10d51045e10f8027022e38ac270864d055618bc6e341178cd2086408b864d0e2e371a08bc2770c9a4d642b54027804e102c13e82190cce0df41dd8469262e006c3348117183a5b5c3fb86ca822f09f400d8117078511a6b4f94d68787102c1be935904fa006c1dd804312c608646af931721d6162401386391bb6181c53f96d709d647a46ad919086fb102c10c931721d649d41e1805f043d045e2cf89b681e7167463f4027a1d611a42058219262e027c1dd808707c616241e2805f04fa006c32d83c32dae09ec0ea81cd03b626945dd89b901e6009c08b95cf06fa431208bc6cb0d1e494c193861708da2f542f78781058e0b2c08b8d2f0a7a1be2236d0172c3e170c2c888610f260814152848481e70a34079938e88d308741dd440ba1d619a41dd805f24a6466a1ddc2770816087c71583bb24f1102e1f9821f043225921ddc4e51c0d0ece152865b1f2a4e84703826b0d420b8c2e88ddb0bb20af2171c5c31d09086633482e3043217b445f8e93043d0866171821907da08740d842e3849218b4317827d003627aa124c62d0c5e09f400d8580843318b413e801b136e0f84538862f12c21ce410c844f0cce0b7c4538d1d05aa09241dd42d5801a202c12f8ebc8433086453842b186f2040c67d42ab84ee51d433386690e3508662e986e50816003202ec3e100b907966df800c82373ebc86681550561003608d800d14e2256a08dc00d05a6174c9db86372956113c08d880b04f2532a08dc11b0c6e113c22585d329564edc481800d05a6162c413888310160c9c95e87611cd22dec91586370896220c1398637089e174ca55844b1cd207945d58ba516ba23bc58041e5950e141c03a839f2c39046e31b844f0896174ca5593b712060034169858b0e024af4155400d8ba605bc010801b001a240c82b91210c6e55e4a55826b0896113c1c682d50236017446683f1043a267c0108218823700340b7811b22420b3419380210c6e0e34227844b20ae174cabc826b0e0252ac171890300361a3c30b88c127a21cac39e839907c60ecc65089630bca07947b68469155e290c8a28ab888d322543818e5917ed046e0b7800d20ae240c010801b0ba6526431b9579295620dc08d826b089e0e3416a805c85c705bc00690571206008400d85d30c2e11a489086372af252ac166826b089e0e3419382e327a20f8c7b68af7142a1bec56e446982de003482b89030042006c2e986170c6e55e4a55826b089e0e3417188c127a21cac39e8399183230bc8a28a4685c700340b780210c6e113c481838d0036174ca5582d50896415cabc826b2242017446683f1043a267c10cd67104fd00360b7802100361a3c1bc86170cce19a4453800d09e6509c1f0945b0bfe467c33d846d08960e3415e89250e0209ac0d882cd0da2081c19382170426) (ReplayFast.packedGroup 6 0x6c476484b91fe21f943ae812d1a2239520d8c00502e23ca42e78379039e02b40d88e5503bb44bc79e41b184a6034c0b88f29043a3ce476c8005078e3734a9f87990992132c3f18f371fe24cdc25b8f4082e3034c79c80050b9e0de40e78f03025a39541ea97531d9205c425b84b1093e3d0479d8f37196e472479e83f32386410476c41719e06001479c8e5507aa5d4c76480ad29fe15f470582a71db23d0477a820f233104b678180d31e72001479e8e131d92010c096821d1db104b60028e131d920f4c1bc81cf2bbe0ad41538f0f02163bd2080c3cb08dd034e12980050b9e0de40e780ad01a63ca479e9437225e216472a91b1043a373476c40d384a609d40698f03000a0de4aa1821f2a4e01a42f6820f11524724b08800506f2181c31985a10ba23d0470584bd2252212c79d40d3800a173c056821d00be5ad47818f3d1db23b2415c8d990bc204b43c48f372362136c10482db01a502b678181011e7205c479e80ad000a07740d88907043252fa0eec00503ba04f40ec8219854a0a9c76487a71dea010c65e89b083bb00141bc81dd004609dc0efd2012419077621080250c4e0e9c79f41b1800a3c0c79e878b0e9650dc794805f07ca1e243d8821d1db206c40219391211203c479b81c7124e3bd4152851e8363001476484bf095a1b0c79d8f3728ce136c48588be82e33cf405681011e723c0c093c0051e82172c01f82bb122a34fc3c4878f1e5221e41f2812706e6136c76c86ff01a7125c77a40ad82023ce400283791caa3c0c0aa8ec91e7a550c06981a3000a173c01983791e7606c47a082cb02e23cdc05684a5113211740f541b1857612f459a4171a1124cdc79484c902e1034e79e8e551e06001478782b511ae34fc79481b11e7612f425280d31e8106c679e800506f2550c72a8f031e1e0ad4a5f878b0e96164432d8d3f1e52235c4b68421036244a41d38e1a83631084a178f4f0b5e1684318920e824f3d0400283791e6e44a466741019e06057472a81591d9200141bc81cf0086087479e8ed907a60e8caef849f054a50a479b4005831e3ce40d88ec9049206c4764818f1e7200147a0897d0f221dcc89984bb024d00160d88ec91e7a07740ef81010009077e0d88ec9055e0afc77a82191e1d00161548f3f1e3606c4764803b031e3ce48fa81df0f121e4425184b523821d6ca1d930d2dc23cdc79d8e550022108421f83d912ee5d3c79a800526550aa60d88ec9031e3ce478d94411e063cec15c84b50202077a0eecf3d0b863c6c2ea81b11d9200ec0c78f39078a0774011800d00423c0c0ac82b9060651fc429810106aa176476c81df09463e1c372892b1e6d086615b8f1a83bb3cf40ee8e1a81af035cb0841dd8b863c6c2ea81b11d92063c79c86e51dea03fc1578f0302b244aa0d8c10303ba3c6a0c7cf1b04323b240c78f3d0b863c6ca138e551e060ae40aa81012255063e78d8f3d031e0aa415283892265063e7a081b11e36168c0c742a99e823cf40d88f1b031f063c76482198206077602582e11c3506c61e2804b1d9225f478d82c30b9a1e3c43c8cb11e6e077410c84db1ea206c4a798f3e843325f43c788790586173424b941d1de906c60ee83c500963b244be87891e360b0c2e6878f10f232c479b8f291ea20dac2ef88ed04963c3c0d88f35087e23d479d41b191da10848e085cd0bfa213c33a8ef50d16146ca3181b11dcd07761e2804b1d9225f43c48f1b058617343c7887919623cdc2608f3b03ba510479a8f3f06da17f410c88f109b63b6424b85e1263e3bd210cc3c500963b2478d84c11e76510479f897d0f120b0c2e6878f10f232c479b81dd1e6a17f41258f0f06da3ca47a885df109e19d4b088ef503630c3c197418f8076063c7a0862b1e723c6c01d91f50f1e21e42e18cb11e6e31d41ae41018076001c08081b11e6e086472a82a91e72136c79e8f512bfe3c0a154ce551e7a47d43ac8f7884333c6cb90943b1e520f14a948f3c83bf3c6c10c81df1caa509c79c824982b23c0a10cd4390b863cf20efcf3d28863c0a0d8c0fd0202522479b40f3804618da06bc1ff03be0c3c1638011003204241a181f51359034e8448f36815b174405680d328a23bd2069c2a71e0502b679d80ad0ba2218c35296e90a7d02b60119028814712a497e409f95562b1c3e18a9e80d703bc07b936300d61fa2031caab140e2b1c55f914d0df5009e2a795d30de5008e3348063004e008c326847303b64f1413e801b106e5df404f84210c5e110418d807101463ee42d49181054a351c07940a385da085c4ef409f804e008c326866900c611cc06b93c504fa006c41b86390ba217aa031c02700464f149048023004e5df4031842108820c6c0389181054a0922031c0270146008c326847301ae09f4bbe809f00c6087c1be939081471934056409f80460f14960831a80c74b6403180270046193423980d32efa5d04924852904fa006c41b89b704d6256c7e280710aea36d2031c027004619348538472804f008c13e801b013e06c42e889b70c5a5b24031809f04fa006c0d885d10552028c4db862d004e0e4c70386af0cb601c473c859110c21e4ca5f82a51a8d06c604f86ca82df20cc95088b2813f009ca7980a3004609f432d83b5013e018c0e7816f0b0e199c334821d043246ac52c81b1244e48cc55e9009205a068c89341b1876a))))) (q (q (q (ReplayFast.packedGroup 6 0x864a038037078a164442f875b00fa05540cf878c806f005c032961101de501c10c95e9006e02d41eb807101f6024205ac27d2c2203bc4a1910b04f202d4a854065843e00dc00b827d04f200840328327022e0144b118dd7019a1ca45638c032832542c17e873b203e085c6988b7e819b008413e80cd29da352208bc327004209f413c81dd01ee03bc45e81a50af650644f3831b1f9a5502032c2270ea500de00b827d04f25d6c817961d209200840ee823d24ce506200bc275002e03bca2280f7043e00dc03287f8806f09d46c085a701de03dc0ff821b115a3cc200bc27d04ea5cfc04e80511bce00dc4b3801719f25504473821f022e42642e1836f0ca1005e13e809d00a2259c13a8e1b062e00dc91a95d901ba09ac10f90990c1a170c4e68317046e553400b8f252b2651d4135913a843337ec759420981ea2a84b08973f17a1080604a877726c64c2205ac0b505cd07864a9868683bb0084a2941d7808e0dc2095c5cf01d50026004812a83873bec12690908247048ca13952282e30c3c213412d863222d2091ce3d24260f344ac410188c60b5a056c77d1c7a484c3d7868909720e8a017d7630956130c7d2402d805a008c84c802d004600bca03405383c21f82016c02300a658440568053005a008c4a18071033e06943c688c3085e12fc47587e50f26241c88540ad815a014c01680230b8609f400d837928be17544a182411186040c7b08101239e411c33f835a82030de40118943020600b41208f610572442a056c053005a09f405687ed0482008c4a18379005a196c08181a5024502b60568053005a008c32d8071007e250c12081a50201048e7b09051209641142fe84290aa50406828904b085e1ba40e140ad878a014c0568379009600b40118101034a1e341dc910b139e230a080c023128502b610083c5243600b412092ca80a7008c0178101005900be88f96bc805b008c029807102e2432c016812d1d6600c40178fad0096040c13483e1056a54a48a0402f804604b4759802d02e2014c03885c3024602b4803402d8046432c0b8805300e2170c32d83c500963eb401d802d1d66509c10e91770dbe401a016c05300e200b40118053078a012c7d681710b86034c017900682e3008c6ce8e06825b008c02985c30cb6087486590070bc217cc4308793024e040c14340538b86008c13e865b007e014c0b8812d22d20f4cba98fad0b22011c42f87e3070a10840eb412d82e20774029827d025a087c02f83e52b7504b6011812d07ae0874759412d82e204b40eec0232282177c1bc8053014a27bc01f85c304fa196c4bd89bf1f5a108402381d7a9ba06c60cf8942825b008c029806902e204b41f281b11f5a011c0cf90f706e223a20d8c0231d66170c15c8ccb2a1a53f20b8c0232195048e01185c3024645dc0b8914100aa332c865417187c2541c01641238046196c4be89c50f1601c43a5948b22820e04478916081a701b41e2951107ae0dcc03891612a0e142c8bb402f804600bc32d85e1015a0f141eb80712a0e45dc16182e2815b1784011865b12f6432a016c02300f6093486580232132008c056923506f2386c081807b049a3eb40aa82b9005a196c2e1890705a21e443c591410ee61d2cb4591691d6e048c8b092712109014e03d824d01a602b401191731f5a3acc1eb805302e20ae486541719f5a0de403d8db5230225a425c8421241e22647a7916881a7034c1bc80ad004601ec76a821f02e209348bb8053025a0fcc844802322c20de413b96111c365cfc0eb845722a614ec65c81a3294d014e011807b049a45cc01b82770cb60dbcb088053137504b6011812c82e3008c1e2831b025b5afc82040d38d1e008c28840ad804601ec05683c501a6012c10e9495004642642e185e100f6008c6f3865b0be621843c98101024f36647d64101849a01ea069c0ad06f20c6c01183c52eba5af2056c0d304ee008c03d96111c3642646f3973f043a483ca4a81030bc202b2069c0231b3a196c03d9099043a52542f089f500e25af43888e38815b008c32d85c3049a25ec7d6407b80a2008c70d807b1caa034c7a08051004600141bc8f3d1daa02b41e2831b07a65d741358f38815b01440118f3d00f63954b08821d1db2178479f865b000a173c1bc83691c7e523c210920f1132187c42c92571a4e213c1878f370cf23bd203dc06d00a2008c32d80050b9e0de40e780ad2c223cf4aa190a31db2237c03d40d381a60aec78140d381a63954002810111ae3cf2080c0d31caa1a3c028865b015a00141bc84b722523ce4781821f0202511c794878b06e61d2c1e285911e79034e78180d31e72001415d95d71e79034e347812680a33c0c00285cf06f2073c0288f41057608143c5874b0f1e1ef406980ad1e7a575ca1b83011e723ca416c92f9024f3c0c0938f3c80a3034c0028379015a04b40288f3d000a0de40e794990c0618dc10e84210a563b649dd8f3880a301441d280d3000a0de4056812dac225cfc03dd20d08ae0e6a029d73f241d01460028e551e720f541bc83f31e7a04b406980ad00f6013c02980511f2a1b343958a6f229a1e94563407b800a0f542e78379039e02b403d899b0eba1b3c3f288610f1613dc2c88205093e189c1528f371b363cfa096c0051caa173c1bc81cf015a077479440d3800a0de40e780ad01a63ce40b88f29078e) (ReplayFast.packedGroup 6 0x2d605a801680ef07740458065043e081c01b809f002e191406787cd242e096c0638065048a03743c68219280e01dc367878b120d033e00b864503ba0124045827900ca087c01b809f01e2485c43380ce81e3005c32280f701de081c032824501ba49bc12d81b7018e250c10c9407125a0c9c03b85c3254a1b3c5578a9d0f16239cad68725024e513431380b10735033e13c80171b522aec9e080b70735022e032821f040e09d401b809f002e088404e808b0c8a095c90b8867019e012407780f7012a3604a2285a702f2275a067c065048a09f40288d0f002e191405691732baa0ae44ce40ad84fa0934028408b80ca087c04e827904ea00dc04f827d14da02b4aec8dd700a21d4c84c9235062e0c9c04e808b07b2579453a873b03f223e444e8d428117170c06e807d0d9e1e2c04540b58c4a29e2056c065043e09d401b804901de03dc04a8d81288a169c4eb81d3025a0c544a482cd14d102a6032827d03ba53b474540a380ca02a201bc0a300f603dc01b80ef0e264ee201bc379014601ec02581031112019401b40a3814a0de40818752813f019474080a3013e0f1413a90c9043e57a49b486bd07b254042f680692082431406780b501ee012457389a88147170c864409f813e4254125823d21960274811409f813e3f7413c80b501ee03bc0cf80a3015a3f144a48911209d02b60328e81016a027c7ee90c904ea07f406e91f12c1a013c859814128e9028e0328e81016a43240cf827501ee03bc01880dd054a0814b06879121661d6c03e8f6d014601c40ee8f752215028e7be8379138a235c866853928e5027e032832881130374a7e8080810b019455083c5010a38ac35a85792aea2c548c64085843e0196044806d04fa021403280f50102028c04e80ad0d960e7c550962f0b66519404f94d2815b028c04480852ca2028c2e8806d010203d4032827d154238ec051808904fa55e429040a38112019407a80a3024a50ec22b40a3811203ec07a821d04ea03e4078801700ca09e404289d10d9613cc051973f08ae11641bc91b50a3214f4025859f0b42545c7e28deb046a04046f78e53061648dca688847064e21b454c8b731ebe2be2051c0f52c210196032808900da02049b38aa080cb028c13e863701ea0194044815b064e09e408f80fb04ea2264b9f80f1015a1464271905883ff3b8c13540ad843a22640d192d9015905f61e9807082b71db41c985d50d950196193808904f203840324125a822584207dc0fb242a07e42bd808904ea049455092930a420822092c08914e64d9a07dc06d0101027e550805f12c62344957863a8103027c044808104f209d410e80f506f2012c02280b501f62d2c35c942729e60404b0840fb8112545c35a8e390e7650ec044815a813f02041bc809f0042077402594411d15027e74080811d663ac404f80fb1d6a049473189cf0c563abc0cd8eac824b0de4081810b84963a3a07dc081013e03bc7598e8101f6024493e8df71975027e13e8d0900a1020613c8081013e09d40858e81022f4bec5a5410b8102027c08540b584fa02d4028409f814609f404480f500a201c413a8279013e02d605a8de6813f2d2c152809e8103020408b80a300e209f404480f500a20a9413a8279013f460400b827d086610c40be812503d229bc19f809f153e1b545644125824a2c720bec32702fa2c744128b2c82fb0c9ca638125867e2f8c9468c04822f0204085c071002e09f406684210c4e18dc75940cd854a4602040c0710102033408585b10d6a051404e81410b59042e00b8eb30c4e3a0491a9181033e0ae473140cd84f20204044827504fa03d40288327002e0934066810b14fa2d8c6a28afa821702147e2810b04050336042821d01ea09f42d882ef270e51ac75d8ec12c2102d604e962281030204051c0f50ea502067478e8100e209f415a9181084218dc1258eb280d7425487a827d01ba53f47c4806b231e0ba40848081013a18dc05b880a8103222487b8145049a3cc403d406b84fa4d04210867b0b4900de05b80af024a0c7a00bc27d002e03c407c80f5010a020401b80a3013a588c2d9962f201a258c03586cb2c3a5b1c0ac89f90e261bf2035c27d002e03d405180810ea609e404285b312c62344b17806b10c60c9c04484f329e653dc18d9418814701ac431827d002e03d43a98327011209e413a961119ce07fcb9f853d0346115ca1d83951f8a02f42ce859f239a55345e9408b849a049a035c017011209f49b38637002e03d43a98327011209e4032c2752c225cfc08f403784fa00dc579873b279e09f400b803715e64854574802501ea014407c80f111562bbc23c823f049a411c04e9160806f09f413c8ab9002e022456380f50ea60c9c0be95e4802f00dc010801709e65d6c13e86cb00ca3db4a0f9267011500de00b84f304ea00dc3a98943048603bc04a944526c601ac1f983f107de012410f947500d208c46e1406b84fa00dc4a182750ea603bc9b18367223e090c00b84f32eb609e410f82072082019415e8f6d1656300c62c8c3f00d607a439b825d2a164e92045c4b318b100de01b801709e609f413c821f0d9601947b6808b0596499c5bf819f1806014417e8de680cb13ccbad827d158e05f45794037864e005c279975b04fa09e41f98379011a3db455c8af301462bda00bc0dd002e01944a1910b2c22)) (q (ReplayFast.packedGroup 6 0x5c28741d3803625ca0e3c01b12dd05fe00d817e836f006cb63419b8036258a0c0c0171b65059600d895e82b7005cb2641418036558a099c01729b104b600d893e8253006c31d40bb802e02ea06dc01701b5049e00b827e824b005c505411f802e284a08bc0171431041e00b8a2a8203005c51040fb802e28c207cc017144503de00b8a2481eb005c51640f1802e27fa014c01b005103be00b8a0281c3006c2dc40dd802e285a06bc0171429034e00b8a3c819f005c52740c7802e28d205bc017145102d600b8a2e8163005c51340af802e2842056c0171419028e00b8a32813f005c502409d802e283a00dc0170035022e296890b0de1013e0b491c8805749d482083b12971004e00985172dc1004e070808b2dc20f143ff802b0026003c8d585d50ac6358c36086c30a2a121c40b804f054a1a8412c809d0bb251fc498404fadc2145424386c30116358c2b1804f0ffe004c00791ab01221754a12927d0d4a5c7c4538ce506ea5cfc087404f81c2022c29e87ff0026003c8d580910baa5094b70927d06f21b0c28a8517090e158c6b1809f0d4a5144b8f88a719ca581c1fa804f245e252405140a987822fe2051ca890ade2a2c4ff8733086d027e36086c30baa5b8428a84870116145c6b187ff0026158c40b80e1078a00ac00791ab01221db415286a1013a24c4a948254813b106c4aa81fe81170384b7092f70baa49f404890a723561ffc009800f0eda5b8428a848701160224a53408b82f65ba441440898a8a15049f4406585723ea2027c73920e9000627980010112127403290f5009e0f144f983d313ee051c15386bf0139013e24e809f009e425c8498fdb093e3fc43ee874b02c5013e1528043093a0a9c027803f26c241ac0458fd6809f174401185c311123f8483391af233252a442c82d92362083402781810645027e24e90ed21fa3fac01f808b893e0e8a000c089043a43d424e817d0002425c68c90928003170c0458fe1235e577c42c80012362083416c82db013b4664833408b807e208caef8164811343d424e942b054a0224876803f07a6577c4454089a8560a9402190f5093a08740e3817d0b86127404290931fc2419c8d782db2bbe216400094a2810b008c670918081031894028405785b6015c106407d84fe1d84a224079818a310203bc1e118a6311c2a38c5a80d715341414051805a00de0128ac718ba01ac02896711806542c0f48337064a2fa436a8037187223142a8930a806f218c01b405180d6317456380372ce2300c0f480770ac215740284077820e00da035cc5d158e00dc0128b7f067201ac601897f242a313a035c025158e2dfc090803700d60eb47be406b98ba00dc39d933917d21b545bf8339158e0be45e5827904e63e345268b2b0a26079c627813907fe05cc9e78c54806f316456380370e7a0094b38933916fe01dc62e403780d6009462c8ac70a0600da035cc59158e009462e806b0e7a59c499c8b7f00ef27c45f4406b804a31742a68ac70a06300ca8582fd24da2dfc195832517d1014661c899118a900deb3c8c0280670d8c699402185ee2ac45de82f916d1005e032827d006e01c400b8051004200cc035809d047e4b2c8c0406b802e09d401b9205006e005c019802104ea09e403887532c220c9cb9f811f078a4602019c01704ea00dc0ef827d19c100860328017006e1adc03b8071013e00840aa80331bee173c03c821f0bda48bc0994033813e0aec13e801700a200cc1269177013a3972019c065043e027c152827504f200dc045803300d6068c03e8065002e576413e8f250c6e035a03ec065022d01ae01b806504ea027c15a821f01160a9c01082a520d201ac8cc4033802e00dc76887528043019413a80370102022c10f4017813e01940108033002e0ae40d08e62802f005c0198081078a019407b802100ee00dc038813d0a0a06847568e6301120c6a00bc06500660084a788eb30c4e005a019c02129e209d403b809f02aa0684019973f0f1900ce05b809f00ee055401081a129e2028c01b959d04f201dc01b8071013e09f403e808523020bf46ea402180ca087c07b80ef04ea01dc01b8071013e07f41da808b010205540198021015e01e402387130052061c46c407981ba3eac03c8f9c804307f413a94750042011c09440218152008404f8077006e09d4045808102aa03bc03880651e92028c2179181122e08043c640a980d207f42478e2a811301dc01b8071013e01940aa81d9098612b475a8eab0cfe14e426e84db03aa34aa03ec077013e005c31284a080ef00dc038809f04fa03741da80890152020403e80770eba1b3c2108d030fca1e2c31b812709ee1dc42a8833922de068c87b40a980ca087c13a803701150226032821f04ea00dc04582791576019413a8a79043e081c01b83b500e2027c00b80dd010201f403b86cf1a061e2c1d4808881172a84042947480ef03744378080806f00dc04f806504ea087c03b8df70116028c03280a9009203bc07b8091033602c47a480ad02aa3ac404083c5139e541c75a40ad8f1a092c6c094451f12169c18a89d6815302b4051408b80ca02740ee86fd02aa16b203bc077011600dc05496108113191439a94cd1cb101de0458065043e09d401b809f01de03dc044807708861d344ed80912e9a5b52044c1dd00ca1e3410c9407016a02241ec80d3205d) (q (ReplayFast.packedGroup 6 0x59e011900d1206174c9db953682234c241f6883b010e020c14681fd043503de00d80f30842008c010821f1c56103c31985d306360336066807081b70b4c03b40859faa006a03cc55f01e501de02780210032008c31b801507c201e41f283af08420f14aa089d1010a4ab48e484451f8a01da042c1dd0ad501e6010804f0032008c31b801507c20f941d59121043e01e441c84450046008431b804f003200541f2821f07c2448403c900d29d61e9c6bd89d1256650bc21083c502ce01da03ccd5504ed01de29f8f428043013c01183a50042006c10f801901e6008caa0962f00f20364bb480770ba6080203bc023009e0064079962f00f2097c06c801b2a821084806879b234601c4224813d00ee39a203cc01b2a82008c0938d55129e544c10f40218032013c01188630e76144c0fb8d71279e55042098ac12c55006600c85d300e2008403c8084805f01c40178db480f3174c2d0859d00f20f1418d918d19d9008600c8079295a3f142d094eb02124d7c03c8021295a3f140848023043e09dc174820f06c61cfc18940198046008403c900d01ee0d8c3198019203e0a7a00cc02100f203dc1b0801f0032036c68f40f780f20084a56802329564034319860701e64edcabc8327009e13cc093954f01ee3f1408894f3089e112c0da90a703ee4f1c8fb8cfb06ee102c6c8411180f20084a56804f004603cc319860701ee3f149db954f064e13cc30b807102221584345802f042e2e6c5cf8c1b16d1044622a80a51dfe33ec13e40f78712067c6e0402184ba449c03c804f09e6008cb17900d0222174c03880f70e0255044e88515092e008435a889d1aaa05140ee827711520a84a72810d10750086a75802f029e00845cd40f78222174c0388023201a58bc12e912700f203dc8fb94eb053e00bc00c83bf06362de207bc1110ba60974893918d01ed0446011900d00f255e431993b72956044480f86b517ca077207bc31b082603da12ed4ad00f1080e2c1845501e501e603c81758e764afc07940db84e6036a03cc67b02ea01e40c4c01b043d05d603c90410406079418d80f7809e13cc0118617006e03dc5be925b16ed059e01190711062053ca6540798e0201e4027851501e619ec011930913a2080c2e9844f001a112c2fd94ab1cd252ec29f40798cf60f140b3807900e2080c8c04167905e013a069c01b2a4d024e93a83f080f31084079404f85261b2a019c0232019006e00d8023201a351c049401b804658bc806804f01e6024c2e88d85058e52640db95790036156c8bc82db024e0d8cbaf8d888037013c04982cb00660b1c27480232c5e1a3c193806d0c2e534c4e380370036059c97e80792ce2034a0b3cc3d18b6190c396923f279501e60f7898f09fe01e200dc0232c5e40340db90570ba200cc29e801b00ed013e011900d0126174435280930ba2013c011900d059a059c0ea81db0646086410e93870545059e02782cd0046024c2e895790c6652ac10e8271024e08644e4409380661b2a027c0230066051c154818904ea01640c582e30d9500ce17380232c5e00cc0ee8d32806700cc18080f3088a53cc19040338266086410e94f309e6008c02782e72a8227440ba8327050e0b84b17900d0066049ca5b90a7063e4e1c138946528ce0aac14f853302ce232c049417585ce53cc011962f201a05d418f946703a105d6173821d04ea051c19593871381013e01183a5054a086410e94f300460cac13a825d2c5e40340ba8127063e534c0279178865753cc079842100be1004194c31b23010c8618f91c929a50c7e0798421063610047e291808633403cb324317804609da09ed36924ba37e415d834f02790c56b16831529a6410410f43158f3610541db827918390c0e2a192a285cf008c1d24015802a0c0ca4c4201804618ccabc8dca8147080418a82fd05f2028a16ac73d0d99059e19386cb0a2a1cf439d84f31f7600940058bff049259eca9782e702ce2ac20a0c6b302810086010967916d108d67fb868f02323f141bc945322de1b2c29785cd22da25f40488c750f12110c89e914f06d6177c2fe821d109e07e433a908083f30244467868b08864a9a0e8c00313d2170c0018cfb1f8a155411a803b23ea1e3c43c87910fc6170c29185c5218645840e8807b27c20b54038815929e6456a0e8c04128a607e403881d12295000e67d8fc51f5e3ea47d58fa50b7e129c43a887d10221e4c8fa94bf00064b64038848b057a14747cf4235a2c6473c8b8406580ca431a03ec273067a5cc411a92ce802f005c03e407f802e195200dc01b00fd018e00b806284df005c1374315802e15c2149c01b05250c0e00d88368603005c2c34135802e04d2179c01b13f9002e00b800a85db005ca8242e7802e2902171c01b0b1d0b8600b8a8e85bf005c3b34015802e005216dc01b0ca50b6600d86da857b005c3f642b780360d5a154c01708550a1e00b8508828f005c0a3427f802e48e213ec0172421026e00d809a84f3006c7964277802e3e1a13ac0172721097600b908c84b7005ca6f4259802e53ea12bc01729c5095600b84fa8493005c5dd423d802e4c8211bc017260d08c600d8ece844f006c645421b8036266210cc0172591085e00b8a5a841b006c2464209802e16da100c017143d07fe00d89ac83fb006c4c041f9802e5ac20f0c01b04b1077e00b94dc83bb) (ReplayFast.packedGroup 6 0x3cc001802328b6112c2e996d31106049c06980d50066000c0fb90a703524f1c7d1414f800603cc22882e727f5046e173801a8117516c03d408980e23a040a7808902ee3df4862824d00f6022c25d84b5219a517c863408b849a01ec7be90c901164334315811b078a1ba411a408b849a01ec7be803b219216f4045817f040a092c88582a51292124424e417f8f161d2c86488152e4242ca0bbc10302cf092c84a411b8d1e3df47e2910e81130224476844302ed0226a1390cd02863df42e4816718ea23b486490bb216625f41b685fd0bbe1e2442791c10cea4174345821d0a36233c08d8089254d059e1f381671fee05de126818e82cf050c1f3942703a1056e1618f7c829f3a0404590ca82870f9c022830104ea065c3ab9652823710b4a3c40f98aba0612044c44d00f500d65b480f914f6079c01a802d16e2190c062808916e61cb4471886316c9022653d80f903ce00b45b880350c862dbc5b9854d247500d65b3803525ee04c411b8b6f006a00b45b8865714f6022448992ad278a2dac5b68399027213f4a978845103e134c23c8b68811329ec01a83c516e62d9407c802d16e208dc5b780890a9e1fbc03984ef0c8251fa01acb63005a2dc40a185f1006a1cec5b4802116e62d8c0168b7103ee4afc5b2811b0c460dec2a8855d02f65dc4896403594f62dcc01a8b68829b083c9c3403581f22d8c5b78507005a01d45b8831901861cb48a488450f6e02fc06081c125de00d4442814d03ce24cc2a6811d0e921d3c3da87bf05fe189491d8e9109fe1c1c14482e482872d8c53d802d16e22dcc39681430fea21b4a058af901f201d49e2839916d214141ee414381f22d8c03a802d16e22dcc396884722922dbc4318b65023600b45b88b730c461cec32f886b05661fcc5b484f307bd04f632b80d9041e4f1c8e4815b014207ca098c02d024d046e5b28b71026203cc5b9862302360a7487b411b82362d945b88b7302862be409880f320f204f47c5414381f202ac49081e714f504f68bc827705360604770413196da2dcc2a486230e5a03e419393972482224c448863f0c8a1dac40287a310da197c1a180ab234a094418280e507f200c48fa879d0451046e5b280f916e22db45b383f7100e219ca6a8b728223203c6cf407f84b601fa084d527024d03de13d814e81b708b473640898e5e0d6200ac023002901a604486f6805701a401540d5804652aa069c0232af1034616394ac8197072c4de409b8046415a049d2310005023638080028117174c00194f30b120e52042c3c5011501e628682d680ef0424364404f854a36f200fc2c30b69006e2c48002800b001497a807080233c9c11f903c8007006c0118011067e05e419185d1000659c44e883bd024e034cb2f401b8022008c00d9671024d006e13980f3003e157c228844b088a0044001801b1ee255c4011962f201a37a42e882e7295655e431986b30ad209c465383148037000c0119571003e4034008819d0346006c1308d850d320b4a00dc0f3003e112c22281a308a2000c00d81db028608c40bb80850d19006e00f80f308960044152842120b2006c017c3c503b9006e011801b04b5007e0798003002200bc00f8023009e55e4b17820d0c66181c03b8079002203cc1e282a508420234345800d03b9023600180f3011a115465380b92ea22382046c00301e6113c1c6823109d901e609781650262238410e821107e609e4227817680ef1454001404f8ba20ef4001401f81e600bc0c4826504ce006c011900d00220a940018421009e01dc2e8801f08e60edc9b78279017a01c40ee813d1cdd007e00882a501e61084820801e80ef006c00882a501e6108401186330c0e279c0ee404f80460de4227890303ca012c8e494b7035e41041a0831728ae1acc278402f804652ac2e980ca8023000c00c802300420eac00a40038046000c0089579276e00bc135804e805f000c03b40118006174403b4003ace2008c09380230006006c10f82772a4e0a9407984211b46004400fc32900e10046011900d0ba607948da8011276e4072001c0f30046034412f82570006007c011930906f2113c481844b071a02344ca401f8006008c068825701e6472420682788007008c0688265201a01e424983c5054a03cc001809b0ba6174401740038046034412b827704be099410e900d00f2124c112962f054a489404982e701b60b5c4c2819d067e0664151801f2cb20b9c10e83c526120c3415880031b2205541a6811a81a30344365821f29e60f1415280f308420772068c023201a0894b1785d120ae526413594ab01a211948bc81d5039a0354079821f004658bcac1844f10b60ada03cc07901e603dc088816702fe06d40db840908224c2410f82cf256e0b5a0dbc023201a2744a9b41b580f2008cb17900d20ae06dca9b417f804658bc80680f300324ab4093937506ca01dc0e481d2822303dc03c80f30046059c0da811107ca122420492ad08aa049c011962f201a06341a081d300ed044603c80f702ce0fb407b8023002a0064079807902ce58bc8068087010605fc0e981fd26f2086c7ea811124c65db414c41fd804658bc03c900d01ee021c041817f03a627420eed18100e106d60b383e902ce329c02780232c5e06d43708ce30682056a0dac167004658bc0da8d1519c6021c0418409044d06d6011840f0c65)))) (q (q (ReplayFast.packedGroup 6 0xf9c0798041078a077c01782a5047a007a017c3e7005d007e038801f2215014e21080532c22250cb5c81a50845014e2109015241a02548f4403b80e2014c02a8a850076442a02ac07100f6073c84c86d32929014e4a18e1b04860a2c48482ad230100ee0cf8a85003f460415c878c802f05d4001400980be5bda003d45b0012509ca8380070fd60de41228103002d001e004942728b6001c00f810b1d65007e003803b0012541c1e2804901da516c00f8fad22e6450486590f702aa0afc168401f803e3e2487792212129001e01d80090baa1b9402489492a0e0f14076942709aa00242ea86e50076541c1e2804901da516c4a48055000e014ca948f9d01fe41da02ad45b00aa45047ce90b30b92071202ad45b00aa54a4029d1731cea3eaa01dc0092a0e0f1402480ed06f2516c0818269003f092c8b991412196177c15a947e80130de4a2d801f22ee0024081804b002f092c1344009803e0024a2d8091089a0ee412f80168013007c048844322aa3ebc226945b22ee092c87c803b1f8a58043c48791236247043b98053011e00248288cfb0332447c00b826112021f6408992bd0929014e00f90cd2012516c8bb8091088645542fe844d22e2108420284030a3a117c8b1838b03f2450c843805722e9007ea2d8379003e040c0c9818700a623640eb894280a702442218143043d007e0488443089a0124a2d801f118645bc7d48095002e098412590f30a1624040cc901322ba4af409488aa803f0244221844d0092516c00f878d1f3e3eb404a801704be09841258f571f1224040cc9013257a04a44558fa5050a1784184401f81221084226804928b6130449d82c312fa1e3c43c80cf003e164c029818d0166066466d922d01fa421401488d903f1007e26082c312fa1e4441e86e9003e19b466d91850ab1033e26082c312fa1e3c43c850b0b8a4582053c0a703a5031e7e391870a1645fa053c0fb175a3dcc5cb40819a4a5d1a039c0d70c4a047a037c081006f2b2401e8c5b00de04740378037180a464c17e8325170101be5f580cf007a316c028806f0e86491c1938273165a23bc9e78c5680df00f462d8beb006e033c0288c0523261cd417e873b0d6a2e046ee81312cfe01cca72828f0f9e076c11287a1278e4afc0374073814a1ad401e8c5b019e02ac0988277187653941778561232e0b14a5b406f847e137a01bc06f09e600f462d9231018e033c0288c0511421f4c436873500de13cc0f3803d18b604c401b81211882031443991fd0c9230ec30b824f014a4cd403980a6824300f462d813103ee031c0678051180a22843ea876b00de13cc06c9639187603cc11f80ab1e12039410481571efa1fa470040c7819e014460288a10faa1dac03784f3007a316cb1c8c3b01e608fc0558f0901ca067c3dd40a797d6033c02888a10f9a0d1401e8c5b058205cc0c18c5680e700f462d80730c9658a46f08c3a80e700f496d8c5a80df033c0f3805100de01cc5f580a7180a1cd445097071dfa1f4462887791c1a312c5e681212a922e02053c07302a62faa039c30500de033c0288e8100e6301439a810880e704cc01e8c5b248e09cc1438233014e00846ef406f807a316c067805100de01cc60280c718ae083c5f59247064e23ba107c073180a054e01e8c5b023b1d0c99c40c780e6301401e8c5b0e864f3a053c03d18b60d04923407380de0d54129813080df033c02880c7180a22843e887b7103e1cd4596806f00e600f462d89b5006e43141a9851318a2312c08e8153079e029c3a4415398a24f9c5e6820f1fb9029e05380bf0c9100f61558ac9019e01441588b2d007a057481b403d8566033c1588b2d0186014432282ab159207bc2bb829b053a1acc0dd813702a62f3401e952e85670ac459682ab1592033c0288157206d0a7614e8ac900a21ccc2bb829b22221acc27982d4856309cc14e42ab853a2b2402880cf03de508ca978319108a06fc3bc816118960484b388b80853b508c0288733019e301414e8ac90aee04246909193055658da14ecc05053a3014564857723260bf40ae8b811a420aae1928ddc853b508cb3c429b98a2316c9be8050821307a41af87d10ef2268c9fc402d805a042203fc02d00fd04f6016813c802f00b400b4063805a018a09ac02d026900960168024801700b40054299805a0b7a149c02d0bf10a3601682d8851300b41f5427f805a15b213ec02d04fd09ee016893684ef00b413b425b805a096a12bc02d04ad09e601694b084bb00b4233423f805a231211bc02d16a508d60168ca2846300b432c411f805a047a116c02d16bd08a60168aa6844f00b4581421b805a29da10bc02d172908460168ada841b00b45794205805a2cfa05ac02d016908060168a8a83fb00b45d541f3805a2ba20f2c02d153507560168b1883a700b45d741d1805a2d0a0e5c02d15dd07260168b0c836f00b455c41b5805a2e2a0cec02d15ed063e0168ba68313507c1bf4185925e53247ff417f925202220bbc261299501a695e80688273382421281591c01049e0598278818f09cc5964037827204dc62895711799008e07980030e76104c36386a72c46008c193864b1bb9008e011803723261cb41a4802101e6000c30b8063018e2ff432183a10daa15840fb84af099d031e17d80c70df62f1a06ac0330d96000c011831b024e144c6d140338042) (q (ReplayFast.packedGroup 6 0x29c43d80a507ea023a01bc00b012203ec0f78037018a40dcbc48b05172e4ec4956853e818b0244546800b0a062e7a01bc09100161ccc04680cf03de4a0499780c5160a00dc1398035151a4bbc0e0850725ae029408c8b551c520532062c00b019e4a04bc986430c7a1c0c38381ef0e664cbc062809101ba1ccc5828b97171a4ab4b3193c501b22ea45d183990f364d6c1fa81bb0a4d037600580cf2f26190c0f7873325024cbc0488b05172e598c22940cf812203ea062c091001603ec39992812f264a2405591ad1082210c38186430c8218fc4c6882d100606f405f80c1006210ec21e83d70b8203342928407018a2002066c36d019a101c4ea91c10ea21f6c3c28481070d033624187db070e11fc23e9202818b1e4cb1240b7811a5c5a048c625011a000c87b83372e2e00d2047c55f02f603a40d7408d816e02d4005809103a60c9c19e822d0daa11d40da872f011a023c1b18273044e03140c785430d8a4efa062d2b30e2e00942a6925309e620d436340b7816e03ec05b800b0e660234047809106c20c9c001833d16c209cc5828645018623bc975932f11c62ea4052857f171a05ec29e840901d206a205bc091067a002c19380b7270603140b58b5a818b09cc04840b7811a002c193862501220cf408086d519e6041a046c091001607bc05a833d01f6023413980dc811f0244193800b011e02d405b8643067a03ec08086d51e8e1534083408f819a002c19380cf011e2e5c9c18b8e811f002c067873301220cf40f783630006190c06288e3011e02940768b8d04f62d646d495e71c461b5443684f3052a1a9c36640ed818a002c399817b01220d8c1b080030abe06a407483f510f604ec312800b151a46fc01b88c108a503a629a85fb08b5023e0678091067a002c0f7889b16c24bac04740cf81220cf40058327045a085c0e980cf0a9a0092067c72f018a1b540f7857f131a493c4208247242e4c9c1398226819b002c0f78091064e0cf4066822d042e063c0e986d502e6031439793f50a864f7c420898d048e4e9a066c00b019a2e5c1818b90819b190c0678871019a36a45d440cf80161ccc0f788490a7e15fa066c0c50c86002c39981ef0f9221c46d491fd0cc6252c5b086210c360d1c0b986d7259a47ec0dc82470cee17740538111063a166c26682dd0d5902460488327006a033400593a90faa21240e9820104760092066c327001600d49d487cf10ca1f54424873703e254bc97e84f301422e7c7e7868f0d9500f601e891b15190246193800b006a4ea43ea88490e6e0d0c04880a3253a0bdc050c54d07f62a32048c327006a4ea43ea884903e204c414482770d6a0bbca97830f09e65d345f2400b801602440508bad03fa03d47af928d10ce2d7490b8d6502f2490c38693548143028419e8b5c814307f40508bac819309cc01a400b951200d4064830b001613cc07a81fd11421f3c43286cb0d1e3f3c5d6400b81ea07f401a80c9061622843e788650e6a2d4409b81e706a62eb40058625066e20942608fce819309dc0668cc70191033601a81fd01ea079c5be8075175a189419b822f0262209472c87d10faa14f438187790ed6225407480e50d1e06fc05286cb09e616340b0830b02321ad4a5b94e4819300d407a80c90ed21f4c4598bac819300d4017830b01ea079c41991a7160204f45c9402f805e3a02050d28d012309cc580408f84e62c12046d28d02010216441856124625c6413983ad010a004c4768391071e35541fe4085ae3248c41398883242a02140478813047e0232047c1332ebe4a4ca328e431efe069a046c27310265c64042813304321d0c10e8883248e069496c80f3246204d490a83412672157424a9021011a0d442ba408d8d823b7c82182ef241a2232042c1fb01e61d0c44192472e3209cc90a821f1c56021411f855d0322236424d963b0bd5022635b941712b238f4463877c80af099c118405581e645ba01dc03f0076577c10e8f572ea6400201dcfab0972459a01cc0150d9500be1e2802f00da02247f887dd0e96005400d803921c208740b18fde807301b404483c5005e00e47be824b049a36d412082a5055e01ec82e90950922408a01cc039049a092c03d819f212900e600a801b219500be0368089002a431400d817f096e12c401790e321be06841268f0a805f01b40448015218a12c40bf801b005e0b2c6f681a1218d00be036801502fe0224862849f06f2006ca1590d30e8250ac0d0824d1e09007e5808a7505f22c2a00ac02f08420f941f383c5003e00ec22b8015007100ee00f802f07ca0f9c01d808d1dc209b405085568077007c01783e7078a00ea029cddf05721a2201dc42100e2460400b845d2c22068c02b401f8106021c017842107ca0f9c1e280530892071c0cd803b00aa01c48c0801f00af36944a44055888e11240d589d303ea015408a8cab1285015604b80c9043a04c49e28d7904e100ee02980870106071c017844908420f9c1e28127033e516408280552e621b0c3608f25043a00ea02ad07103b9014e01780550342014a02ac02f08420f9c1e2805508a201c48c081a5122e059c4914055805e014e21083e507ce0f14ac28003216a00e60668018805f03cc1f38071005e01ec01c83e5078a173c02983850fba1d2c1269173286e4502029c3e700a500be01783e701e6014e1f28052805f) (ReplayFast.packedGroup 6 0x179c133805704ba07d48ca88a308d6078c0a4808505aa004c69e4047808e0874033825b04ca01841b180750e2e1ad49e4407580f2019c0e68035008e087412d8363114e0cf41a0825504ca01840ed82f10b09019e03c8047043a00d446f807b012e060415e819f2026066403a8277011a183c0338f6d004d0236079939306860a94046802701b609044f289e31c8e3a1c6da408d81961064033c06708e501d6023807b20260824139836300ea1c5c17593c880eb011c1b1809700f2410c330853124a601d401a407b80f2011c10e803501e6237c6ef8537004e043c115927d059621a40ca86c30d8210d445d877d000a26848218d7f068603dc25282a71dee09348454079808e087407988df034a068c0878026808f087407988df1c223b8470080970176011c2128155004d01d6b8b80f303020af402893891dbe59c4002804f0152037c13c403580f2025c05d804703025ae446f8031034a066401a827d04ee096c03280750e1a0014b2f82d328ae1a64a5d814a806b01e404b80bb008e00c41a0803480eb025c05d80470302069403a407991be03ccb084075854a342c14f8e7f0839019603c80051342342a013c0270735013e039971700a24e2407b800500ca46240658f25009d01960d280050572019400381a505ce01d4b988d8d00e212941208f6280eb3f0c3bd8f9880e700d4028c19f2e2d00d67e28004806325c416b8004804b00c40ce8035041a009426281b6804b00d40ce873d2ce2001401286d5267208a2012c025033a1a4c19c820d001607bc018937f046a14046b78050806b009c431839a80630674012802707361534431820c804f009c0ce800b004e00c410681ef015600d40d681b7018609cc10d4031804e0674314800b015602140988293036e08bc19b93d30fa21f543e781cb0f6e1dac3d08865269a094410882210cae03648bc93c7040e48540f281f3027e1aac17282811afe08a448f85510049009e013807515ea009c03a800b00e601ec193862701562aec57281ed0e6a4c14b218e5909ea06fc2e187d10faa1c1c40f876b01ca00c48979215011a2bac578847909b101d6013807300f601d439683270c4e002c0559215011a023c55a8ab1156615244c18479112623ec3b581bd0366039a046c73b279d01d6013807300f60c9c313807480f709cc19e808515ea118453a4073ae2e189c2108073000a023419c807a811f189c00581ed27a623dc56f408d800a189c21080f315760ccc87b40738c4e009c210807315ea03cc90a8aeb15ca01ec55494e101f2124cafb8af080f703cc87b4073884203cc313807321ed01d61248ab70dea2092039c42101e604c43138027066e2aa455b94e10e7648541128ab1156603e483795f71569009e00580ab0016189c1838027026229e4005854f2e3a0156b388004804f009c313800b269209cc557803515b9009e313800b03de108402a80750756471c1fa8027001601ec039928080f7210c4018073087501d632b8577000601ec8e493c504125bdcb4f82bd01763acc03880471f5a04ac8b484db0935015602a8aeb006a09cc55940558c4e002c210807500aa2074410881b10061da442080e52cca01b48e484f307e60fd41bc843880eb195c2bb800300f647249e282092dee5a7c15e80bb1c563acc038804722e6401c2e08fad07ae03ac105405580160f1402a854f00e7152c57240558c4e4d240f78733250213bc8d6898d2f26210c0df80bf018200c438386410c7e200c21e843b0b8203341fa860109b1002e02a827300aa1cf406b800b015e4ce403a829880ab035c02a80050672002c039809e80eb1534092400b810a002a02ad671013e035c19b805500e701d4092405590c60154039924700160152039c0550682002e09280d7242a002a02ac39b015e035c01a9671013d00d619b82f4801701cc056800b01de00d439d811f257e0e6c2a8952111261f2c44b809d0aba0152005c035013e047c312807503ee002c29e85510a8e0e6c04e80e3081e4ffc04680f91dd20cfc93b80050032335c349867f22ed023600585510736027c01a8d9700e9002e04f803500ea485404f8035026201d439d81f7015a002c04e855d254e3ba49ff861324ee098c66c400b823e189423c800a80eb193c0574035866e027a005c11f0e5a1dd404f4005800a00d4042800a800b002c97b808f0142023403a8b8d173e0dec055800480eb02840468091150607ac03a88b301565cca048c08d012207b401b800b04f60284046809103da0d541cd8505066e22cc72c858d0f9e1c0c2f78865042a104a050c08d012207b41aa8b81011e2dd45bc963711ed02460468051040201d40e98355012208dc144816f044d02460288201004a1414046807503a61cc4084408d811e0234058408f90c6002a046c0b5001603ec0838085006a03c40f48037866e23da005c00b006e02dc01a808d03a64794012408d806e080201ec0031c3500de01b80910016023413f80fb03de1ccc546803d25de141c997824f2bca0324582408d8122002c07d81ef0e660284940932f160a21343eb88470ed22e7c01b8a8d0a0602345d4808f172e598c9e28ba3073211e4268408f81f60e749d480c8811b024407d80372b0e02340058003011d02860488b9f01f600dcac3800b03de1ccc04680030a7e2a340508503265e2c14047d2ad172e))) (q (ReplayFast.packedGroup 6 0x76004946b000d003e003800d05c2087a004c00f00120144011400f803a0024028800706c21cf4009800d00420b2c0028171001e494c366821f00561acc354402b802e331438782a7049a070c84783cd20f5003e16586c1065a026400788b68043007439e8013002e1b1caa0894f0bae1abc358926b2c5a0c6a00ec0090e7a02140c440098022001c1b080090e7a004c00b800d008a38e41768259050e04cc44f86af00b601643d6827314ca0c44091803480130074b3880050022002400383610e7a004c0b8802102660cb200ec011003a001a010c6c12ebe393c6624009800e0d8439e801313a2253c3638d550d5e00d41888d4d0635001e0098021002200ac0038009063500ae0108011055201840208013001a1b2cba68681005604c44a3889f04325bdc14f805f0d7224f2015c73d27125d2c10c88b08047005cb084021802e386a00ec017050e5842009c0130262094c00b800d043e00741528021028e0aa40b2882b10aa3b5c2e190be8043004c006821f003a0a94098806f004200c435186a1072a089400b960504a6003401590bf09ce3b5c7fa80950082008a015c017001a21548988041128e008e8c0842101750086009800d043e007419f82a500de005c14392d9004251fca9491f52bbe176456187910f5e3ff40b487e304b2061466e8ff4804304cc15280171c7a495c11c859f072a44c41ed9180803b01bc00b80052c6e0074054802128d60a1c0294021a13a0ae47c4401d802e00340a382a9270e0b845a58dec80275c5c00b967100de003439e9339043e001417082190026524405440198cd62252009cdd902b6438a008c21f001b005c006868f008e019c0398034801b00840169611003a0034009808b2392004408d904112ba00340088013003a472408d9041003203cc04582a50842008401691811e463c64b0a8f0d05963b14a9440118026007402480f3239200641528421001a022c010802d0d9600440158f331ea60f248c0401d809e0122006c049005a003400e80211dc20214098825704ee099490a89ca80430194024401d801a01340248021003a097c02e8074803b00340268049004200b4009821d00460b2c16485d1283e026c9238e4d051a034c09891c9208200746ee8ea104d6018c0ae8e9880470034026802d00921b2c0098033040602144e8813101aa2804011404d805a01cc034804c80e7012412f83ad02610136024802d152a218c93e8517194d0036006806707a201340068067005a01a608d8e5c809b01a40068067009200b40098681009a01cc10e85d5246201fc070880b01a2506a039c00d00ce01242bb802d00263b1403980d1058e377c71e877d0d12484c00283d309720564661838280e700340338049005a3b8499a80f2809b019c026807280cf012412f806700eb491c0984073809200b400982e7241a087490a8e2b011101a6006803100ce00b472e404d805a01340188033152a019e02e830f0d3e51aa026c049005a175437282e7010a1cec3608ee104fa09dc86c400d809200d400682a50cf60134b9c80850e7609f4453404d843a00b4024804d021e019612f804f810a04c2026c049005a004c013856108b50036030802d000a0874006804d00ba01940278049005a03cc049825703364b12032c061000a01740068035043a0b9c016804f80264834027405d84be04c419d869e809f5814016868917ce02043be400d80c20014006804f02620cec34f83d0809f013c024800d005a0874009825f021e01748e4802a80bb00b44048e3d05a22562027c00d009e04c412f83d0809f48c4024c04f0092097c098833d0d3d013e016803c8093000c023d611005b011c024805d005a067c033938906c60d8434f806900ca06040d28edf0682013c0028f7d1c8e437405484bf04f1019602e806700920d8c1b0806500d3000c9a880f280cf005c098825f00ba012400981a5033e230c885807108461e3425f81d880cb004c0a8405784820a9c15c8f5c805b00b40248ca6805b019410e805704be00b49c4944480cb000c079845127f5015e10e80470026506c02b976703c20bcc03f4057808e017410e925300ca096c02b94ca80cb09ccba5938900a2001410e8049008e512ca3a80a913da01ba02ed71700b9018616682ad00090176023814f00c10126a2d804900ba0186098825f128501760248061000e011ca2f945b271209cca22815f027240c421284b5154501260238cad008e001c024805d043a5d2c2ea800728ea3e1202ec2730093012402380130262095c13b821d29b64c3402480070ace01740cc80b302590186a2d80510262097c0d84047808e00c4028813104be087412d827704ae004c0188193030e068438988b9005203cc818921513a201a2023c21d00260184098827d04ae09dc12d821304be067c0d29013006a0434032870d0d96001c01480f3006a18542eb956b119607ac13c8e890ffa031c0238dd911ad00a605c80b3005101861a08072808f449474d91311f3205b489a403585a6342c0024013802600d40238003089211142ff888304ae087402681f703fd011e0098047088601c40098047088e237c0308067097e230a033c03511be1e32030c03511be1e34009842103b2237c885405784ee0664827404f8682013a023c8df2c2100d646f801703625842009c21d006a011c38f827d0c16) (q (ReplayFast.packedGroup 5 0x10c4d886812e2e0a8409840098006001c00a86cb001a067cba69253000a01b401782a700360874041800f0e7a02146b783612e9609cc03b91e7002e002c0ed82f900120cf403e88b5072e088c80d400f8106010c09883432a123f544d8817710d1003600380150d965d34001800500da00bc15d82b500360874043800d001e4e24ba582731ae6512c02b80a8801f02940028131034a251c9fd889f0492028c11b80e50eca1da43b588650fa621c495290e50e150036003801500060014036802f05720a9c00d8053001a51ac187873d06c2109a001c00725ee006400980430006003c1bc8197052e09ba007c21d00260a9400e800f00a20f140018071007e460478e95df2e09003e00e80150032087400986cb059604c4ba6800f007900760018013054a09d4154814700b2017c18d804b2302062c44c401988420a9400c83c52302005400d8083002604bc14b80291c350066009827500be1084152804b06f20ca2009c0070026011401c87ff2ce2004c003821d007204c400e83e3008a1a3c00a974d290a0504b1c8249083e08d432e83370c4a006200ec00700260f8c0988253043a01b40178015227640048b38fa71b9a170c6698d988027001c00a806d005e0f141528071007636d2007c94723d1002e00b802500165c6439e9717001e1b34353801d15ea004c99c8aa4803b35bc012800b002e40dc20f800b004a0c9c1aa93831561005e09880172e2e04c200bc33d003a005c00f800b043629d453c81ef0c4a0a0c36a833119e5007e00e89b3004d007600f801d010a2d1200ec0071ade007c5a084fd001e5d2c862801d161d007e00b801f000e003c365868f27020a0a00fc0170662021401086d5000e35bc00786cb2e962cf43478b0b0b56223c3db9671000a007cacb402183a2001c6b7800f2e9608140e484fd218a007617c8054802f2c6c535801d002e001458b967116224794141401d8e764afc0428b1b0506045c58881ed03aa00dc5894017962e005c588833500d64bf200bc11703aa2c5c00b93830505005e1939716802719141a5872d0daa0a449bd400f802a0042006c0171eee09347614009802e423c1268ef8800f001c0098017001a0024007821f050e50ec0be9098801f02f4004c0070026003410f8287043204cc0118009001e0c3c11c85a70b5e0a8ca8b86b5028a31fc176831a801300240988261001a087c00381471055003e0068009001e001c10f8133050e008c9cc813104c60a94129801725b200d413590c51d9a0074126908f1316404200ecef913163b6a007c0090262001c00b800d000a003c10f82870266008c1319399003a00d413589451d99) (ReplayFast.packedGroup 2 0x22000c002800700da00bc00489170002242410e82b5054e005400d800b134d0006003806d005e000c0028009122e0ad410e82a70576005400d8723001e00049b0800c801f005400d8cf51e2d00361268ef280170054365974d0106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35923 : (runProg 6 (evenMask 217) (s35923,get4 s35923 0) p35923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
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
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h40 h76 h78 h82 h84 h86 h88 h92 h104 h106 h116 h124 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z7378 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3855,(R (R Z7614 u40 40) u104 104),(R u84 Z173 84)⟩,⟨Z1235,(R Z4971 u76 76),Z1235,Z1235⟩,⟨Z2093,Z5828,Z2093,Z2093⟩,⟨(R u113 Z2947 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4316,Z7726,(R u1 Z415 1)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5427,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2253,Z6094,Z2253,Z2253⟩,⟨(R u63 Z3237 63),(R Z6972 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4502,(R Z7841 u116 116),(R u79 Z658 79)⟩,⟨Z1733,(R Z5550 u126 126),Z1733,Z1733⟩,⟨(R Z2479 u40 40),(R Z6452 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3462,(R Z7113 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R Z7424 u92 92),(R u65 Z29 65)⟩,⟨Z1023,Z4814,Z1023,Z1023⟩,⟨Z1924,(R Z5735 u106 106),Z1924,Z1924⟩,⟨(R u22 Z2766 22),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3915,(R Z7643 u92 92),(R u65 Z239 65)⟩,⟨Z1286,(R Z4993 u76 76),Z1286,Z1286⟩,⟨Z2139,(R Z5856 u126 126),Z2139,Z2139⟩,⟨(R u124 Z2995 124),Z6850,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z475,Z4354,Z7755,Z475⟩,⟨Z1496,(R Z5457 u106 106),Z1496,Z1496⟩,⟨Z2304,Z6152,Z2304,Z2304⟩,⟨(R u127 Z3258 127),Z6997,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4550 u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1786,Z5574,Z1786,Z1786⟩,⟨(R u113 Z2527 113),(R Z6490 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3528,Z7147,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7458 u116 116),(R u65 Z62 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z4852 u106 106),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1956,(R Z5767 u126 126),Z1956,Z1956⟩,⟨(R u63 Z2811 63),Z6696,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R Z7665 u92 92),(R u15 Z305 15)⟩,⟨(R u18 Z1306 18),(R (R Z5014 u76 76) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2155,(R (R Z6003 u40 40) u104 104),Z2155,Z2155⟩,⟨(R u124 Z3100 124),Z6886,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4406,(R (R Z7780 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u78 Z1538 78),(R Z5498 u126 126),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2350,Z6298,Z2350,Z2350⟩,⟨(R u127 Z3299 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4630,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1815,Z5605,Z1815,Z1815⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3589,(R Z7167 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R Z7574 u92 92),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R (R Z4888 u106 106) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1999 u40 40),(R Z5796 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6740,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4074 u76 76),(R (R Z7685 u92 92) u116 116),(R Z374 u24 24)⟩,⟨Z1364,(R (R Z5038 u76 76) u106 106),Z1364,Z1364⟩,⟨Z2223,Z6058,Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z6935,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,Z4452,(R (R Z7821 u40 40) u104 104),Z587⟩,⟨(R u88 Z1646 88),(R Z5531 u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u78 Z2389 78),Z6342,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3380,(R (R Z7075 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4670 u106 106) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1846,(R Z5651 u126 126),Z1846,Z1846⟩,⟨(R u49 Z2598 49),Z6572,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,Z7343,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R (R Z7382 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4742 u76 76),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1899,(R Z5718 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2733 113),Z6624,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3873,Z7618,(R u84 Z186 84)⟩,⟨(R Z1260 u17 17),(R Z4975 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2107,(R Z5834 u126 126),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6828 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R (R Z7734 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1469,(R Z5436 u106 106),Z1469,Z1469⟩,⟨(R Z2263 u60 60),Z6110,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u63 Z3244 63),(R Z6980 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u78 Z703 78),Z4520,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1737,Z5555,Z1737,Z1737⟩,⟨(R Z2502 u104 104),(R Z6464 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3488,(R (R Z7121 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R Z7432 u92 92),(R u65 Z34 65)⟩,⟨(R Z1049 u17 17),Z4818,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1932,Z5743,Z1932,Z1932⟩,⟨(R u22 Z2773 22),(R (R Z6648 u40 40) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u22 Z259 22),Z3990,(R Z7647 u92 92),(R u22 Z259 22)⟩,⟨Z1291,(R (R Z5001 u76 76) u126 126),Z1291,Z1291⟩,⟨Z2143,(R Z5870 u126 126),Z2143,Z2143⟩,⟨(R u63 Z3035 63),Z6857,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z483,(R Z4366 u126 126),Z7761,Z483⟩,⟨(R u22 Z1502 22),(R Z5466 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2326,Z6168,Z2326,Z2326⟩,⟨(R u127 Z3263 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4560,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1791,(R Z5580 u126 126),Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z6500,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3539,(R (R Z7154 u40 40) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R (R Z7469 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4859,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1960,(R Z5771 u106 106),Z1960,Z1960⟩,⟨(R u127 Z2834 127),Z6712,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4028,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u15 Z320 15)⟩,⟨Z1324,(R (R Z5020 u76 76) u126 126),Z1324,Z1324⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨(R u124 (R Z3120 u92 92) 124),(R (R Z6894 u40 40) u104 104),(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4418 u126 126),(R Z7794 u116 116),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5510,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2356,Z6314,Z2356,Z2356⟩,⟨Z3319,(R Z7028 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),Z4638,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6543 u40 40) u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3595,(R Z7171 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R (R Z7581 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1167,(R Z4952 u76 76),Z1167,Z1167⟩,⟨Z2016,(R (R Z5801 u106 106) u126 126),Z2016,Z2016⟩,⟨(R u88 Z2900 88),Z6773,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4084 u76 76),Z7692,(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,(R Z5044 u76 76),Z1382,Z1382⟩,⟨Z2236,Z6068,Z2236,Z2236⟩,⟨Z3194,Z6941,Z3194,Z3194⟩⟩,⟨⟨Z591,(R Z4468 u126 126),(R (R Z7825 u40 40) u104 104),Z591⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6404 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,Z7080,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),Z4694,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5669,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2634 113),Z6578,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3644,Z7349,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,Z7390,(R u65 Z21 65)⟩,⟨(R u84 Z949 84),(R Z4747 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1906,Z5722,Z1906,Z1906⟩,⟨(R u113 Z2744 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z7630 u116 116),(R u65 Z221 65)⟩,⟨Z1267,(R Z4981 u76 76),Z1267,Z1267⟩,⟨Z2125,(R (R Z5842 u106 106) u126 126),Z2125,Z2125⟩,⟨Z2972,(R Z6836 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),Z4334,Z7743,(R u65 Z449 65)⟩,⟨Z1479,Z5443,Z1479,Z1479⟩,⟨Z2273,Z6134,Z2273,Z2273⟩,⟨(R u127 Z3250 127),Z6987,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4528 u106 106),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R Z1760 u106 106),Z5561,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,Z7131,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3738,Z7440,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1069,(R Z4825 u126 126),Z1069,Z1069⟩,⟨Z1942,Z5753,Z1942,Z1942⟩,⟨(R Z2800 u126 126),Z6656,(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z277,Z3998,(R Z7651 u92 92),Z277⟩,⟨(R u18 Z1297 18),(R (R Z5005 u76 76) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2147,Z5968,Z2147,Z2147⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4378,(R Z7766 u116 116),(R u78 Z502 78)⟩,⟨(R u22 Z1509 22),(R Z5481 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2338,Z6264,Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7007,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 Z723 78),Z4576,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨(R u113 Z2535 113),(R (R Z6508 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,Z7158,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R (R Z7473 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4869 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1970,(R Z5778 u126 126),Z1970,Z1970⟩,⟨(R u127 Z2847 127),Z6721,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4036,(R Z7674 u92 92),(R u79 Z340 79)⟩,⟨(R Z1337 u92 92),(R Z5024 u76 76),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2210,Z6026,Z2210,Z2210⟩,⟨Z3124,Z6899,Z3124,Z3124⟩⟩,⟨⟨Z573,Z4424,(R (R (R Z7800 u40 40) u104 104) u116 116),Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5517,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2365,(R (R Z6322 u40 40) u104 104),Z2365,Z2365⟩,⟨Z3326,(R Z7034 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),(R Z4652 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,Z5619,Z1828,Z1828⟩,⟨(R u113 Z2572 113),Z6550,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3616,Z7298,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z148,Z3831,Z7587,Z148⟩,⟨Z1181,(R Z4957 u76 76),Z1181,Z1181⟩,⟨(R Z2027 u104 104),Z5811,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),Z6783,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4096 u76 76) u106 106),(R Z7702 u116 116),(R u88 Z385 88)⟩,⟨(R Z1390 u92 92),(R (R Z5050 u76 76) u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2241,(R (R Z6075 u40 40) u104 104),Z2241,Z2241⟩,⟨Z3198,(R Z6959 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),Z4478,(R (R Z7829 u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6414,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R (R Z7100 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),Z4710,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5689 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2653,(R Z6590 u116 116),Z2653,Z2653⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7414,(R u65 Z25 65)⟩,⟨(R u84 Z953 84),Z4801,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1919,(R Z5731 u126 126),Z1919,Z1919⟩,⟨Z2755,(R (R Z6639 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R Z7638 u92 92),(R u65 Z232 65)⟩,⟨Z1280,(R Z4987 u76 76),Z1280,Z1280⟩,⟨(R Z2134 u106 106),(R Z5847 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2988 u60 60),Z6842,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z459,(R Z4344 u106 106),(R (R (R Z7751 u40 40) u104 104) u116 116),Z459⟩,⟨Z1490,Z5451,Z1490,Z1490⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6142 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3254 127),Z6992,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z711 78),Z4538,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1765,(R Z5567 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z6480 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3505,Z7135,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),(R Z4831 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1947 u40 40),Z5758,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2804 u86 86) u126 126),Z6668,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z291 78),Z4006,(R (R Z7657 u92 92) u116 116),(R u78 Z291 78)⟩,⟨(R u18 Z1302 18),(R Z5009 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2151,Z5994,Z2151,Z2151⟩,⟨(R u127 Z3057 127),Z6872,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4392,(R (R Z7776 u40 40) u104 104),(R u15 Z519 15)⟩,⟨(R u22 Z1518 22),(R Z5491 u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7017 u40 40) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4618 u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1810,Z5598,Z1810,Z1810⟩,⟨(R u113 Z2540 113),Z6520,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3581,Z7162,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R Z7487 u116 116),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),Z4879,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1974 u104 104),Z5783,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2855,(R Z6728 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),(R Z4048 u126 126),(R (R Z7679 u92 92) u116 116),(R u79 Z346 79)⟩,⟨Z1341,(R Z5032 u76 76),Z1341,Z1341⟩,⟨Z2215,Z6050,Z2215,Z2215⟩,⟨(R u127 Z3162 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z581,(R Z4442 u106 106),(R Z7815 u116 116),Z581⟩,⟨(R Z1628 u24 24),Z5523,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2373 u14 14),Z6328,(R Z2373 u14 14),(R Z2373 u14 14)⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z750 79),(R Z4659 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1838,(R Z5634 u106 106),Z1838,Z1838⟩,⟨Z2594,Z6564,Z2594,Z2594⟩,⟨Z3620,(R (R Z7325 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3847,Z7600,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4965 u76 76) u126 126),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2084,(R Z5818 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6791,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4112 u76 76),(R (R Z7717 u40 40) u104 104),(R u88 Z396 88)⟩,⟨Z1397,Z5420,Z1397,Z1397⟩,⟨Z2246,Z6086,Z2246,Z2246⟩,⟨Z3203,Z6966,Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4492,Z7836,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1712,(R Z5544 u106 106),Z1712,Z1712⟩,⟨(R Z2475 u40 40),Z6426,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3434,Z7106,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z793 79),(R Z4726 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1880,(R Z5701 u126 126),Z1880,Z1880⟩,⟨(R (R Z2672 u20 20) u60 60),Z6600,(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3663,(R (R Z7363 u40 40) u104 104),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R (R Z7379 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u22 (R u18 Z881 18) 22),(R Z4739 u76 76),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1894,Z5714,Z1894,Z1894⟩,⟨(R u113 Z2727 113),Z6616,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3861,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u84 Z177 84)⟩,⟨Z1236,(R (R Z4972 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2102,Z5829,Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z6823 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4318,(R Z7727 u116 116),(R u1 Z426 1)⟩,⟨(R (R Z1420 u20 20) u60 60),Z5428,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2255,Z6096,Z2255,Z2255⟩,⟨(R u63 Z3238 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4504,Z7842,(R u79 Z659 79)⟩,⟨Z1734,(R Z5552 u106 106),Z1734,Z1734⟩,⟨Z2492,(R Z6454 u92 92),Z2492,Z2492⟩,⟨Z3464,(R Z7114 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u65 Z30 65)⟩,⟨(R u22 Z1025 22),Z4815,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1929,(R (R Z5737 u106 106) u126 126),Z1929,Z1929⟩,⟨Z2767,(R (R Z6645 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨Z244,(R Z3971 u126 126),(R Z7644 u92 92),Z244⟩,⟨Z1287,(R (R Z4995 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2140,Z5857,Z2140,Z2140⟩,⟨(R u124 Z3006 124),Z6852,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R Z480 u14 14),Z4356,(R Z7756 u116 116),(R Z480 u14 14)⟩,⟨Z1497,Z5460,Z1497,Z1497⟩,⟨Z2315,(R Z6158 u116 116),Z2315,Z2315⟩,⟨(R u127 Z3259 127),(R Z6998 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4552 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1787,(R Z5576 u126 126),Z1787,Z1787⟩,⟨(R u113 Z2528 113),(R Z6492 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3531,Z7150,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7459,(R u65 Z63 65)⟩,⟨(R u22 Z1084 22),Z4854,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1957,(R Z5768 u106 106),Z1957,Z1957⟩,⟨(R u63 Z2814 63),Z6698,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4020,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R Z5015 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2156,(R (R Z6004 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u124 Z3109 124),Z6888,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4408,(R (R Z7781 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5503,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2351,(R Z6304 u92 92),Z2351,Z2351⟩,⟨(R u127 Z3300 127),Z7023,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4632,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1817,(R Z5607 u126 126),Z1817,Z1817⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6536,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3591,Z7168,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7576 u92 92),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),Z4894,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2001 u40 40),(R Z5797 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6741 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4076 u76 76),(R Z7687 u92 92),(R Z375 u40 40)⟩,⟨Z1366,(R (R Z5039 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2224,Z6062,Z2224,Z2224⟩,⟨(R Z3175 u126 126),Z6936,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z588,Z4456,(R (R Z7822 u40 40) u104 104),Z588⟩,⟨(R u88 Z1647 88),Z5532,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6346,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3392,Z7076,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z757 79),Z4680,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R u49 Z2610 49),(R (R Z6574 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3639,(R (R Z7346 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3684,Z7383,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4744 u76 76) u106 106),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1900,Z5719,Z1900,Z1900⟩,⟨(R u113 Z2738 113),Z6628,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3874,Z7621,(R Z189 u76 76)⟩,⟨Z1262,(R Z4976 u76 76),Z1262,Z1262⟩,⟨Z2108,(R Z5838 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6829,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4326,Z7736,(R u65 Z441 65)⟩,⟨Z1470,Z5439,Z1470,Z1470⟩,⟨Z2264,Z6118,Z2264,Z2264⟩,⟨(R u63 Z3247 63),(R Z6981 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u78 Z704 78),Z4522,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1750,Z5556,Z1750,Z1750⟩,⟨Z2503,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2503,Z2503⟩,⟨Z3489,Z7123,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3730,(R Z7433 u92 92),Z35⟩,⟨Z1063,(R Z4819 u106 106),Z1063,Z1063⟩,⟨Z1933,(R Z5746 u126 126),Z1933,Z1933⟩,⟨Z2774,(R (R Z6650 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u22 Z263 22),Z3992,(R Z7648 u92 92),(R u22 Z263 22)⟩,⟨Z1292,(R Z5002 u76 76),Z1292,Z1292⟩,⟨Z2144,Z5954,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R (R Z6863 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4368 u126 126),(R Z7763 u116 116),(R Z484 u14 14)⟩,⟨Z1504,Z5470,Z1504,Z1504⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨Z3264,Z7003,Z3264,Z3264⟩⟩,⟨⟨(R u78 Z720 78),(R Z4564 u106 106),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1796,Z5581,Z1796,Z1796⟩,⟨(R u113 Z2532 113),Z6504,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3540,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R Z7470 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4864,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1967,(R (R Z5773 u106 106) u126 126),Z1967,Z1967⟩,⟨(R u127 Z2837 127),Z6713,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u79 Z328 79)⟩,⟨Z1333,(R Z5021 u76 76),Z1333,Z1333⟩,⟨Z2191,(R Z6018 u116 116),Z2191,Z2191⟩,⟨(R u124 (R (R Z3121 u92 92) u116 116) 124),Z6895,(R u124 (R (R Z3121 u92 92) u116 116) 124),(R u124 (R (R Z3121 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4419 u126 126),(R (R Z7797 u40 40) u104 104),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5511,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2359,Z6315,Z2359,Z2359⟩,⟨Z3320,Z7029,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),Z4640,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1822,Z5614,Z1822,Z1822⟩,⟨(R u49 Z2549 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3613,Z7172,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3828,Z7582,Z139⟩,⟨Z1168,(R Z4954 u76 76),Z1168,Z1168⟩,⟨Z2019,Z5803,Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u116 116),Z6780,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4086 u76 76),(R Z7694 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R (R Z5046 u76 76) u126 126),Z1387,Z1387⟩,⟨Z2237,Z6070,Z2237,Z2237⟩,⟨Z3195,Z6942,Z3195,Z3195⟩⟩,⟨⟨Z618,Z4470,(R (R Z7826 u40 40) u104 104),Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6406,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R Z7095 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z765 15),Z4696,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1866 u104 104),(R Z5671 u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2635 113),Z6580,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3645,Z7351,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3701,(R Z7411 u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),(R Z4748 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1912,(R Z5724 u126 126),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3878,(R Z7633 u92 92),(R u65 Z225 65)⟩,⟨Z1268,(R Z4982 u76 76),Z1268,Z1268⟩,⟨(R Z2130 u106 106),(R Z5843 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,Z6837,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4338,(R (R Z7748 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1480,Z5445,Z1480,Z1480⟩,⟨(R u124 Z2274 124),Z6136,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3251 127),(R Z6989 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u78 Z708 78),Z4532,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1761,Z5562,Z1761,Z1761⟩,⟨(R u49 Z2511 49),(R Z6470 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3496,Z7132,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7444,(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),Z4827,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1943,(R Z5754 u106 106),Z1943,Z1943⟩,⟨(R (R Z2801 u86 86) u126 126),Z6658,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z282 78),Z4000,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u78 Z282 78)⟩,⟨Z1298,(R Z5006 u76 76),Z1298,Z1298⟩,⟨Z2148,Z5970,Z2148,Z2148⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6867 u40 40) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4379,(R Z7767 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R u22 Z1511 22),(R Z5488 u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2342,(R (R Z6266 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3272 63),Z7008,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4580,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R Z5591 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2536 113),Z6510,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3555,Z7159,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z7481,(R u1 Z91 1)⟩,⟨Z1129,Z4870,Z1129,Z1129⟩,⟨(R Z1971 u104 104),Z5779,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2849 127),Z6722,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R Z7676 u92 92),(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5025 u76 76),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2211,Z6030,Z2211,Z2211⟩,⟨(R u63 Z3127 63),Z6900,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z574,Z4426,(R (R Z7801 u40 40) u104 104),Z574⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5518,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2369,(R (R Z6323 u40 40) u104 104),Z2369,Z2369⟩,⟨Z3327,(R Z7035 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R Z4654 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1832,Z5621,Z1832,Z1832⟩,⟨(R u113 Z2573 113),Z6554,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3617,(R (R Z7300 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z152,Z3832,(R (R Z7590 u40 40) u104 104),Z152⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2028 u104 104),(R Z5813 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6785,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z390,(R Z4098 u76 76),(R (R Z7714 u40 40) u104 104),Z390⟩,⟨(R Z1392 u92 92),(R Z5051 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2242,(R (R Z6076 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3199,Z6960,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5541 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6420,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,Z7102,Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4712,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5690 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6594,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3654,Z7357,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7421,(R u65 Z26 65)⟩,⟨Z969,Z4804,Z969,Z969⟩,⟨Z1920,(R Z5732 u106 106),Z1920,Z1920⟩,⟨(R u22 Z2757 22),(R (R Z6640 u40 40) u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7639 u92 92),(R u65 Z233 65)⟩,⟨Z1282,(R Z4988 u76 76),Z1282,Z1282⟩,⟨Z2135,(R (R Z5849 u106 106) u126 126),Z2135,Z2135⟩,⟨(R Z2989 u60 60),Z6846,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z462,Z4348,(R (R Z7752 u40 40) u104 104),Z462⟩,⟨Z1491,(R Z5453 u126 126),Z1491,Z1491⟩,⟨Z2295,(R (R Z6143 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z712 78),Z4540,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1770,(R Z5568 u106 106),Z1770,Z1770⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6482 u92 92) u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3506,Z7136,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3746,Z7451,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1075,(R Z4842 u106 106),Z1075,Z1075⟩,⟨(R Z1948 u40 40),(R Z5760 u126 126),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6670,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4008,(R (R (R Z7660 u40 40) u92 92) u104 104),(R Z296 u86 86)⟩,⟨(R u18 Z1303 18),(R (R Z5011 u76 76) u126 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2152,Z5996,Z2152,Z2152⟩,⟨(R u127 Z3061 127),Z6876,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4400,(R (R Z7777 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1527,(R (R Z5493 u106 106) u126 126),Z1527,Z1527⟩,⟨Z2347,Z6276,Z2347,Z2347⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7018 u40 40) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4622 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z5599,Z1812,Z1812⟩,⟨Z2541,(R Z6522 u116 116),Z2541,Z2541⟩,⟨Z3582,Z7163,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R Z7567 u92 92),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R Z4884 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1975,(R Z5785 u126 126),Z1975,Z1975⟩,⟨Z2859,Z6729,Z2859,Z2859⟩⟩,⟨⟨Z349,(R Z4062 u76 76),(R Z7680 u92 92),Z349⟩,⟨Z1343,(R Z5033 u76 76),Z1343,Z1343⟩,⟨Z2217,Z6052,Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6927,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z582,(R Z4444 u106 106),(R (R Z7818 u40 40) u104 104),Z582⟩,⟨Z1629,(R Z5525 u106 106),Z1629,Z1629⟩,⟨Z2376,Z6334,Z2376,Z2376⟩,⟨Z3357,Z7067,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4660 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1840 u40 40),(R Z5635 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2595 49),Z6566,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3632,(R Z7332 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3848,Z7603,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4968 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2087,(R Z5819 u106 106),Z2087,Z2087⟩,⟨(R u113 Z2940 113),Z6810,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4118 u76 76) u126 126),Z7719,(R Z401 u104 104)⟩,⟨Z1400,Z5421,Z1400,Z1400⟩,⟨Z2247,Z6088,Z2247,Z2247⟩,⟨(R u63 Z3233 63),(R Z6968 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4494,(R Z7837 u116 116),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1723,Z5546,Z1723,Z1723⟩,⟨(R Z2476 u40 40),Z6434,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3436,(R Z7108 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z794 79),(R Z4728 u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,Z5708,Z1885,Z1885⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z6602 u40 40) u104 104),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3665,Z7365,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u1 Z8 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z4740 u76 76),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1896,(R Z5716 u126 126),Z1896,Z1896⟩,⟨(R u113 Z2731 113),(R Z6618 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3866,(R (R Z7616 u40 40) u104 104),(R u84 Z179 84)⟩,⟨(R Z1256 u17 17),(R Z4973 u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2104,(R Z5831 u126 126),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6824 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,Z7728,(R u65 Z434 65)⟩,⟨Z1447,(R Z5430 u126 126),Z1447,Z1447⟩,⟨Z2257,Z6098,Z2257,Z2257⟩,⟨(R u63 Z3239 63),(R Z6976 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4510 u126 126),Z7845,(R u79 Z660 79)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨Z2493,(R Z6456 u92 92),Z2493,Z2493⟩,⟨Z3465,(R Z7116 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7429 u92 92),(R u65 Z31 65)⟩,⟨(R u22 Z1031 22),Z4816,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1930,Z5739,Z1930,Z1930⟩,⟨(R u22 Z2768 22),(R (R Z6646 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z247,(R Z3974 u76 76),(R (R (R Z7645 u40 40) u92 92) u104 104),Z247⟩,⟨Z1288,(R Z4998 u76 76),Z1288,Z1288⟩,⟨Z2141,(R Z5859 u126 126),Z2141,Z2141⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6853 u116 116),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R Z481 u14 14),Z4358,Z7757,(R Z481 u14 14)⟩,⟨Z1499,(R Z5463 u126 126),Z1499,Z1499⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z6999,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z717 78),Z4554,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1788,Z5577,Z1788,Z1788⟩,⟨(R u113 Z2529 113),Z6494,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R (R Z7152 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7461 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u22 Z1085 22),Z4855,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1958,(R Z5769 u106 106),Z1958,Z1958⟩,⟨(R u63 Z2815 63),(R Z6702 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4022 u106 106),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u15 Z309 15)⟩,⟨Z1320,(R Z5017 u76 76),Z1320,Z1320⟩,⟨Z2158,Z6006,Z2158,Z2158⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6891,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4410,Z7782,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2353,Z6306,Z2353,Z2353⟩,⟨Z3317,(R Z7024 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),Z4634,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2546 49),Z6540,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3593,Z7169,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R Z7577 u92 92),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R Z4897 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2002 u40 40),(R Z5798 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6746,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4078 u76 76),Z7688,(R (R Z376 u24 24) u40 40)⟩,⟨Z1367,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1367,Z1367⟩,⟨Z2229,Z6064,Z2229,Z2229⟩,⟨Z3183,Z6937,Z3183,Z3183⟩⟩,⟨⟨Z589,Z4460,(R (R Z7823 u40 40) u104 104),Z589⟩,⟨(R Z1655 u92 92),Z5533,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨Z3393,Z7077,Z3393,Z3393⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨Z1853,(R Z5662 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2632 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3641,Z7347,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7387,(R u65 Z19 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4745 u76 76),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1901,Z5720,Z1901,Z1901⟩,⟨(R u113 Z2739 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,(R Z7624 u116 116),(R u1 Z201 1)⟩,⟨Z1264,(R (R Z4978 u76 76) u126 126),Z1264,Z1264⟩,⟨Z2121,(R Z5839 u106 106),Z2121,Z2121⟩,⟨Z2961,Z6830,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),Z4328,Z7739,(R u65 Z446 65)⟩,⟨Z1471,Z5440,Z1471,Z1471⟩,⟨(R Z2267 u60 60),(R Z6122 u92 92),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u127 Z3248 127),Z6982,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u78 Z705 78),Z4524,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1751,(R Z5558 u126 126),Z1751,Z1751⟩,⟨(R Z2504 u104 104),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3491,Z7129,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R (R Z7437 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z1064,Z4822,Z1064,Z1064⟩,⟨Z1934,(R Z5749 u126 126),Z1934,Z1934⟩,⟨Z2782,(R (R Z6651 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z269 u14 14),Z3994,(R (R Z7649 u92 92) u116 116),(R Z269 u14 14)⟩,⟨(R u18 Z1293 18),(R Z5003 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨(R Z3042 u60 60),(R (R Z6864 u40 40) u104 104),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R Z485 u14 14),Z4374,Z7764,(R Z485 u14 14)⟩,⟨(R u22 Z1505 22),(R Z5472 u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2328,(R Z6248 u92 92),Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z7004,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u78 Z721 78),Z4568,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1797,(R Z5583 u126 126),Z1797,Z1797⟩,⟨(R u113 Z2533 113),(R (R Z6506 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3542,(R (R Z7156 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,(R (R (R Z7471 u40 40) u104 104) u116 116),(R Z87 u82 82)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z4865,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z1968,Z5775,Z1968,Z1968⟩,⟨(R u127 Z2840 127),Z6716,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4032,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u79 Z331 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5022 u76 76) u106 106),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2197,(R Z6019 u116 116),Z2197,Z2197⟩,⟨(R u124 (R (R Z3122 u92 92) u116 116) 124),Z6896,(R u124 (R (R Z3122 u92 92) u116 116) 124),(R u124 (R (R Z3122 u92 92) u116 116) 124)⟩⟩,⟨⟨Z568,(R Z4420 u126 126),(R (R Z7798 u40 40) u104 104),Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5512,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2360,Z6318,Z2360,Z2360⟩,⟨Z3324,Z7032,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R Z4646 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1826,(R Z5616 u126 126),Z1826,Z1826⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6546,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3614,Z7296,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z7584,Z141⟩,⟨Z1171,(R Z4955 u76 76),Z1171,Z1171⟩,⟨(R Z2024 u104 104),Z5807,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,(R Z6781 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z380,(R Z4088 u76 76),Z7695,Z380⟩,⟨(R Z1388 u92 92),(R Z5047 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2238,Z6072,Z2238,Z2238⟩,⟨Z3196,(R Z6943 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),Z4472,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6408,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,Z7097,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5673 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3647,Z7354,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,Z7412,(R u65 Z23 65)⟩,⟨(R u84 Z951 84),(R (R Z4750 u76 76) u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1913,(R Z5725 u106 106),Z1913,Z1913⟩,⟨Z2750,(R (R Z6635 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3879,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u65 Z226 65)⟩,⟨Z1273,(R (R Z4984 u76 76) u106 106),Z1273,Z1273⟩,⟨(R Z2131 u106 106),(R Z5844 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2986 u60 60),Z6839,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4340,(R (R Z7749 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1481,(R Z5447 u106 106),Z1481,Z1481⟩,⟨(R u124 Z2276 124),Z6140,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3252 127),Z6990,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u78 Z709 78),Z4534,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1762 u106 106),Z5563,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2514 49),(R Z6472 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,Z7133,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R (R Z7446 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),Z4828,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1944,Z5755,Z1944,Z1944⟩,⟨(R Z2802 u86 86),Z6660,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u78 Z284 78),Z4002,(R Z7654 u92 92),(R u78 Z284 78)⟩,⟨(R u18 Z1299 18),(R Z5007 u76 76),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2149,Z5978,Z2149,Z2149⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6868 u40 40) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z512,Z4384,Z7768,Z512⟩,⟨Z1513,(R Z5489 u106 106),Z1513,Z1513⟩,⟨Z2343,(R (R Z6267 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3273 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4587 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,Z5592,Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z6512,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3560,(R Z7160 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7484,(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),Z4873,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1972 u104 104),Z5780,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z6724 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R Z7677 u92 92),(R u79 Z343 79)⟩,⟨(R Z1339 u82 82),(R Z5026 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2212,Z6040,Z2212,Z2212⟩,⟨(R u63 Z3128 63),Z6917,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4432,(R (R Z7802 u40 40) u104 104),Z579⟩,⟨Z1606,(R Z5520 u126 126),Z1606,Z1606⟩,⟨(R Z2370 u14 14),(R (R Z6324 u40 40) u104 104),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3328,Z7058,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1833,(R Z5624 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2575 113),(R Z6558 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3618,Z7305,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3842,Z7592,Z159⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4962 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2029,(R Z5815 u126 126),Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4100 u76 76),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u88 Z391 88)⟩,⟨Z1393,(R (R Z5053 u76 76) u126 126),Z1393,Z1393⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z3200,(R (R Z6964 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4484,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5542,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6422 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,(R Z7104 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4718 u126 126),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1871,(R (R Z5692 u106 106) u126 126),Z1871,Z1871⟩,⟨(R Z2670 u20 20),Z6596,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3656,Z7360,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,Z7422,(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4806 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1922,(R Z5733 u106 106),Z1922,Z1922⟩,⟨Z2761,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R Z7641 u92 92),(R u65 Z237 65)⟩,⟨Z1283,(R Z4991 u76 76),Z1283,Z1283⟩,⟨Z2137,(R (R Z5851 u106 106) u126 126),Z2137,Z2137⟩,⟨Z2990,Z6848,Z2990,Z2990⟩⟩,⟨⟨Z463,Z4350,(R (R Z7753 u40 40) u104 104),Z463⟩,⟨Z1494,Z5454,Z1494,Z1494⟩,⟨Z2300,(R (R Z6144 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3256 127),Z6995,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z713 78),Z4542,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1782,(R Z5569 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2525 113),(R Z6486 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,(R (R Z7138 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,Z7452,(R u1 Z44 1)⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4849,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R Z1950 u40 40),Z5764,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2806,Z6674,Z2806,Z2806⟩⟩,⟨⟨Z300,Z4012,(R Z7662 u92 92),Z300⟩,⟨Z1304,(R Z5012 u76 76),Z1304,Z1304⟩,⟨Z2153,Z5998,Z2153,Z2153⟩,⟨(R u127 Z3062 127),(R Z6881 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4402,(R (R Z7778 u40 40) u104 104),(R u15 Z530 15)⟩,⟨(R u78 Z1529 78),Z5495,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2348,Z6288,Z2348,Z2348⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4624 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,(R Z5601 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2542 49),Z6526,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3585,Z7165,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u65 Z117 65)⟩,⟨Z1155,(R Z4885 u106 106),Z1155,Z1155⟩,⟨(R Z1976 u104 104),(R Z5787 u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2860,Z6733,Z2860,Z2860⟩⟩,⟨⟨Z353,(R Z4064 u76 76),(R Z7683 u92 92),Z353⟩,⟨Z1357,(R (R Z5035 u76 76) u126 126),Z1357,Z1357⟩,⟨Z2218,(R Z6054 u92 92),Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z6930,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z585,Z4446,(R (R Z7819 u40 40) u104 104),Z585⟩,⟨(R Z1630 u24 24),Z5528,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u78 Z2378 78),Z6336,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3359,Z7069,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4662 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1843 u40 40),(R (R Z5637 u106 106) u126 126),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2596 49),Z6568,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3633,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3849,(R (R Z7612 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4969 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2089,(R Z5820 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2943 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,(R (R Z4120 u76 76) u126 126),Z7721,Z406⟩,⟨Z1406,Z5422,Z1406,Z1406⟩,⟨Z2249,(R Z6090 u116 116),Z2249,Z2249⟩,⟨(R u63 Z3234 63),Z6969,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4498,Z7839,(R u79 Z656 79)⟩,⟨Z1726,Z5547,Z1726,Z1726⟩,⟨Z2477,Z6442,Z2477,Z2477⟩,⟨Z3437,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,Z5709,Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,Z7368,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R (R Z7381 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z917,(R Z4741 u76 76),Z917,Z917⟩,⟨Z1897,Z5717,Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6622,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3868,(R (R Z7617 u40 40) u104 104),(R u84 Z183 84)⟩,⟨(R Z1259 u17 17),(R Z4974 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2105,Z5832,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6827 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4322,(R Z7730 u116 116),(R u65 Z437 65)⟩,⟨Z1452,Z5434,Z1452,Z1452⟩,⟨Z2260,Z6108,Z2260,Z2260⟩,⟨(R u63 Z3241 63),(R Z6977 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4516,(R Z7852 u116 116),(R u78 Z702 78)⟩,⟨Z1736,Z5554,Z1736,Z1736⟩,⟨(R Z2501 u104 104),(R Z6460 u92 92),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3467,(R Z7117 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R Z7430 u92 92),(R u65 Z32 65)⟩,⟨Z1037,Z4817,Z1037,Z1037⟩,⟨Z1931,(R Z5742 u126 126),Z1931,Z1931⟩,⟨(R u22 Z2769 22),(R (R Z6647 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u22 Z250 22),(R Z3976 u76 76),(R Z7646 u92 92),(R u22 Z250 22)⟩,⟨(R u18 Z1290 18),(R Z4999 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2142,(R Z5865 u126 126),Z2142,Z2142⟩,⟨Z3018,Z6854,Z3018,Z3018⟩⟩,⟨⟨(R Z482 u14 14),Z4360,Z7758,(R Z482 u14 14)⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨Z2319,Z6166,Z2319,Z2319⟩,⟨(R u127 Z3261 127),Z7000,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z718 78),Z4556,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1789,Z5578,Z1789,Z1789⟩,⟨(R u113 Z2530 113),Z6499,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3538,(R (R Z7153 u40 40) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7468 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u22 Z1086 22),(R Z4858 u126 126),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1959,(R Z5770 u106 106),Z1959,Z1959⟩,⟨(R u63 Z2826 63),Z6710,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4024 u106 106),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u15 Z317 15)⟩,⟨Z1321,(R Z5018 u76 76),Z1321,Z1321⟩,⟨Z2160,Z6010,Z2160,Z2160⟩,⟨(R u124 (R (R Z3119 u92 92) u116 116) 124),Z6893,(R u124 (R (R Z3119 u92 92) u116 116) 124),(R u124 (R (R Z3119 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4412,Z7785,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5509,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2354,Z6310,Z2354,Z2354⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),Z4636,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1820,Z5609,Z1820,Z1820⟩,⟨(R u49 Z2547 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3594,(R Z7170 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,Z7578,(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R Z4900 u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2015,(R Z5799 u106 106),Z2015,Z2015⟩,⟨(R u88 Z2889 88),Z6764,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4080 u76 76),(R (R Z7690 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,(R Z5043 u76 76),Z1381,Z1381⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨Z3189,(R (R Z6939 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z590,(R Z4466 u126 126),(R (R (R Z7824 u40 40) u104 104) u116 116),Z590⟩,⟨Z1659,Z5534,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6402 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3394,Z7078,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),(R Z4692 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1859,(R Z5665 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2633 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3642,Z7348,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7389 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),(R Z4746 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,Z5721,Z1905,Z1905⟩,⟨(R u113 Z2743 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,Z7625,(R u1 Z213 1)⟩,⟨Z1265,(R Z4979 u76 76),Z1265,Z1265⟩,⟨Z2122,(R Z5840 u106 106),Z2122,Z2122⟩,⟨Z2965,(R (R Z6832 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4332,(R (R Z7741 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1478,(R Z5442 u126 126),Z1478,Z1478⟩,⟨(R Z2268 u60 60),Z6130,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u127 Z3249 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4526 u106 106),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1759 u106 106),(R Z5559 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2505 u104 104),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3493,(R (R Z7130 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7439,(R u1 Z37 1)⟩,⟨Z1065,Z4823,Z1065,Z1065⟩,⟨Z1941,(R Z5751 u126 126),Z1941,Z1941⟩,⟨Z2791,(R (R Z6652 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u78 Z275 78),Z3996,(R Z7650 u92 92),(R u78 Z275 78)⟩,⟨(R u18 Z1296 18),(R Z5004 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2146,Z5958,Z2146,Z2146⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z6865 u40 40) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u78 Z491 78),Z4376,Z7765,(R u78 Z491 78)⟩,⟨Z1507,(R Z5474 u106 106),Z1507,Z1507⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨(R u63 Z3267 63),(R Z7006 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u78 Z722 78),Z4572,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1798,(R Z5585 u126 126),Z1798,Z1798⟩,⟨(R u113 Z2534 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,(R (R Z7157 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R (R Z7472 u40 40) u104 104),Z88⟩,⟨(R u22 Z1096 22),(R Z4867 u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1969,Z5776,Z1969,Z1969⟩,⟨(R u127 Z2846 127),Z6720,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4034,(R Z7673 u92 92),(R u79 Z335 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5023 u76 76),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨(R u124 (R (R Z3123 u92 92) u116 116) 124),Z6897,(R u124 (R (R Z3123 u92 92) u116 116) 124),(R u124 (R (R Z3123 u92 92) u116 116) 124)⟩⟩,⟨⟨Z569,Z4422,(R (R Z7799 u40 40) u104 104),Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2362,Z6320,Z2362,Z2362⟩,⟨Z3325,Z7033,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),(R Z4648 u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,(R Z5618 u106 106),Z1827,Z1827⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6548,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3615,Z7297,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z146,Z3830,Z7586,Z146⟩,⟨Z1174,(R Z4956 u76 76),Z1174,Z1174⟩,⟨(R Z2025 u104 104),(R Z5810 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),Z6782,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4092 u76 76),(R (R Z7698 u40 40) u104 104),(R u88 Z382 88)⟩,⟨(R Z1389 u92 92),(R Z5048 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2240,(R (R Z6074 u40 40) u104 104),Z2240,Z2240⟩,⟨Z3197,Z6945,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z631 15),Z4476,(R (R Z7828 u40 40) u104 104),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6410,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3412,Z7098,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R Z4706 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1868 u116 116),(R Z5687 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2645 u116 116),Z6586,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3649,(R (R Z7355 u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7413,(R u65 Z24 65)⟩,⟨(R u84 Z952 84),Z4799,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1918,Z5728,Z1918,Z1918⟩,⟨Z2753,(R (R Z6636 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7637 u92 92),(R u65 Z227 65)⟩,⟨Z1277,(R Z4985 u76 76),Z1277,Z1277⟩,⟨(R Z2133 u106 106),(R (R Z5846 u106 106) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2987 u60 60),(R (R Z6841 u40 40) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z455,(R Z4342 u106 106),(R (R Z7750 u40 40) u104 104),Z455⟩,⟨Z1482,Z5450,Z1482,Z1482⟩,⟨(R u124 Z2285 124),(R (R Z6141 u40 40) u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3253 127),Z6991,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4536,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1763 u106 106),(R Z5565 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2515 49),(R Z6478 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3500,(R Z7134 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3742,Z7448,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1072 u86 86),Z4829,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1945 u40 40),Z5757,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2803 u86 86) u126 126),Z6666,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4004,(R Z7655 u92 92),(R u78 Z288 78)⟩,⟨Z1300,(R Z5008 u76 76),Z1300,Z1300⟩,⟨Z2150,Z5990,Z2150,Z2150⟩,⟨(R u127 Z3056 127),Z6869,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4388,(R (R Z7769 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R u22 Z1515 22),(R Z5490 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2344,(R (R Z6268 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3274 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4588 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,Z5594,Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z6519,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,Z7161,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R Z7486 u116 116),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z4878,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1973 u104 104),(R Z5782 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2852 127),Z6725,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4046 u126 126),(R Z7678 u92 92),(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5028 u76 76) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2214,Z6042,Z2214,Z2214⟩,⟨(R u63 Z3140 63),Z6921,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,Z4440,Z7811,Z580⟩,⟨(R Z1627 u24 24),Z5521,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2372 u14 14),Z6326,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3351,(R (R Z7061 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z749 79),(R Z4658 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,(R Z5632 u106 106),Z1834,Z1834⟩,⟨(R (R Z2593 u82 82) u116 116),Z6562,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3619,Z7321,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3843,(R (R Z7598 u40 40) u104 104),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4963 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,(R Z5817 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2927 49),Z6788,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4108 u76 76),(R (R Z7716 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1395,(R (R Z5055 u76 76) u126 126),Z1395,Z1395⟩,⟨Z2244,Z6082,Z2244,Z2244⟩,⟨Z3201,Z6965,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4486 u106 106),(R (R Z7832 u40 40) u104 104),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5543,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2454,(R (R Z6423 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3432,Z7105,Z3432,Z3432⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4720 u126 126),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1873,Z5699,Z1873,Z1873⟩,⟨(R (R Z2671 u20 20) u60 60),Z6598,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3661,Z7361,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7423 u92 92),(R u65 Z28 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4813,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1923,(R Z5734 u106 106),Z1923,Z1923⟩,⟨(R u22 Z2763 22),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R Z7642 u92 92),(R u65 Z238 65)⟩,⟨Z1285,(R Z4992 u76 76),Z1285,Z1285⟩,⟨Z2138,Z5853,Z2138,Z2138⟩,⟨(R Z2991 u60 60),(R (R Z6849 u40 40) u104 104),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z474,Z4352,Z7754,Z474⟩,⟨Z1495,Z5455,Z1495,Z1495⟩,⟨Z2303,Z6148,Z2303,Z2303⟩,⟨(R u127 Z3257 127),Z6996,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z714 78),Z4544,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1783,(R (R Z5571 u106 106) u126 126),Z1783,Z1783⟩,⟨(R u113 Z2526 113),(R Z6488 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3527,(R (R Z7145 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3756,(R (R Z7454 u40 40) u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4850,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1955,Z5765,Z1955,Z1955⟩,⟨(R u63 Z2808 63),(R Z6690 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4014,(R Z7663 u92 92),(R u15 Z302 15)⟩,⟨(R u18 Z1305 18),(R Z5013 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2154,(R (R Z6002 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6883,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4404,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R u78 Z1532 78),Z5496,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2349,Z6292,Z2349,Z2349⟩,⟨(R u127 Z3298 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,Z5604,Z1814,Z1814⟩,⟨(R u49 Z2543 49),Z6532,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3586,Z7166,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R Z7573 u92 92),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),(R Z4886 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,(R Z5789 u106 106),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6736 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z354,(R Z4070 u76 76),(R Z7684 u92 92),Z354⟩,⟨Z1361,(R (R Z5037 u76 76) u106 106),Z1361,Z1361⟩,⟨Z2219,(R Z6056 u92 92),Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z6934 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z586,Z4448,(R (R (R Z7820 u40 40) u104 104) u116 116),Z586⟩,⟨(R Z1631 u24 24),Z5529,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u78 Z2383 78),(R Z6338 u116 116),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3378,(R Z7070 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z4664 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1844 u40 40),(R Z5649 u126 126),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2597 49),Z6570,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7341 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3854,(R (R Z7613 u40 40) u104 104),(R Z167 u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4970 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2090,(R (R Z5822 u106 106) u126 126),Z2090,Z2090⟩,⟨(R u113 Z2946 113),Z6813,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4314,Z7725,(R u1 Z414 1)⟩,⟨(R (R Z1416 u20 20) u60 60),(R Z5424 u106 106),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2251,(R Z6092 u116 116),Z2251,Z2251⟩,⟨(R u63 Z3235 63),(R Z6971 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4500,(R Z7840 u116 116),(R u79 Z657 79)⟩,⟨Z1727,Z5548,Z1727,Z1727⟩,⟨(R Z2478 u40 40),(R Z6450 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3460,(R Z7112 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4737 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,(R Z5710 u106 106),Z1892,Z1892⟩,⟨(R u49 Z2707 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,Z7375,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35923 ok35923)
