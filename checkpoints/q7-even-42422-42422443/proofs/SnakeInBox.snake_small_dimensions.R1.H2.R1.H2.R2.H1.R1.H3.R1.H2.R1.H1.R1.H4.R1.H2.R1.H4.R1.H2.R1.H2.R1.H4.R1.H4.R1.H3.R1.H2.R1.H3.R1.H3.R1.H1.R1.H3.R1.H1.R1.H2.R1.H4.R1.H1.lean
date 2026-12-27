import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s36839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 6789140490831622602772) (lf 57349)) (node (lf 8191210140627507527822) (lf 927820693310373904) (lf 9003002018643323879512) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 7600959378354602573878) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 1004403883382341674) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3227987) (lf 8117540251321749930004) (lf 11476770955)) (node (lf 33538124849165) (lf 113254932512792) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 7600977402648716738632) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1099000917242314812) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 102265520676922) (lf 8117414160427787976742) (lf 5570453523)) (node (lf 135802102669491) (lf 918820090991181852) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995624981) (lf 122606552866852) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 1098959680723648520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 7453367412465659838520) (lf 12550627475)) (node (lf 8389107741) (lf 864793387331960876) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3375405) (lf 8117315071340380995604) (lf 1335443)) (node (lf 1335331) (lf 864770298930003984) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 963870383332311094) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 882810542271004722) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 8117333094534983532580) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 927841584031383576) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302181903) (lf 1135017065582329928) (lf 5302181903) (lf 5302181903)) (node (lf 7852679219) (lf 108864469794886) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 13086588952) (lf 7969822195638356869162) (lf 46731190542357)) (node (lf 35737953558553) (lf 7527109337371195686940) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 105015306240008) (lf 1761367) (lf 1761367)) (node (lf 1153058410315055288) (lf 828755793682972680) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280084) (lf 109964249923656) (lf 972878681561825336) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 918844280247222316) (lf 1581247) (lf 1581247)) (node (lf 8191345281055680184474) (lf 1004423673115541524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1827007) (lf 9002749775282748817420) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11074183301) (lf 3440955) (lf 9002812830075578630164) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 9150503874056812068880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 8043708259921224646714) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781959) (lf 860290895269298232) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095555379332) (lf 3309929) (lf 7969822192339821985828) (lf 918820095555379332)) (node (lf 1089973376620322978) (lf 109956800512024) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7583948817) (lf 1117004865827668044) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867093) (lf 1098993770618060882) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659603) (lf 85769423708188) (lf 9003001993354556440618) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 900805693018800156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804116164759) (lf 14966128648) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 990893079265738760) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 119857707090010) (lf 7969939299124273365052) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 119852807913516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389369885) (lf 1004410480049553444) (lf 8389369885) (lf 8389369885)) (node (lf 141304157634752) (lf 6936804511016068513804) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 846758100785922068) (lf 13356032135)) (node (lf 58827026571307) (lf 1134986279256981520) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 9150503900445091135552) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056427) (lf 1098983324787834936) (lf 2056427) (lf 2056427))) (node (node (lf 11745222791) (lf 3187075) (lf 9002902910864219226148) (lf 11745222791)) (node (lf 7852236857) (lf 113257214492696) (lf 7852236857) (lf 7852236857)) (node (lf 102158438002440724053245970) (lf 981902372551442516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 882782497342062600) (lf 8121147447) (lf 8121147447))) (node (node (lf 31338296188937) (lf 819750800632234030) (lf 9002920932959310135346) (lf 31338296188937)) (node (lf 35738222026797) (lf 1116978477548601372) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901717) (lf 1004411577950584844) (lf 8120901717) (lf 8120901717)) (node (lf 16980598973) (lf 108858631045128) (lf 16980598973) (lf 16980598973))) (node (node (lf 516111) (lf 702640709660016656) (lf 945863680867319876) (lf 516111)) (node (lf 112713432342661) (lf 900815588623450158) (lf 112713432342661) (lf 112713432342661)) (node (lf 761945) (lf 860285396503117862) (lf 761945) (lf 761945)) (node (lf 3326217) (lf 7969876222341210996748) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 7453223277486374420500) (lf 155659)) (node (lf 4362346525) (lf 1116971880478507024) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 7600977392753112088630) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 1004410480452206634) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3490133) (lf 9003001981259928535060) (lf 11476885643)) (node (lf 1351112876580175884) (lf 7516553240) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14832738507) (lf 918844282663174216) (lf 14832738507) (lf 14832738507)) (node (lf 7449731119) (lf 1004418178778546244) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 89619861700624) (lf 9002893904764476096550) (lf 14161191059)) (node (lf 135801968418983) (lf 981870486713892892) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133264076869) (lf 122609103093823) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 828752495148040200) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 918839888039215168) (lf 882806689014251576) (lf 14698373275)) (node (lf 139100906021021) (lf 981886979388424236) (lf 139100906021021) (lf 139100906021021)) (node (lf 67626206978123) (lf 846758098034458644) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 666609717644263436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 6936741465019331723284) (lf 1409359877)) (node (lf 417827) (lf 7600959357463881646096) (lf 417827) (lf 417827)) (node (lf 4899512329) (lf 7527136375461634375738) (lf 4899512329) (lf 4899512329)) (node (lf 1876133) (lf 909832140035276850) (lf 1876133) (lf 1876133))) (node (node (lf 86321394720907) (lf 3490145) (lf 6936777502612443775012) (lf 86321394720907)) (node (lf 1581201) (lf 1116992771199516696) (lf 1581201) (lf 1581201)) (node (lf 113813078204559) (lf 9298140907827865796680) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 945866985240674378) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771907383428) (lf 89620667007004) (lf 7305757423382114566186) (lf 85771907383428)) (node (lf 8120705081) (lf 9297996768450533867548) (lf 8120705081) (lf 8120705081)) (node (lf 12618104419557713788998) (lf 105015977410568) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389615675) (lf 990885382684229640) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 927853678659469379) (lf 1098979471933636664) (lf 86322065875085)) (node (lf 1581121) (lf 109958679560236) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 1099000914557960212) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 6789167508031340363788) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3375425) (lf 7453313349478921994260) (lf 1105927)) (node (lf 15503581351) (lf 927820695592353808) (lf 15503581351) (lf 15503581351)) (node (lf 50033081294923) (lf 981886980865081402) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 891817741928415288) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301739535) (lf 3506545) (lf 7231970443788607258660) (lf 5301739535)) (node (lf 4094107699) (lf 1117002666804314136) (lf 4094107699) (lf 4094107699)) (node (lf 7583932433) (lf 9150566957436944203852) (lf 7583932433) (lf 7583932433)) (node (lf 8389566549) (lf 1098997069152944216) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159239) (lf 102265520603180) (lf 8117396152626348228658) (lf 12282159239)) (node (lf 103916399583387) (lf 7600977378459460927516) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571222) (lf 1004384090159480844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084829) (lf 909830483788398600) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6936696433977169445004) (lf 819734300642705424) (lf 972880880585080892) (lf 6936696433977169445004)) (node (lf 680003) (lf 117655261069356) (lf 680003) (lf 680003)) (node (lf 105181121517887267174711324) (lf 1004413778584485924) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3219847) (lf 7748461250260765179916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 8117450179329202356244) (lf 79791760533807327459983364)) (node (lf 90068884478223274941366282) (lf 864776894657298456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 927847083871420480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 891817742196850748) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 3416479) (lf 9002956954059747770404) (lf 1187857)) (node (lf 4093943829) (lf 119852807913496) (lf 4093943829) (lf 4093943829)) (node (lf 133605092909203) (lf 119854284357716) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 738671705165299720) (lf 16712130775) (lf 16712130775))) (node (node (lf 84628054252200188107210772) (lf 95668451049518) (lf 9002983983354093436978) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 981870488190664732) (lf 8389107771) (lf 8389107771)) (node (lf 66526426865689) (lf 1004421473555382284) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050845) (lf 1098989367538040840) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319055) (lf 7526974222785304559632) (lf 9002983993249698086980) (lf 1319055)) (node (lf 1026930679425286276) (lf 963865983540953134) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585337443753328672) (lf 1004406082137194534) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3326221) (lf 7969903243938975268876) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 738671709728833556) (lf 1138821)) (node (lf 270361) (lf 7379517363785671557136) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 9150503894947532996662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 1004423674591936554) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3490135) (lf 6936723459416915230756) (lf 1155085)) (node (lf 11142328850567594819598) (lf 864786790262095896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 8043708267617806041160) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 122608700686404) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 864780748316999696) (lf 9002956955159259398182) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 783712102706954268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972254741) (lf 122604941836296) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956283609) (lf 909817289648668680) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129237069837) (lf 105564055928896) (lf 9002902921859335503928) (lf 51129237069837)) (node (lf 1135012671898730652) (lf 900825483422728236) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 12765696388745191309338) (lf 1004410478975811604) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 6789140486433576091660) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 765693307493105684) (lf 2483134469)) (node (lf 1466531) (lf 900799097828081680) (lf 1466531) (lf 1466531)) (node (lf 7047159881) (lf 864793390553235514) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 972882534818578482) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3195235) (lf 8117369123332002562084) (lf 112709673787525)) (node (lf 3691405331) (lf 918839882200645656) (lf 3691405331) (lf 3691405331)) (node (lf 999912930287337614) (lf 927853679062138956) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 111063493050442) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 900809546141335580) (lf 846770195413827626) (lf 85771907383428)) (node (lf 136902151184567) (lf 864776895999770652) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441748167) (lf 108864469516296) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 846774590507466760) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230797) (lf 112157702848579) (lf 8117450201319434911804) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 112155823800364) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241869853) (lf 1004396186398179364) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 7969759128750899150860) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 828743702276407316) (lf 4764803079)) (node (lf 1368229) (lf 981863889644453904) (lf 1368229) (lf 1368229)) (node (lf 99739700883462732043010058) (lf 8043681241621995257920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044872) (lf 945860937456959544) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5301723143) (lf 3309941) (lf 846766896878944292) (lf 5301723143)) (node (lf 4094058533) (lf 963882476215304216) (lf 4094058533) (lf 4094058533)) (node (lf 925713) (lf 981897974504915022) (lf 925713) (lf 925713)) (node (lf 1135043461982863588) (lf 1099000919389798492) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13745439023113) (lf 112161125400620) (lf 7969840214434912895026) (lf 13745439023113)) (node (lf 138001260109979) (lf 918820093407363100) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401685) (lf 860285394758287372) (lf 5973401685) (lf 5973401685)) (node (lf 14020102025499227619388) (lf 1098981670956531720) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414155484147122316) (lf 918813493921251344) (lf 1098981670956892220) (lf 8117414155484147122316)) (node (lf 1728707) (lf 138546787516460) (lf 1728707) (lf 1728707)) (node (lf 139103053652125) (lf 1004421475165995044) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293443) (lf 9002839847275296391180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143287027277828) (lf 3244363) (lf 9002902902068126203924) (lf 9740205143287027277828)) (node (lf 837765199679471754) (lf 85767544340504) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241755211) (lf 981890277923520576) (lf 6241755211) (lf 6241755211)) (node (lf 16980467917) (lf 1004418178241675324) (lf 16980467917) (lf 16980467917))) (node (node (lf 1140957193) (lf 3359103) (lf 9003001990056021557284) (lf 1140957193)) (node (lf 11363464596172407341076) (lf 117655261069336) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1089990970752647314) (lf 138546787516500) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 846758097832804360) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1116988376039227438) (lf 7305757431078695960632) (lf 1269787)) (node (lf 4362575917) (lf 9298275991627431346204) (lf 4362575917) (lf 4362575917)) (node (lf 66526426767385) (lf 1098983321835044876) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549821) (lf 118754235842568) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269903) (lf 8043483056850111528976) (lf 972886378143219782) (lf 1269903)) (node (lf 47834057990151) (lf 9150422830154240180278) (lf 47834057990151) (lf 47834057990151)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 9002956940865608237068) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 6936723450620822208532) (lf 1204359)) (node (lf 10805813393) (lf 837748701165731856) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 9150512902146787754038) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 860288695843356722) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217707533) (lf 3490139) (lf 6936741473815424745508) (lf 42334217707533)) (node (lf 11745419407) (lf 837769590141796376) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 963880277192114248) (lf 1695823) (lf 1695823)) (node (lf 8657969257) (lf 945864786217418822) (lf 8657969257) (lf 8657969257))) (node (node (lf 1677893651) (lf 89619862257680) (lf 7748434245155675324458) (lf 1677893651)) (node (lf 1515577) (lf 8043600157037493141532) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 122606552645640) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284696) (lf 1098968476816801800) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 51131384569877) (lf 963880282359513160) (lf 7969939296925250109496) (lf 51131384569877)) (node (lf 532543) (lf 981890277923356716) (lf 532543) (lf 532543)) (node (lf 138003407855819) (lf 945860935041040404) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 7748371178268217606156) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 7231925398996240449556) (lf 4630814725)) (node (lf 125355399856260) (lf 918813494458548240) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 900822185693216826) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 105015306682418) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 7231952429390097743908) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 105560632983576) (lf 133603213631667) (lf 133603213631667)) (node (lf 5302231057) (lf 9150512914241415659596) (lf 5302231057) (lf 5302231057)) (node (lf 16309182643) (lf 1004421478253002834) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910023) (lf 85767544659996) (lf 7969885246033140170794) (lf 1677910023)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 122609640030216) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980598971) (lf 1098976173398310920) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682645) (lf 117653516222499) (lf 7969903270327254335548) (lf 121506840682645)) (node (lf 12953559201) (lf 1117004865827602476) (lf 12953559201) (lf 12953559201)) (node (lf 8389369941) (lf 1004403882979688484) (lf 8389369941) (lf 8389369941)) (node (lf 1056833) (lf 6789203536828359393292) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 7453331363877431509012) (lf 11208351879)) (node (lf 12349391012) (lf 9150548910053085855760) (lf 12349391012) (lf 12349391012)) (node (lf 129206509478091) (lf 7600977398250670227520) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960491) (lf 990896933730746424) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745239183) (lf 3424633) (lf 882795693897973796) (lf 11745239183)) (node (lf 7852154917) (lf 1135019264605519896) (lf 7852154917) (lf 7852154917)) (node (lf 63227757764691) (lf 8043744299713359953998) (lf 63227757764691) (lf 63227757764691)) (node (lf 138554908754148) (lf 738667307118723080) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 18143619751945) (lf 119857706909740) (lf 8117450195821876772914) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 927827292662120476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901719) (lf 860290892316508172) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 990899676335603720) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270351) (lf 981863889643962384) (lf 7969903274725300846660) (lf 270351)) (node (lf 97926681079912863791333380) (lf 864786793483468846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138553297830044) (lf 122606553202724) (lf 138553297830044) (lf 138553297830044)) (node (lf 3211529) (lf 846753702739410956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3211601) (lf 7969939277134040809492) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 100059182366744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 963875880890449984) (lf 51132458688525) (lf 51132458688525)) (node (lf 15705342156) (lf 1004423675799896124) (lf 15705342156) (lf 15705342156))) (node (node (lf 1204243) (lf 3506559) (lf 9002812839971183280166) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 136347495825432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610195) (lf 1117010363386036310) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 945837291111350280) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 100066497790006) (lf 8117414170323392626744) (lf 10537361555)) (node (lf 68723839311917) (lf 837769590141796396) (lf 68723839311917) (lf 68723839311917)) (node (lf 16644776150) (lf 860278798225293332) (lf 16644776150) (lf 16644776150)) (node (lf 1056891) (lf 6051198665889813790732) (lf 1056891) (lf 1056891))) (node (node (lf 1564823) (lf 819734300642869264) (lf 9002984000946279481426) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 864791189650931766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876579) (lf 1098983323579875366) (lf 876579) (lf 876579)) (node (lf 3490073) (lf 9003001976861882023948) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 6936714443421567451156) (lf 90117)) (node (lf 1318945) (lf 79170474704912) (lf 1098997064119681112) (lf 1318945)) (node (lf 118210990497927) (lf 900819986669961270) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 860290894329774122) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3277139) (lf 972858890352525332) (lf 13624254603)) (node (lf 11068316684945203691532) (lf 5637505048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 121509793849541) (lf 918844280784126024) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 1004411581708681284) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 113260637044803) (lf 846767996390572070) (lf 10134659219)) (node (lf 101717107859607) (lf 927827290380140572) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 122606687084582) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305946681) (lf 747687700647411720) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 981886984287633466) (lf 7748515317645549535288) (lf 14698111123)) (node (lf 68723570745373) (lf 900822184887795756) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398278219) (lf 828743699524943892) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899582) (lf 7748299120674179547148) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 9002758786880050085908) (lf 7158066364012550996100)) (node (lf 303139) (lf 864770300809052176) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 981884781841825846) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1004410480989077554) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098442) (lf 3375457) (lf 765702103586127908) (lf 81000834017453136398098442)) (node (lf 8781505959233624260750) (lf 100061195714584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 963880278936961096) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896979) (lf 122608834904134) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704458261) (lf 95668450738200) (lf 8117396148228301717546) (lf 5704458261)) (node (lf 66524816023607) (lf 837755298235498524) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106587207) (lf 122607492284424) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410180837560) (lf 846770192460890120) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85837127663781805736280076) (lf 1135017068199903304) (lf 9002983986652628320312) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 927851479636181036) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675162) (lf 105013293416468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 6272640659568023879692) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 6936804515414115024916) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 927820693713305616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14497161414) (lf 963872580610719802) (lf 14497161414) (lf 14497161414)) (node (lf 16577781927) (lf 1004406083345154104) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3342697) (lf 8117396144929766834212) (lf 1171471)) (node (lf 1089971177395601554) (lf 963880277192015896) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 630857) (lf 1135019264605585484) (lf 630857) (lf 630857)) (node (lf 8389599349) (lf 1099000918718709842) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838921751) (lf 95668450738220) (lf 1098971775352242218) (lf 5838921751)) (node (lf 103916399648939) (lf 8043681221830785957916) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804116066455) (lf 134153237331976) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 101162049536008) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 702640708586242064) (lf 945859282820808764) (lf 121506572181645)) (node (lf 565315) (lf 7516880940) (lf 565315) (lf 565315)) (node (lf 68725718556749) (lf 891817740586237988) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 891803995751956615) (lf 3211591) (lf 9002857866071852417044) (lf 891803995751956615)) (node (lf 58827831877675) (lf 9298275985030361579536) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478226456770) (lf 927847081992372288) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925323) (lf 1099000916973879352) (lf 1925323) (lf 1925323))) (node (node (lf 13892706439) (lf 3219847) (lf 7969903257133114802212) (lf 13892706439)) (node (lf 3825508373) (lf 1117005965339246616) (lf 3825508373) (lf 3825508373)) (node (lf 102158438020455122562727954) (lf 117655261069396) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 972854491231649800) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 837765199141748782) (lf 8117513246216660074546) (lf 48932092846089)) (node (lf 35738222026781) (lf 1134992876326518812) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973385241) (lf 1004413776973873164) (lf 5973385241) (lf 5973385241)) (node (lf 139105067049149) (lf 1098987168514752520) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10551816850932691550222) (lf 6862891436130552741904) (lf 9002956971651933814852) (lf 10551816850932691550222)) (node (lf 125907840311429) (lf 900815590502498350) (lf 125907840311429) (lf 125907840311429)) (node (lf 8657805401) (lf 1004400584578973734) (lf 8657805401) (lf 8657805401)) (node (lf 3178765) (lf 8117450174931155845132) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 7748371182666264117268) (lf 286739)) (node (lf 270365) (lf 7379481334988652527632) (lf 270365) (lf 270365)) (node (lf 7896134315035445444742) (lf 918834385179476022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892515) (lf 1004413778987139114) (lf 1892515) (lf 1892515))) (node (node (lf 13624369291) (lf 3359063) (lf 1098959680724336660) (lf 13624369291)) (node (lf 1433647) (lf 136347495268376) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9150503904843137646664) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 1004421477313478724) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 7969885243834116915238) (lf 12013723795)) (node (lf 135801968418967) (lf 85769423519772) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327672078421) (lf 122609640030271) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554777) (lf 846766893925957640) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043618171440365453450) (lf 927847087293972544) (lf 9002893914660080746552) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 102262098051116) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398212635) (lf 860290892853379092) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 9002677717688710758412) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 7231889370199221420052) (lf 2483101701)) (node (lf 1351843) (lf 900799095949033488) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 7600923351756606799930) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1004413779524010034) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3514795) (lf 7231925407792333471780) (lf 112709673787531)) (node (lf 12886327440) (lf 918836583665713176) (lf 12886327440) (lf 12886327440)) (node (lf 131405532717199) (lf 1117002666804641864) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 783715955829489692) (lf 7748479281151949111338) (lf 85771907383428)) (node (lf 8120639513) (lf 7379562406379015110684) (lf 8120639513) (lf 8120639513)) (node (lf 12617969311018801217558) (lf 122608163454984) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8255332411) (lf 93465468026888) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914386186389) (lf 112155823800355) (lf 7453367414664683094076) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1117002666804314156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241869909) (lf 860278799299035172) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 6936741460621285212172) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 7748461254658811691028) (lf 1006706695)) (node (lf 12282290311) (lf 9150512881256066826256) (lf 12282290311) (lf 12282290311)) (node (lf 58829979639883) (lf 7527172407557188288576) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 1004411580903374904) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154239499) (lf 3539313) (lf 7453331372673524531236) (lf 3154239499)) (node (lf 3825623077) (lf 1135017065582231576) (lf 3825623077) (lf 3825623077)) (node (lf 925769) (lf 9298140910026889052236) (lf 925769) (lf 925769)) (node (lf 112434676557187077582389332) (lf 1099000919121363032) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642887) (lf 102259078152236) (lf 9002839868166017318962) (lf 14429642887)) (node (lf 138001394393259) (lf 918820091528314908) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076798002144061472918) (lf 860277698176778252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558109) (lf 972880879511109640) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117288054694580748428) (lf 837748699420622864) (lf 9002983988851651575868) (lf 8117288054694580748428)) (node (lf 1614019) (lf 119854284357676) (lf 1614019) (lf 1614019)) (node (lf 139103053766861) (lf 945860936114782244) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 7969822179145682452492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 882786897804951572) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 900805692213133336) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 9150512907644345892928) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1004411581171810364) (lf 16846250187) (lf 16846250187))) (node (node (lf 9346855575561) (lf 3441021) (lf 8117540260117842952228) (lf 9346855575561)) (node (lf 7852236837) (lf 7516880920) (lf 7852236837) (lf 7852236837)) (node (lf 1089990970954113218) (lf 1117012562409111636) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 765693303332175880) (lf 16712130743) (lf 16712130743))) (node (node (lf 84628054252196339615170568) (lf 963865988708352046) (lf 9003001997752602951730) (lf 84628054252196339615170568)) (node (lf 33539064438813) (lf 9150566931048665137180) (lf 33539064438813) (lf 33539064438813)) (node (lf 8120901705) (lf 1004423672578670604) (lf 8120901705) (lf 8120901705)) (node (lf 17249050813) (lf 990907372917112840) (lf 17249050813) (lf 17249050813))) (node (node (lf 1564833) (lf 7600761199080276983824) (lf 990899677141106756) (lf 1564833)) (node (lf 1026932878448541828) (lf 981880382318870574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 8117477196528920117260) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 9002749779680795328532) (lf 1204357)) (node (lf 4362346513) (lf 7527091316375616405520) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 927841584434233398) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 105014769811498) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3539287) (lf 7969741127546529169444) (lf 24740957888523)) (node (lf 11745452199) (lf 918829986595848216) (lf 11745452199) (lf 11745452199)) (node (lf 13758931085) (lf 927851481917931592) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 900827137522073616) (lf 972868785957175334) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 7084369465202851627036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610133) (lf 105013292728328) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283577) (lf 972867685371379720) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129505521677) (lf 918844286085726280) (lf 7969903268128231079992) (lf 51129505521677)) (node (lf 1135012671898730652) (lf 918839882200645676) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 121510733439179) (lf 1004411578487455764) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 6936714439023520940044) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 9002776801278559600660) (lf 4630618117)) (node (lf 1351717) (lf 9150485859658302554128) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 9150449853951027707962) (lf 5973286921) (lf 5973286921)) (node (lf 7449944167) (lf 1004421476105519154) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479126669) (lf 3228003) (lf 801730900605157412) (lf 112710479126669)) (node (lf 3959840787) (lf 927847081589604376) (lf 3959840787) (lf 3959840787)) (node (lf 1071978770998050958) (lf 7896134317226884448332) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 122609103339594) (lf 16577880243) (lf 16577880243))) (node (node (lf 10470203524) (lf 918823944650850332) (lf 9002857878166480322602) (lf 10470203524)) (node (lf 16711622839) (lf 7896071240443822080028) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 122608834625544) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 882803388063301640) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730843) (lf 113255335444515) (lf 882808888037507132) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 963882476215304236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51133398294557) (lf 860285396368900132) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034753) (lf 8117333081340843999244) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 9002839851673342902292) (lf 4764852231)) (node (lf 12416508069) (lf 79172354080784) (lf 12416508069) (lf 12416508069)) (node (lf 99740291179273090748661770) (lf 900825486107148352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860028488) (lf 1004418177973239864) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5301985295) (lf 3252619) (lf 9002857874867945439268) (lf 5301985295)) (node (lf 4094058517) (lf 981896874993221656) (lf 4094058517) (lf 4094058517)) (node (lf 12396716463577138528272) (lf 113257214541902) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1135043461982863588) (lf 134153237332072) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31337759301653) (lf 112155286855724) (lf 8117414167024857743410) (lf 31337759301653)) (node (lf 7010609527555859234970) (lf 9150503880653881835548) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66526426882133) (lf 1004400582834143244) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658288700) (lf 891820483057057800) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 927820693310210064) (lf 7453376426261984362564) (lf 8117414157133615890572)) (node (lf 1613893) (lf 1135043453861691436) (lf 1613893) (lf 1613893)) (node (lf 138553297944780) (lf 990896932388569124) (lf 138553297944780) (lf 138553297944780)) (node (lf 3318163) (lf 7231970430594467725324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 3260747) (lf 8117477200926966628372) (lf 1138699)) (node (lf 1053944579064422562) (lf 981870486713761816) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167996941) (lf 105560633147456) (lf 5167996941) (lf 5167996941)) (node (lf 16980418765) (lf 972882535489667132) (lf 16980418765) (lf 16980418765))) (node (node (lf 9731956877) (lf 3383707) (lf 1098968476817358884) (lf 9731956877)) (node (lf 11363716799950966112276) (lf 1117010363385823256) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8929206034056095482002) (lf 1135043453861691476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 882786895388639240) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 1135002774548742190) (lf 7453331383668640809016) (lf 3959660571)) (node (lf 4362575901) (lf 837765192095219756) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043081) (lf 1099000914021089292) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664395965) (lf 1098997064119549960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 702640714223419408) (lf 972888577166475338) (lf 1564827)) (node (lf 56630687883271) (lf 7379562420672666271798) (lf 56630687883271) (lf 56630687883271)) (node (lf 843843) (lf 1004421475300212774) (lf 843843) (lf 843843)) (node (lf 3375385) (lf 8117540246923703418892) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 7231871355800711905300) (lf 1335431)) (node (lf 12953329821) (lf 7379562399781945344016) (lf 12953329821) (lf 12953329821)) (node (lf 5973286983) (lf 9298086854736732602422) (lf 5973286983) (lf 5973286983)) (node (lf 7047258181) (lf 1004403883919212594) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3539291) (lf 7231889378995314442276) (lf 24740957888517)) (node (lf 16040452263) (lf 864791188308672536) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 981894675970031688) (lf 5302214727) (lf 5302214727)) (node (lf 1657395039200723048) (lf 1004418178912763974) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5704425491) (lf 1116982327450206224) (lf 9002812842170206535722) (lf 5704425491)) (node (lf 4362543159) (lf 819740901605031964) (lf 4362543159) (lf 4362543159)) (node (lf 64327135043605) (lf 122606686879752) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284664) (lf 801731996492808200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569869) (lf 963880284506996808) (lf 8117513249515194957880) (lf 51131384569869)) (node (lf 516155) (lf 105560632983596) (lf 516155) (lf 516155)) (node (lf 120410684874907) (lf 1004418175557320724) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 7969732107153134878732) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3522871) (lf 7305712375291212873748) (lf 10000375941)) (node (lf 1368103) (lf 7896125277042280857616) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 900822187572265018) (lf 118760746303684) (lf 118760746303684)) (node (lf 6912794663) (lf 122607492726834) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3211625) (lf 7305739405685070168100) (lf 918813498284261508)) (node (lf 133602945163411) (lf 1116998268757737496) (lf 133602945163411) (lf 133602945163411)) (node (lf 647241) (lf 963882476215369804) (lf 647241) (lf 647241)) (node (lf 9224480056519836713138) (lf 990907379560972370) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 981874339434151964) (lf 8117540263416377835562) (lf 3691192343)) (node (lf 33539064487979) (lf 9298023790048298139676) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804250415255) (lf 122610042732552) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315739) (lf 846777889042399240) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 119857706909780) (lf 8117477222917199183932) (lf 103914654638221)) (node (lf 17248559293) (lf 113255335444524) (lf 17248559293) (lf 17248559293)) (node (lf 6241820701) (lf 860290893927120932) (lf 6241820701) (lf 6241820701)) (node (lf 17249050873) (lf 6936777489418304241676) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 7748479269057321205780) (lf 13355835527)) (node (lf 1400875) (lf 9150566924451595370512) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 918839882737614912) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266891) (lf 1004423675531460664) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892722831) (lf 3449251) (lf 9002893903664964468772) (lf 13892722831)) (node (lf 7852154901) (lf 113255335444504) (lf 7852154901) (lf 7852154901)) (node (lf 63228026216531) (lf 9298140911126400680014) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105316) (lf 765688905285599240) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 31337759285257) (lf 10939662380) (lf 882803390479368242) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 963856087936303132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973401625) (lf 1004406080392364044) (lf 5973401625) (lf 5973401625)) (node (lf 16980599029) (lf 107759119400968) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 79172353589264) (lf 8117477227315245695044) (lf 221207)) (node (lf 97926681115941660810297348) (lf 9150449847353957941294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827035) (lf 1098983323445657636) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 9002857861673805905932) (lf 3227913) (lf 3227913)))) (node (node (node (lf 5033517067) (lf 3244369) (lf 8117513229723985657876) (lf 5033517067)) (node (lf 33538124898341) (lf 105557411594264) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241755205) (lf 981890279399964736) (lf 6241755205) (lf 6241755205)) (node (lf 16913350860) (lf 105015977771068) (lf 16913350860) (lf 16913350860))) (node (node (lf 3422724115) (lf 3539327) (lf 6936804525309719674918) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 837755296490553372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369429) (lf 1135026961187209306) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440393833) (lf 972858889278226440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 846777891995222072) (lf 10537361547)) (node (lf 68723839311901) (lf 864791188308672556) (lf 68723839311901) (lf 68723839311901)) (node (lf 136354006221000) (lf 1004393986301149204) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056887) (lf 6124985642184786214924) (lf 1056887) (lf 1056887))) (node (node (lf 1826967) (lf 864770297587662864) (lf 9003002015344788996178) (lf 1826967)) (node (lf 118211393167559) (lf 864791191529979958) (lf 118211393167559) (lf 118211393167559)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 1098955282677825548) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 7231862348601457147924) (lf 90119)) (node (lf 2214830105) (lf 981863889644126224) (lf 1098999263142936668) (lf 2214830105)) (node (lf 127008023109831) (lf 900819988549009462) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 1004406082405629994) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3342675) (lf 9002983966861419020308) (lf 11476787339)) (node (lf 1351112876580225060) (lf 117653515894808) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 13758980293) (lf 7896125307828606435400) (lf 13758980293) (lf 13758980293)) (node (lf 7584210991) (lf 909834889686761540) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 119857706909763) (lf 7748515307749944885286) (lf 10403094675)) (node (lf 135802102669463) (lf 85767544471580) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 122608700391487) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 765702099425329160) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 102265521045562) (lf 7969876246530466807864) (lf 12550627467)) (node (lf 106115557187741) (lf 918836583665713196) (lf 106115557187741) (lf 106115557187741)) (node (lf 67626206978131) (lf 860288693830090772) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105595) (lf 7969660049559096819724) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3457325) (lf 6567806583544469602324) (lf 1089541)) (node (lf 319523) (lf 9150449830861283524624) (lf 319523) (lf 319523)) (node (lf 5973286981) (lf 1116992771199991862) (lf 5973286981) (lf 5973286981)) (node (lf 2007269) (lf 891817741525762098) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 9002776810074652622884) (lf 81000834017453136196747268)) (node (lf 1581231) (lf 963870381587218456) (lf 1581231) (lf 1581231)) (node (lf 12322920480632667160590) (lf 9150548940839411433544) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8255332435) (lf 1098987173548294214) (lf 8255332435) (lf 8255332435))) (node (node (lf 5704491029) (lf 109962102112280) (lf 9002839863767970807850) (lf 5704491029)) (node (lf 66524279136281) (lf 837755300114546716) (lf 66524279136281) (lf 66524279136281)) (node (lf 65426781003847) (lf 105015708942344) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 882798990016725000) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 927853678659469347) (lf 990893080071340088) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 109956800512044) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029609626) (lf 122605479460884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 6936723446222775697420) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 7231952420594004721684) (lf 13221798021)) (node (lf 12282355879) (lf 7896134284241535614992) (lf 12282355879) (lf 12282355879)) (node (lf 14497161412) (lf 981886979388637242) (lf 14497161412) (lf 14497161412)) (node (lf 15503777959) (lf 882810542673657912) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973579) (lf 3285391) (lf 828752498369429540) (lf 1140973579)) (node (lf 1089973376418857106) (lf 981894675969933336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 925773) (lf 9150548943038434689100) (lf 925773) (lf 925773)) (node (lf 8121131093) (lf 1004423677678944344) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 100066497314860) (lf 6936804531906789441586) (lf 12282159251)) (node (lf 103916399648923) (lf 900805694897848348) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571270) (lf 134155384815624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 1098979471933243400) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730837) (lf 79167790186512) (lf 9002956967253887303740) (lf 121508719730837)) (node (lf 581699) (lf 136347495596076) (lf 581699) (lf 581699)) (node (lf 51132995575837) (lf 1004411579561197604) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 7305739392490930634764) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209159) (lf 3227975) (lf 7748515297854340235284) (lf 40133852209159)) (node (lf 58826892337163) (lf 85764859985944) (lf 58826892337163) (lf 58826892337163)) (node (lf 8043708269824413548682) (lf 7896134310629814681664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925291) (lf 882810542942093372) (lf 1925291) (lf 1925291))) (node (node (lf 13892968591) (lf 3375485) (lf 9002920925262728740900) (lf 13892968591)) (node (lf 7852204069) (lf 1135020364117164056) (lf 7852204069) (lf 7852204069)) (node (lf 133605361377491) (lf 1117010363385823316) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 990868890009567240) (lf 16712130803) (lf 16712130803))) (node (node (lf 84626873552489231146975240) (lf 864786796906020910) (lf 9002956961756329164850) (lf 84626873552489231146975240)) (node (lf 4094124077) (lf 8043744272225569259548) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 1004418175020449804) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249050869) (lf 945866977925742600) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319067) (lf 7084252365015470014480) (lf 8117540277710028996676) (lf 1319067)) (node (lf 1026932878649893058) (lf 918829987132964910) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1056861) (lf 1004403883113906214) (lf 1056861) (lf 1056861)) (node (lf 3244301) (lf 9002893890470824935436) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 7969732111551181389844) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 783705505637187600) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 7896125297933001785398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 945860936517435434) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3408215) (lf 6272640672762163413028) (lf 13624500363)) (node (lf 25841409253391) (lf 138546786959384) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 927851480038883400) (lf 13758980237) (lf 13758980237)) (node (lf 16040943791) (lf 1004423676336767044) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 8117477210822571278374) (lf 14161207443)) (node (lf 135801968320663) (lf 1116978477548273692) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133264076821) (lf 14966128703) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775554745) (lf 882795691481792520) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1286173) (lf 105564055699520) (lf 7969885253729721565240) (lf 1286173)) (node (lf 105565801365660) (lf 1116994970222805036) (lf 105565801365660) (lf 105565801365660)) (node (lf 50033349713947) (lf 1004406080929234964) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105535) (lf 6125057699778824273932) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 7305676346494193844244) (lf 4630585349)) (node (lf 1368227) (lf 7896107262643771342864) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 864793388674187322) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 945860937054306354) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 3539297) (lf 7305712384087305895972) (lf 112710479093899)) (node (lf 1466419) (lf 102260219002904) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1135017065582559304) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 1004421477716131914) (lf 16443662547) (lf 16443662547))) (node (node (lf 10470203538) (lf 837759151358033948) (lf 7969840210036866383914) (lf 10470203538)) (node (lf 66524816023577) (lf 7527136358968959959068) (lf 66524816023577) (lf 66524816023577)) (node (lf 12618104419557713788950) (lf 107764957872136) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8255266907) (lf 1098971775351734280) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506572230805) (lf 112157702848547) (lf 7748515319844572790844) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 1135017065582231596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241869901) (lf 1004393987374891044) (lf 6241869901) (lf 6241869901)) (node (lf 8658067521) (lf 7231889365801174908940) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 7969822183543728963604) (lf 1543577607)) (node (lf 15503646887) (lf 9298086833846011674640) (lf 15503646887) (lf 15503646887)) (node (lf 50033081278475) (lf 7600959383852160712768) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040712) (lf 909832140437930040) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5301723147) (lf 3195253) (lf 7969840206738331500580) (lf 5301723147)) (node (lf 3825623061) (lf 927853678659469336) (lf 3825623061) (lf 3825623061)) (node (lf 598033) (lf 1117004865827897420) (lf 598033) (lf 598033)) (node (lf 139104933028083) (lf 122610311299164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 105564055535660) (lf 7231970451485188653106) (lf 14429905047)) (node (lf 102816351084699) (lf 7896125283639350624284) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798001593970114710) (lf 1004392886252634124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 990895278289027080) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 864770297587499024) (lf 990895279094595644) (lf 8117414157133615939732)) (node (lf 1630403) (lf 1135026961187029036) (lf 1630403) (lf 1630403)) (node (lf 121510733389981) (lf 1004418176631062564) (lf 121510733389981) (lf 121510733389981)) (node (lf 3260675) (lf 8117396131735627300876) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205143286557491204) (lf 3162443) (lf 9002893894868871446548) (lf 9740205143286557491204)) (node (lf 102816082649227) (lf 918820090991050776) (lf 102816082649227) (lf 102816082649227)) (node (lf 1679437) (lf 9298086860234290741312) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 1004413780195098684) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973581) (lf 3506557) (lf 972867686445547556) (lf 1140973581)) (node (lf 7852236821) (lf 136347495596056) (lf 7852236821) (lf 7852236821)) (node (lf 981902380672499858) (lf 1135026961187029076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 801722100888010760) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210760) (lf 981880387217866798) (lf 1098976173398753330) (lf 84628054252200188107210760)) (node (lf 68723570860077) (lf 9298140883638609985564) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973286937) (lf 105012756545548) (lf 5973286937) (lf 5973286937)) (node (lf 141304224522429) (lf 1098993765584617480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826977) (lf 702640712344371216) (lf 9003002007648207601732) (lf 1826977)) (node (lf 1630279) (lf 95665028497454) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 1004411579695415334) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 9002920912068589207564) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 6272640663966070390804) (lf 1335429)) (node (lf 270353) (lf 819734302656217104) (lf 270353) (lf 270353)) (node (lf 4899528773) (lf 7896134305132256542774) (lf 4899528773) (lf 4899528773)) (node (lf 8929278100447367282850) (lf 122606955855914) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3359067) (lf 6567806592340562624548) (lf 24740957921293)) (node (lf 11745452175) (lf 95663149137944) (lf 11745452175) (lf 11745452175)) (node (lf 14832738445) (lf 9150512912042392404040) (lf 14832738445) (lf 14832738445)) (node (lf 1076488969238724782) (lf 1099000917779185732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 9002983976757023670310) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7527091322972686172188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 122605478772744) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641107641) (lf 990882084149297160) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537050976269) (lf 927851487487967304) (lf 8117477220718175928376) (lf 33537050976269)) (node (lf 138551150198940) (lf 927847081589604396) (lf 138551150198940) (lf 138551150198940)) (node (lf 138003542139083) (lf 909832138022010900) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 7231862344203410636812) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 6789203541226405904404) (lf 2483200005)) (node (lf 6778363941) (lf 9298059812248247402512) (lf 6778363941) (lf 6778363941)) (node (lf 7047028745) (lf 9298023806540972556346) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 990896933328093234) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093893) (lf 3309923) (lf 9002812838871671652388) (lf 112710479093893)) (node (lf 32439284424723) (lf 105558753935384) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998018190) (lf 8043708269816829296716) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 1098989372571549770) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 85767544397852) (lf 7969876238833885413418) (lf 1237015)) (node (lf 16711688377) (lf 8043645193033766928412) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748119) (lf 122609103093768) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599019) (lf 972875381952888840) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 113260637093966) (lf 9002893916859104002108) (lf 88521223348365)) (node (lf 12953559225) (lf 981896874993221676) (lf 12953559225) (lf 12953559225)) (node (lf 68725718605853) (lf 1004400584444756004) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056881) (lf 765688909446594572) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 7231970434992514236436) (lf 4764917767)) (node (lf 1515687) (lf 1116971880478834704) (lf 1515687) (lf 1515687)) (node (lf 99740291233316286277107722) (lf 9150485886046581620800) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 972882535221231672) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3375481) (lf 7748515306650433257508) (lf 9731956875)) (node (lf 7852236851) (lf 112157702848536) (lf 7852236851) (lf 7852236851)) (node (lf 1728595) (lf 1117005965339295822) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 134155384815720) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 48929945346069) (lf 10939433004) (lf 846774593460338738) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 927827290783072284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106603545) (lf 860288693293219852) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227422780) (lf 945863679390810120) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270363) (lf 79170474541072) (lf 7969885260326791331908) (lf 270363)) (node (lf 97926681115943860034904130) (lf 837765193840148526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 121510666272924) (lf 1004423674189283364) (lf 121510666272924) (lf 121510666272924)) (node (lf 3350935) (lf 7969840193544191967244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812045835) (lf 3293515) (lf 909808495569223700) (lf 1812045835)) (node (lf 1053937981793255562) (lf 85769423388696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 1116998268757901376) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554170441932) (lf 1004421476776607804) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 10805715085) (lf 3408255) (lf 6936741474914936373286) (lf 10805715085)) (node (lf 1499191) (lf 119854284357656) (lf 1499191) (lf 1499191)) (node (lf 51133264076883) (lf 981902374027870294) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577650871) (lf 891794094777597960) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 837769590745808950) (lf 7748479288848530505784) (lf 6107144219)) (node (lf 8389140541) (lf 918829986595848236) (lf 8389140541) (lf 8389140541)) (node (lf 136354006221000) (lf 860277698713649172) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980353213) (lf 1098999263142838280) (lf 16980353213) (lf 16980353213))) (node (node (lf 1826971) (lf 9150287701274697891856) (lf 1098989367538286666) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 7527136373262611120182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843811) (lf 1004423674323501094) (lf 843811) (lf 843811)) (node (lf 3408153) (lf 972854492306014220) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 7748380189865518874644) (lf 1204363)) (node (lf 12953329809) (lf 7527136352371890192400) (lf 12953329809) (lf 12953329809)) (node (lf 7047028807) (lf 981884780365381686) (lf 7047028807) (lf 7047028807)) (node (lf 7047258149) (lf 860290894866645042) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3244381) (lf 7748398213060121411620) (lf 42334217805837)) (node (lf 16040452239) (lf 900819985864507416) (lf 16040452239) (lf 16040452239)) (node (lf 7449731147) (lf 109958679658568) (lf 7449731147) (lf 7449731147)) (node (lf 1990771) (lf 1004421477447696454) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 107212852920344) (lf 6936804527508742930474) (lf 15944596496389)) (node (lf 3825655833) (lf 7084387479601361141788) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 105014769303560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445854497302812229816) (lf 846767993437601800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85835946946058649289785356) (lf 981894675969933347) (lf 9002956965054864048184) (lf 85835946946058649289785356)) (node (lf 516151) (lf 1116998268757737516) (lf 516151) (lf 516151)) (node (lf 138003407855771) (lf 972882532805312532) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 8117306059743079727116) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 7969795161945964691476) (lf 11074117765)) (node (lf 30239724199943) (lf 8043699229632225706000) (lf 30239724199943) (lf 30239724199943)) (node (lf 118760746303684) (lf 7896125300132025040954) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047))) (node (node (lf 918820095555379338) (lf 3228009) (lf 7453313358275015016484) (lf 918820095555379338)) (node (lf 133603213598867) (lf 918844280247222296) (lf 133603213598867) (lf 133603213598867)) (node (lf 925775) (lf 981896874993287244) (lf 925775) (lf 925775)) (node (lf 2007157) (lf 1004423677276291154) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 85769423446044) (lf 972870984980430890) (lf 5838675991)) (node (lf 67623924949035) (lf 7527172387765978988572) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116164807) (lf 122610311200776) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 882806686598234120) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 10939662420) (lf 909830485801779260) (lf 121506840682637)) (node (lf 12953526433) (lf 113257214492716) (lf 12953526433) (lf 12953526433)) (node (lf 8389369933) (lf 1004406082002976804) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 7969795157547918180364) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 7969840197942238478356) (lf 11208417415)) (node (lf 32438747504683) (lf 9298140877041540218896) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 8043699256020504772672) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 105015709335608) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3506553) (lf 7969885242734605287460) (lf 11745222795)) (node (lf 4094107685) (lf 963883575726948376) (lf 4094107685) (lf 4094107685)) (node (lf 50033618214931) (lf 1117005965339525198) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 828739301008310280) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 136350381572140) (lf 9002893911361545863218) (lf 48929945329673)) (node (lf 1548349) (lf 981870486714220572) (lf 1548349) (lf 1548349)) (node (lf 66526426882073) (lf 882810539720867852) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245757) (lf 1098986069003108360) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 1116971880478343184) (lf 7969939303522319876164) (lf 221199)) (node (lf 97926681115943859833552900) (lf 7527172397661583638574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 1099000915631702052) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 945837292588253204) (lf 9597722763)) (node (lf 24741897609229) (lf 109955994976280) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 1116998268758130752) (lf 5167947789) (lf 5167947789)) (node (lf 138554170441932) (lf 122608163815484) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 5570207763) (lf 89620667195420) (lf 7969822193439333613606) (lf 5570207763)) (node (lf 101717107957927) (lf 864776894657429532) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 9298276025712291807322) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122665) (lf 990873288056143880) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 900822190994817082) (lf 9002857885863061717048) (lf 12550643867)) (node (lf 4094009373) (lf 100063074762796) (lf 4094009373) (lf 4094009373)) (node (lf 136354006221000) (lf 1004396185324437524) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056831) (lf 6789068428839538032652) (lf 1056831) (lf 1056831))) (node (node (lf 1564815) (lf 900799095143497744) (lf 1098993765584797778) (lf 1564815)) (node (lf 127007486189767) (lf 9150449851752004452406) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 860285396771553322) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 6272631656766815633428) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 7305649324896429572116) (lf 155655)) (node (lf 2214830097) (lf 79172353753104) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 9150485880549023481910) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925351) (lf 882810541734133802) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3424597) (lf 990873288862040084) (lf 13624270987)) (node (lf 1351112876580225036) (lf 119852807585816) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 112713566560397) (lf 8043699260418551283784) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 1004413780731969604) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 7969876236634862157862) (lf 12013707411)) (node (lf 100617327796375) (lf 963856087935975452) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158293) (lf 122608834625599) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950812216) (lf 801730896981164040) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 900825489529700416) (lf 8117450199120411656248) (lf 14698111115)) (node (lf 139101174472891) (lf 102260219002924) (lf 139101174472891) (lf 139101174472891)) (node (lf 51133398278171) (lf 1004403881905946644) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105591) (lf 8117234002149041668108) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3359023) (lf 6789167512429386874900) (lf 872488965)) (node (lf 352291) (lf 7527172381168909221904) (lf 352291) (lf 352291)) (node (lf 7047028805) (lf 7379562422871689527354) (lf 7047028805) (lf 7047028805)) (node (lf 1876165) (lf 1004411580500721714) (lf 1876165) (lf 1876165))) (node (node (lf 81000834017453136398098436) (lf 3440993) (lf 6789203550022498926628) (lf 81000834017453136398098436)) (node (lf 1433745) (lf 100063074762776) (lf 1433745) (lf 1433745)) (node (lf 131405532717255) (lf 981894677446475848) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1099000917913403462) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 112161125400600) (lf 7231970447087142141994) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 9150422815860589019164) (lf 4362543129) (lf 4362543129)) (node (lf 47834326425623) (lf 122607894986760) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 972870983906312200) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 927853684363739212) (lf 9003002001051137835064) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 963880277192015916) (lf 1564847) (lf 1564847)) (node (lf 9224371956382669815962) (lf 1098983322371915796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 9002758782482003574796) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 882795696851353733) (lf 3350935) (lf 7305739396888977145876) (lf 882795696851353733)) (node (lf 11745419399) (lf 8043708236831480463376) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 102262098264122) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 1004410481391730744) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3154255887) (lf 3482023) (lf 9002839860469435924516) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 109958679560216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 630801) (lf 981896876469731404) (lf 630801) (lf 630801)) (node (lf 8389566565) (lf 122610042863704) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 100060054863916) (lf 7969822200036403380274) (lf 14429642899)) (node (lf 138001394393267) (lf 9298059818845317169180) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191327264458147414166) (lf 860268902083624972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 882808885621522440) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 783705503086870544) (lf 8117540273311982485564) (lf 121508719730829)) (node (lf 614467) (lf 138546787287084) (lf 614467) (lf 614467)) (node (lf 68725718556701) (lf 909832139095752740) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 7453313345080875483148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 7969876226739257507860) (lf 9739988966106397196292)) (node (lf 58827026554891) (lf 819740897712504856) (lf 58827026554891) (lf 58827026554891)) (node (lf 8634004080183119200394) (lf 8043708263219759530048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 1004410481660166204) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 8117513238520078680100) (lf 7600842263877932630150)) (node (lf 7852204053) (lf 117653516222488) (lf 7852204053) (lf 7852204053)) (node (lf 120410953375891) (lf 1135024762163740756) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1098955282677071880) (lf 16712130791) (lf 16712130791))) (node (node (lf 84628054144109948558278664) (lf 927837191689322542) (lf 8117540267814424346674) (lf 84628054144109948558278664)) (node (lf 4094124061) (lf 963856089681149980) (lf 4094124061) (lf 4094124061)) (node (lf 48933972287513) (lf 972882532268441612) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719037) (lf 972888576092618760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319063) (lf 7379400270195359711248) (lf 972885278631592004) (lf 1319063)) (node (lf 8412634141899923931268) (lf 927837186387722286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761889) (lf 860290894061338662) (lf 761889) (lf 761889)) (node (lf 3293453) (lf 7748542315054057996300) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 8117306064141126238228) (lf 1106053)) (node (lf 4362346521) (lf 7084369458605781860368) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 918834387058524214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1004418177033715754) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 6789149506826970382372) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 819750793317302296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832738501) (lf 7896134315027861192776) (lf 14832738501) (lf 14832738501)) (node (lf 16040911055) (lf 107764958167108) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 9002920926362240368678) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1134992876326191132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610181) (lf 105012755791880) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775325369) (lf 891802890870751240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129237069845) (lf 981890282822516800) (lf 8117459206319666413624) (lf 51129237069845)) (node (lf 138551351550138) (lf 1135009369000722476) (lf 138551351550138) (lf 138551351550138)) (node (lf 12765696388745191374874) (lf 882810540257738772) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 6567779557548658819084) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 8117333085738890510356) (lf 1409392645)) (node (lf 1400995) (lf 8043681215233716191248) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8043645209526441345082) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1004418177570586674) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 3162467) (lf 7969795170742057713700) (lf 86321394720901)) (node (lf 3959873587) (lf 900825483422728216) (lf 3959873587) (lf 3959873587)) (node (lf 1071978770998051014) (lf 9298276015816687157320) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 1004423676739420234) (lf 16443662515) (lf 16443662515))) (node (node (lf 10000416900) (lf 864780749122306076) (lf 8117414162626811232298) (lf 10000416900)) (node (lf 12953526455) (lf 7600923335263932383260) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419557713690646) (lf 122608700391432) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8255266875) (lf 828760191729549320) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186381) (lf 112161125695564) (lf 7969876248729490063420) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 927853678659469356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389369947) (lf 860280998322323492) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 7748398199865981878284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 8117396136133673811988) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 963849490866536464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174300683) (lf 900825484228100160) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196222757368004680) (lf 1004413779926663224) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3154239495) (lf 3277173) (lf 8117414159328276348964) (lf 3154239495)) (node (lf 7852204083) (lf 112155823800344) (lf 7852204083) (lf 7852204083)) (node (lf 7583899665) (lf 963883575726997582) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028069) (lf 1098999268176199772) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870385950048390) (lf 109962102112300) (lf 7453331380370105925682) (lf 963870385950048390)) (node (lf 138001260109995) (lf 8043699236229295472668) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 1004393985764278284) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619420) (lf 103361072824328) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414157133615939724) (lf 900799095143333904) (lf 9003002003250161090620) (lf 8117414157133615939724)) (node (lf 1663171) (lf 136347495825452) (lf 1663171) (lf 1663171)) (node (lf 139103053766813) (lf 972882533879054372) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 828739304229896204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143287027277830) (lf 3195211) (lf 8117459186528457113620) (lf 9740205143287027277830)) (node (lf 129205167022219) (lf 927827290380009496) (lf 129205167022219) (lf 129205167022219)) (node (lf 5167996997) (lf 963875879145603136) (lf 5167996997) (lf 5167996997)) (node (lf 15772246187) (lf 945860937725395004) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3539325) (lf 9002983975657512042532) (lf 18143082815497)) (node (lf 7852040213) (lf 138546787287064) (lf 7852040213) (lf 7852040213)) (node (lf 1089988771729391762) (lf 136347495825492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 828743699054886920) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107194376) (lf 95668451278894) (lf 7231970454783723536440) (lf 84628054252200188107194376)) (node (lf 68723570860061) (lf 1134992876326748188) (lf 68723570860061) (lf 68723570860061)) (node (lf 8120901657) (lf 122604942589964) (lf 8120901657) (lf 8120901657)) (node (lf 16980549853) (lf 990910671452045320) (lf 16980549853) (lf 16980549853))) (node (node (lf 1269911) (lf 7895909104260166680592) (lf 1098986069003403332) (lf 1269911)) (node (lf 56630687948871) (lf 1116988373153251374) (lf 56630687948871) (lf 56630687948871)) (node (lf 876647) (lf 1004413778718703654) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 8117513225325939146764) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 6789149498030877360148) (lf 1138823)) (node (lf 532513) (lf 9150404794865009737744) (lf 532513) (lf 532513)) (node (lf 57729259987013) (lf 8043708257722201391158) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1098983323848310826) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3391835) (lf 6789167521225479897124) (lf 42333143965709)) (node (lf 16040452267) (lf 1116988373152940056) (lf 16040452267) (lf 16040452267)) (node (lf 990904631520952460) (lf 9298086864632337252424) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 1004413780866187334) (lf 7584211049) (lf 7584211049))) (node (node (lf 1220629) (lf 981874338628845584) (lf 6936777505910978658346) (lf 1220629)) (node (lf 9076653868811560468630) (lf 819740899725983772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 105014366601224) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956054201) (lf 90166933094408) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51129237020685) (lf 109962102210632) (lf 9002920936257845018680) (lf 51129237020685)) (node (lf 138551351550108) (lf 105558753935404) (lf 138551351550108) (lf 138551351550108)) (node (lf 121510733373595) (lf 1004413777510744084) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 7305649320498383061004) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 6936777493816350752788) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 7600977371862391160848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 7527172404258653405242) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567))) (node (node (lf 702640716170477700) (lf 3342691) (lf 6936804524210208047140) (lf 702640716170477700)) (node (lf 102816619585683) (lf 963875879145439256) (lf 102816619585683) (lf 102816619585683)) (node (lf 647245) (lf 927853680941187148) (lf 647245) (lf 647245)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 89620667334684) (lf 882798992432857130) (lf 1677910035)) (node (lf 136352328261814) (lf 864776897878818844) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804250415303) (lf 115461539381256) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599003) (lf 97863514603528) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638229) (lf 113260637323342) (lf 891816087292264508) (lf 103914654638229)) (node (lf 141300197728441) (lf 112157702848556) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820749) (lf 860288694903832612) (lf 6241820749) (lf 6241820749)) (node (lf 8657969217) (lf 9002776796880513089548) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 7305757411287486660628) (lf 4765048839)) (node (lf 1515685) (lf 1134986279256752144) (lf 1515685) (lf 1515685)) (node (lf 120410416455883) (lf 9298059838636526469184) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960523) (lf 1004421476508172344) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956871) (lf 3408249) (lf 8117450188125295378468) (lf 9731956871)) (node (lf 3422855189) (lf 1117004865827602456) (lf 3422855189) (lf 3422855189)) (node (lf 50033618231379) (lf 1135020364117213262) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498596) (lf 666609712007053320) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 31337759301641) (lf 117658683621420) (lf 9002857882564526833714) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 8043708243428550230044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 1004403881369075724) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675216444) (lf 972885277557686280) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270359) (lf 963849490866044944) (lf 891820485338775620) (lf 270359)) (node (lf 97926090784102505085681668) (lf 864786791604420654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138553297944732) (lf 105014367158308) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178761) (lf 8117414146134136815628) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2885787659) (lf 3490127) (lf 9002920916466635718676) (lf 2885787659)) (node (lf 1053944578863022218) (lf 1134992876326060056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 1135012667535818816) (lf 42336231399437) (lf 42336231399437)) (node (lf 16913350884) (lf 990896933999181884) (lf 16913350884) (lf 16913350884))) (node (node (lf 87970662170764) (lf 3441023) (lf 6936777503711955402790) (lf 87970662170764)) (node (lf 31339772796967) (lf 1135026961187029016) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 9150566962934502342742) (lf 48933972369477) (lf 48933972369477)) (node (lf 9150697582724241866934) (lf 909808493555515400) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 7969840217733447778360) (lf 6107389979)) (node (lf 35738221912093) (lf 95665028186156) (lf 35738221912093) (lf 35738221912093)) (node (lf 14564376776) (lf 1004392886789505044) (lf 14564376776) (lf 14564376776)) (node (lf 9445872513900345000124) (lf 134148204068872) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 8117540285406610391122) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 7600923349557583544374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 122606687420454) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 9002983962463372509196) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 7969741118750436147220) (lf 1335435)) (node (lf 105563922071696) (lf 7600923328666862616592) (lf 105563922071696) (lf 105563922071696)) (node (lf 4899528713) (lf 100063075008566) (lf 4899528713) (lf 4899528713)) (node (lf 7852564549) (lf 1004406082942500914) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000833945388945089052676) (lf 3277149) (lf 7969759141945038684196) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 918834384642424856) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449731143) (lf 1117002666804412488) (lf 7449731143) (lf 7449731143)) (node (lf 7852679251) (lf 1004423676470984774) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946361877) (lf 10939105304) (lf 7231952432688632627242) (lf 1946361877)) (node (lf 8120639543) (lf 7379535384781250838556) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 122606955347976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521802424) (lf 1098969576328445960) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85837127537679366701088780) (lf 981894675969933379) (lf 8117540271112959230008) (lf 85837127537679366701088780)) (node (lf 516143) (lf 1135012667535654956) (lf 516143) (lf 516143)) (node (lf 9224371956933029675210) (lf 1004421474092253204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 738667311682322444) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 801722104512135188) (lf 13221601413)) (node (lf 10847144912193109418018) (lf 918813496337596432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490503876) (lf 927843783457488954) (lf 13490503876) (lf 13490503876)) (node (lf 16040911015) (lf 1099000916571226162) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 3260777) (lf 7748461263454904713252) (lf 918820095354028164)) (node (lf 837769598262853778) (lf 927851479636181016) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 647185) (lf 112157702914124) (lf 647185) (lf 647185)) (node (lf 66528306159701) (lf 122609640210514) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691175955) (lf 89620667564060) (lf 990885383489945642) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 7600959364060951412764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 12818645000) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 972878680487821320) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 136347495596067) (lf 9002920938456868274236) (lf 121508719763613)) (node (lf 17248559289) (lf 117653516222508) (lf 17248559289) (lf 17248559289)) (node (lf 6241755165) (lf 882810541331480612) (lf 6241755165) (lf 6241755165)) (node (lf 17249018049) (lf 9002812825677532119052) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 8117414150532183326740) (lf 13355901063)) (node (lf 25841543503883) (lf 1116971880479064080) (lf 25841543503883) (lf 25841543503883)) (node (lf 120410282221707) (lf 918839884616663104) (lf 120410282221707) (lf 120410282221707)) (node (lf 1958123) (lf 122607895380024) (lf 1958123) (lf 1958123))) (node (node (lf 13892706443) (lf 3539321) (lf 891802893152731172) (lf 13892706443)) (node (lf 4094107669) (lf 981897974504865816) (lf 4094107669) (lf 4094107669)) (node (lf 102158438020456222141603906) (lf 1135020364117442638) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 846753699786227720) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846101) (lf 136352529055788) (lf 9002902918560800620594) (lf 48932092846101)) (node (lf 4362575931) (lf 85769423847452) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 1004410478438940684) (lf 5973385289) (lf 5973385289)) (node (lf 16980599005) (lf 972886377069330440) (lf 16980599005) (lf 16980599005))) (node (node (lf 188431) (lf 1134986279256260624) (lf 8117513256112264724548) (lf 188431)) (node (lf 125907840344261) (lf 7600959373956556062766) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 1004396186532397094) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 7748515293456293724172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10403029131) (lf 3195219) (lf 9002956945263654748180) (lf 10403029131)) (node (lf 33538124898317) (lf 112155286667288) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241755149) (lf 1135012667536048192) (lf 6241755149) (lf 6241755149)) (node (lf 16913301708) (lf 1098983325056270396) (lf 16913301708) (lf 16913301708))) (node (node (lf 5570256915) (lf 10939293740) (lf 7231970444888118886438) (lf 5570256915)) (node (lf 101717107957911) (lf 900805692213264412) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045651) (lf 122605479125012) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 81370839941128) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 918836589504331834) (lf 7305793459875714990136) (lf 14698127515)) (node (lf 8389107757) (lf 1116992771199516716) (lf 8389107757) (lf 8389107757)) (node (lf 16644776136) (lf 860285395295158292) (lf 16644776136) (lf 16644776136)) (node (lf 1007735) (lf 6936642381429482881036) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 918813493921415184) (lf 990910672257384536) (lf 1826959)) (node (lf 113812943986823) (lf 7527172402059630149686) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925349) (lf 860288695306485802) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 6567779561946705330196) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p36839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b411c426ba56209aa95dc61b0c9d1a36348868d0c290f5e1e183d684d7089c03b826aa573289c59e809517414ade95b91e70846475295bc42f083247c295ad2b502c605747be52b59f96056c7c252b3885e186c1ed51db88fe11f423991daa563207c3f152af87461aac3578354807b08ac01e485d914221723f7c8a10fdd00f601e8238a55b18943b886d2a5571dcc36a47f1908e1fc27accf6b1eea140c7ac52a9a55214642808f6ca5533dac2838f74a54f17fc3008744a54b04940d052a38ac217a2950c685073e031c14743b18f560e6410b837907614a7e3d683aea53b1cd43dd87a2a5370f342ef85dd08214a6606d80f6a52f044c27942f9873a0be294ac02d07b201a4949c7d310b14a462a8855b159d49be1cc926ea51f00b41ec528d879a016c0728410a517008c61782bb06254a260418464a50f177433f802302f20802942c4d1097a28da941c849104f23cc413528183d607f407b527f914a1ffe47487fe8e6b1cd439986148183199c34a40bd817a0044060527d8106119a259c5df01ca12ca93cc08308d149de42888a9915622a2937c217076549ae3988177067d49a62ed83a30e861e8a932c6b902260b0a0e9c6a90c2a1b9c36b41d183a207940e9525d8c76015c1fc5199a43e1f6603588110fa7238c3ec47c9820e1f12301d1a10c5209643138629218218948d186050c02461430182ef05d60b648269177228e041c1628343224208dc7e587c580761c8e0e081288c073cfc8c2842f0c4a1f243019193078e468c30b88130fa621741ec83db08ee11d428d87231f96467c82680610076070c93c812a8e473cfc8c2842f0f92180c8c983c70c4a468c30b918d0c6e21843e2872290c3215c45c83db0d8a193a391cf3f231a01448c2842f0f92180c8c983c710c2126c921471f8e461e1c38f47c9805a00ac93b91848c07180c1e187c88c07180c3e4c6272309180e9328f3f0c4a468c30185ff085e49ac42e87d310261f2423486290c4a468c30286012182123417782eb05b23f2c8269177228e08dc08382c5068644823e4c6252346499479f842f24d621643e487d907a6466422b8f3f091a3f2c22280f124ba01aa933c88b11e61fca92ec6030bfa01240289266a33346648cf8625234649a479f842f07a6111423d8c82a33318948d1926924ca3cfc217926b10b21f243ec88570f8a21f41e9926f0b02164c92e9199209a1a7c271800709121114641847d1f9600ec0e180b901d201aa938c041026149be93286030bfe122423452698a361454281904d233e46640849268a4d7185c30185ff07b20f6c23685150a0649bc23452659e7e18948d18617003a020c7e580270c4e46141e1842f24d649941ed927124d2467a935cf3f01063f2c013808d224249ac30b885d0fa6204c314921f218149ee07880a0a4e3120423a9270a4d3180c300850324d149e607c88130fa6217440787c510fa0f0c31291a30c2e041c084914723321a8428184e107b6148430185fd0826105c207918ca4ef18bc860527590ba1f4c939c813243d49c68c980831f9549be8cf8593233149b637a814d062549ae13e8629218149a68cc859309e121b643688e110ad499e206918c846f00cc113827d0c4608da932c3c324ca413400e801107aa0f6428a8033233e3f2c0e1812aa4cb187c01b851b07b9124624883eaa4c71adc3a182c4a4c31bd40a68548a4bf082c0f185e9100a23cc451525d8b02164c8cc83c90d3e03f427147ed918a1fb292dc59103c6225c4748806a4b31fe445588dc91ab20cc47988d482671cdc2d1412d8266004c0965257810202da929c3cf24a549569228128a4a719bc04684668e831d041aa525181020a4c13a524f8252007492280f5016d491608281030401205e922881689671a4c259522d846248b240ec5df09651f563ea881c90d32284434524d91c221b2925c3cb07d549263e28860a48f2184922c8e1117148ee1e5923a903f238440f488390c621ba3e7c7cf1105490e31b83f6a483123c1f5523f8c9e22ee3e488baa47b193c2f886ca90c71f2443143e987960fa240cc8e3103148ee31583eaa473041c09848758fa621d291bc8e1102d48d61158238a4670424098467f828e052c011467b8cfe17fc33d4c2f829205140114bfd8e6e05fc2d14abb8bb6115c25941e183c2077439483410eaa20f447988e495530e641d846db820e0b0a36ac6db0c021b5254dcaa915760cac18f8a9a95772aa45fe831d15752aa6194831b064e2aa25ccc5630ac215445794b8997320dc41af8b890b562e1a5ccd231185e0d942d58b98985f16ac6175231972e0d94616522fa45e13d42849182a45f461427e9198a45b041c35782c2a457079c0f781ce998b2b5c2ad8cc4a45307a40f881cea44f469c17590c2a44b145427e919ca4470bf419b5221a44246bc21891b2a44310a42138f4ea43f088c11b521b845a182415c824ea42b485c90d9214a43b3eec7c982d91fb5486e90d90d30596455a90bd21705c20b2416e90b4a4370b3c17290a8a42b485c90a5219820e008c30882c4a42f485c16a82eb214d485e86382d12295485685b914505b245f2909c4d1144d48462638a30a41f016402e8200a40f00fc903520d807604c2905c3c30a220f5a904d2092416009c0158f78a417482477480311dad4826014802f006a3b62903c48707d5) (ReplayFast.packedGroup 6 0x4b029a6c79705454d2e3328272a6932aa43aa88cf10954d1e12e8340916b22d4447852ea68b1cdc9a1c17f264d4d0610c80b325314cce2ee9332a67f30bc18a533d8e86169a99dc6e3028614ba05cc03b01714ce60c485a4a66f1ffc403533582ee1cc41a053338dea1e8a998c62707c94cbe09e816ca65b05fc2d2532b8c8a103a994c1f101ed4c9e22b85a4a64b116c047532388ae12ca0f0c7290eaa07844728827051d4c8622b931f83121d0c2d2531d87f612c298dc3fb096a1e5c2a5531984124c5e3db8aa8a62b2aa4144c2892627209442752ed8f722aa293fd27f03454b8604180bea5bf1cdc2d248cb90a6232a963c7c310ad4ace3ff87f4a5471fe4428529f82ea1c9c97548c99152232294ac689052123c646788f0a51f17a43aa928b919e2292928c0b30395493e0f188b6a4870fec2a5523d8f5617042f452198226482e35c82c4a333003c00c813090c3187c43048fb8076493a47cc3a5251523de30c923c91eb1b7c97648f388464b1a474c3c32529239e015919891c7441496f48e18f624a8a46dc2312431234e01692b2918f08b497043eb879e0faa455c399253d22861e1928e91330f1492143f9845e49421d9c39907650a3e1cf828e84d3089c134439d878a0fe217dc39d05f5090e1128242847f089411f4241844a0902148c39f0521114e1e38452875f0e641d743ad87320eb21d5c39907550f661e183d890ab00dc90543d587860f521eec3c307b913861e484e087eb0f141fa43f7878a0fda26fc3c909bd202642a880890a72154429484590aa211241dc855107520b642a882c8ff721543fd41e39156078a444c8ab1111200e455880290ef22ac43b4847915622623fcc8ab0ff1205642388148fd3211c3f447e1908e1f82006c8a100191f9e45087e6904b231c412488791b6221a418c8db1061223e46d888e919f23a4473489791d2225a41fc8e9107d20be474882e904723a441148b391e622ca3e8c8f30fa122564798894911723cc445483d91e620f2419c8f31065231646288ce913f231444f489d91a6227243dc8d310f521c646988708fcb234c3f2487991c621e2457c8e1115d1f0e47087c290fb238443e478391f61e0a478c8f50f0522de47c8782916b23dc3c148b391e21e0a2fdc8b30bf522c645885fa915f22bc2fd480d916e17ea405c8b50bf5078e40581e2901320340f148059012078a3e8c80503c500363e8800c8f9b1f3400647cb8f9600323e3c7c700191f0e3e1800ca623010c925433f87360cfa1a0c39b068111461e3845088ab0f1c22a44e38792138a982c22f260949061e59240a603176c98052f7842e4bda974c3a325d104ce2ed8132a5970e8496544918796124296cc3cb25b14b361d192cca58702cc96152d787a24b5a987c7b924dd4a261e79288a52f1ae494b5279879e49e2931c23124c549ae1cd926aa4fb0f3c93e525d878a49723a0c3a30e812ff62e78bfc85470e9c1514271845e09c213ac22f04e909ce1178272a40f0f3c90343e787960f9a2cfc5db0b3d0f961e583e488d70f3c2354465879e1192231c3cf08c51b6e11886da8963177c25844af8bbe12ba25ac5df09690c461d28310862b0e9418a4317874a0c5a275c3d109d50d6e1d1835a86ab0e8c1aa435387460d4a127c22d049d09de1178276857f08c415f42c384620b0a279c3d109e513b61e884ec881f0f34207454d8bba15322a5c5dd0a9515262ee8548861f0e941874313874a0c4a163c231058d0b0611882c0858b08c41624279845e09e2208c3cd082110361e6840c88130f34204440b879a102a233c3cf08cd11a61e7846889e30f4427845458bba15122a3c5dd0a8d0f061d083c08b4f176c2d345a38bb6168a2d0c5db0b4116962ed85a4a5fb0f3497e52d387a24b4a95ec22f257949862ee9260a4cb08c4932526d874a49b291dc04324754c360e2812ca61705a4984c8a70fef236c3fb4807900e078a983c03707b5442641c88919156224241bc8db106d406e80d9108a60b0a540428274a607190c38d52418c4e4902980c18702654bfe0308440a5fb01843228410a5f7038406e8022a5f349fc97243db87860f6a97bc7b90bd14a162629284a20b441427c85130a1e4192882d1050a0e140c8335105a0f2146c8ee501d8e6e173c3bb44ef87a213ba80dd01b203a146c882501b8a0e140c80d52f586ee4bce2dd8c32a5e3141c8ef52ef8a36141c8f052ed8f624bb426b8895112e23cc47488a3111a4a8c0eb852c9867085c61952ed82ee1cc4975c4d70b1d4ba639c83548aeb17742ba52e7914e236646d88d8a5cb082c2dd85e8a5c731cc63c84d718f54b861498272a5bf41b48f484fb23c52e3684491ed0a0a47ea277c6b909dd2c9e5c68b39164e0d8458652dd8bba1bc4200854aa213408c888850522114b6e6d48ec30a0a3a528e2d063238a14148da44ef822613ba619c7b90bd249dc5544b8d98662e741b18b8ca4af00ec92b4491807e12421abc3a306ad0fae24183eaa5b301141f552d7821213c296ac5dd0af14b4e2ed85dd09d54b46321863f0f4530ce1b5837718654b3e1e8810909dd4b3639c8356a5971ef41e052c987a213ba963c63700a2193c03692c591821f7e45087dea58708641c485d1257d0d661d18358a5830e8c39c8358a57f05f40e752bd8cde023413b52b18f4e1b0c3a942398456)) (q (ReplayFast.packedGroup 6 0x1932088cc0d02222b421f3c00f07cd28f651e8d7904aa1e343cd8d251c521c6c96c923b1a2e0b8c6894e29874a0e8454d4d958cba114a6a3cad7198b51a46084c0d8a4215646624a3d9af251743cf81fd074a0e9c25a8a3d2496003c008824f0c0e119a51ecd7928ba07f43cf84b5181a14847148795074607cc1d283a725b2492c0078013008600fc12792810c120b1c9648d470b4e3654a338e9901e228e426b8a3c981b30347148d7928ba0e8c3cf81fd074a0e9c1d092d924960f9400780110026010c01f824f096a4a04303860908ce0b1c6a38d9528ca15cc12a8a9b1c9151a6190832518c139260fe879f096a3924a33c0f1093628daa32c0f1147530f6127800f24953036714879b1af251740fc854b15a230349258cbb0086048c6ce4c0d9af20e8c1d283a7181a492c0078013049e18241634c0d874a38a43cd8d7928ba07e42a58c0d074630f4568815d2496010c1578d7e9c5338a46bc48678f9e219aa31ca590ab62772a30c8630f8d517e4e48323139938a6a2e83a30f3e07f41d283a7096a4b64925800f0022004c021803f049e181c3048467058e351c2398d959b2a371c16b8e289a8f351c6a882d71a9551761d283a728b71914030824ea8b3181c00b824ea8af07043bb54558cc649e2a29c6272495514603c88130fce02922c9c59324f1513e03d865d08a951363158490a897124c925544987460e94a23c1130d720b1aa20c6630ce950be01f924aa82f31f41928bfa905b20b43c14df987460e9ca154de7973a0c845bf4de187460e9c9a54dab83820e326bcd44107460e846d5838f1af2379c1d183a51bc136ae6bc94171b560e8c1d2942f1bce378617682d31bf23784a22c6af058150bea2183a303d607cc1d0942ea88718a401e5441a82e36aca1fc04126e550f60208238a87701dc0525417a82e378416c8df905a2379ca1cc3a307425052a1bc81d082150d61d283a128671c5419b51098386483217dd10905f550c6356876f0db150be3ba81cb071950b61d183a1071d50ae0408270a8531be419b54278c4e123c1f25425884618dc028839ca847105c31b92baa8430e9c1d082aaa83f14c4967541d821204baa0dca9b28331e343cd871aa82f0e8c1d282c127561abc6bc82ef1bf150563b8838ea8271ab496b53df8aba4f7aa08c833109128a6a0884d1097a28a2a08ca31097e324aa07c4e90a994d6635b9358a81b1ca43aa540b83d22072a04c0b30432073aa03c04f005a01b494983d6a80b1b7c09e821102d21fcc44594038a5e0fb421f540183121d0c2d153ff81aa035c01153fd8de60c5a17dc6e302860bea9efc13d0dbe14b2420c83710812a0625e8a80992b4f7c26584bd19294fee26584bb16b14fe625e8b44a4ff082c0ba85b124fe17a29cdc20b27354fde192813b0dc20bea9f6d3ed15da157c5644af395e632927c2c19903363e125e6d3f7179a16c458753f78b5e17045844af38ada2bca9fac14d0a9929de2d78a76a7e708440b64ca5a7e632942b78ac2a7e715642ad8ac895e715ac2ab8af2a7e31b7c38341118ade3312086c111021a08022ded3f10b7a170453653f195b216fc53b53ef8ada158c64f53ed8ad6158456053eb841e0dd43d68327075d4fa61d1817d04014f9e0be8358a7cb086405980d701ed11760bf845d0b494f8e0f883ed095214ac26a85a0a7c316e42b18c32a6c3486c9b053df995612ec66e53dd8f6a1c9c2d78754a7a309749e84a5f848a0a8a525ca4b14be12fc66e4a4b89a212f452553db8d26039425a532581be4c929d1c14327454cd61b0825d26694f66056845b092d4f5e0db9244a7ab4eac90a53d3808604ba9e8c2af222d4f361a093cd15514bb610b825d06c21cc40bb92ed279f0d049e6c83f10954e2e0408824a6274e2c1ec484fa6260a1a412c66504e92086342836104ba0a1c4108825104e213c14781d9262d4f2e941828ea6bf0e249af53c9842e4bb29a2c5cb26894f1e0be92cca7431abc36b5339a742062499c8358a78b07c49828358a5431cc4950539b82e61cc42d883412736068a41cc1430dc6078c41c82f8a7674ecc0c182bea787189436953c1809e090a9d9d26527660b029dfc60100794ef63368276a777047c10281a0a7731c9c3aa47f98ff220e29dbc2c524c61ae42d153b58f1e1bbc37a92cf0b454ece35b85a2a7631e3c9318312a75f051418753ad855e49aa9d3c5b904224e9a9ccc14327314eae08382bea75305342a553a78ac617a49458752a7330e6c37182af05f220ec3c141e184ba0782950c25d25424e641a053a58d5e4ab29d1c6e305f14e8622f81870b494ace959819ca73f1e143c4939d8b4a07c440e539b9006210a9ccc83f10514e5e3fb8804a72b00ec05b539382ea163a9c8c1f10b494e3e050938d8fd2217a9c5c64f271322ec42c538784324a629c2c56325ed4e0e01f9240a703472c82e851b235d4dfe94585e8a6fb115c24b537b8fee21341d953798c82103a993c737264d4dde1ff84b0a6eb17fc30686d6a67309d4138866f26714dce3149234a6e3225c452536f9552068c9b6c80310a14a1e0579286a6d705e40bd8022a6d304ec0b6536782fe073a9b2d01d039a4d8e35692cea6c30c1c161535f82fa4b029aec62b0dad4d6e37687a2a6b31acc3d153578d120a3a9aac21b257d4d4e0209234a6a322ec408534f83e2) (q (ReplayFast.packedGroup 6 0x354416894391ab15276059867a9b171dc436a4d7f9b161f541318d7ea9371f4442454998e2a4aaa9b7c20926dd35fea4c94391afe0bbc71e5499a8720b6416b8da6a92f1dc4a245431820250c2a4ac6230072487aa18c6a709c5362e3ea82632862362c16b8e1ca8631f541319430a927057403654498c4a1234a20543185d20b446bf4dd38ede36ce31286d89aeb1894a1847d584c636cc6e987d51aea0b4c6dd4db7866e311637c864e8fab098c6df8d4b0faa374c6dd8db71b660e941d082d51bb650d46e78c4528920abc1af8bf8a89336fc6dd82d51bb650d46e78c451b760e8c1d08c2d06e22e1a622c03b09ee142462245938916164a716c7b30e0e237e46f88530765374e1318db31a960e8c1d0838f071a07046ba877105b6376a6e5c5ff1c59371e0849108988b372c6e981c324652a6619d8a988fab36cc6a587d51aea0e8c1d082c91b5636ea3eac2cd1b651e863ea885e84c7098ca498d4b28920e8c1d283a707420afc9d582c1003a183435782791b5e52541c78dcb1b7e35d428283a30f420e9c1d0838d038e2ff46e9945d1b8e160c6228beb04ba2f02a4acddb1aea0bb46dd549387460e94a48c2bf0582004c3009234a91f1c045934263846651dc73482631b460bbca228ed2a91b004c00e80baa913005c05d5485802651b600e80bea8cf013c214947aa88b0e8c1d2944480cf013c0ad8066a8ab0bbca364e69874a0e8c9d54d998c0239a25eac04f00d9098e1d183a52756519ca2483a3074a098c6cc8bd50a0651146d34ec18bda361611d825897ab0f0c2f68639074a0e84689804f085e234c42b8859246e22ec12192bb063e1be419b8d8484c7519c01c83c30bda18e4a24822507460e941d382ef057e0b0407c801d0d3a183435782791ae2385c760850528aa487c21383db10ae22bc130826317a951561e185ed044a203c409887d115e2174271865d07ba160475a846d28a9519e15683a3074a4eaca3682ef1b1d51762469454a8b3160c22a4eb1884e0f626e1c43528cd28f60288dc28bdb0e9c1d085ed25020aaa2f6ca3d0bd93a8603592c50c9937f66ae827d1c0d35e6382864e90df126c22945ed9af221bc2f6861d046637f251ec4931479370e24d83f68bdb35e44378233147a17b46e184931bf9370e4378233147a124ca3b45ed9a7e35b46e185ed1d41370e6b6945910de08cc51e8d791b865224709865d1d6212146fe545990de35e413e94591c253a866bc945d1d4201444378233147a11b42f59477090a3ac420f849b00f2220c1fb4dc39ada21bc69f802b243e35e4a2e8ea1147a11b44078813249a21746e18e8f090a3ac424d807908a5370e437802b147a11b4a4283d890df52344378dc31a2e009c6a5548d9b8621bc51e8ea5291934c6698802d004e3572698cd2d0066343a437c86f1a6228f46e1948d892636faa45c6370c995226a2c8d7890df35e44378dc328b236ba6e1c2511af121be6bc82511a6228f42368d7928ba375c6e18dbf1a96121403b8dc7083a126c32e845310de218c44c80511a2d220e4418452a90f003c1f44d319af234c41288dd69a63186c51e846d1af2517469883d910b222ec42f87e110ae49241288dc31a2e519e028863728cd52166bc945d085e106475054838d5a4b22752c0391d4952065f9832518a951fe94983daa8fb01dc03c8e0726a23a12a3dc02d07b64a4c0354a3d9af2094451e547981f63612a39c02d10be21643f088bb00da0c9495d4b7b864a0cb45bd545987460e941d3827328b209c251eca3d28e651dea3b861d0c3636faa3bce8f0c46375aa39ca3d1bfa35e233ac6070ce9519621792baa85b17f43038678a82b0e8c1d28107058d4d8e09e93f124b349640b4527d8cc649f2752c02d1a2d39a6306867c8da318943b786d09c9301440364e2d8c1a1b4a6fed4731bfa36fc710947705a20b5c7498e651b1e18943b88ea49bfb51cca2e83a5074237f46eb8dc31b66105c7168db71a2e00b47248ddb0d420b546dd942d0e8e1dd46e9851507b6216c46294290d9539266fe94731b6638b46db8e491aea0b4ca1c8dba9c931894a2e8dc31a2e01440168dd7082e18dc0fc879b286a152c6e78ea50ede374c28483db10ae49241ce852326c6372a716c3a307420b3c1648ddb282a36ea6fed4791bfa0b4416b82cb1c5a1894724942d1cd13a961d283a70db218241278e77801e00640974e698072517473d8e691c82105ca1a8e731a5251941ed84f70db21ab47374e49807251743b8876f1cf639a47208e77082e50d4739850907b651946944e2d807251747528ed31cfe369c31b84171a86014472483d9025a07140e08ecf090235c2712c7710db137f6a39945d1c7a389471c8dfd007238b490f4dfd87460e846f08dfd04f6505470e4e2d882e1894409881110ba22ec1ed94230df21b5c36a86ad0ede38b427e8e34a8f351cc16c82e504aa3862a3bcdbf05b23882a3ac05102b601b2a39c3a3074a0e9ca38c2c1057e1824a37c019049d51b61d183a51d2651147104e2587460e9471294451d4934c620b842f1a6151ae03b80a0901b2034a34c815243d519e44c806b09821932a32c02b084601441d383a110be1f8403580e905554d461d183a71d3319bc04682789c930e941d0885f10b21f8445d806d0c9e0cac37c83371cc138a644888b6947b189c51e4c0da6a2) (ReplayFast.packedGroup 6 0x176c53b94f91bb218b401e8d6f032e4d4c6d254f9a9f6397aa79ce5f1d9a53cca7c8dd929f70b8c0968da4a9f3176c316803d1ade04b46d2819729ef29cc2d58a70a9eb0b7c16482dd1b4a49c671d92711bb153ce72f81ed03ea1dc473e81cf05ba53c6a218dd8a9df07b40fa8da5039600f4a77535781a64d5aa77c2e31bb153b617294eba87e3762a69ce7d0ede534a56ec5dd0bbe2b7425e8af0a9cf189c98854e580724d22a68c5dd0bbe333c25f8a4ea797034c34493ca996717742ef8cb3147612dc5224cb38bba177c25f84c7196552d628d85051daa538c75f53fb8fca1f6a9fcc7e50f954d2612b8dd88ad715ac76384351a7535866b7861b27f24d246b494d129ca4feca5a83db10be1f846b785dd0bbe3444a7392fd298e3582a73cd111a9e013c2b7806ca7f74d246b494d129ca4fec6b754e589ee53a46b254e1821213ca9fdc3c327f6230442e88d31a2153469a48d691ade4fe430d8d49006e14441ed8859117653446b986ff27f553466a48d6f269235a428894d10df200dc9fc861b07b6216445d93faa9a3352401b93f90c3635a428883db10b222ec9fd8d690e0a355c6a494d11ab64ab43578d5305ae095c6a654d1a9c235229a4cd6f27f2186c9a48d49006e5394a6854e18c4a1b5c35782d31aa54d266b794e10c4a4d2401c93531a994d269a493f90c3617740f681f50bb604b42bc81cf0df21dbc9fd85d3118211b442e83d8a9c353a46b28d6f27f2186c2ee8d7329ce140c1ed94e110b153a62ee85db29b949c60839270a9cf00e4a1f8d4ca9a353441ed54e58a3614146b98d6529c71ab496954e19176536c9fd54df83921752a6ec10909d9536e37c8578a9b31c542bc54d787a24a5aa6ac77529a707142eb5349a6924fe4a5a861b07b2534642c88bb27f6533e37c92d4a9970ed419b54c790b222ec42f87e110ae49246e154bf9ac24bf46a754b5807200dc6a6943f1a914d262369463269250ec6b554638bb6177ca2cc66308c550ee2ed87750ba54fee30d85dd0bbe508c6b092fd1a9e18e432793f9885e34429a4c4750902358a995c67b265319dc3318496a5cf1eac3ac527396c63dd62d78b5c9ed31d0c0c483589e5b1eb439393489e2b01849954f078b721b0447092e70e0d2cfe9fd93f9167d29de53b8a729def4e243264eed821a4b22775c1e5265121be2b79462901b01e423c94588bf717ec16c82db1dd117ee77682ef1e0d009626a880d0bf6009424792a8804b01144378f190bf620340088eeb0d4e3ce41748f511dee00942428f689def09f479686652995009643785fb101a00940cb8ef6804b01e443780251dd617dc406846d014a1f8c92684550b063bda775c04510de3c642fd8eeb05d23d42775c86f1dd63cb40228f190bf6004c00882d71e720d0c1628f118c1a09da77ac49b14853bae4378eeb1ed2011478c85fb101a11b4012827d1dea3bde2478f749deb03f40cb85832876138c43e87e29dd7121440648858fce49ca437c5fb101a11b402280250d3e141c242848f05de03f47888f1500f2065c2c184e3110a22043f48871013e12fc22845fb80863bfc0218f010d3e01147748621044620341f0846d0022003c1e48485091e3bdc77e80790b0613fca63886f08aa21c444085fb09be18c431b8521081e3bd2437c6550cba3bac13b834329a12036021886f101a3c025d8c4e1000e0e72406c04500863ba431383e5176213fc77e880d1dd652fca63480d808613e477d84391dea3bfc31b869f008a3ba43108223004a0f2413e94b5101953161da838ea96b010c0228ee909fe3bf431386550cfa1dd4a634bb1808a010c7748013298a3bac13e94cf296a2ec402186270cfa1dd423f8efca96b183433086630cbe3bdca6494b509aa169c0c494d2a96b3bf468a8d1305b20b947768eef05860c04a5a87a2a9a70b14a68c2d91dd9532626a85a92991533e0228043298e3ba2a62c04500863ba4313801109aa1994a628ef708d2531c33294bf280209daa65c34304ed531602280431dd2189ca6294c785d63bc2a62c44709aa52f43b094bf0b3e531c77e54bf8eea52f2437c04510de0bbca5f82ed1e1552fe02282ef0c4e5314a5f8f110eea52f4782865d0ba6011478880790a0e1a7c07e858109c62204438847308a952fe33182ed297e3c2aa62c04505de346428386270022135478a8197298a532ca67846917fa11fc5a554cf9e2a1354788858308f232f4a66c7370b3d532e78a84d50cc2198c78894c98b3e531e2c184791979531678a84d508fe19f433086631e22167ca61c583197952f6332867ca973199433c4f6385262092437c62707ca011401284d51e323ddca5e84fb25523dcc21c8f6329725304407924d0cf2195433286631e5a3da403b847310dd52e613e94b90cca3cb2a5ec0451e32189c00894bca983187490f54bda97a19943318f2d1ed209f42398bb0a97b52f41748f51176211fc7ba94bf8eea19f2a5ec28104fa52e433e8f511e5a3dd413b819708fe0e245a554bb8cc6119aa5cc2810cfa1dd47a854b78ade2b3aa5ac76d0ba552ce3378468a96315fc3748576a95f18e40278240a95b0e2416254ab8c6e108c02883f6947b18dc2118a3c90cf138c4338898a95318e49e054a78c6e108c32754a590321f1a9fac6f527e9528e2228408a94300c40158ee0a8db00eca368130a93f)))) (q (q (ReplayFast.packedGroup 6 0x20240f188ad113616442c18ecd0bd21eac3b78cd68b231cb46868eb30b2254142f28e150cb222da231c5db0bbe161c2c68ecd1d6653ac23146a3a6923aca2f1c0570c760fda226c0c90bba11242bc87151cbe33dc0fd87990bbe4bf46fb83151a82056c027947b1b4a12fc916951518250fbe2ed85df07e20fbc3e188af00e6113432a846b1d65055667b815507b51276236946282ab3b1c42b887d0192538c75f84491a1a1e2c2ee87990bb6177c2ad856f199e26e46708ce50e42178c67385af1d9a174ca7584891d6605546d28ed529ca38ec35384e082ab1c9c3d5855b042221f41e480fd02aa138406886a3101212743c145e3863211242ad85dd0ade33942ed8ce11372177c667821110fa0324a718ebf07923434a7284e101a21a9c71d8ed51b4a055408f8b5b29da0d743b9838b1d9a31bc2c385e329360ebaa76c0c903da07d40e6951903913b5676a80c8a9cb0324a718ebf01fa04046d28e3b1dab0ccc9164cf78bba104ca7985771d8d03262ed8ed5019211b467b8e9128c63acc23a84771d9a35bc2ea81c329e2369267bc0c908da512c6b7847328c63aca064c0c91d2233dca25c03f0c4e512a67bc0c91d2233dc7599271890a2bda3e6c7cf0f9933dea728d411ade0324748927103fe07b407b80f109363a8c67b94ed1d9a123c51c54fb8bba176c27692d30032182494d54ed8b52160ca768ebe99ef176c67b8439097628baa76cecd1ade07b40fa94e91b4a072c0cb89eca9cb35046b780c91d2249c40ff81ed0bbe03dc0788a42a4e33b549388da50a32542c76652719daa53a475f84ff2a223b32522c5dd0bb6177c52284d7148d032676a94fb019200dc6d280331ade3b54a728e5f05c2547493840c99daa032417782e71bb2095c72f54eb8b1a12247595349aa0a3852064c44901921be496a856f1d8d03266d28ed529fa1a7c064861f07ba216c462885f0fd21b2ca759348a4e30b3c1729270a69336943a38ecd26923b54a768e5f2a4a549e0c6812caa4b1d1c24a84891ade3acc03c80a506fe39f41da81c5072d53ae2ed85df0b0616d4759950528c61234331846b1c2a35bc03994eb014953f676a85dd0bb653f2064ced50bba176c06494fda9fa3afaa91c88f100933de224878b0bba1e642ed8ec70e3215bc2ad8cf6a9fb0f4494b8e3b29d20b6c6d240c99daa187c1ee885b118a215c43e84490d3e137c27180fd01925494a9186cb0df21574a7e552588921e2c3cc83190e36156ca7e55238892548609e82110ab61eaca86d30b0bd1032676a861f07ba215c43e869f09c603f46d280ff01f2002422484df027a216c462885f0fd234343c587990bb6177c65e8cd12a1a08442ad92d50df21c6c36583190b8205a4096812f0fe602d43e88d6f0192027aa7dc51b0a0653ec6d2551fa87a3762a8ec1c11cf919d62fe8674a9e30bbca78551b897a33a2a8cc5db0ede12542e95517892648eaa8ac2f71c75544e078849b148d2d7604881ed03ea176c08b81970396160c2808b5caa23123ca73550f88ee0f72a86c5db0f161e6476387190ab233aaa1dc5d528760722a85c5dd0bb6146c2838e911d7e5426920801309d9541e022923496c7176c5b185b119d954162ed85df011a19bc23554eb84fa53aa241c48315ed2b7607889ec91a31dcc2eb444995ba07fc0f685db11a23afc2248d6f01ee350407889d909ae2752468d2d30bba53a46d286ad1daa13bc16d8e3a8893112424a88d0a9f753a475f54f3885a3502224c4490e8e23449a4c5db0ba52bde2ed85df08ca118c00885ff249529ce25b84bd15a929c656684c515c129be2ef8adb097a2baa068c0cd01a21f0a224c8d1089229bc9a485d1025929be2ed85df14de2b7c25b8ad294df518c759844915ba177ca748a7309ae3afa224c5db0bbe369453894631d6629bc57b8ae508922b62537cda514e2518c75988d10bb6177c3b787751daa29bc9c18e910a362ba4539cacf08922b6a537ce7d1b4a07b40fa85db0bbe35bc0e4819514da29cc2248a6e94e3234424784951d2235bc9a485d10eea52d473e819514e14d26468849503fe07b42ef8ae5097e03dc4ef48d191a23b342ed85af29e52a1e0f681f5287e510c0e54a778c5a00f248ec343071d234676685db11a22a1c57b48d194ee4d2456e95071d9a23446d2950505ae38eca7f8ebf0a022474a7d83890d5e0b0453b833315d9541e37c855929f954164688da505de3b52a7dc8d11b4a3b3416b8e3b29fe3afc28085db29f553fe2ee85db29ad2346468812ca4170d0c1c648d1a9d6234471d891d05b21dc476a48d1923a07046b783890e8e3b3408382c524161a7430086af1d7e4d4c76a84ff1bb2188401894ff0df21b2c468885d2a064f4c748550389020f72a7fcecd1daa3afc27f8add0bba15e457685591d8d24760f681f51cfa2474a7f81cf0076510c6ec82d11c765406083812ea9ff04b448ec7930f161ddc73e8ecd0bba07b40fa85db0bbe36940e6819905d20b4c539891d1bb238ec2d6929714da3afc338858304723acc008846aa9fb4b547634a7794ee3b5472f82e729da3692a7dcae90b6229c2a79c5b915d12a1e2d58aee94ef397c76685db29e629dca7d8dd905ba0b8c1658e7d1b4a38ec0e086af020e35bc16283431c2a09f454385af151953ee76694f314ee397c316943d29dd53e635786d894ef) (ReplayFast.packedGroup 6 0x1bfc285858b0b0653a4744458b8bb633aa2b5c58b0b12493a26ec799093e1e2c38c83f100a6186c0198cf72a06215c9248bb309ba1bfc71d8d3b009e15ac078947a9c77014c6ec8ead147a34ea6ecc5dd0bbe37cc97e8e9c9767014c765842b0066186c67b95031d6e217c3f087990f161c6426e8dd91766182471d856f1c92351271dc5dd0bbe528c7534dd99d9617742ed8ec31a1b160c2ac8ce099ef14542848eca99e717742ef8dfb25fa3a9a26ec4dd1d6e3b2c28494e90bb63b0c5dac58319d52ece2ee85db29c11376019861b0f261e2c2ed85152a06216c46284dd19d616bc2d886cb19e62d8434e86a10d3e1ddc1c4844d1c5d137628a861b0bba176c08484f30d3a183430086cb0e8e19da1f8c49f07e10fce2ee84130af90fc61f880271a790fc676894e91d7a1a7c02986191d5e01e41f98bb329ce3a3428184770bba176c2ef8cbb197a32c41ee84dd08960fc442b43f39da253a475e8eaf012207fc0f685df176a3a34021862707d2104c1f98ec5087203dc6ec43f389f20fca5dac09107a6125a5d9c223287e37524d5c5dd0bbe18e431b84db9bea4bf474f449f8122014c67b849f1cbe3434746849709b5226e3b88e7887e349341e383f108a5136e23b803300a6186ca718ebd00f20f1c2ee85db0bbe2ecc65d8cbd196226ac1ee84db09ba112c42b83f18f8622bc02483f111352ece71d847729c63af42ee85db176a135c5d94e3ba87a375413e82811c2239e43128eb29a1b397c03c94e30f2611e47488e3b0c3600cc7518d0d084e0f6442f87e90c4a16ec052943d1b9a09f41408e0f1ce23ace3b894bc9a1b11e40488d0c9d4713f4a644e3b88f2538c048879303da07d42ed8e890b0653242dc85bb199638ec5a74e918122125a73ec6650ced397ea7180911d563abc743848109fa125c686c1ed03ea176c65e85af0b62330c71d8b4a893f18ac02183e90826538c24f8d411a1a3b1475e83f31d8a02440ff85dd03da158c2a880f71a7a03c44eb43f380f20f1c2ee85df1cbe0fcc74f4e5f812207fc2ee81ed0bb6177c97e8df501ee34f4112804f29a2009c078806b14a21f5c26e87c29a1b538c68685e11d7138ee3b881ce9a1b02442c18e1509ea34340788d3a9a1b02440ff81ed01ee16ec6864e158b0635be0ff81ed0bb6177c66884bf01ee29426a0cead0bcb1784757449f812218ac02183e929c607fc2ee81ed0bbe10e407b8d6f1a123aac7578d351d2e350407885870b0a16ac5218a4f0bca179c24f84a10a4a149c9274d6f812207fc0f680f70c56010c1f4843929c6177c6b78ebd1bb334f432c8e9e9adf02440ff81ed01ee18ac02183e90872538c2ef8d410b0634e474d80f1093616ac5214d41812207fc0f680f703ea176c6b78dd91c2a34346a081cf161138562ed8bc09bb3176c2dd8bc09adf02440ff81ed01ee176c6b780950b7629426b7c09103fe07b407b85db0bbe35bc6d2ccd1097e29426b7c09103fe07b407b81f50bb6177c6868d41039e12fc5ab4d418ee2176c2ef85b9097e336a686c1ed03ea176c4f881cf0b721dc452e4cf7a9c602440ff81ed03ea176c6d08d970396366c2c18cf71a2a03dc07889f099ef365c6d094e31b36160c2ed819b1b1a16ec2e0877119d926e6018921e9367160ca18489b8c624a6c74f46a38d5e113608382c4889350f46e443ef9cda0b446f78e4f1c560bf491641558912518a064c21107dd014e0aa8ec7089a112406480531d22123c1f54591a7f601aa1f5d44d03da07d42ed923b29bd055606480531d2218aca718ebf03fe17740f685df0aee10e40aa8d411d46369402185911d9a51341f58d6f01ee3acc32cc0f109362914521459180a63a44a2585a9019235042248e7d29c63afc0ff85dd03da07d42ed8d6f039e03dc078819b13de27c426b89ec889303240298e910c56538c75f83c90892369402183e9025e04b420980f9020e070471d8d6f0452350401385911d8e10e475180f100a201ac3eb87c300f201dc35145918b2211362f08ecc889311342244591819211242ed87730bae07146d2844d82aa3b1c0ae8d4087e7148c24d8cce82ab032422485dd0af2350438a815b1cbd014e06494e31d7e176c02994b509fa369476694d302aa376406494e31d7e014c27b8ec70bba15e438a82dd1cbd05560648053296a50f46d240538192055402980370072547c6d241558c2e188c6ec82571cbe055471d82cd287e36920aac0c903da07d435786d91ba6510c3b88e7d039e53d2029ccf70192538c75f85dd07b6217c40a81550af21c5472f805301f203f40808da51c761abc162812f007601046b78dd9046e0b7470a83431cf9014e029805487df202424f85e50f0501562ed85df2a363342029c15519ee0f6c42b844d1d460324a718ebf00a601542c3858d1d9a3acca75946280ab03242ee85790e2a397c24d8449042221f492480c929c63afc1e48d0d1d66541470a822701a20fbc27085f10d3a1a9c1ce8e3b07e61a9402a925a87e703242ee85a90b5e16c46738b5b0d9e4d7c162810729dd0fbe1e484db07dd014e0aa8cf707b6215c2268ea30192153ca718ebf0792176c2ef89b300a61f0c03983f31d66118e331846a87e70324a718ebf0b0601e476695191add014e06494e31d7e177c2ee8ccf0a4a136c224813d136608441e48d0d00a60fcc457865508c6)) (q (ReplayFast.packedGroup 6 0x7b40fa85db287505062ed83eb0ee6174a09fc4730936123c68a809103fe07b42ef80f101ee28da077cd97001202440ff81ed1b2603bc6c88d150c4e123c09f84391b3e03dc078847313a2156c659413f8bba177c1f3840a81df00246cb807900a611dc019861b00160f6442f87e90bb603bc2eb818d013e03c468a40ef8016186c01983d910b222ec240864f0df21dbc6d486ff25aa367a005c42f1a29002604880530bba07b40fa85df093e00246d08d9719fe072c6d483c700f211e430c800b1b2200cc28a950310ae217c42c9237249a1f843f488bb0282153c24083f108aa17e432b865b08a2364c97e8d7b1a2a013c21780ef0f864aec0368243027e1bec38086fd10e605a2228cda91b42364428a86190066540c42b924d08f201e41f8849b08a10fc62ee85db0b06366c1e8929707e23602240c5dd0bbe18e431b8d7b25fa364a1f8c2cf05b2361c12b8d76828336a46d08d910a2a014c3c587990bb6367c38c86ff01930324675400b9b52014c3c587990016367c38c86ff0a16162c064c5b116c101a62d88b528017002c6cd8583012207fc0f685db00d2345407b8435019103362ed85df083a126c6484069812207fc0f685db0bbe10e46c98d1501ee544a005c3cb00f20f1c2ee85db252e360496984ed0452182407c8019253634546c98027093601443e388632955002624f809103fe07b42ed85df07e20024a74800b00d20334250843901ee050474d8d39093603c452185ab148d050624f83f10012002c03480cd0942050427f8480894317742bb4481812207fc0f684391d4e03dc6a28193893603c45224141893e0fc4004800b0b0602446b740cda9d21e2c3cc87190bc2176c7658eb909fe2ed2034c3f1093e002400594e9299e01a2064c0f1145d01a62ee85db00d23b2c76184f51a1901a604880530dfe3ae427f8e148017002c0348eb729d23aac27f8d09012207fc3c585dd03da1e642ed85df0e3215dc21c8e971a6a03dc0788a4313aa294452784a1027a1cb42c38525019101a62ee85e50af23ab2005cd4129d23aac75b869f00a6186427f83c901fe010c0a0880b10d21f7c3138d09012207fc2ee81ed0bb60fa420984391a6a03dc74b802701e2293c02894ab0a4e1494250806914a2161c2c280c880130fc424f805309ba53a400583c30c3600cc2408009019a3aac75b84fd0d3e0f7442b80ff115e0506111943f1b9103fe2ee85df0c7218dc6f792fd1d2d0336240803300a6186c1e194e90bba177c03c81931a163b0c0a08515085e234c066885710be21649249237249a1f843f488bb08aa114c077858901fe3a6c97e8df10c72013ca548241280e193c32686e10d0a04ec37e856a81ff18dc02884a301fd064e240803309fa203443683dc828353a469c40eb8df2508a004c3f1093e1374005805329d217bc0048eab1d8601e432b865b1a7253a407880ea81ff0e74327806d0df61bf471493de81d7120428a80cd0066186c1ee885f0fd203bc21788591176342c04f819128ca51ec37d86fd009a493a066c42f0c36012c07540098bee17bc1f8849f09ba002c240803300a6186c04885dd0bbe13f41ee885710fa1d246848eb71a6a10bc066943109be138c004800701fe05042c88def25fa179a075c0eb28f503be2408033032603bc04f45e7812207fc0f680f1092e03dc21f8a268b2310bc42b9237090200cca5482410b2251cc06988388283176c2ef874c819b10bc68484810066186c27e83dd10b222ec42b9237249217bc2ee85df0e5a161c06694ab1d2e4bf46f7804f29520904a03864f28f61934370868502761bf407580ef249d03362178d090d0e161c39684810066186c27e83dd10b6231442f87e910ae21f492485f70b5e1b2c37d86fd116e21dc06684a50bce149c3e740cd819a05022f3c5e703c521ce3fd87828f9f17dc2f78bb08283120401985b102811d3624b8cb48e930fc424f84dd0016120401980530c3613f41ee885710fa17dc2f7854f00f2160c26f84e3000e1d246a288591176217c3f084810066186c21794650c9a164403687af06564d8a3a4c5f7093e0fc426e800b09fa120401980530c360f7442b887d0b06138c26f80f9249a01e422889b30cba216445d885b118a217c3f486550bde02443e786cb0e9a51946918d2b1a3e1d241a1801104ed1f3e38086f90a9e17742be84970bb650145694749825206340a0c4bf013d002ea74854f00a617747438e951d12186434f84ff0e921be42be87cd0282160c1e3880d10e621d43e7880b0016138a3e6c5dd0bbe18e431b874b9bd64bf474141419a0a014c37d86fd0bde104c27f85830d3e186423c8079028221fc44088bb10e2193425e84508283195c32d88b71122160c26f84e30282500a2c8c19301de164404f47499d2a53a474484ff0d3e014c30c8d050a9e1f3467b8e23287e370411187490bde1974704874b247e23323a5c6cb0e8e1d341728e671c8e0d0ca62474989fe160c34f8619078e20344398875118a1f3c40586cb09be138c31986350c6e1d243a58141116933de16c8bb3a87e37023e6ce9529d23a2427f858300a61e2c3cc84130b161c6c3e68e83084634ba3e6d4e91d1201e42ee85df25fa10242058deb0c1201241128d2f004e1f3471183330db51f361e389b302021f3226ec3f1093e014c3c587990e3213747438e951d16) (q (ReplayFast.packedGroup 6 0x189471240cd8016014c06683ef2a32120472d82cb05ba38dc3e48e788903545ca8c8e8d007253a475e861d148e3b1427b83db10ae48dc2f3951913561e4c0fa8e7905a238dc351922d06b20bd417e8665010209d45d88df487df002c00488751ad50336029861d001600242ed88b507e6517424080cd01fe3a1c01c84fd07b6215c42f8859246e205445d8bb31c9e179c1f78e6d05a2487c715827b245a382c17a866501022ec413a4bb381fe187416582dd0c9e38ac73686f9274912062ed945d0b52014c30e94e90f161e64744848100720f6442b923716de2ecc3908e5305960b7471793a51ce12ece02985e729d21e4c0fa8e7105a238bc351922d06b20bd417e8665010237c413a863917630a2c11f45e78ee207042f34b6fa9d2291c72982cb05ba38bc3e48e70948f1c5496a40cd8b0622d4029861d0bba176c2ef8b6f148e111464880cd081601242f08e8b1a7612fca3d40cd8b0617840668e9c8e4700ec3c981f5020e1a8c01180810e460d62523c4fd148d2dbe45a800b00120fcc01d92d50e2a04b409781c1020e2d865b082cb05ba387a5b0ce4305a2386a45ac00b29d20024021923b090a545c6b18d65116a2d8496a486b8fc221aa5b0c7151aae04bc16581071aa5291e27a8e8a948b33442dc8cda944f13f423a94c2916f11bc75748b59ad213d470a44819d7a11d475543f39ac2357a005c4550012014c6a48d77001622d41f98053090211546bb80091a92002c30e88b52896364401c8a2710b222ec62243f38bb651746cb944b1b2218740058039144e215c43e88b7092a368451b86ad0d5e366c1f98d80946f189436b48b78c3a002ca258d910072289c42c88bb10be20543128481116e1a74a5c8d7d2576487c37c827b255a3632513c5db28ba365c1ec84752a323682005c41300163644473c62711a122de2ed945d1b2e0f1c30e82230902215c457865d297235f245acda90012352402984551aee22d4a258d90916b22d42ed945d1b2e0f1c30e8223090200e423783d910ae22bc32a865d1afa020413b82d905d622dc6c048d1807e0fa2466c5db0bbe121c94448b78686363245ac5dd0bb61a7c3508d9b29ae3602448c421082e3a2a43fc43907d121d66b095111abd21ce193886382d21bee95183ae8a4f1bec5b74455801250fca218d4887e7160c27e94308013176c2ef80090a4e518c331848508d60044431845507e650fc68c43f381e2518c2ef848508da014c2ee83f3287e37042138eb110ae217c42c92490fc222ec6e1806b1b8a013c97e8dac90c74dcc6bb4839a7124aea406c2571cb51d3602788e68df716c467d45278062014c30e80092a0a176c2ef94630cc611b4242846b00e6149c13e8d7d1c123ac442f87e90df6063404f80f11a3d1d26312872d8ee253e237dc5db0bbe198c2358687803a004409845278012518c236803100a61874293885f1d621a1a293c0310a4e014a343c5db0012177c331846b00e6518c242803100a6187444287cd08da00c430e80a109a21334606921e8cb716c45e546578936178a2fcc42f114116460c685d689bb07142ed88d087d710bca3940ef808602963179234801303bc0049511014a1154a1f85db29aa13742c894e91b9a014ca8883f31b7a09fc6d885f907d6377442d85030d3e231432b837f0d95195e37c86ff25aa37422fcc6650ede17de31286768b23176c13e82810b221dbc31285d7038a39f470245e58c7219322c8c28109ba014ca8883f329d2176c1f5859129aa3a022c8c0530b2217940e287750bcf0ed41cb45e590b222ec2ee85df0bca508c73592fd1bd218e4a328d2a8bcb1be437f92d51ce916462c582e51c85162e2ed94d489bb54442ed84dd1b820a04a6a8e6689bb08cc5d943f38c3a1372052c00901de544402983f308aa029426ec61b0c323704a1e8e9488ab00cc0138d2e814b002407783f309ba217c029943f0fd20294a8894e908a911263328276814b176c3b7858b0bae11b40c680a500f211222c5c5db0b211376a8894e90bb61374236858b07d616463b785d28b1711cc74344dd87e65444048805303fe1e2c0f687991d623704a1e82571d2a1c6c7238d2f01ee1c040788a0887e70fcca8894e900a6176c30e803109ba1dbc2e985d708da07142c5885f1d62388c1688e668b1700c4293c61d28d1137601880530c3a544426e85271d29137601880530c3a544426e8527a4ea0faa26ec3f32a220b6471143eb89ba0fac75585031d6d0fae029878b0bba1e6423b83eb07b21c6426fc4130aed137623e83dc894718e431b849f9b5a4bf46e243f388a253fca88805307e650fc22ac5df1b8237746e68dc90c3600cc281807908ee543c5dd885f0fd212fc05043f388a254441f944518d5e374a1f9c0530c3a00c490f881310ba53fc3c5879908a21c6c22a83eb1c9e0b9475b43eb88ee127c1ec83f307d5115674a82e51c8d114630e8031243e204c42e94ff04aa114422a449f88ee10ac1ec44559d563a1c69a8eb70792140c46944518c3a00c490f88130fce203c91b822329fe0f1c2288e951d121f346978deb0d3e22bca54865d05ea38249d5834305d6399a228c07908ee549c05243f1842e1ee41d9927725ed0fae7458ead1d963ae4281950e827f4e341ec40ef8012014c6cb80ef027e364430d803308ee105c1ec88572492126ca558d1487cf) (ReplayFast.packedGroup 6 0x396c69e8575805251d2240c4810aea144c67d8df51d8a094c65a4575808a490476844818f1617743cc85190a1a37ec76582531965056602294e302b249040ff81ed1a7a3af4a2584851ad63abc0c9c0f703250566a71811703fe07b40fa85df0b52140469c944b090a03dc6b281cb1d56126c078819713d503460ac849f01a2186c3a580450c3233cc30b84552896492c24092411766121474f8e9729c62d7467f40d181a237b40ac8251093d112e0ae8ac081a3056424f845519b617742ef94fb19fe0f240688cf30c5a112c2f9800f008a102c3a584130ae917ce0ac849f08aa0344679862d089653ec67f83c919b612043a5842f0aeb234c42c88bb0aea4b5466d842f018a1be495d457599b637640ae8445158112062ef85dd25fa0fa492584391bb217842478df4889753ec67f84810a0a37642f9874a81a353ec67f8159093e115428394fb19fe0f2406886f90dfe341a068c3cd01a21af42ef85dd25fa056424f8cdb018a1e2c3cc844b0e3215d432788c110ba234c3a5862f0be7011443f45758bba137a225ccdb018a112c3278413086e15d46ec444b8bbe33542ed8ceb137e336c06288b9118222fc457885d118a112c46986cb1bde1d2c2d784831be9127e2ee85df093d05660ac85f319e60b641758c911a091f161c487768be705640058009176617cca8b874a8be705642f98cda8e9717742ef874a8beb070491c44a1887212822f9c42f01991636a43840a8b0f123c0a0415982b2376417782e319e6291c5da41598bba177c24082e3176a05641748d0c8903144c27d8d1e82b305641778cf282b3336c16b8d05086e187406286af02b2193c37c92ac82b3336c0ae802b05ae3414a7f8cff01fa0ed446087ef024e06343b8839682ab1dc433b40d18bba176c34f86a119fe4a5c68240c58c7218dc66d86370c7218c40628d0501a237b494d800f02aa0b6c16b8cf3047212020aac6310c7218dc0688ded253600640628d05001211540058bb309020b443e240d18c7218dc0628d0501a22ed42ee85df25fa094c24082d705a200240058e6b176603fe0e0812c81a30b2c1668d32818b0314684854f0c6e18e43c5879901a22ed439081630e0a2bb2068c6370c72034407f8cf305de095c24040ff818a034431c863729fe33fc07e815d1a1218c435780ff05d2120453b80291766065409382530fd637b43e98cf681ff18e431b94ff19fe034407e80c502ba00a42f985f50c6217742ef8c4525fa4a6c67b80ff1bd2012400c87d717661f0c16280770686377a07fc6390c6e53fc67f80fd018a05740148d090be617d431885dd0bbe4bf494d8cf71bd2012400c87d70fc21f0c162885f0686234c6ef87cd00f6233407f40d18c6e18e4004800b0bce2eca062c6370c72034467980c5001211540058bb3090200ec16c82eb1a0a041c09481c10f8a39aa062c6370c7203446798dd910ea1f34217802d1a0618d42f585f10a360b6c1ed885710be21f43f887e11a0a53fc67f80c501fa3502062c6390c6e034467982db1a0a53fc67f8dd910ea1f34217802d0bd6146c1ed885710fa17c408c84e302b218dc31c8dd910ea1f340688cf30a3604640628d0302a218d42f8842f005a17ac1ed885710fa0b6c68294ff19fe138429788931012161c2c689ab02aa03fa682c5dd0bbe3412062c42f005a17ac1ed88570be617d402587c3018a51ea068c6370c72376452380d09a831384271812702ea01c40368207009a012ca91852e81a318dc31c81fb0bba1e642ef8bb51a8233cc0688455001612041658d5325fa0c546b0d22d1bc5034631b8639176a056c31b86391a8233cc6ec88750f9a10bc0168d030bd617cc2fa85db0bbe538c96a8cff0df2141407e83db15b62ba442b885f10b203443f887e11176049c036865302ea16c402687b524bd21d631b86390c62352443a8bb51a8233cc3158d5305c6541c2404d538c6e18e4004845500162ecc24082cb05ba389c3e48e6a9a830b941738d3290eb350443a84a09a8318c46a486370c72354c67987150c561b5c3578e2705ae35026a9c6370c720bbc6a0cd41090121d620988749a9317742ef8439081135061298dec9a3f347c6794d07a5aa3762681c5dd0bbe341c97e8d029a6711542404d1fa9c633fa686ce6b25fa37a2685c1c30259342631b86391a1233cca718d0b19fe13dc3e64d098c6e18e427c85131a1233fa685c6370c72538c67f84fb09ea00244d5944d17653426a74800a9a0b389c97e8de299ff17742ef8df125fa3a6a67dc045248133de2ee85df08124a6c209804900d9336e2ee85df1a664bf468d4cb58f1617743cc8cb38e3615e2648c00b020e00245d982e5176a1f14622c2551bd91f162ee85df25fa1f146f44bb58bba177c72592fd1bc921d643a80cd08aa014c31c8637090233cc5da82d91bc53036a748df0976b014c2ee85df25fa18dc16c8e26976717742ef94be976348dc3eb48758016041c00485e71ac24f4c6af45e7820e128e01d812e890317742ef84a2819b002c22a800900a6176ca7480cd1b9a3534a2e95172a3237246e08dd50c3611d427e83d510ae48dc43e89b31b6a1a8c916848105fa36b431c88750f2607d49c585e706b122d6040827490eb48b417e8dad05ea2ec2240c00b245a1abc351800908aa35343c981fb03ea1e6418a848106b20fe633283f88903))))) (q (q (q (ReplayFast.packedGroup 6 0x227644e916d05de40fa44ec2d905ae422a448c435083e475a444c427082a3d82440d359058921fe2ef80db040121d610781688fe316c42f4444b8ab2112a3f5c4750b0626cc2e4889d11011f3e3e78125023e2ad23e7ca6902462cc23e6cf131e6a0b447a5472389ae16cc83d46a7855e0bca2fac66f011a17442e784688be71a2c30a4523810209da26fc7bb0e31136610d83c0834705d40d14481841606820d1c20b0345112e3d893f0884318bc96c439d85de0b6c6da4199882e4c1a017c1ed03ea176c017819929c60e742108d691d72002408b858703963b140cb844b09021246a318eac8903160c23c8b4e889700247628b5d090a3ab2210c19929c6178421085871d79108606884210896113e08b80cc8897034401784210a460fb42ee800b0236110c64c439da896066601780d1112203340cc811b005e0344448861b006e0f6c42c88bb10be1f8442b83ed0bba11041ce844b0ab63262225d249006e186c01780d11b8634ea1cec02f01a20fb4220811b11222b020ccc19929c63a220ccc19901a200bc7458523023622442ee8c9901a20fb421d4199805e3a2c068845500163704a748e890a46187474580d111220fb42ee8d2f088200ac64c85630ac223ca017c5dd005e050626f80cc805f05040178625033237041748e670ee20b8c16b8e471c461c5411bc6af0da5050611b81410332046c06880eb03fe07b4a2580f7073a126c9388dc905c60954727439d884603142ef94ab1486492407884d11172353430e864c846f03440a08423019905060a080090016545c6884141a9c634e4315844b007e34441ce814115ee08da225d24b073b512c24784851a2208de69e8b5d1a69066612880ea805f0664017823708aa0e7416f8d2a846f066401780d1046e0b8c129c2df1b7908de20b80cc833300bc0cc823704a6034420b80cd073b00b406884170c36046ca3f947484a7344468c82e3001108de0178319073a066406884170c36031422a811b006e03f41ed885f10b21fc43f088bb28ea193c68886f9255617cc0cb832b024d00be0cc80d1082e186c0178039148e355c004811b07b60ba442f8e43102a08dc70081598c4a19940aa402f8332034420b861b005e353422a811b006e0562017c0d10012046c20b80c50c3600240178252873b0664a7180eb1aca112c004802f01a2105c30d811b07b6217c3f0802f28ea34e20ccd4e301d606641ce844f04a20b8c6e6444f833203aca71844b84aa394a1cec455001653a45b78dcc8333034420b80cd089600dc06884170c36046c1ed88591176216c44f80c50bb6193c37c945d0c4a362c1ce86af0da61d1c3b7819905d2531c69541999b9237540cc858308ea1722225c0d1082e115401b861b023605661ed8859117603140ac43e78f6249fa0cccdd5033236f21cec39d1b6a0ba470f439d85ae0b4c6de42fb99a612fc529425387b6216445d8159a99e193a075c1591be603ac00580091a9e11546d6803b04a637ec16c82eb1bc617d46f4425383f61e645238de5062a0b2c6b040eb823603441298deb082e113c30d83db10b222ec0ac8df301d64b52129c2fb1be2046c08b80d10bb6177c1ce8def093633442c18df52896094a1cecd1b022e07fc0f681f5090623346fa81cb1a9e03dc0cb8adc85f7046c0ac8df301a207ec2ee87990bb6177c1e884d5252e0c5ca7192d309da32d4306801d063211ac6f7849b199e304c371814305f614b20acc0d1084205641ce8deb07ce046c2258d1a87cf17742ef80090016353ca7488cd1be237bc291849b191d0e760ac80d10842031430d844f07ce002422a800b1a9e36b41118c0d078a177429184f71332266c1ed8857249221f43e7839d115e012434f86a71bf61c8c6f143e782b2034421085dd02360f9c6f8852319310f9e2ee85db07cd113e01b803908aa36b21f3c3d1252e538c6f182db1bf505660ac80d107da153c21d415982b2512c6a7415982b2002408b809104a7123c1f341598bc237d208dc11b02b2094ca7182e905c6113c7448e4709f6291c745444fa9c6144428b85051d723af473894991ca5094e0ac811b04a60bbc74a425382b2046c08b85dd0bb6146c96d83d1252e1faa0acc11b02b2094c6e0851b1bb9094e22784810a36094c6fd448184a637aa227c44f1d2a144c65a8e8a889f146c2888cb51d950566227811b01a2538c7448dcd1be2186c01b85111d72094c72981591a71113e08d80d10a0a13ec74583ed0bba064e21f857682b34b540ad86f911e5046e31380d10bba176c0ac84810922542408d8d390a0e161c6a2411b822e482424183d303fe07b408d8d4d1b92064c6e6411b80a2108c2d483c5018a088c30e81231c9223cc3eb87e10df2492446194ab073a19342a986df0f5e0bbc17482e302361c1c3e188dd1112147426c88af089e3adc9558e6c890312043e6887510fe14046e68d390056108c02888bf00da056c5238e52917f1f5c92494ab093649c4755487f890221d40628dd51a7a1874211887f0fae1f8492488c3295612f4326487f948e17ca43ac8751da2141c75e48758a32140476147cd879617742ed929729c61f3428c87ef9bba1fae16b8e3e8f9b3754768874b85b238da240c48129c61d2c76885131d891d2e28c850d1d95120624086178a1a140475c44819d7a13ec7624159a5b203440ac84808be7) (ReplayFast.packedGroup 6 0x2b9aa69c2c5062d5346010861309e1533e0078017017d53260a6895f062d53163628b30a9871ca41b68d4e978b1b0c3d88bc4a97f19a41395411827a1b7c2b4c5690656504258bc11f02462c5a55fc4bd157d52f62bf854aa96b1e443c484950eed38ae09d86e11c55528e2dd8ec4a94308c418b544d8f565132a4fc1072211526e1048373075d521e27286baa8ff3da42ea53998b724e62a3ac6090c1a1a5292cc13b0dc24962a39c37306be2bea0c2c18504e950ee3d5811f0b823b12803d43b062d24864909007151551a60b98367254951361088563024616e4a86543b83de0d6aa18c3fb0a89333e1088ccea847197c33b540f845a08c418852b18cd222d2762c2050bd2229c45287f70ffe3b140b44bc5a56217a25d5c65f0cf11f6601587d91a3d17ce34785f290c70534a0793f48ae30c9c431456787022bf22b2c56517562a2c2b38bc48acb15942b885691749159653e85651505218e1078862a823048c3629258a81f1ae418b4de792be4fd2431c11f06e6218a1e8c3d1079a15125bdcb7b1bcd257e11883d10d721852490c561200e2a0a48fc91f124218524aec95d12be1852a06c1b1017d028e19180a2a80f0bb4877540585b642ba985c5630422048498592e4a807377c541812514c94fee33f854aa7df1ab436b53ed8b96169228fc6c9024a147a958c8a7114a236446787070efe4ac2042c08504e94ea696485a6a74f32bc3628ca08ff31fe417c48f191e24ee2403c83f100d4dfe9bf940ca74b23644679326a1bf027486f53278d864c9a9ccc3751be1147628e84d527e94e5e194832b14f54e26090816ea70b173c9965259a4b21c1a9b1c34304e5025e04b8afea6c3007400c80e6a693053418b52e7a6fe4b9a9a1c89d117e108c0d25339828614b2927c11f02462d7a6efc11f1bbd28062688a00a1670cc438d4a01897a280244ec89d249e42cc8794e6b80a25094435c86b00d506960d28e6aa64f1d443bf8706a60f233c97350b385b60bbc85952d98f121e5c19a871aa5a70e1c16252bb9e2e0b6479b52b789ae14b2612c32d06423092959c21910fd4ab62e0837b1be126ae00e817b13554a7e0f78316a53704ec65a529780d649fe3e987c6a4ef16942cf81832591337666e84b7199948fe08f923ea4bf4a8c43a525d8dbe14ba92dc13b02d1493e44e90109d471cc49cc48bf917e3a8a91fc205256605a28ebd2fd087d43861be8b36a1bf047c0b750ad8ab6338a81fc0511bde522a81dc79f0f3a1e5c18b834d0401401e2b1856f17893d861fd86949ebf4e5c0b446fb841e047c1b986fb02d53c6608782009e0f06240c084f09def00ac68f842300a21f62776c14d062917ee01c85fa9dab043c71d4ecd84123b1e1bd88aa910b043427845fba4ea33fa0ebc031110a51aa0b2c11f02c9069611985fb1e020b5c79c416f834a07540d3416b82de075c0b54ec583b6068267ccaf90ab633e24e4cec506560c7c4e44ec5942e0c744ee4ebf9d7e0cac18f8aa69d7f309418e8af89d67273c1958a329d632ae41958c7c9d5b0b6c7fe4ea3a1c2401c16d90ac9ca7394c57c856319dd3a7662f84b718d13a5e0c4835a9d234a4c0384e839e2610d48764e6d809e374a40bc639295e205c3264e6b8bf63c62700c7b3041e3802524ca49096e28fa72fc4bf18d1308609e813b1841394e2b7856115d5392e0c4817f0729392602f8539081d38ee1a282c49c5f15b42b78caa9a7334e49f64e2b8fee20dc46c8cb502d20b6c3834e298fae01aa713d06b1122422a712c6e10276493a6f4c03b1bd1385640d886924b9382e03f81af017d3816028947a9c034fdca0883ae9bf70c8c53c4df7824605a26f9c16903b606726f8d2f724ee34126f7d2c500d537b60288dd29bd72f1c3618bc49bd307040948de5803a02da6f1c2450629377e0918b04814f1c542bf40a38dc21c22001c0a70006028a6e9c02d1ba5376625f8bbc9ba701ac6d6d29311410a7e14f8694971f36b41ba835f171d36b65c08369173d2f4e36486c517a52ec6016842f009e52bc5d8806a9afb08640e44d7b9dee0f626b0c29f04e521861e1886091f3538c77646118c2223e266dc6ed19b5355e131949e8fd713f43f54ccf8f4e333a6a9c05d26c11d663d487589a9f1eac9d34d418e864ce247ac55911e933ae2878cea8fe3082c3f841a38b62068a0aac62502a9066630d81989a7315bc9f74d358b664a7a67fc62319fd2bde0a48af69a670ddc98c4d1f8056530268dc03929413436376940e88bb173422e4d098b964c9a683c5cd2685234e1e188d29a0b1ee41d64d03822e11525fec5db17f903ae0758df699ff00e41ec4cf7846208bc679c38f072e05f41ad45f98c3617e2675c61f085a0f6a66dc6130c2219fc01184030a9533562d5938499a31bd49d44ccf8ac23c1a65ac6e105f128a66068a28996705fc2d14c9185c60b9c78c4c8f80be102a622d2b71ebe10547ab4c1383de079c0e54c0d899a132c25d8a48976b18f42064bb38f3e1e5c2ee814b0a962dbe02d820096bb133426584c3147d2bde125831495bb034c34484a4937f26fc81e82d1201926fe17482d3215d26ae09781ca9337086406b82009123145428d9086911322444cd8889083a3d6a4cdc99b112310a4448499b91123d4a4ccc41f21bd237631c8240917f22fc16c82d720e122fe81d82ef22bd)) (q (ReplayFast.packedGroup 6 0x56ae196930ea12b3de416d8f8e9d5b3ab484a55a9843235f4ad3c7750395569636684deab47451c8d182d9218101c629f805f081d01be374854a800301c4000806e8df70c9c37d55a18c821e8a5efc6830d0a2f7aacfc4972b3b189c1f4559b8c5e0fa28fec4fd0a2a47f2accc22d0545565e25992bd05454d369a683168427084c554482d873e1a24416829083bb077425755738d5a13aa918d23106e20d7c5c353cdaae647ba98bc2a305552eb641f8b9106ea2eb241fc37106fe315a414c5fd0c0e19da0eec40f00b620720ecc6610ced07561b0825d0f6e1a140ea828f03b207749e641d59052209c41f88490682075498b402f805e014a672c3cd19c953562dd85ab16d1019e01480669aa7042c6a948f58b5623d214fc669053d4a6e192929a90c71bd44314d618cd23582675c02d19d54e1639b93849ddb1bd47764d0d828e343222ec73f08b94f1e1c493c699cb18f430a4cc98f6217a2034c06919912e665cc8ce50ade5352541ca830ab62efaacac5510ac62a12970c48b25c12ebe5d784bd176d2e165c98b8516015326a649260ab27132c26184bb196d42761fd8cd0a137238c882851109ee41fa846d0d11fb209f48984fb7966216c46384fafa57a125a7d6c5b118a105b60b692a307553e667d68faf213a09fc7cc85031f413ebe140827b1f5e140c7db4fdf8a0e3f7a7c6cf8d04fe42327d6cfad213555ce8fe850521153eb613d82811f59402e80595732025402e281851b20154c06041848d017d42b693b94bb003a4b249804af1a15a2bac2a88af0a15b158c856429f8c7e0a7a5d1cba9097a2e8aac8cf3f086a4682ac7d4f517550f7628a83dcab1b2afc5634c81990232226cac07b1b29405613e9014ab1713ec28691faa0f7144c28584f920f52bee19d8afaab132c945cd509ba13609fc7ca5587972e2c141b18b869f470a0413d8fa2a25b3f54866827d22593b6e13d8edaa13b429484d85032139561698094ba9edb145427e8f6c9e0b09fc78255838c4e2eaaac0c077032e027a4dac9bd097a26d25ddcbc3097a2eea658ccbf097a32c2abfc61f21e555f682290530a06412aabdd57b0a3614148ce557ba316141c8c15579aaf23bcc77c85031e0155e6abc851b0a0a3db2abccf5d0a0e3d52ab9c50521d121b64368452929f4354802850721b524c664e84bd191924964a78931132e158c49255298c3a1d32795c3632ae526be26184cb135d324e25b8c92930f54a46454931932e261c97a89309e4b41ac2148efe98d331a479284271e5531a621a8c68aaef55dc7a784271e8d55de21a842923652a861918aa0aaeb40340ad90c08183129c0604e91914200b47485531846254c2613c6231bd9289635c8a24963f2c7c5958b9106d6309a5bdcb7b14f52e0e2d88cbc963f2c7c1bb836317052c7e57f8361163d55ce0b9936eaae3131425b8b58aadf0c945fb4dfb96f637ec5455259864a4962ab6ccbf0b762d42a8ac4c52a2955ae5a5856314d92e161b18377170930a61b58c288f3b1e7c3ce954d821a13b2592d54d16160d845925569802a007c05f48858f3e1e744425567a0f6140c834448182ea16c4240556580a2526aab1c6231cd9558630e81d6aabf1edc1d9555d8c4617ea640c4bd1901555e191832d153d300660284bd180144de116822b04b131a62149136989b31a426584bd189931a662984bb18d154aeaab84cb2a55556e05995598ba23baca04555798be130c6295555892a03daaa9c15d20853396672855b15d9554622b84b0aa9f3bac68448cb8f6e1a6c4659316aa9b0ddc1b18b8aaa9715bc2b094d4aa9320ec21f5547815602c461741d784fa075a0c2d2e9030a4b3277dd083086a3bea7facff5086a3b8aaa2c27d21d5550e0f381f701ed54a62b78abca37746ec23d8471235546ee8dd846f23613d863c881812a520d6a66ed529058d32e665c8cdc908b189411b483b8c7a3d823c1c39b0dc20c7c157878310762114aa0ccb503b60cfaa9fc057048554f6195856f287554ee96e8614aa730fec2a6553786ce0da459d41a7823e069a9a1c1a5113a22fc9a18e6aaa6b51d4a7a86d6aa67410c8a282d7216d1d3e467874eaa6354a40114de78d160fec6f3545f86562aba512c11309e1285e50b8a250656273250bc32706522772507ca1728be0cb41928a0e942f28944ee8321142d54be1ba837313ed018e20380629be7081408f8df2aa5b0ffc0314abf89962afa71dc79f0f3a1e5c18b82012a5238ea9bfc5c126fd54ae2628c4aaa531e7c3ce810b1e310ebe3d983aeaa4f189c21f4cf999f215bc2ac8af0aa4b14c421f55238c7a1042a8fc3fb0af1547691b94a8aa371abc161551781b612c265cc4c5097a32e206bc0d700c5505e5538323157130966129416a2170144027910aaa2b16fc2d68b68aa1f085ca87551381f61f0aa87c20b042229a2a86c5b10b76326aa85ccd115e554263da8ec4aa0f18f420454f58bfa53d2a81c2d3229553f68be904305b64512a5ec79729794fee57b861087a30f449fd4b2986be0dcc1ba8b28a9f318e4885549b8c36374a74ec7b71955069e1b9949b26da069a62cce9d097a131462c54f58bfe1a52a79c20906e6526c9b6819c80fb01fc03e8200a9e300fc05b54ef801e004407354ed821e0d1415f54eb80b61032a72c66904e9538615793a2a9bf06a405f54d58ab2) (q (ReplayFast.packedGroup 6 0x462209fc61b2afd000e09f800289b708bcacc42b3874a051478c82b18dd60c4a11ec4db1b7e08f41588d8e847b136c6df87cb006251f42fd823d0bda08941d183a527563884157894705663a3c696804f294a52a23e5c23d09b60e8c1d08d5d04c635fc6fc8e211c0e0cec6d58e648bf7136c40685fb1afd08f626d823d1b1e36fc158c2d728a908f63e584db1b7e17b411283a3074a0e9c2fd8b73129608f440a947d00624eac71082b10f86203ca3b921e902b136c6df8d5d04c6388440a82d11cc920561d183a11b5517ee1d183a10bf620347328dab1ab91f2e1d183a516f2203413187cb1c41203626d8dbf012237846fe47cb874a0e8c5bc85fb1cca136c6df82d928723a4a2fdc4db1b7e09ec6f08e0689b717ec26d8e2104ae391453b82cf1d2517ee2f68e8f0c72136c71082571c8a0bdc696804f0486206c2fd8225074a3574698947d0f96203400683c7128e3a1412e93511c0d203626d82b31c411f2e6ae947d1a6217b4747863909b6388412b8e4505ee34b40278243103608941d1878d074a1e6c4ba800d01f6363ca1e8e930e361c045f844db89b6095c72245fb84ae17b472284db1c420bdca1f8d2d1c8a0e941d38d8f02b62a3a26dd4451cd23a4c1738d8e893b0ea46fd444b8ade133442688d9111e1fdc19684d10f62497409e95b708964fcc30c8051113104c669e80530bf63a3426d85f910b222ec42f87e110ae48dc924861b0262375422a8029093a4e946e1806d01a2571440645fb8bf604c46ea8455005212749738053018a4e94466825104ae3abc6fa8e5b078e08940ad806d0fae48dc3e1824100f60a2c9c58e108bf704c46ea80a51ad603c424e8053274a3a34a4d84db88fa136c6b54227844e01dc3e14477808a566a098c0530c3a04c42fd8e8d08ee177c40a84130f96124c2628bae902b04c42fd93928f9711dc062864d1186205468f8d3c8bf704c426d85fb1a79136e2ed85df08da4a2445b41319a7a35ac0988ed10c42136c75794632a0a384423687c981e2075a3a5d38f1141136e0988ed10c4235ac03c83c7093a00c423b8223243e203c3e192e7001104c6098849d8bba177c027805109b504c66b58131093a11cc75741319ad61e4c0fa874b1d5e541470880770bf63a3431594e31d7a0f243e480f925ce04040988da08e9735ac1e380790f924b9c3a541319c6e010c35186af026257c41ac47c9806211dc11187cb0fca49ea3a5c0091ad517ee23b86232a8217ea23bc2230e961f2474683c30072188ca208d3d11363abc6f48d6b001201e423b92e711424b1c027802e9bd337a49c5828b11363abc69e94410f923a3431182931bea11bc4508857246e52bc0294de991363abc69e94410f923a3431180390786088c2ee85df1c2209ec13e807b0cba39e46b5846f10da228424d885710be3a7c3f092fd1bea013c6e9806d0f8603a408c8de91b41226e3a595051c2209f444d94491ad551063e494411d1955062178052a883109c02953a580a610d469e47c98e96512c6b5827d050238440ac8e788e973b443a58e1104f609f473c8d6b05de0b646d087c91c6d21b6237886d19fd1d2e76882ef1da24e940048d6b010211241a1874aa74b3b441758e78a727239c746489b84f6226a973c0fd01f638dca7f8ebc91571eb419488ab109a4e9442552bf8f564b9a44bc627288120ce18f82af0e521e9c361883311ca1d42419c833107a55022f3d3c702fa4afc2f381cc911b16cc9c9477b8dd21512296c77b0ef2135c296858f112e2232af0c3a70d221e8a0c3c1872bc157c61c486d8abdf1cecaea85a4abdb49b45129260abbf12bcaef881cabd70fec21f44618e76185423085a4abd306243a1835691df23bc4298aa8834f0c9c0d352438dd215cc92155e78d5a5752af2c62b07d2005430a55e38d1e101425a55d5879e1894aea55e18306008aaefc1f10952169a9c8c4af09621e5c0fb854ca67b12bc258879127211cfe0c4933c8e771cec39f8614abbb036c25a55db80860fa2aecc797094e1532aebc6610cc6167aaeac6630c29574e25494eaaba3010c91c55cf831a03a405e530180764c02ae6c083007602eaae5c48d2b93020c05d55c78872239aa9dc493017922f61e583df2a7521ee43d88bca603070498055c58c7210d4a5483250c9d570e013806a87d718e4027885707d648dc9e040a5808a029274cd4bf1d322072ae0c6cd0d9e17caad9c3a50dd61e8aa59c08d29654ef603093bca7bf1ba438d520fa41e093a802d00505de0b6481c40978132025a9dec64508194e9e378854a86970d2c9de5005a00a0b6c8555295a6b20b02923d3a70d921b0c64f46b18d6a1ac43d150d589fe4352873c50321cd1aae35586a90f45395e31686d89cab1ce41ad486786f22aa2384c0d325291a9672b8e55040116163dc82170766213446c86df0e1256c409e92470c920cb436f87b9042e0e6425e869707e20ecc42688490fee223c459887524ba4f7c352858501fa01444335247865a56ca44cc84d111e497425f948b248e2262adfc6e70dca1852adec7bb2b7752c438d55b98cca148aadbc6df0aba1c22adac6e907f6490c0fb84b4ab674fcc951930eab6304f436f87b3076621343fb888f11b221d49ef85070e0d497609e855d24b9565e15580e50d26565aad7d2a32abd237e3d8832911be112aad6c3fb27b5) (ReplayFast.packedGroup 6 0x23b64a182f90462181400f860f045e005433b81552992446c05b827d1f7d0be617c88418eae258c1b2894285f30be4400c6050c1e19da17cc2f912561af43de838b299240744b6833f8eae258c19a832f12e2248c4b082af275a210494d42f992460be44b8818d004208ac00a832b023e04a419f8801076a400a400c231076a388219fc231045640d416c900085f30be408f892285f325a43ab896302e6248c17c82050b76068217cc7fd107a200441b875712c605cc0c68021002a248c09488ed06320cc44b0813b055e0cfc17c48ed846208b4acc8961063a0abc08f90348eaf08c411795f11256184c302875725d20d4c4b981e503e207d41c088ed2bf61b64118822b1c22434aafdc3a1002a4952476c92b070208c4010822b002a248c094811f1c42400a3abc231045e57c449589a112da05d41ae838712e616d439389232776200c476897312d21b243ab49a1831226825e2c56f178957162988f14ab5f0d5c1a9866d11694b4e0be95f106b21adc3c282c3065e13628efc55b25a51c4638587110f4502e60e1808301714416247924aa1370e240e64f538c7218743274f1f8f2e1e2438c4c4589a213144ff48e38dce191a1b6d10511c60db484d441b988a1094219841b1ea513e628784f923bd3c6e285850909ea478a4d0c231045e1d0c1ad47558b821d522ecc5a70b421cdc2ec49139dd607221e7c20f2b5e21d21e5c3cb2b8a26841e78912934357141e589a09e073c7c78182d91e350f3637183cca8d316eca3455f98ede19f2afbd24d1b2957d63c88776abe71efc155555f8dd60c520cec7d10ffa06729f8c7ab0bd14ee61c284d8a6131bac38d4dad805a36b2667c6e1199d3fb623e85031fd91c1e37083230e0d4bde3c78776999f0c946674fa3841e557a7c6cfa31f190f3626b933887970f2c1e6843ea5171eac1bc92f725164ee286fc11f0901244e48984d1134133263d887f0996b4c2466448d5a7e2235465a502586fa437a7fecffd204a0b6481955f1870a3f82ae6c3b520c54b4e09e88748e9f1d3c4524995a5a64b2a1e7c3cd079e12f4a8b8994ab8b0f2c1e68888a6db0dec9dd936d27d556de375871cab4f431c892827d1fa11d4e39387ad0ea5566e0fa87a2ab331bac1884fe182fa0d4a74cce9923b211cc7f0557f85d60ba48425147a28e0b648d1557d89323652abdc637107155061f585f8aa4316bca904dad9b5a01b2a9fc583289d4dc631d953ea137421428291f886db153c84d41e186da078269ac5c104161eac2a88d3526e217a2a58c57729621532a9ece211c2154de87882d722d5532610d838b25953b6e76f8edb1db1529687890b1059e430aa4dc1ef03ce0732a3ed1f723ca140c9005477854a09d2a2ac2eb215d512682c905f0b06416aa20c6b509d54fce3128678a79f1c443e053a5a74a0bac70853a5a74a404c16a8ffea74b0b4c17690b48b331e8c2cc8e36a7471da43af87a2a727122440e50058f7615dc3904e79a00a39e2763c5c11d8e0dec983d30710954e3e32f86610f454e361c0953ca4eb188c93a538188024dee37a94c8a6931b242b19348a6d3421480682d920794d6e26889f0a6a30b9416e91caa69316e495f531ba49e049453a53198f761c826eccdd9140d4b9e0899260a303172c0994aa7954e0c748c052c7828e3b22944c7970f121c8293ec6cd0d9e185293ac03924ea0f6a876d0ed0e0243ba5f8c7bf17e149ee2b78a88a3030c6c55c5069a70241a482a850f20c541a62888513236903761d380dd01160802553caa7064e2fea808d06d0a1641a272bc7731cad3fa645d85e49e33190437484109da311f401983d89d931ba42a44ebd891a49f2050c079014113a61e68401028e152427486149d5f186c31c8d7a9d3f431437f90c69d3311bc23e8fe8956b34b455a4e939f3e065c8084e8f897e2b82746d21924d93a1637a9348907310bc41c85f89cf31f2c86d4e7387f65772732c2af275a21049d14d798c7235e272dc64504aa49b41274097812e27f2722d2c50c9d1656335859508d119be046866f04e938de35884f09c634924a554e2185b20bac17790369c23384416b82e922ad384683182d12081381e8e7851b236137f61b193189beb09c406f8e989b9f17fc30686d89b3b0c849b44b29965254dc58e4d679b9e36746b380911bf639cc6fa8e31288a0bb47644df59ace02446e78df51bf70e8c0f581f307420e34ad3838e9beb373c6ce82d31ce5373ea1f8dce9acf373ca218d669b9f373ca1c8df49bd31ab436c4dcf9b9e37a471882d11ce537d66e78de91c620b647644de987460e94a228ec905de4eac6ce4dd58bba4d6a163d359058d36fe0a686f5048a0c5a6d5c54308213686922812e9b1f0d14163443d81b64c6c1fd9543087a121ca8b4a73984a2be2538ca7314e135ae1b1931902e64f3a19fc77f067d35766bb839d1bb9355e0278d4b8c3610bca3d4d3d8bfa182436c483386d220ca696cd2d05522752698c17f270a173c0e681cf091a5732696c4d115d52fc619886eb0e412deeabd957c96e728949fa4a8f86520c9c56b497582d6252e107937a928f198c23448cd95620c745fa48b79aae352a44dc89b1f8611bc7e3489b88fa11cc8c0489988fa00cc1ec8815a71a027a406c463092d127624e8b7a8f9708cc802915d05ae41b2001c42708fa000a2fdc6230c3a)))) (q (q (ReplayFast.packedGroup 6 0x6842e8812f03a10686302860f0cf104060d181a1001a200417c8231045e1cac10d94c91a620a3449b810127a225e2146c28d001a2004395821b1a6253240d181a105f208c411789370202097488b8291055e25da148c17725410a36400800d0e56532417c89190d0a0cd414687af12350a360d1800d1002086c69889170e6253240d08335126e246c3c1890c83470be414581a306820aaa0d1c00d1002556c0d14221a81202cc77541a3846208bc40092e903a906860068231045e200497481a1051a088405981a306c207520d1c2b50342003411080b303450886148822f001a20040d0823125d20ad49c382210ead0ad615481a085230034400955903410a360d0800d0512254405981a1001a2004144955912a10a26262895a8443131425e89a683c7036c40e41d5930a13144bf41a3932213144c441a1846208bc40092e9056a2004006872b2992086c698836502030be41cf86130c0a183c3058335065e24244ad895912ba247c4a280c70d0a0cfa04dd3c925060a42006c00d046208bc40092e91165003604d8929041608c4117880125d225240b9800d05f208b40d1810121ee0cf40ea821d12b64b2c34287b5063223b40d0882b0522077c30986050c1e182c4aa930b123d0686423880311521ed41058231045e2004974894902e608b42629101034217a44a885cb12aa256427d888c83ab24a44a693c910a2200c1058231045e200497484db1291040617c839f0c261814307860b051a07544a282a9129a4f24428810103c5075617c828d055208c41168e8512ae0be41cf86130c0a183c305894d279221440f1813d123d068e04d81d4820304ec48f409b801a08c4117880125d20be412e8101013609f415a8231045e2004974892d0c0a183c33c8231045e20049748289044208c4117880125d226149e48851097a200c4c081a32a9e260a144c231045e200497489850c2603d407982a912f64f2442884bd0996200c4c0897d0346260c39b85cb08ae4e749cf87770962167c3cf83fb11f1026e0808231045e200497482f904ba097c00f80150136024405b828927920886154897a813708c411590a9045a4244117880125d224b448082211f26248c04a809b013a25fc4c282a912f64f2442884bd0996200c4c08eeb1e16342402795c313061f5ca898480820308c4117880125d20be412e8914801b003408082a903ab2424268895a801b07540808231045e200497482f9129a23fc494895b06c635ac342800d1bf91cae17c85e385160aaa0eac101046208bc40092e912910406118822f10024ba417c8613004208ac110822d03aa24041a0897b06c6250c9e490f5222e42640748849104e4d5c4c089850d0a0a3c06780cb099625f4791802b00d61f5c92487c30bc60404894912b07f64b221a0c231045e200497482a9056b243c268898483ab241c15481d5056a241a006c8490e5e1cac413828f019e032c00642b586d60ad4048956927360d044e0898f0f6a20d47954341845e20042e5912f0b76263442793c8856b0dac40086050c1e19e415a89910682263caa784bd13150d061178231222e05cc40087310b620d0489788430ede200c89982db09010ad6117836b1f56024c30786050cf205cc40082f927924bb44248827107a0d043c0872f0e560a3c06782b52a9e241400642b585f24f244248827051e033c9ab8903001907564838231045e200497488b3045e0be449f822d21ea1a1447e82a9125e3c8c9e481d5009e2124397872b001a209c065828e801b08bc11590990462445c11690f5044244c479186390c3a00ac40588b1001a206415a93c0920f007c00a80b71286244448384d1127d2446118822f06d6445c7d58095122224dc157890c92870be414583a9055516d62da93ba927708c411683332b3121c64388d94926f08c4116832f06220c3c3c381e7078124ae10d9366924724b404a890e916722cc4a4891586fa24b2459c36506ce24a226dd46912a90be617c82a71166136c25f89189217008400a812e89b7136c4db48ed8b762552472ce55071922ce17c84db09a212f448a4841906a24ec2d58936906b16c42dd89ba86c720d44948363129120d61b0837712591d5e4ad899106c22612353c0150c0a0fa226dc0e50d26136a19fc73102ee08343d78e2485f3248c353875705f2259441a83ab109a1fdc118822d0f7225a42b1812323be21cc4b5813b067d20d617c8965041e248a419c27d1e451d5e4a182f906e225923a8d1cf219e0b648a946a785f2259419389228d0714dc207433f9d0a258217cc943067e1a0c4b089230ea225c4192884105f21d5c4b182af10664a6c4b98835071620bc495811f0d4d0cfe341896112461d444b8832510821d5c4b18231045608bc1578833228a42a488b8973067e09f44b68fbb077a0aa400f80151a6202da3a8c68312c22104118801f045a00543df83350552242c3a884d9125602dc04a8fa51f820bdc7dd47518d062584491831d055208ac19a868312c21d5c4b18231055e23b48534683865e248c118822d1d0a25ac09e88410eae258c010822b045e0054acc8311061e25c436e879703ee15743418973299224ac094894302e6047c1959001247e09f4813468392e2210417c875712c61ca43d3896f0ea2248c3ab8963073623ac472888f1166497434183ed096a259a3a8c7a90ea1) (ReplayFast.packedGroup 6 0x1dc428084f509fa066c005943d020e03347458dc1148e2d820cdc501028201540cd80cd892607fc0f685df01ee3034066419b8a0213f45438a4500aa1dc440385db1cce3a1c6c88583287a37040cd920d1abd066e140819b16112a1e52280550ee2201c3c981f50bbe541475e927106b238247338d911abe1a8c13f819b15f6388a02ac5dd0bb6177c543846324e20074276805516c63b0c27e8e9496c713fc6304a45900e2e0c5228b62970716ac2ed85bb0b722db2543c80700aa2a1c547849b170616ac2dd85db09762d0a547ca8f0b6630fa543ceb709fe2a1a61fc5db0bbe16ec5ab4b83970613fc27a84fd1d4e3b2c21c8e94950f3aaca748a8697072e0c2858515150e53a475c8e9b08723a225c1cec329f63a9a547c5db0bbe16ac5ab4a878a32002a522c8070bb617047ba4055948a16c402a4a45900e177c5af89d9897a2d52403c80713b2291475b8d6f05de0b9c6e482571c9d29162d481f503da32f40e585df1d7927662d481f503da32f40e58a8f028202cc3b88a44900f27642d481f503da32f40e58c3f13b22e0c22381410b5207d40f68cbd039602cc2ed85df150e201c6d24a878b522a1a61fc5dd0bb613ac9df8cc6970735bc2d481f503da32f40e585011ac6538c53b8dcc93b335bc5c181410b5207d40f68cbd039602cc2ed85ab187e048c4ec4c3f8b5635bc2ed85df097e048c56f4b83828216a40fa81ed197a072c0598d811b5635bc0a085a903ea07b465e81cb01662a3c2ef8c3f1bce0e2c5c14de78bbe335e63184bf144130fe1ae82e305ae3414424883d24d630fc25f8a570712286261fccd7071230fa6d5c747028216a40fa81ed197a072c0598a449b03176c2ef8da49adf32f40054d638b5207d40f68cbd0396050400585190a2e124c74a4cbd951e340ca7481c1022e358c65e8d6e9ac753a408b80091aca13d427f8d691ae600bc5238d849997004400e812e997b30bc2c181410b5200246f384851ac5318628a8e88985f00246b24981841e2602547ca8f0b5207d40a09409148b177c52285ab0b5e2e0e66b84bf14ad29162ed85df14a212fc5224a5194a216e452e4a8f8b5207b40fa81cd0282073ca0485df092630346d548079b92160c6e6414182822e0a3f7c807268d12465478c6106562ac20a0cc2f0bba32ec65e85a90f261e2c0f681f50fde1ddc0e6814109211fbe2d485db0bbe51646658a870ee21fbc0e08de68fdf17742ed87ee9abb013c0684cc78bba176ca7494ff2ae635723f7c39d198e535c3f74cc7985e17742ed839d29ae331c6c782ef1b01379e0f681f503960fcc08b80089b03360475b4dab8f261e2c08b8009019a515c1f94ccb83da07d4a2594e7039532f661785db1979331e2ed8dcd1b82289c6e44cbba5222b442b18cba8283045c2ee8140892353a475c85db24763a2c51384909987331c2d58cbe997b32f42dc85ab199532f666185af1979365e71982d71ba1363e76182ef1b9936062c1850119791fbe2ed8d971b36289c6c8439d873a36a46bb82d91b010e761ce87ee970730bc2ed8b4f969e16ec5c14b4f969e16ac5a54d6b8c1a180433c4cf7969212f45a84c2fa8c611c4617847b1d0d30be23f944b1ac52dbe027805101a12a0e00794889383186430e8ddc9377158497249b79f1a43d47d2827d21211d563d483830ea91b8e3719338934f19c433989169333266454a856f17dd26662b08563152d25864b081470a8d1cfe0c487431ed20d5c33792650e7d26462078888931f3e447e882d91f71262e177903493131ba438e49859a3e203c4088983a46e22eca5482f51b6d260609e887292ff44dc00682f9051625ea2dac1750b6925f6742833692f70ed415549799d0a10424bbc25d279525a62e6817f12d125ceaca8a8292e3017c5b7496f83121d0ca0084ef06ad25b648c81ca92d705f484d4969843249424b3d0d305b642a24b2c21b0f7a0e2c0bf8bfd0b9e4d924b1c0e3004525862a28cd10dda0b0a4aec48712b3189c4abc6630cf1138e07e84e2929b01fca6f49498f2e1e2438d494582460c9c2aa813d24be0eaa4a1c0ab01ed24de021941c8ca738549b846518ca617ac328492f8052524a496c63d2b410f2e1e5927c92470f2caf2491f879657ba230c3cb08c11cee1e5873a830f0f2c0c3491b87964a1a48cc3cb26d5245e1e595be922b0f2c99f491187965702487c3cb2a6124361e595468be70f2c2f9490987964ffa346c3cb0d19241e1e5929c83a70f2c0e9473587961cd2482c3cb185d19fe1e5867e80470f2c011461587961852481c37b260e3b32480c5631bed23fe244945891fb42547d048f993323c5a476c4271da10e4609983909167492c220416d841e05b2458c5a31019225e01983d6911b07ccacd48618af2110a302c20b0c09213e105946889f3142c27c484781b64e4a421c35d274920d6a218dfa9057018472d48198ae656d21b1c61306c5202e67b800c856b184c15a47a78c8236aa3c1c10f1b1d1d5e39b93ec827f188c09f4731890a225a397c6e52b491cae1e5828b05f24bea308c7a7264d18163d5937e89b70c7c7154481807221820d3c20f034d0d8e37793fa86831a3c6f3433f870250ea19ec4231cd50ad63778610851b144cac541a381c654b2080c3211c01028e3d980a2801b183c3028101001a068c0598678834700344008021002a)) (q (ReplayFast.packedGroup 6 0x49e48b871c823700244b8840c81f70024116875b0eca19c49688614819b00a423f80f12b010316332827300e719bc98f406d8bde114a02ac32d0b09014e078847d11d100d62a88563158500be64c855b1581002e2ff803c8013033412b81f500aa04c4986802f03ea0d74350806d001637746bb80090df2014c4e08073018a03f42838d010c2e107407d80351b8103ee02a81310bbe120c646849b1b9101ce37c850700aa04c40ff81ed0bbe01cc6e093830906353468c80f702363722039c413018a03f42838d010c2e00d60cc885710b6216443e88c51176138c27086cb0c9614943d4872700aa1a5c4784009a5aa0022005c03505de002a01ac02f00aa04c401a84831d6e4e0c6b9806d0d4207fc0f685df01f603dc32c4035805e00d4029806d1b52049c96d819910b222ec0398d4481d7097c3e14073818a00242ee94db28c901b60048127005e07d406685dd0bbe01cc03692fd01d6014c00580fb018a0bbc250803525b6234c42b8859246e22eca549465076a055617a942880e700bc35083c9001217742ef8ddd0c2e371424f8d770a0e03f40298d1913822dbc014807310ae234c6e08d49087217f42c64073844a1f0c03980c5044a48dc45787c311ba099c14588251b6101b60178d9305de3a9a004c06d001103ee0178d4505de3452036c02f0f1617743cc8719173100d60178e9505de3642004c06d00aa04c471980351b3e041c88480091ad100d60178ecb05de3742017c1f5019a015409894e329320e74017803502aa014c07d8dcd1ba2370428280370c360f6c42f87e11a322dbc497415580aa161c0984035805e07d402a81310ee601b420980350c5611dc36c86af1b6900d60fa805502620334a4c803500a610ac4ec403583ea015409880cd29323a2c0aa8052805f07d40668055026252640298035005e27642158155885e34ea01ac0530c3a07d402a81310ee61374066949900da18ac36c86af1c6607ec691402f805e014c1f7839d006a088c0fa805502620334a4c94e30bb6177c47f83f302aa34bc7448e8b1d0e05745b783c901fa01e493f825282ab0e740fa80cd00aa04c4a4c94e302aa14442ac415580aa04c40fa839d00a600bc30e80350ee60f6c42c88bb1ea61be46e5815487df0154a8c8130873b0154098951907dd07d607d806d00aa04c40fa8d2b1a32348c1748d15020e44240048d1083eb0e740fa80cd00da01540988437089e00240058a471c66527c6b4444f83ea03342ee82e929b239d221bc1f501f603342ee94d91ba10e760fa80fb00da0154098839d08a236d21cec053086e07d430e844f03f7014c21b8b6f018a1774005892f2a9639120fac0fb03ea377474082e900da38fc6d4810700aa04c488480091ae507d60fa81fa84a700ac5ea41fb80da387c07d8dbd05de36340838055026200248848d5a83eb03ec036805502620bac1768db51aee041c00491091a99050601983da824f1354a7194e90d4103ee12b80cc81a3007413b40cd81a21e643c5871b019a17740ff81fb03da07d45cc85790d490346066806d1c36015409881fb0f3200bc11d8315245a0344129877314dd0346066806d1c361abc3cc81fb005e08ec18a82c3002608e2036c06d05a60b4402a813108aa002c0048d0b1a9901b615680cd0f2607d406882db01f6390c1ab8e8129c639c4695802900a600bc062804f148e39d40a084fb086e01b43eb923727820abc55640fb81a203ec02980cd05b6398c16b8db900aa04c43b985db2556174c37c846d018a03346938839014a391a07dc0d105ae03ec08b82ad00aa04c42ed805304ae0e74a4c94e30ee600bc6cb8dcd09f63464014804f086e057449787dd0fda164409345598a0a3ae220bc9d70ab22772068c0d10b16002a08dc0f11de903466c68055026200246858d5a819b03340298d0308aa0b9c316802f023603440528e95082e066442f87e1063227dc2ba8d448c5b033422a82cd05ce340c02985dd0bb618b471f94d7014a4b6c74a83eb1a8918b60668455059a0b7c31643eb87d6234a316c62d00a608ec18c80550262176c52286f9151e387c3b985d308da03140528e231072348a547c62d0f3207ec18a86af150f0b0c0099234948b015409892ab0dae1abc70f40cd80aa04c40668a45150e3774170930d1b792a1e0668a4505ca0b74740858b80aa162c09840cd805e033418c825300aa04c4522877300160b8c1668db514df1abc6d94a45948a37741738d76948b0b8c1728da8819b0c643cc81fb04760c543c58a6f0e364b5418c879903f608ec18a8a6f0f16291438e80cc94df0c6402a8131245a13745b08db5059236f2522cecb05ca37422bac02900da15d46ae49f79cc636a40ad8d4484a7094c4fb8d8705ba36324fbc2e305d2390a129cdb904a635da4ecce8b086e34ba403c0f10e951a862ed85dd073a535c6c78d9a8c2f1a7c3508dcd29fe36d20cdc9f70b5e27c20a0cd2b02ba39d2066c5dd17310156066800b00aa201c53785df023e276492740cd900e04b202ac807151e0154a71814103fe07b42ef80cd03363a2424984851aca3aac24d8e9b001203dc30b84391451066e02a94e3019a201c28b8d9b03364834617419b948a01543b894e3019a145c6cd8141287a37347388671100e1e4c0fa85db003a041c1ab82771c1e16ac2dd827b161103360a08a4500aa) (q (ReplayFast.packedGroup 6 0x22e045818708d53a1e21a8f0e9d03107420f8f169ceb10a4ab14e7185721852735d09321ba195c8714e678162008a441c0f50a5600243d346578cba01ec24d88830cad32162ad8c84986f1bd42bc4b29986e2ca26a3d26d153530de1bb838306d630d2603cc0715922a741918aae96770dc41be837f16752f766438bdd18964bb461b4cc5856e0e3a603d48106420cb4603472b9a8e1cacaab8ab08e571cac6624bf58cc62072508c86f0625040650d8a33020228420afc15f17e9398e021959c9cb706dc0cc4cdb90de0c5a274ccdb09d23432727cdb506b538161b68d2c96d3144484447998f322f52192c3251805106645f8e79034a381445f8e79083206924a6c03b1299149e29385c10b5e2da242ac42d10a9391e973926c9c8b245c38c4e4388de3faa71fc7710c4a38de29286769c674c0c38d86eb049d246e054891a9c57042c4784e258e863a5a711c14d033138863df858a9c3f19cc338886e9a9b005c6a64e1b827e39e270ac00908213846a2d926d1e29383e22792c888b7116c40e4bc584222f12704d24f26362baa700ce8d24c137f629b85788e8b25a43a245d38f7e174a6fdc009081d37de10c81ca9bdb1e3c1a383169bd308041f94d8fa8de0b0a3b1c7631b1d379e93b84ea9bbb21bc0f64dd18f1e0d1c1894dcda18e429c16d90009b970e9c0f686f51b5137166e2843e9b9318249644dc5888a15cca914dc18a9e542a4b0d26512c136f663885ad18b536e628b85de8a37177c28d8b8c9b6b198439e86149b63375437886149a6b16bc94547eda6d21fb4a0290ee994b56ec2bf413182622ad42ad8c6e94c7100432341318ac604c252dc2112691296652c89f514c634d452d43e79682329464f83e71935294652885ab0b5e295a4e6c211139936ae1e589489b530e9c2c2928c948712f4521415fa56a3b5c0af8ee29b431ceca434d9f9006437a6cdc5050a363fc26cbc44f1b2704349644d919f023e2c2818f829b1f1db40f64bf5a56a3b72395c72b064a2fd26c6c1bf043d361e6c385170a32462a6c3d1870a36469a6c0c515209d35ee28d851923c9144628885130a1a47b26bbc585081935ce1c683970ed623c472a486f8de61bbc30a441790de105a6b7c73b1ad3061c2d24d658a6e4bf2524d28514910d2e1a58d2e8cd719ac0f64d638d9a0e5a524c4c714911c4e386871303d9357e00e84489abb39e40d2842f1139356e33286149a9b00740a74d4983da0d6c1ce86f695f7499445f8e792af60692139c273036e06ac57d4349869202242244d458ec21dac0f64d3b866e34be387871703d92a3e7ec8a8f1fa5259e4b38198991b3234630c16318c1150e02f85429a572cdc1b58c309a4f45bc21591769a471c048da4d198cfa1ccc30a4d15922e1c6a04cc09d0132279a688c43f0a721112681d2c1058a0c3a680c0812b5e09c2675c07f016d331e3148e7c997b37b48b84c9994e619da646cef102be3d2a630c15b20b930fe79d955322ed30be11d85ed073a0c24612c5250c29306603f940c982314c4606c5d90ba92f5611d85ed033224141f94b838f72069a0e6c1f103d207325b7c78f0f0a1c6a5b1cb631e1a10d486c4b63884e10a478b453b837a06c40cc430d8a760c340a7485582ba2154949800096c3108c81f4afb829e0662561c6252bf12ade8be82ef20852a3e2178ede8f2733ac37f879310b129ce48b81fe94df1d9421b4a478c3635ea522d0d1085e3c2a504c04f0c723a824fdc2e721a527e6016806b0fae11bcafb40bb80fa02ea4fbc201049d27767cf87011f41163e08380228a5703d407981988a53229c451888f112a14a4295877f03b6163a4ecc62b1bd127564ea8123024a270a4eac9d5023e27b2135c26b28d5220639d888093af27ec4fc83231411270633f854c83d707cc0f581ca9337006427949718e76167a4b3c10b029d24be612941714e524b663583211831241e3ca85a491ff19fc2a347e38cca4d8a050c0310141089ea3582270fc523ee17791ca91e30e7416148e985d60b448b248818cd611aa2cec59d1119201e39d85a488bf061c22f808e8fdb4da417782d722d11f767c890c3032e40023d1c5c10b5e2d0a3ccc18100451e4e45d86508a87150c9bc478b811611a2395c321065a304208ac14502291c9e48480f68e430864133471181e23d4236cd53d12ce400a365c56302460c9c3dc837329451ac639582a28d570a4c33746a580ba01640cc46a18d8a2ad234bc02d08fa201a32cceed09dd192e23a953e8c5b15240a3812e8c2f39fc16c8e1c8bbf177c30b907f0a2a419230bc4fd09fe41b22efd5672111177639c83870eed176ea2d833324d9174e37590b28b33086c0be8385039116460cc891907b516363128dcf0ced162e37485730e41161e2c3858b02c60574800458b9e12057c7744587aaea3c4a004c00912e11616004892c8aeb0024388455980124a5206ec00901b91496004938e89c700242cc44dd801238da250c0092745127e0048da0858f0024163448380125782159c00905651156004954c88a70024440407d801201f2227c0090d6110de00486aa87e7002490743ef801256ca1edc00924a90f26004899a873b00249ac427380124f5a133c00927d10436004810c8403002496841ff8012241a0fdc009248907d600488fa83db00243d1419980120802098c551156d) (ReplayFast.packedGroup 6 0x52e45d582a2a3cf1a4c9854f57a3ce3dc42138f56a3cf10d421491e6a61703941514ceb99d60d62983c1ed0b0a1bda981c01703161a9297dc86f06214bc601680371ddd196632c9446a5cf48343438105020614ac9ca52db87c202c402352d5838251b20fac0f303e94b4e16582e522d14b4614b94e4a56b16a42ee52ad8be6078a7a9c371186523060158f53009e2304955c7df09a201aa06cc0d901094a860878358a53b4d4486682e121dd2ade55b90b6a34743048bb82eb2345199e85282c489b31efc26c459b8cce119c2cd84ab03313ff62f984ae96db16ec2dc8b6c968f2d1c62b838116553ab67fe8ead05ae0bbc88d450f8a1e144288bc60d222d2d1e1ba8373168d314662b85af18a1313e1f88c4ea5372afc805c11f167d253e805894e94c31a341514a4d94c212f42688a4ca52b15cc0374ec39d863f62949cf7f08e64162948c125024629b2855c2ff068a0662421c84305d60b448ae4843a1b60b5485546d990861b628d5d1ab08e63f4a947c7650eb63772945c6932a454a1e1fe84590c29339e67385af19c106fe25992fc836706fc0d981989d1f12ec5de49d393a613447475283837606bc0cc527f96e615e2530ca61097e337a859c4b71779429608590b29a5714fc29a843a964b2c9469595889b7338ac33d45df94c61cd228dc51b0bbe14646dc4ead9d5a429293ec6250a4a1d6c33b4db18b3a36c293dd31f24313a2e087810b1d160b02234c66708d144064888f1e9c4f1eec38d48919c4e22448804ac19582047c5a05271956612f455c525f989a0c9c55f466ba8ea10da333c6670cd549565af84d113d9139e2738ec895c3132c6414abfab1a2afc25d8ae0996f047c0b54a3fa50a28fc25f8cb69903564c640525383fe351400652518f2e078c78c52458d9e07fa4e9c9db097a274a91fc66d0cd21c4a897d12f140548f626884bd2a5e287a907c76f0da947ae4e884d115a9472633d87bb1c561c6267cd1c90cdd105e20b84c919f1224671388910a2e48128f2c7bb1a29478e3dd87769bbb0e946ee51db8f7639128eccff3032a42028ead2c906d942862b690a0a3934f6c92951658b7616e45a3427982fa09e289ac78f0f0a1c62622cc45176d44be2688bc2a25b1e5c3c886bb0be544ae27e91f8a25328e42688cbea1331eec84c4a2185f613441f88a20a22f180433b49f396b212fc4f95109a8022032883c5f3096944068f7851923d538ae31287650a4a19e2186d27b179d017602e830c8f2710ac3c9469788521a5a07dc67301f5014e21480528a3f171c28f4901842224022a9c20f0aa535ee1b894728acf2cec2b347b38a2635ea0fcc1f91c551c1e3d98706928703544a150958d6e42524ddc20b247917763de85dc89171ec44dd40b9891602e241ad43f10691e9e02f87a6840308ec100474b805a1d2a7f6c46f1fd921ce10788728bcf0e242f345538aa656c287bc38525a53b1e1058ec68abb4e0466840038c36000a02ac55d00a9237e10b88de9103122444088b0a13f46142379192a0cf3f2c2399192a0230ba417590529cd7039c0cc450f8a12143a288ce6b0a224042735d1e523d214648334657a26a4764883865723a92da6735909e8a1f143c5b450e382e64eea858c2eb05aa42c22afc55f00693a9e189940f12092846508822d061d32167538c84a1bf2abc08f8b2a9b7314046dc91e2a1bb1ae47839218a1370c3c18a823110dd2456a07891498eb0cac63a4fc386520c9c5764ac9864e2b2274ace95213611fc7e14a9d86360c9c54e471d87961c72859c10f033142862af8ace86af1abc1ab509b9d2a461a4dfc9bf20ba433416b91509f67113c4b84e438cfe15225c6c211156109e604482788a372e3428d92f10bbd36c608684dc990b3ecc8ed8e42974f2e9c2ab856d15a12e9e6428abc973b1ba498c4a8da72e2a2c1938b9c8c0b36c40f64567974e159c5cf436f86de181253dca7b151a4ab453248ab86ea22aa84cc9171c8a1d6c0f65095868e0b02849c0a9015e008a832c34708a51c861cb8721071d40fe0a5891a9fd7086405980f6974f0dd41b98b0e950b2e9c2ab856d15093d2e7a5843523913f8e23981d6800700cc0014ba794fa156c5d348e591ca0e5a7eed50d15fd3f5ea0084ef1c4908062f682009f9b06bc2954dfb8b0a37ea4a2c20f12893ee630c8a08985b30b41b58b309f67476c7f14fb18802100c6b7490783e6241a7d5cf9d04fe42827c6c28104f63eca7bad17721820a047e54f4383de023c4824e039bc2380a590c36106ee2c82634d57716c609ec6344f2b89de0db2787cfc1216e09f488e4ef586b2060447883549dc744bc7eb827d219d3b5e1d289050046066408783169d9b44b47668fb104f63e6a766c27f0502427a701cdbb1ab209f47014ecb803a52ea416c0d310593b0e23991bc98ef17045a04c718f564a3a637cc6f156a31dca908c709d7302cc75bceeb1bed2bbe57485af15dd05b609d816c9d573bac94092991c293a9e23f847108f63f724b3cc5b19760fc23c1c78312cd2d3ea8a8b4e9d43153c2218dc08e8b1d141c9490d921a550a74dc5790889191e378864694c71bc45314e97a27655147f94e9588f611f47e64e8da23e3f0c13e90b89d170e8c0cc47a38f4654345a34b6d8b562db2744ce89086a10a48c44e899e7a109c7a14cc1a96e3302235c0391d5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4046863955d23153d6686782e5239d2ade55b89fb9eb240444fd9002a0230b8416f9012956f2adc80890c705da4002745c7871d1551a62bc83fb24fd285e50b84c70921519612581490345489e9139178a8c7189c222545f8b7e16b45b554599b6a0d627acc2e305ba0b948314f1b9e363d6297fd2ff049d515e1278258a7274e4ca7e54558f9e414aa20c24d062950ee83b84731f1550361268258a80f10fca2d8258a01b429415f48fb91f655fca03900ca37f10042a2514fa81a3d2a865d14f237e0b648655429a51a4bf4151541783fa1e7c40e540d886210cc7a75405a0be433c17791ce87fb0ff434784ae9f6703c452849078c12241c7d953ff874a0c0429250cda7ce51fa388c7111fb523ee82e88fb21994fb640e84b10d1e103a089c6b902264fb29fdd5372111425684a94ed1bd14fb64b193e98be620729ebced503952d7644e843503490b6e5ae82daa3ef4204900850723ed4e6ea6e817f273521be437888ca1ff4ef4259939ea1b71bb431650d99ffa28fa86ac51921fd04fe86a813f21b6186486c4db18a6a14cc6d853d186020d1c0f653cd92c612d28d5d05505de46d26ddcdbb23554f2e1d182be830f061c2d3445b8046258c22d5253943e288a20bc417022104ce0998b4e91c7238c92953bf8b9e51721dbc3b70f812cce589933b1665291652290c8a3df47bc21384291eed4e969d281d09ebb3d7416c8f32a7770fec51f48638af2218c19b529f866e49fc4be527b903a28fa909c86f05724a7c9664979a33211344bc5211a4ca146a16ac2d5239642141699168a07b4fd493d927e85b7484c262921085ab0b5417682db22a10b5681e82d520b94eb62ef8604820304044e75069825a41a20dfc1bf087d4e960978105039d324e9319198990332042628c92a74719ac36b539f9e2a4984a2d51ed8af225f48f683369c3734bc2bc44199c3610629cdd2cf29ba18244034e6b8a6213ba352c6a5060639aa524c53125f928fe5248a3ea5470ccc4be50ff8a2a4152848d0630a2e46d24bec97d0af13d5e0f881e90391021e04394ba911b332c0978905020e0c5a212c4251ead0d4617f830106a222340cc4141a54643fc868909121923c2ca5487a1028143fe68d90d521fd47be7ae843523dd287e25e84d1143d325e65684bd192d49d652686c31495487e253843ea3d347a40f6496381be258a02cc0590969191e2f98646a4272d74644d213191143fe90f9275101e46cc87f951d1e8d4e5e15c92e8a5ef1e24afa42c7a14a0b1a951cf9324ea3f4a7f3c78725ed27ae25e89ea9d975614a2c4647880a191a216c4eb25923b2c93b442b847a359c216842b1a7d3d6e74585489b7711f42378fe68c2f185c6dd4425886610942188f5aa4c706e40d68198a3fb3a144749260a3f7406c33695792a52253a8f6c8e927e947a61008694a3c3018c0114fed811e19fa7f3cfed1fcd477639a8776a29b43248a682d923691ade9d586db0d6e4f9a62ec5b70b5631721a8c19906a2199a895cb5f13da13045aa50e9920a0c5a873c2c10db1435e39b9440a1ab04fc310861d23dd3db6869955d2369177e3c885de9eab3d5487490d499cf47f47b644f999ce13e286ad0d521b53db68f084ff23dd3d5687890e721ad3c6e7b68f5509fe3d726cdd2631965339e78d8ce70a2a366a673cf1b225647a2637cc6f19ce4c3c95191de9e0f1e1c8ee46b5a4c22e621a9cf69144a0d4a27cd47d09f247b427b91fa86a70d541a986b51e0d381e703905ea72b05fc2d052ef8e72156291ed0a511e147763c787970c09295652a84d119dd23a64748a24a0fb125c253880c91d33da490c4751a0fa1d4227ec2d111d20bac27e915ca1d3145427e90e8a16313aca3a8034828304fc0a0507da16243c4168916aa0d741ac83e82d528a941f68b482d121dd41ae8e5915105b24332745c78f0f2e1e6c302478b8cc61e2a5bfce8b0585240e36a8a4d1496335c5bf92550d86240c83181971fb53f7e64e84d11455366e27f91dc9b23161430a4bdba19e400c0cb8f9296ff293491e838113e52a465ed832b15212a2e545831d06562dfa5dccbb9065629fa336d3cd25de41f4281906a81a319b41a780d1058d169e39d85a6985336446cd8fdf1fc92c865908c2916594e4e9c982e7059e40da9c9d063059a455a01bc037005a3bc2191cbff18960c8c645538f8b760fc26f2c0131bc94e0e0838452a57318a412c4097812e4ae2576caed06522ad29c0c0131c1d2fce29b930681333f4423e918a812f026404b44e38a66138a594cb29171d2a7654e8aaf063a2fca9bfc3fd080a15da9bcc37927c14dc633784968e9f1eac3a793f0897f415441c90608297278425f8b0280c7052c031536b8a62541a6c3c21527e12b269b5832915912a2e53c831f1515018e07180629b03361c8228d8120a54daea2f8c54a6d320740fb830e9e8707dc7a15367810e06629b2d44304b14d660209500a06b0b5417690349387361c821420b842a082c4e15351805a00e47844aa586362a92660ccc10ac6158456b444f9e8a0bbc7774035889e13aa017c035005d4d268c2955d21814cfe8b7955d216d4c0e00c9302a6730b1436c45418a82364a204d3bd08114a7685282c2a3474a748d14a8195022a226d8cdb103314c9e0e080bc991f21bc18a44099dda1024647864106294c6e4128ecca617) (ReplayFast.packedGroup 6 0x25fc136833705fa0aac12283170af2332c5318e7108910bf652f82aa84db17449158fe7287e48541558de327aa1adc1368f6304b1037604580dd025906b612a91e70555037606e808b026606b401d81a9091a02b40da82fd060b25fc19b83a5120a1a942bc9501283a1bd418292a28d4b0cdc122950112f90bf61d08579025e507400c81fb13864e4448141b9abd615e20d6c08b05fa06b46658b26835b0bf406e9117011604cc3e08337035a125c95e808d0cde05f41228579254656b41a79525116106b66f0943f0a9e06b40dc85cd0af2332c96b814d089220949fa86a524c60a5c1a78dca85fb445c0458133130a15e417e8a1f245248ac24b892b101a4b5c1fd95d90969287e04582fd130a15e41d08d11087e498c20189c387f6240a17ec133011603744c28579222e153c3e08337074a0bf424b843f07f6507c2318cb3280209543c8938325450bf619b86f5029a445ca1f813308da104c0d681b90b9a4b5c352953905fa270c4db8a4d24ea0dfc38891b521a6558c7a849c3949a49d46ec8f6d06ea287a4c2cccb011525c61b8836506fe30d2481c2a501cd037604580dd02590da62e085b119f90376099808b287e485488b86db282a037422681071a620a9487b938b26a90376083812d0af204bc0d681b90b9a51cc0a6819928d253ba045c1330116123c0528439090a0da497b80dd0db240f419b83a10f7a17742ac4369811615e40528627222e508c0ec8e7d06d2037419786d911030b0c95082c086d31f0406e8337074a4cca06ec0a5156d022e099897f011603741b488810ce64bdc3de87770e6a15e412a8a62910315e488b808b01ba043e19783a104ae0a941de86d924ca0b0c160929d003a00640878147104a039c1ac878f2a710da62bc8133011603741d0897f06d219c433987690ebe1814291c2a52a910da61978369222e175c1978257054a1b64233c73f05810da60998495074217447ab821b222e4a7412b86d8857718a454340dd92fe04cc04580dd0af22adc314803d04a24ca40a5c3a10ce24bdc3de93ac81bb2adc3149235002615e4099849501160e844bf82a504a210fc77683fb080214c406e82bb058618549c98671149a0e041bf814a8577445c39994750ed2375206ec59929920afc9c98a4d06d20dfc5c38a8b16f5022e2bc898513860cdc18c854f026625fc155825704aa56b46df82ad0116123421f8a4b080214c43d8851b1442335c10b83b311562124526883d296a19c4339861512e20aec909852317121ac46d280b5289249ac92a811f1559022e2bc82ab1b7e04ccad6814d12fe0744023821f08ce146c9fa84030802125c481866301ba022c3398880930b270c2bc8133092a16a418c854f08260aac12b82552b5a10fc09f8a4b0a62288480d866d2af230a4362894f0c7247141408984938715e48e782ab28e656b454d8ab70c5200f40e889c313ca468a4e1d03b16720dc44e1912a96731f3c59c94c520a5473e2d485790a9e0aacad694731536288421f853116f5468e8219179032e3f024f2c9e506fa0dcc50f8b9a93cb40ec1b890e109a22792870d0e1173540f681e85788207040c2a64b85a44a462a590cb211709437625982aa9e873d0c189503b9616388e26889e09a47348c8d94d5f8cca06149a54d4d81a207b2622cc45098e13145034947a8520aaa3c5c537087d05263c58d4d128d04ce09981490259340e332934b010a4a740c2420b8422082a20bc2c30582043c96041338cf604cc3de83a1029250b46b5897f1a0618a491a80a50cf252e439a80130cc614943bb841704ae1bdc4bf8629259607942ea84450a66169a681c1331ad619ec36c8ab7065e0b0c160801d021e4b04593c66528ed105e19792cb03ca079c1288d02826704cc3148679246a004ca5c81491ad62c9c12b8629246a004ca5c8d6b0cf60944155841726164d3c1624b2795360cdc16194fd0e822c9c9188d7b0d8a515220bc245061e07dc9854133882e04ca698c25919f3091415544178c4e492c00986790cc652e46b586d911d20b0c67c88fb24c2105a67cc97f08724362233c3a511d213bc86e82951c4504ce0a486d9156e488c19b8ab70db20bfc6b5867b043e119c099866519f2357c1624cf9874a34c2099c6d91ad619ec474851b19f20b14918810f0266501267cc67b25ee4b040f8931688cf0c0417f83a50baa1da425093ff19f223a47b482c50cce007408785d90956119a698c739069a4f140cc4cf9874a0a8481d866685430a84042478b8f164d9c4a34149829233e401d948d025d33e60a494430db20524a468d6b0cf60b0c162935f2972189c22285791a622ff49c2853119f134c6a348a3e8d4b0e9490a906b0af24a8c6df86f5029a0c16a9c86a4829319ec0a4821b1a620c127c6cf8d1dc50c1633d821b060a48a497b81cf0f1649ea182d46f2a2211142bc93bb087d0526155946f0cf6468c12a814924524c2c3138a3f239e11120a4c337074e54443b4875f0292498c14e8dcb087d052619b83a705fe0524182814d12fa12849458440a3470aaca37943f1ad6468ca39947d8db64852a39c2451dd9468e5cc8579234551be7ab946f0c5219ec12b825129924c2c155546f9eae35aca378ab7066e0e8410d85990cce1b62a37cab7065e0e9433d81d105560954a37829709420c0436c546fa3ce28fa8e7d5ad0af1)) (q (ReplayFast.packedGroup 6 0xb3c7984f37847617b42928f1a9e6718a433c4f1b8ed61d846a2829b23d13c46006873523c50d36044834d1e22199a78bce8b0a9938568528e1497bb2f745d04ed7a9423b5a74ec7b11d393c4e5a284c516793c1672d8aff1d970dcc5c84e5b86e20df45954e4b9c963cdc2138f329c9710d4214915a992b2094472496192c21ec464a4e3b9abe39f270ad29d28ea23c26d6c2a9072d36a62cf87611c952e065c0836715f9363676d8d571fa533467918d57224d324e94c8c2e98df1e3c3c2927c9887469482881971f9d2ebead192d321d90e46a00839095df1824a2b49cd9e2a09624b0cc4d29e62cfa448d2bb1eed1cce8b3920105b243aa388c67b285a4772291c627297113f65d784c5216512fe7bb8eff05de3c5a034d45f00d10d2e10b89cc853b190420841bd99a2258205dc0bd037a02ea0d9c41303661be419a8445087e15cc38787150696095c09f825528420aac25f8d450eea0a7414b928b0d26012400c805f1cee28fc236810f0a36224427784ed1fae0e3494181a51cf236b46e98839024603c431c8f7a897f06cc222870f0e2e0d2c12b94210a4a095438a857306660cd421f897f097e4bdc3bb87330e72435cacb82c1147e11b43398c43021d12fe19a82ab284209543af84a11b520a5c94586930032017c6498f13147e11b424a84be869706cc2228573087e0cd488b867b105213f41c78397074605f412a82ab251a148c1a58411002e006402f92c9250644221a5d1e70d264f641a54523891236342598e1489fb06cc21f84450ae61c3c38b8523105219ec88b871506660cd412a9421055638ec57784fd0db6484227ec6d9283e3d5473b841109664c8c2468751108613f428a871114a12bbe15594210cf6445c18c8aef0586007408782a323cd2bbe3a886d9022e043c9918c6f15dd38ee94684890966104400c805f19260b0c36c4523905218a491a8677284638dc007866303fa50da0d9c44503661b543ad87650c4a25fc2bc86d72742183435486ad0a460cdc1818dbf10763772291c1b30c4a15e436b860d0daa0e842918a6e885b10b476541b3888a06cc0458775087e3c141559421066e15e437a814d2b5a14c46a2810f053a146c09681ab1cb506ce22291171e0a1f04045838f072e0954155843f074615e419b897d0dea0534ad68531068e043c0f6829d1c7606cc0db851a91fb23f47bd82ef1f4d0f5630d83d495f7224457d851a9cbf3e041778fe490c741ac36d88fa9087210c8a6430390c615e419b83030a99339e1fd8ffc99c3494c2688e5e8407080c0e5950e98871be453984a10c621d447aa8f1b19ce13f441c914c977f2efc5f48c43266a338279ac38f21cd273610a89cc91e34f2c4784d918a4a3642789d0d7259213b48f185cb1ad504a60d581289e0b0ed40454bf38cc22fcc29246f38de6120a771ce25060249a2738c00f003228826ecc3c3078a474a550caa11565375652686c1021d372e29291e89b7b3dcc79a82d91e2536967fb8fbd05b23e6a61ecc3d25fd245e1e589170905356e8bc90c305a245226a6c201049d352621c84b0820704bca0e81029a6304b428d49c39386043a67ed2271eb20b8416e90f099af3174543921507460e72640d061200640a47788f7f0c3a1f225edcc8117b6065c16b8fba9903433c16b915294c72adc2269214925b298c4964bc586562f1262ed3d5156d143e2a7850e985f564c6404aad8f0a2ab22a9c32d0aa525c64b88b8e81c7038c9bb46f18de246fa433c38526a919a63d6886689cf051c27342a18cd20a822c7c2310b1d2f561178d5a96e30e8c6a444e98c0213a24fcc42913f12db61168bd4967308c4617491f8c4a247a556c79120c9220e3cd888282db0c840b64a4398ba36f2437cb6d24e512fe500810f1f3212fa17dcb391fb50a8e9688d4c81172dc4052808a8297124c222410f85f61344521408b82662dc41f084930c4e2ab4045897f05460e845918255077a21bc09688fb1732052c88b810e90df48a424f81d08abb4d2c2ee8e7c854704cc5b883e1155a2c8c12a8337026625fc313849307c227ac15582a3025a022c61a86650aba21ba61ad1fd10df2e6447d42a3a4520744151866510dd2e1e510845a96e3022c2224b6ba73618049674b39a26609f4869436986d22dc42d78b6a964f53d44f54b23956e540490a4b1d956e48e490a4aad811604cc545c48f08892a1ea3e8ab694c70cb4ab74a2187fe4f32500ca011bb1287e24b8439095d283e7c68fab1dc527ce0f781f71fd90d861b08b2293d74bdca1149c3930a171c526498593e613444f589f2929f53542dd85ab26b524ae7c38ff90a0e3fba48cc66512bd240e7828f0a91b7283c268892e8d4b0e8497b85dd0f7a114a2efc919039d12fe4a7866d238a406c31c82ef0d8a12fc778436584920a8a06ed2311f322e3a045c133011650fc06e848f092610e49e989370af204b49158107020a15349fa81cf0f1e1e5c3cd821b1a76485206ec08b01ba04b2182c37d1af60d9458e42fd9bc609b60fb8a5e81bb04cc06e867312fe174417e808b04da06d409980ad035200ec18280dd026609b404581b5015a00ec2e892f7287e177c2f395b88bbf4d7c90a82ab27aa236c0708a5e84db25fc06e81330ce6174413682fd8f7a53243bb82550bbe15e2136c0dd0266174491592291fce4bdc33986710116) (q (ReplayFast.packedGroup 6 0x200c41381df027204dc6f98227051d0bfe78c8336829f095c05f82a900060d7477583190eea56a4101952b0756213442887f71062200c0a784c31e26449c04e863b204a05f62f08df2829f54ac0be814f1e2505f61ae8b5d1aba0ab490581d502fa10cc21884be83ab132c5a8417d89962b540bcc11f1be632dc178843504fa40c20a7cabd0d96320a037c54f03a9000e05f82a904ae01bc48985670cf605f4001844511f6123c2f09404800702fc12b82a904aa0a9c03789130ace19ec0be841308da3bac904831901d2153c0a7813f03460f6442f87e10fd205e400187cf051216a47a942898346501424b85170cde26dc84682fb1b1a0f9c17780cd1e15000e0748a7b0e9a557408f80031f2505f612b806f017e19ec23682a91226159c12a8eeb241203a40be88fb229e0a2409f81a307b2217c3f0817910aa3c2c1778f508513003424787310c4e501486987a283ab1594542833324ca3b220bec46d1226159c7759209063203a42a7814f027e55dc0d183d910be1f840bc90df25360fc42d4937d0f4505e67bf90191de2013cae1414fa22e1b6424786271fba19dc4f581d91e6a4ffc69787c081af132c585406f817e0a9c12a82a91dd6550c12b92090e4207a406a80d70666053c414882500de111421f85731d5501be39080db03d2046c444893102f244d40378f2b19e505e6074870f0aee14842a692652685053e1cb8eb7022b123c33d40d7872e3adcaa1872101b607a41c78eeb066e37b4405867b12d20edc06b8727091e011a06bc2b7022a3a1485840bf84ae02fc10c80d704aa0a9c079814f02f205f436c4179801a03cc05480af01660864482852b0a76099c0bc8fe71ad6534a0a7c0f3054e095415480bf01ae1d1c05480af0166086412b80e906ba071c1c48fcd2856075437c83330f764034144813f16ba069444e8e7905fe1114688843f0e1e053c0868bfd0a3611a4469947b10ae216c42c804f10fa231445d88f727f6443c87c89b322210bfe37c80e92a560d442a182ff09bd0d460d28e79005a227409f8419117e4d0c4a288f285ff14e42bb4289815e02cca2941d5866e241417f82f903aa3ab412e828912a1064eabb8c69171d05f68068b7f02fa1cf47dd835881af527405fc25701ae064c05f83330f7603cc07a8351296a48f436c435181ea03cc36c8d6b16fd02fe0c9800d04ae0aa412a80f301ea0cdc36c90e7214a0bfc180852b00fa02fc05880231f0230d42bc84030afd02fe36c833705fe01f40b88091017e00fc1a88425088a23ec789952b0e2e261c74e81a308f64dba1a8c33705fe01f405f803f06a206242bc84550e2e10fc1fd8c5906e213f238bd52b06e60dc46ae8f1288ab17545a7940487cf43d4668913086a335ac33341a3a35643220c9c0d704ae0d4415483330f760e3412a82a701e603d40d18231068a42945bf852b11e21cbc6b580ab0162124c487867f0012064a0d1c0f501e60f9c26f86e90346124c22a41a3871a068c01f8455884a111401787ec87cf0e3439c87bb0a9e1c3c69792b11ec23954712807f07ce11b405884930eea19c433984550ae610fc3ce85850d76146c30a8955131a21047a944558df203a42bb8b5d15f624948f043e7871a1ce469792b11caa01fc7128f610e1e1eec18c80e9299e068c234803f027e1dd4ac7951707ce104c2b984551cce146c4b381a51cf251ec237804f22190f9ea67854f1fde14c4733851b16ba313a1a8c0d704ae0aa412a82a701e603d41c683370e7242ac742876b2716401c712879728ba078c4be83511c3e124c6bd89b486a30e340d1803f088a2bcc3f641a39c1602fc0408e5481af0aa489980f301ea035c199911716fd035e8998dad01ae03cc07a90a50cf602ac11880b100460954153856701220cdc88b849509260d443338b27084a11148348d4100c60f9a06bcdad226608c433d80ab0162035c19987170e1e095415380f301ea0a8c5bf90a5201a385439e802300c60d640f781a30aed035e33d80b1015644cc118809106320cdc91182ff060214ac07980f502e23b5c06b857b00c64a6c4b0513384ae36b436c512b84aa25f263cc4c518f1449e2628ba8a22716fc58551098166244a7eec8291cfa3dda06bc5790806035a489c219122535762618d5c8e9b440c7a7874d21a13ca63b587610ce218125c8cfdd172135de4148627100239f47274b919be22e4231ed13f086a3ca2060c63d018135762658bb6829f017c0a74351a22e1f041a84afb827e06946ae8e7915f6374c0248d7695f72bec20c50e785fe0d340cc407380e6389286bc6e909bd434e3ab8829100d035e33f80d69af715e46cb836c970335ec1828b80a19f00a47dc50b38af254942bf45358a6a364a31dc4c5158d18de31b863b2225266e4cd84108bb312842ea85330bb13c6678f871911e2006478c4def9bde193a832cb891e1d31e61f88b9a98cb31e425e8c64a07b12dc6694ddb8bda350c3a68dda9fdf1614207476d9d0a4ff420843b78eda0eda7f6c04f1e753f968c391b1059245625b9cb7324d93f3e2dd85b9161d3ef603082589f7722d4680860d16fd3b2e72d8eca9f571d6c3b293069f3708b403080229f1b0a9ca034f8181ae3b5a7bdc62b2bb5399e4208e67169d3dde006945898fb31ac25e8c7c98c7318c25e8c729e6f1dac79b4f598c5252e27abcf511e76) (ReplayFast.packedGroup 6 0x344d384de80eb02fc03289130552000c037950f08da0034153825504ae0c64074807508261b6447d86710ce6024c2d485cb091e1d7c3b483f1144a10fc2c287cf07da18541ce883b0af20ccc06290e10f6a17a4453888f16660df404d40c583463bc480195632031024e33986d9082611b44898eeb241203a47f392f7018a024c5128439027e125c28d866f258248c40d18c8107b2500c42f87e90511026e8fd8b968127238c94f4075800601bc05f806512260aa412b83190db223ec2bf833324ca01d42d4848f07e21f3c04990e109963b2c5954093aaee068c831905b0a06313a03ac7bb25ee4bbc8f1406f817e01944898003054e095c03a854f00de111436c85e10126026c2ea80cb06661cbc23340cb99821314729409b8a46283a037c9130552153ca87954306321b6438b952b0bc2453c03783ab1e262144401809b174e435c4c3409ba04a18ea03ac0bf00ca244c00182a705523bac12b831900ea35ac36c88fb0196026c2ea40cb8db203145a7940507e21f3c84482eb201d031639b85a50b4619bc474409b81360ccc233409b8ed20cdc2bc830127fe128433c883b2a4d01d605f80651226000c15382a91dd6095c18c952b07e216a45a787370b4a168c8f1866f0afe23a48354065800602fc0a780650ba23ada032c0650a9e02fc154814f04aa000c7758075088a110c1ef854f071a1ce43b586710b0a026c199872f1e3e29cc5ea80211ae5026e2a7833726f62e62049c54f1242435c4b9407580ca000c05f82a9071a053c12a8eeb0a9e1ce43b586710ce601d41188e45066e3704579858526f501d62a7835b045e391419b8e8515e5019600180bf0552053c12b82551dd60194209809300ea2cdc25e8b2f1a122cd43ba8b310f9e16ac84390892042403c77e94c5118101d60498257017e0aa412a806500060e34153950f029e0d747758319075621444548df10ed619cc062809b29ee1ee41ae83191be2543c1d58849104e2144454884d0fee104c90480e900ea21d40b5898103be04e409b813b00d61f5c0678cd529aa12f4065409b9342026a065cb1916ca2d5c0658e84819f2d7c49a8b1112721a14075828e80eb0d7418c8df10756212c411884d0fee2124209920901d2048c9278935162224e425e868516aa01d40d2816d265e2c5c5ad80cb86824f42062c92914ca2c1404d8cd51611024e0328413000602fc154838d029e095c12a82a706ba3bac904831901d2024c3ba87cf018a421c8449021201e3bf47dc88c12a121a82062c5bb131a3edc04dc6730ce21dd43ab80c51fae1214aa48f288127095c05f82a904aa01942098003054e543c0a7835d1dd6482418c80e90756213442887f71062200c6f887b925e616c4049809b15d62ba425e8d0915b5026e2d4835d0632047c65b8df30ae204e409d806b0fae48dc1a887e3018a1fb49518c1c81272eec6848bc080cb053c12b80bf0552000c04980651656132c59b4065817e0c6412b82a90006053c049835d1dd62cfc684950f07562144454806514d62d0c66a8b4080eb1ee408c8179104e0e640a880cb0fa2026c1478075009e089a065c0cf01964a5a0bcc287262a097c1778fa71dce013c94b406584ae02fc15480032a1e0d7418c83ab109a20c40a780930f7237c406b838d2a862d7426582ad241624f44a08a75040610d403282ff05e10196904806502f1080e53a823106ba0c641d5884d0fee19cc3b5873902da4cbc58d8b670666387c15c93d11b2252f2032c119097e019410190a300ee089e9fc80cc840709f4177914282f34c541778ffb086a3b9a049c31905520a9c3ba835d04aa3bac1018093189a34240bc8aaf18a6437c113417996ba132c9058c7b157216c408f863d201e09f47c340939dd60d743ba82032a1e482407483ab1be21ee442688510b621fdc418880302f2024c55f8d091589024e1ae811f0ae21bec6f98139026e04ec049806b0fae1f4c91b8351018a26744cf87c686a30d744728351055a52a480a82f082f30d746f885b12a1e0eac5ae84cb055a482c0bc8abf1a122bd21a8ce9305ff40c413e8f8882f32144401884d10621fdc0bc40d781ae2bfa113cfad2a11080e1018ba31a122e42101c4cb09762e6c5de8df11a12196a0a7c257017e0aa412a82a700063bac18c814f0ed635acad482030a9e11142218627297219e4472860f0cc64ffc95682fe84073bac3ba82032b5250b46b5835d2412089c1a884c5096e0fd449f8b3716b237c43dc95150722189c23043f5813a16fc7c38ff905de3e721c8c47f08f6397c98a4351871a3baca168d6b06ba550c1a88933165a2d446f884bd16920e442228627076f19e433192ac872324cc5a78391018a3f5c23092430c4e42ca1a8d20906ba104c101822706a20edc62f8ab10f6a047c76285bb18b50ede06d835d241203a41d592f50f722b3c4288803109a1fdc24c841306ba047c37d85711be6260409c813b00d61f5c3f09249246e217c1fa8897076e407ca549082876f212c411884d10620d741db825b0fc619bc1428d490f950ede1ae88e5055a0bc411a81d7205610e4816435181d229c462c811f0f7225d443981db027204dca79806b01261f5c3e98351097a26b44d887c686a326a44d287c2844f089c262911318f1089e0748b011726254c53f8b75176e0eac3db8685109a214442485710fee)))) (q (q (ReplayFast.packedGroup 6 0x17be074800121f245b431c8053216a187471e8f390056013c03587e11186193c6bc86f900ca452a134c47d01e239d2000d16d00020a4c88d828b00a642d430e8f3904aa452c15282a7048a1a2c7df865b04fa26e44078811103e22ec13485ef086a193c37c8636800300048208053216a0954171914a80031a2c7df8053216a000413e911b0c77332c7b14611870a1a1a000cf3904aa452c3458fbf0c22014c85a916d1a3e204c42e87df1dee0002308c68b0c763efa000d15f10563c54308841322d2058c000461180a642d48b6861d10563c5420984390c211a2e029868b04aa4852350c6eb1c4d1a2e12a914b00a642d434082e320811a060e08e3d25cd196e03c807722c21aac88d405380a6510c7df4053a2da3ce41288257229602948ae943f2082056c30d90f9009e014a31ec4950eea19ea08ac775022918ee0788f388c6f03c44eb46119da24572307c6051fdd16960f6857526ea074a2b2d3930a9740d4a8190528a8f153caf68b988a872a441948327152d14ee5768fc318e914a696b854889bf4f5c0e844d7947228ec4e88945143912fe155829904b112de11582ab04a22982234c5350331119e006903f2455118e3cb879f1c564bda204c40927e91186018945113711156155844b866a5322219c5cf0e6e1ef41c5877688073b3420144318a96151c3c3878f0b4a137220cce9f0e0a1c0c879430ba59213e20c4c1891c4a354c0cc42c786160b1a201c1d100ea035a1fad26528024eca1f3d17322ea45e4513916e879305d497543ad847617b4116924486a30abc70e40d79616035c711431782760c7448040d781ae2c145858351062e12f45808b03075a036c2d58abb16110d465328b0b09a2278458580d7097a0c5c5818b0101b60aa457e83c9161a15bc196805507e22c1c1fd955106a10f2658584bd16060aa457e868b0d1e1e7c4948b050ac60f2418c802107e224447e743c995fa24a46d58b0f0ace4f821d6c31716020eb422b8b0916161ed426889e12bba39cc53283ed160e08442ad85e90a52135c58243ad83c640ea1ccc44b2b550e4622b8497273a0ff41ef873a86a32c242d58b04862f131458542ff87e2314a179c66327e50a3e9408020851315bc1088cb502d1089e0e181f48407428464141df842e2e320d1c7bb134e19c438e41938dd227020bcd22f230e466c27b919e82db53d49d1416bab9a414a0a8c39b018e1fba0a7c085103903ae2e881d081bb123c4f54059a8b6016412740cf975213444fe40cb8c6e53e48f840939ed6009477240879db6240c14088328043021c236806506660aa400180e9287e00841538093031a02cc7f5822101aa544424485cd0ba2209488b86b71fc24b5c0c980dd027e210c865921d1da201e401988148043000c043806506660aa408b831906ba032c33887610ce61dac3ba82a7012602cc9a081ab1fd64f9406a8021116204240978015134e39146a2854f1b8a2ed44448c4d157e085c1d5884d0fee21d409d8c0080434b0c9a593ab0ed61d849a086730ce20d7408b893700862ff40978021134e39146a286bb1b22040c2a78681019e31940a0814f17b22fec97180eb1861053e25e87b518562fdc7518c6682832e5425e8b9a81d70abc12e9118819f37c43dc8d05109a20dc06784bd01d616ac6248cf529c2308a075caeb1302338a067cd05109220f442688370f7237c406785ab18823364a708c16819f2efc4c08ada8197445c1cb838f0db602cc9a081c503560a9c7f58d77092e0354231866f1c49021e0328003010e032c77582a70cf650b4075812d04324e1c0e7958f0ebe34bc06740cb8006032ca36408786660aa496a95431dd60a9c33d8d6b0db604e410c9387079203dcac780871a8a4944a73843f192504e63438c9481d754443138f10819f111464940cb843203cc0fd84a2817f01ac96294a680df1ec4037406580ca11b400180bf055209541538257066e0bd406580932682088466585a92a22174441280eb088a109469c8bad019d03ae04980cb00ca08842e680030ba2445c96b82a9017e1f041538ccb104a54442d49341066e0bd412b825508da0c642a792a30afe47b42bc830127fe104c41d81ed0e4a033c0758f99026f0dc463140eb97762a045e983f1173e08443a740cf81d2033c07582fb0d8a3d4c63e40eb97a63db2067c13f07ce033c0a089b701d6423208cc2fb0dfe4232075cd8d04fa3c2c73690c8819f0f9c54781d71489032e154833700060a9c12a80bf00ca0d740968ccb1cee4c349a081ab2a86032c06781070b1e2ab402188b1088a39ac21f40cf9d0a1db443040cb825a3facaa18ccb104a4d0419b81170632398c24b880d0cc64ed418b82ad020e366c9db84ef26be20a434a94eb1dc622240de87a5248e153c1798831105e213447588d7075a31543088c56818b02cc97340bf80ca02cc973800280cb019400195431dd60aa412a82a7066e19ec6b5809304324e1c1e480f701aa021c412938526be1134742876d1d42539c21f888917ba15f474c4093825a000a032c093001a000c01d946d129a02a415480650a55026e6ae91271741024e96a800280eb01d47c291d880eb41747ea8197238d01be3da8bce80cb241419b400384ae02fcaa182a904aa000c032806f00ea153c0498337013611145cc83df0db24b74930891923f9026e2a78d390127) (ReplayFast.packedGroup 6 0x75c811903305261f8a163c05320da18f48448241091a41dc163931f068640cc3258a2520fd0b1e029906d2b724864819864b20fd090633d8d6b291a52b405e418180a641b4236847d08de11ec33d8f8b20ee42249df80bc827355f49de4007a0263c04050905300a641b43ca862301d204e40c08cff2ac63a446e98857156e408c0b1832b000e014443e908520e2571478a907f2116090429088391f1617c431e851b09c10606050805320da11b423d867b21121dd455b4139a026028402982a9054e096421f8fbd0c8a09047c580f301ea04e47f580ab01623e6c5b68ab703020e3209cd01304823e2c1fc80f501e60a9c15490530cf604e455b84910ed638ca09cc05320da369c237847b20ee422475e808328ba129c3ba85950ed2165c163921481433c043cf908a80a73c04029805720ed014e84580a52026014c68f88130fce512c7c584470141014e84580a5202604e4a258f8b04fa0a0481990630cca0a4c9b1805280db01e401380f100da38a23cfc25704aa04e4809474b9ba600143a54795884e422a120d08b048210d47804241848209f4140903320c6095414990530fc61e32120c61d1372204c3f3885d1da241b402b80a1812241dca1d80a101e23c020b5c28b01d2000a09cd023027205ac836944b0481132621a861d0056013c3ec84c9298109060b5906d00ae50ea09cc02b086a408c31c8233009e1e547c580f12ac21f64035903305021f5c3329063246e0904145936302711e56811816b289641b20b5c4350c72013c2f28269048609047c582f505161e54aae95411072414c37c833702d64e2c13d90328f2b013c31c85e504820a2c1348f8b086a187423d9089271618f4819906304f652543ec84c9902213247f445e5809e18740158435103648dc3ef885d117201ac45084c90bc91e3616580008ee70144a3094248eaf03c4736474f840201623a6c6ed1b411cf60f881e903951cbea05896c8e4f0e341ca83a11a891c769368b391dd901b6926924900a2126c03683f68e2f4bf418844318046002433f8bb30861140e2818b85234d140e38b919b0a06461a38bd22509fe460a30bd17922ea45bc8a287eb22e510ae5d6917c87d7215c4c1885883fb1e1c3c787970b4907ce0f9930d03e6512c11e81fd07d610ac30b85031b8e39bc048944b08561f540fe82eb0c2f08f404887d50c4639fc6fc94211c2e03a48f7827b1bb510ae0f981c3289608f40fe85ed007610ac12b8e611da6350c970954108de3ad2215cdf907d607cc0e1944b047a07f42f683a5074200ec28182572832508497080e91b8e394469b8ea91c1a24bc02784bd13f10fae0f98091289610ac3ea83eb289608f430f81c303fa0e8c1d082572832508407486171a7e34a4a478d2487d7512c11e81fd0bda095c7308ed307d6350a215c0912896098c0fe842b00020b4473f442b8122512c13182d905d638720f9c0912896098c11e81fd03e6095ca1080e908563b3c71a82cf1cb110ae2f6842b0e2e350c769847b2a811c5e30f85150c2e0b3c6904617a8ce17b2215c5ed1cc2349472e85151aad07cea25809104c607cc0fe944b0122098c3ca878d0eee0e8c1d089710c2d07f6a1e81fc86a3512c0d941fd9d8250d41a881fd025a50847f5923b08890d462f6823b06a2359ca1a825886a33dec2a7842b074a48b40f98f7b047a1c5c1d183a50742300c61c923106a107ce6fc81f30742070447247178a1213dc01d8d0b283a3aea150c4af054212c2094c29304b1041608281288e1f1ef434c4705a2f63cec6a58fed21f51c0e7a282d91e5d1bfe691916e8df729c462c832d19711a6610e83c0806300c413e946a8d174a2484c40578cc6015a130c261115d0b1e0cc8359058e07b2342c56325f2213a0f0c68503c11a063b98e268cb70db464f46118f7e0cc4adb45ef892a1dbc5618d990cea197c36885e38c4a0c7c2ba45459e2a4f6c02c441da702492a1a4cf070a890c7e3308d1884a7041c1188727036e48e2113c82b1e29050e31281d928461c4c36a4053904a4d2c00082cb05ae014c155861102d504e609c82fb1fb638ec1348627108504e611d800100060b2c16b805325020084ad340538cca0d246f0808501ee086410e81390042414a001c2ab076a0962000c053216a000487c916d00063ce421a804f02863efc07895c304d21f643eb915d04fa0a0491b911b22ae52bc08a8627051615741554143a2da3ce402990b5000243e421a861d044e205c1458142844f45b479c8053216a000487c84350056013c0a1828b11ba4aac40d4143a2da3ce40a1904100a642d400084350d02455c00182ab2716096488d833504f6022c067414380a642d48b6800121f23ce421a8003022e0b8c8a586d9076a050c12987d7246e178ca5741439e7205748b48053216a000487c916d024600ac027861d05c6452c08b86d9076a000c155828b11ba206c91b88690fbe217445c88d31b864574ae3915e80af189c2428678800745b4001915f083a000487c805701d218e402990b50c3a3ce42f7802b00d6282419e87d70fc21a6491b88c32782529c0a1831f11a9000e113915d0cb6010c001422781d2000487c916d00a642d471e84271e72000c13495631f7e11ec113916a8cb745b432d84351e71000e02990b5208238f417180032295196e2f791690872567231bc87b09a5)) (q (ReplayFast.packedGroup 6 0x35fc0f98d7105b23542112c5ed047a08ec1d283a1044a09fc074849d0df20cdc12c427f80a617b411d83a70005089642785ec80a708946f0833b00a6210c3ea8d7f03e635c41758d5880a708f42f6826904fe03c423e80531bad0cee6f08d3f044a08f47528d291a2e347413d94c11026217419d81f310aa343a19dc2251a2e34a41748d1284ff02444208606844b08f46f08257284203a419d82251a52349468e827f04c60b246904225847a095ca1080e9067637841e185ed044a00b402784751cba37fc720842f176209fc12f806b04c635543eb8e1903e651e43e14475847a378412b942101d2193c2f6833b074a0e844978475098a550223ace7b1c2609fc1318d6d03e611d2327c5ed0df25064a1e9445093a11d472e449d809e00b430d8639085e37ba23ac5ed07460e9473d864f1c250cee6f086290bda0e8c1d283a1067611d473d8e131cba1274a0c943d288a193e6d18e3902b60bdc54c44758bda013c01683c3044a0e941d0861b0c7210bc6a58dd300d611b43eb87e10cf235ac46186550cc6193c45786f90d7e12747308e4d0da211d472c433b8bda0e8c1d283a11a52349468e849d2832511469082f706762de242ac61b11d9213e1348dd6908722dc0f98d7e908308cc1408e02906733fc1ec861b218920be4b184b090573a2c721481f885e3aba28cc28b11b90a364f689e313e227d447a89ee8143028414685190a0247e23d9c5110f66143c28b92008847121421040bf8846014405f40bb983214ac05d418f9e4a10d40c7481ba96657a495e48179a72100a3fdc0a903522414295478585520e32036c05100d91d362e78a248e974b1c93082c288bf007c22f44e98c1a13a22d9c7710e950f262d983c88037006c3fd46138c261d32068c78501a115060f385408fa716e43e948158cca4c121e3c3c71bb1166e3cb859a9023503c7a1480f92162232271c4e31c1d202e1d18ef49013086448d445f802e117a274c61309d11fee0078a208bbf00342ef41138462044a3a6c6090e9903463c880d08a8307dc2a047ef83e64b9a3f3c625251d1d06042874125d219da3efc45703c51f663b8876f20bd1f4e108856327e11f1e262903c8f2b23e47408e868ec724ac3b180070a023fc23b1c4ff0a323e0a369c4ff1df1087604a931481b33f647d28fd31dbe3e4c2f294ae810b0a9c042866501b2087436986731fd636b2369d38b2a8608743329363269639f46f086d3004209d4008801714221f1a10ec2a70cca09d40088de10da64dcc0108b22810b021436986652972518c3138425260a1d8c07b821d0f2a1c7c153866f1592180c44d89868ec70a9c9c54085854e021213cd5b91f5d021613c867b0cde4e2c73e8627092e199413a801104f219ec663938b010a1b4c3b1821d051e0e5c591479fa436185412682c284f309e43cf87d30f2a4d2c369873923c6199413a80171bc200443e347d38f3e1b4c13c866504ea005c6f0857f0fa652e4a168629049e019603282588fa7199413a80890cde4b7c9a58017002237849c5822f0ce6550c24b843900ca15e478b87c7144a357a3e5caef05851f1e39c876b13ee1ea69b982588f3f1b4c3ca86a1186e1b4c9c58279269617743328275010a1a1c3ca801126e61e7c9058ab68f3f550c18947958da6378401042798da609e41d280210cca09e413a87751abe02249a582b9003a004433783a5010a1e54920843f0ed21d7c332822f0b0a185433985d518224ea23cac6d30ed2329213ccde10cca09d400e80110eea357c04286d30d0e0b0c300923500422ada042c665010a0a9c9c5827904ea332cad44085854e02123b1c665260a5552042d38b04321994117867b104a37840428011002e555424f896c8e97378453786af052e357a369c2a702b2189473e86d3274238ea369c22f0c4a1eec332875b122e0f2c1008e3b04ea004400e92352a360ccc12c469585523222303ce030faa09fc6d745978c4e015c95641e18f5207822cacf9f214609fc84644e18ce61cd430244618cbe1a52163c4cb1d1d065664b84bb0996337a0c7ceff084e3bca0a7c9cf09a22b1a061c68f282e030c2fe860b0c0e426441440c3831e1a3c257840507fa030c21285fd0966078c40e8af301be1904a0b860b0c12181c0a78e831df60b1c0ca846111a23fd20cac18d29e23fd42708195032e10d47a58f6f0ec60e5a230c4e1086a3d9c793847304fa1182270cf7123e644f40788fe2858f188430e9203058e1b4a0c7c68f095e10141fe84b309c22bcc19783b5029e18242fe89bf10c6105c11b40c389660ff434781e3095e0fb4202881d09c22bcc2ca80c3031e16a42cb87b10f6a32aa2cbc2150bd2229c44784d10b2d063e34784b303c6063c15545f189a2314a0c7c4b307fa1a3c0f184af080a20742708af30c120cbc1da814f039a100c6f282c3137d030e18c80c31466273c505813d24ba08443d8839f1126222c42987fb1012228c93781690bd2286c2d4818f076a07344f34597958e49746554595945a134465144e18d1e12bc3228258858f4a3c7d5414f8d1e181c337814e8303043c2dc8a4c81430a348fb4053885e186c3a5400780a641b400386291e02094412b908b2046414caa0846d08de19e43319076800f014c83687952026188c78080a120a6001c0c08cff10ae2adc165924d00020b1c7c580f104d2) (q (ReplayFast.packedGroup 6 0x1b4e823806d209106768cb806d232102860ce80a120f6001a2c1d0bd217e160c861469186ca0aaa16bcdcd0d22001c16b80008d230b644c5429f9bba223431f829f0d1a0ae472744ffab4e0bbc813827d1ef90d96348836489c34aa400386d31df9067605091f7000e13fc83c415782ae056c0ce405380a613823fdc0530ff502ee02980ba91ab014c612406580a601920fec05303f910c6029843091a7014c959468b80a61a2a20ec0530839169602985a48c1f014c307434980a60d222f1c0530bc5031602980c48313014c0c4446780a6119a468c0531e5107d602981f4918b014c84a48c380a63fba0b6c05302d923060298dca8bb3014c2ec48bf80a63c6a1a6c053069914d60298534916f014c6c848b180a62fca151c0530545052602981489137014c681489380a636c2446c05323d1138e02984e290ff014c9c1403580a600d2068c05301a1150602985408b37014c2cd487d80a64c1a43dc0531c1d199e029866690e7014c981486f80a64292434c0531c6d2026029880890bb014c637484f80a648fa421c0531b25210602992829073014c8e4466b80a619aa41ac0531c7d204e0298db88fb3014c6a2460580a618123c1c0530f051f560298dfa8f8f014c7e6427380a609ca3d2c0531a751e7e0298de88e27014c389479b80a634ba393c05314dd1b460298a728d7f014c64c452b80a614aa2c8c0530b21046e029811a81f7014c07d400980a600222c2c0530b0915d602985748ab3014c2ac452580a6149226ec05309b9128602984a0893f014c24f445380a6114a03ec05300f910de029843687e7014c1f9469f80a621fa1edc05307b50e76029839c821b014c08641ff80a607fa0fdc05303f507b602981ec8333014c0cc468180a6365a337c4570b9a05fc24b8e63039519565158ba5012a2d02234c05308d1193e22188d08a2f21bc2d885bb0b8233b217ac51705e918ce17280068c0f181c5d4463186fa04940184607812a2d122f7c9a70e4d0a465158c9d1872326c1488be08bdb083c6ce40e780a639dc073849e8bcb0a5c71d4593840a496a13bc68704ed1456154832f0a2a284c2688c0e8a2b47ac19a8515199a13445204515842204ec37085150f6215a465f4515842214522b5c3b5006114563d786e1027615a489444818902142e09680308413082455844c986362a7a24ec327119912060c6811f25222b3a15bc013056e3a9a0a1c053028511d694393e8885f021405e43d9a8b6498497e43c388262642150d3db0cde0a821d3c4872b910bd628a800684c3033c2658a0682c3510c55b40319de211d47bf944b08ea3dfc83090550786186c21781610062095c12a90032032088c31c82f508da132423d846f0bca417c82c94af0cc60a2c56185932716001c82d902909021a7c130416180a641540169061085e186c23a8f7f1b120034821849d07b2142c42b900304b24934aae83f9074e27ec16590291ba63a443129037009a012c0288c610656058435790570bde20e4322905f0c6a18ccaea861518de416432f8881289e2ce43d2856a893b410c82a84751efe11b423d846f20be41643318ac3288627ea23ad06108ea400c24e905508fa142e12b82512086550480c449d88ea0294801447588ea08cc048849d1902015c949449d88ea12742368522893b021440a849d000e418421a84750c4e015c82c806d20ae52e473e848f25ee417c40e8a29021e10e4285905c893b418421a84750c4e08cc04885ed1902127482b806d00ae41622f6c09108fe4a4c3ec8730893b014c6378e7d0b661d942c28bd486af19940068f630c8a231c04486151b6a0d5a23ad0610c3a08cc048800d20aa10bc078826908fa374c80c8c8100920a4c7b1866508e90e9e80183d31de20e9c80c9541208600c417a43a7a00600341d38f7f04fa40a47b182930cca005c23ac01d04aa4d2c8218ab7059618943cf9036874f400c67f80e910b222ec42b924d0c4600dc1e983f9205211d43288a47291618c482b8061074e1254246905f20b2192c6ca905b09322924222840c874f0fe4814849d093236541d39058893b018420681b320860cac56a4475a05203a41d39059083313046ca43a7ab961234a2e80131ad60bcc7b4933885eb3bc42fc803710b222ec42b924d246e10bc30d8639103e52a4a57956305ea0a2c6db8695098203c47bf848d271641646ca9028806310fc1d381b308264154018841920c100c60188257200500c682a841303663bc4042902901d2558c67f901910ae217c92687e900623dfc24a848d20be41643258d9520b6126452484448833106417980208833014c6b5867b285a186c77888a110ae4934042902920b2513c6ca8581093200843b78db9289214f44cd402180a600821d3d055074e11bc82c43a780a611b433d86630cf2518c23e847b1efe417c75e875f07f6129c70d43a585ba0b2416f8ffe8747106487690c087431f1c658433b9c8e3e6a13fd35d087d07ce4a5887483d724b45508ae280a707aca25805283d74a04a10405384fe07ac0f980531a2e344ca1c82ef1a8509fe0f581f300a639a468b8d2128720b646a142638c364c4a11ecaa7044b132c54e41eb83e6014c1d283a104ae34941128a9b03d629dca0c41eb87460e943cd83a1071a2a6c1c7868103d508961d283a1287a506a0f9c053106a089413188430faa) (ReplayFast.packedGroup 6 0x304c020877100c909b618c827f0356532416483890ba20aac67c94731bc609b448a83111826535c02187710a7615e427c42c98ba25324138922b24520c547f58cf884db2ff49c29219257a0c44187879704d909c61648fe683570c64a648a1701960c64a6482a70a8614ec24885b7151a09fc1e7877507120d74a6481ab0dea02145cc8579227630cc12e84c5186106ae1c482a70432503c57b8145111a09c475b81ab0f8a004c0208465029a2e642bc8e9688cb0c4c18a869f058a183445f43cf8632532429d84910b6e2a3410c827f079e3f9c2f38d6b15ee11940e6949b0cce0c4a232c085199650fc3e280af141d0f3e006831929920a9c54684910a7609fc2e783cf0a8e136c57b891319961f140208043263615fc3d985790e9a0534a9c84651b7602147cc44db8f0e1e5c37a80350af2021476680a5287e0db21e7c1b1015e02a4482852a828b1f1c0a2909284ff0c64a648a9a83ab16745968a6d079e07545a685531695075613f81d5167909fe5a88509079e2d443d78a6d0df2084411a856f07f60aa4596832d07e256ac42684db162a4fd45a58b4f025a1b1409184e504fe001a1e7d56b14da0f3c18c8b5116a616745968fa30996213459e8235111e13dc1998b1508860fb41fd861689ef16944f483cf16a61c5401043cf96a255ac26889e90b3a2cb45368b5109ee2c541908fa309962cf4426888f02762d4c1f883cf046a179494484431ce60fb430bd33b169917962b98b4b169a140437145a589a22d4227bc4f70b3b2d44154850989a227a227bd56b09ee2cb45a98a6d16a20754789857316962d3409e832702460f3a27bcb5316a208d426881d51e2627a437592892632111439881e289df13bc776926489eb19cc33883b289c724643df8ca489bb45047fc827d21e111063ec808a882f0fbc3cd8d4d04b10fde220862b0c9d0f763c786e911850a8e26e887b0a660a8a0cdc3dd03350f9e271887b09ba201c299859c87bb17042d88a5c878f107c03642d185c618ca151c73b03d9099630f83dc846b55c467b41d183a2088e3578a3683a31dc4357870d0f760ccc1618417003a0a8a023c12d008d05b629b887c81f3153c35a40cb8ede1d943ad87710c4a0b240f68bab0196074407c86af0d460be443392c3055503e60bc82c90ee21dbc06581d12456088c11a816d01f108d63b8800d0c4a1d6c3b286ad0afe4b3c45b93a711a905b60bc875b0eca0b24153862503da2eac9a0816c81f31d6c3b282c903da1dc431285e50ede032c0e8822302f250f491580f90556086c1e080a70a922bcc76680ce84471dbc3b880cb245207443ad8765059207b43128bab1fd6088c17c86ad0d5e03e2111c2ab04360f040fd93d3036503e65fe875b0eca0b240f687710c4a17949e3876f01960744a1e9229245605e414d8693269a0a9419b8a9b1ab6419450040cb8eb61d9416481ed0c4a2eac3b8876f02f21d1c0c6848d0166124c05680b5270a4b449af80f90446032c0d994c91d4e510c54d86171712356a111c6af0d460be40e682ab04360f041978cdc81f31d6c3b282c903da18945d5848d270a02cc3b8876f0d5a504c17c81cd0556086c44240cb8eb61d9416481ed0c4a2eac05692d126be02cc06594c911ae565c51440cba88605e43ad8765059207b43128bab015a4b4405a849301661494246846d0ee2003412a90e9066e086c51484990be61a7469c857f1056109406789bf0f9a06a409787d501f20f1c065865716d2442c0168cff044608d442b9249115e1f0c1fb826522710b2635486250dae05e63b8800d0eb61dbc36686cf0f761d1c0c689210e2607b42d283ef29922e7437389a717aa57549af8881270a55cc164817905a250f453b81d082f30f9c0bc8fe48593512ca7381d082f332ec1e991bb246205e427b82c922c50f9e5218b8907ce0c6c3f5850909ea46b23f5cc0b0b5a3072168c2d1171247048d791b90fd64542168d1c721d60b448b349218ee200343b786cd0d9e0be4488845504322eac05980eb28124e94446817f008620322a8d5dd11c504c609883270ae21544552468d814a111217cc28b05f21a32446c01113551d9e14b94be8ebb1d9c3ae81ec8f8b163c753479f8ce21dac0d581b70ec2223470f879e84c31ce43e240cf84c2133406743eb8c720faa48dc5ab14092466045857e921f469c86182d922911ece09694c91a8e15e2288c3970ace144486a90908a230e5c2b38e068a1f143c28887b305ea4202485c54f0e3e34e2481d16518ee328247cc663091a19e247bc6250eca19c42c2861491eb508c2ba86d491e31dbc33d48ed8ee21632475ceeb011d202606d8809270d23a633d88131c4d155e2b6855715cd2396133866691c74f6c155405189360142435c33509b1193e32784408da32fb402a84d11419015615380548ae30c9c18d8aa2887b0dc41ba8bc686c30ea4ac3837706c10ece6d586d080ab01545f683b3098a2f921d9c8e317c22a54435832710d62fb43db8a95041e0ecc42687f7087a2fa409e855b23be0fc408b85a91d7215c4588443d97da15cc21e84bd17cd01564358bed0f6e2a541078bef065a239447483b310a222a44cc8055097a2fa45f380db26820fecaa88b1119922faa474cbe5098a2fb2472cbe111c7132c5f648dd86ce438a435c2a9054e2f5a028d4ab00a221aa46bc29b0555))))) (q (q (q (ReplayFast.packedGroup 6 0x184116825105263d8c40a88c71eea516c044921b06222844936881d03ce19e408a90d302b21e74896405180f23f2c07880272b22011487e8251218218740cb91210d5604a4042919313fa01447ba918d0fc638420cbcfcb01e201340eb918500ae419a03cd591008a43f4301825107f24304890807911ce065c8bb827b269223e484f4197808a43f430182512182187403c88e7230a00ac1fc9121045a18f48cf847b0bf2215c42f8859249249343f088bb1b86463478a93bd093236548c98663091a129c33e8e8b0fb101e6a258444808b108c2238435008a01e40cb944b230a427c75785f90982215c91b924d295e3654145938b224101e60168078832f108c02284470c06065c236942f213d065e027843500d601143f0885f0bf201e6a259184808b361421a8423088e013c3018fcb20ce009c078807900d61f6c3f087e510be027c42a9185008a065c882919e832f065c224d43f0071108e11d8259086a464c027860311f23f2c01380f100d61f8442f885508464612217c68d218211148d080e9010a015c890944b1f96419cab044278e063c2220cc503028a3d52039c5cd00e50f56927850a823b041c9e9409d80ae560c257406d81d213f437d8039188604741ea8197013a46548c7806d1e810f567e38fc500a23b721d3c0a9120a21021b0c30704b10d5e1df87c085eb10e49984241804209620c8c3611859062642e8765086e23da0b5c4c5125d01a674b8baf00d10516172878c81770964153808da5fa14f41ec40778cf623c43ba8132807f00fc1d3404b8cfe02ea01cc04b1efa00e4229404b9dde414401c9045009611cc02b90488097012c800861d04b200e48228627086a1f248138085297204a49a58e7d0556015c24783870bba0d5c369404b8072029482240399dde10a4828861b009601dc01c8f7d01e2051201cd0510c363bbc21480771142215c9269237009618a401c808d11f205148138419209105161288e6d202d01de025847d03223df2025c039098a012c1538eef0852414480080771efa109c67f8857246e0234813827b20860f4c476863d0311012e978900100ee414430d8eef1efa109c2148cff298e411c42b9237011a409c13d904302d6018431e83d328b6012c155814503130b5c2248240828b0eec6c588350e162fc2025c22d00ee3df482880f301ea0aa40a2838d072e06243b8945d009505ae8008cff10ae48dc8288eef202e558c0b594ae811b3bbc9c583f9051652bc80b40779dde4144214847d009a09a4aae9027202e0a047b19043011a0564025c3d5209100e601c902700963df403b846d08de11ec217867b209217d4827407780963df401c902707f2405c26b90508073012c7be83d300ee400401c84db04f6410c31e8eef209e10a423d90511066215c42d8859113e22ec43c86510df2362c00382f507aa0b5c361904908923af4a2e84990b02134cae785c889b701dc0258f7d084f400477784292aba11b4237847b2092413c331863d15862ada03bceef00963df403b819188de412431488f880ef4144016881f04a2405a025c04b20a1013603b862304fa1a5a025cd831dde109c30d80f110aa216445d885f0fc211f432895c31d220014025804d0ade0a24108889903223d7a26bceef25e2207a238c76503d911ae4af8a108893413c9269045091a4124a27864b0b02289482543d58466113c55b82d7089203c47be83d509b6409a1eac0f11efa18f48278471086a111c003807b0cba1394823944b09ae41146c084b307aa21b442b84c1249a11ac3c9864b202e4134524904a89cb28f424d887110c9135e32e807b0c7a413c23880070c42512c8228d8107aa21b4368885710b2130492688bb08d61934328944f0c6a1bf42c4882c889308cc2278435088e001c3108ab705ae11c4224849909661f8c813807b0cba1f244368f7d08a7512c82244498466113c0158051208e10d40038621156e0b5c23884d71efa075c813834308921d9c00e8453058a1dac88b44d784662adc16b84d709b70d0cadc44d784662adc31e904f089e409ca2590451b020f54ab18857202e49349de92fd0c961114298904a80a310d4028447188e211cc827863d1ef911963648006806700cc01680391db1113e23282d1089d11967848c911dd10496091812514d510b61638ba2879f3bb4126871c862349b420886410e2d09fe30c88f284db0cac63540ad838e0714614406580ca002c22a8319299205e471386e50e3e153c5b786a1015a2a9c13691e30b5212f413f8c33064e0c6c1b88a78859304f495b427f863205ec0728a870c523d6425b426d8632532403281790d422a9c00587bb27be02b41ae84d1098a135a005c065063205e471386e516de1eec9ef80ad0016173c5fe938502fe1504469842c801701943dd817906321a84153826d226e1c7c4a48b6f015a532413f81e31ce24e1c20b800b24f109fe55384c514e2316425e8321181109b6032817906321c7c0d5c1792b7905ee559831d17ed02b6339867100ca05e418c91e5063244da032c319299209fc0d58065016a02b4059897f1c3e33e448a4065863209fc0d58065226e387a032c31904fe06ac2e8806502f6079c446417b82f60044a648af7281e17446f182ab043203542c88df680cb0c6413f940f03560b242e8826d054e01949a0879f1d6d01962e88315122a) (ReplayFast.packedGroup 6 0x104c15480ce89b7136c19384cb1735136e2b684cb17364e645e144d7909e0f2a1eec7bb1e2a0f741d693de89a715fc02244c18f5a23bc3a942af823e04ec37082af0ff2164a25acbd31bd50126024909288e342342ca827b05023ed21b4d17d05de42da14ac4af105e041c89641fb8a4e1e8c32483688103003492b8081035206d42c780231a020a540fd444981d6073490384b0886f261409089d2854300c4a9982e3059a42a20c8c1912b0d0a36096840284974f6c155824b0ce60cd412b86d704960a843b880cb0ede1ab4357812d051a4e445cc8579137d0a3602b848d036615fc40b424b85421dc4065876f0ce225fc47192cb03ca079c0f48d09258212d4258868f1b56015c24695e7025a10fcaec857915e6106c03a828d09a22d12100c2a9054a080431f846084030a9412a82510496080431394071451108e21b80fa840328a4152824b28b60954a64822d0f7a108c1c387750ec21f641dc82011a9a003c439844908e219c430a8509120d11c633c8d6b2bae1bdc29988b288931f643b087750b1617bc37290ac88470a94125945b04aa1ef4211876f00c601dc719800f248210fa211c22d0846112433889a7062a3452224c22d285a1c442f18c3c8847022c21b80fb147d092e12a824d0496108c3388a3e8847118411687e70ba6108c3b0808b1451108e11687bd03da37741848627062210fc51443158eb611c2147c423051e0c540d9862728460764221879b0af10c561478423062a06cc2c680430c4e1cc44bf8e7d13e64a541ab844888470a3c0d983150086189c398897f0872108c7d884c10dd239f488b89f30a5113061ab81b30b1a189c224c6770a4a1bd4a65808a88470a3c0d983150086189c73e882928460db41da83bd274a04b21b6c1ad128d0c561a8828f8cf603142c6828e84ff05ac03182da824f056c13f406388920db433986710ebe1dd4006876900c6387c24780350ede15dc0938af71186106c18a82a515910c561b68775001a018c70f848902d61da43af82ab2596079c0f4831527da23021b6c6730ce21d7c3ba800d0ed2018c6ee85cb02d61dbc5b98eed24da339446b8245057220ec2718e00837f10fc0df945a864b2c942658b1e85ab134465540638ba2123c24485cb0ce619c40b580350eea1da43af876f08464b2c0f381e908920a9427184c1121600340938a29103a12c43cb945b084a0b5400c8063233213b432d836d06490b564618549144a04b416a44c1884a053a224c7750ce619c40b5800d0ed21dbc68a808a885f1ed42f488c90d35108e339867102d600d43ba800d0ede479446d416b80a6134c3b7871f02d6198c02986710c1a17fc3ba800d083b4ab4617416b80a600d43ba870f02d619cc56484c3092105ae33c848f00a61dd43878035084a2b22029c0530eea1c3c01a876f0e3e518c0b58a8b175505aea318775001a12840b58e1f0dde0edc37d416b925e05ac3958847097a07aa029c775001a1da43af876f083a19c4339848f23ca10fc2bc858500a60a9c41d441d806a002c3ba800d0ed21754a1684232896189c02b95831dd6169c2ec841c884702143af8775219a00d4005854f0e1e16a421f842f1dd611242bc8423025a0c1461987cf0061112601a800b0a6e304425082a7018110be3ba80350016130216fc57908720b7c41d42ed825a00e40d8c125158100d63ba800d0ed21dbc01a86710ce634540d8808b03621dbc3b480350ce21dd400686731a2a1744247875f088a10fc2bc840107f61814230812d05bf0a2c2a0805483631dbc3b480350ce21dd400686731a2a012e2bf8d39008900d6025876f006a0526485804480971dbc01a871f008a35ac3ba800d0ed21d7c0998b99088a110ca31853d084202ec45b40358ed21dbc65282df0eea003417680350af2052405780a9009505263ba800d1ad60bb416f80350af214f4153958f12261284a88878a806b0b7c176808526be08642e794c9085e1dd43b4876f1292389c35093df084600d40a481e303623f447e08fc91f5209ec9188f910a0e11220d8d44b0362220c21f42ed8eea1da43af876f02661a84099894909ad0b7e3b7842f09b61dd417682de89b71dd4260c76f290a48340b042ed9fa20bb47e0442f8ed21dbc26d93df0afe1dbc3ba842f0ed2136c9ef84f7098200346b5853d0a160a2c02a812d01223bac2a080572b0617622a0d0b316f514f61db83fb2a4d142e27b876f0eea10bc3b484db27be1304048958f094214cc29b8eeb181a142602b843e89ef1dbc3b484db27be02443ba84f70432329415389132a224a6421f958f0a6e128227bc7750ede246226dc76f0af21a844a487750ed21d7c3b784d79ad6335ca1f8f5911021592269c7690ede3292260c133012d05b60b6843e885f104c2174453a1ba28a2217d4271d11108e217876f1292128437487bb0ebe0fbc17082190b9e0524211442f8ede1dd44a487bb0ebe0fbc042800b0baa3da421186630cf218a462e442383c613f2170d40305bf04b401c4197825a065a0ebcbff098a30120cbd403151a00e20acc67b0dd6204c350408986320514a52407985c20b7c003405187762ce2022cf3f2342011487e80791f9603c4028842f088a110c044912100ae419cab082512181022602b80610c8a08b43019067011227fc1f0848f1406467c6b7891a811319143018bd50cca)) (q (ReplayFast.packedGroup 6 0x8b406d84750c1a0ad4508801d264a0ae46b0845a801301f419a807d036a00ec24f80f902f234f40798009283a04bc963814701ca4a341fb8a28828f06d401d849f01e60aaa07cc00900760704a2195010386020683585e10ea101f603e803b283901f601d9501001207040e1807d19960cdca2180f90102003413880e784aa43a203ec00900765404665807d17320704a218081019641aa040c6d520d501f60e081b50076127ca21800d038618b447f82710daa03cc15280e707f634e48354009801215e438a802106a215da01fcdbf066d002600481470945002601d941d035214ac01d81b500fa07040068009032615fca80912b054a039c21f803f272100260d4852b001215fc21c81b280130cd401d81a90a5654040e081b5001202040cc912b0ae614fc15591e7145114fe14c85da833b3f440ce8f448a6b2dac9ca45279b4a36f47d987328a4728d4285c4d11959141e10b88aa86e70dcc1b880d689af1eec2834145828a451a1e1c3c326e908be11784d689d30e042da44238eca108a267c3330d410b262aa82c880f301e42a5436b8c160daa22fc01108bd128637684e8811b35940464209840a082215bc01d056d122e31593ee83cb07c40f242d583ee0b5200dc01900351206300861288cf045c5ed43c5878a1dca1facda90b410f9630688b086f719cc468436b8bfa191a1a6c8930d0107960f2834c85ab079c29a4283859e0b9c7ff41df8072431417791a88003001c00082cd05ad066e16a8a3282bb066c3d184cf0a4d044640e8791265901c616d8111185e16a40ae817f00e2077caee8283135e268c4cb85c313250a0e10c8009101219d420741df8b52044416d815d00e205fc3c88cb3265a366410c8c2f01b6234c2d4884308ce30bc02e938680e305fc61788d30432036c5fe810d00e24e14aee846300ba324a038c53f1b9201c20aec15d0b7e130c789415d83aa55b42dd8ae08223044426184cb198504460888c870b56320a088c4c50b5a329a07bc3b50153263c0a2850b1f4101d656a811115b20a0c558807503aa16f41bd8c33099629c42a78abd08860fec65d407582222b641418ab100ea02a412d828315622b549e484d11096274453888230432036c07b8091050e29fa054d1eb043202a456a84bd25322b32054cad50b02024414181df1562044456c8ad5124e057454984d113a2086405780a901b629fc1bc88210cd22aac4258267119e24149ee8ad31ed238940e383f482bb0a9c8f5411182222af42658ad482232b541b5811115ae29fc56a8283156205740ea8d3310a222a42458ace85070aa48f5415d82ba0a0c39c8389010a4f9a0aec15d0d7a01940888ad711be2b44660930f109a2364493870714e22a7c1afd46510110a0e0ae8065261e212c4118aab06be29c410c8aab00ca4a640488a7f054e00845498df504ba4474892828306db03fc177803882230f941b6811115550f968f582a9156247ac0ea892714fe35ac2c483b728c6153c97a8ace86db1ce4032838902f24f9c8f1808500d206cc01a411195aa04441b5c4d113a10446567811102f21eec1b582a915620d7c6198a710b564e1c569901d00ba4e121b5c1790f76153c65d8021131105761548ab08223075419c8ad514fe0dac26889d10f0a12040ea407586f229fa034c62707ca189c988815d12fe189c02b8d6b00d2339c51f406980ea148c0ae85530cf650b43138bab0ee21f642c781111ad61bdc250897f063e015c221836d008a0194a9d8591055602945dc800304020c249ce80688b234a3452f436d8a2a0db203ac5530942015c313942d1ad619ec0ae897f0b22032c0ea953b00ea28fc6738cba8b233c4409944a18c4e2eaca16867b0aa60574291876f09420f9403b858f8e3e1ba428a836d0885154e0ae897f0c4e015c17a8d6b21b105763138d6b175619e4330815d0aa600843cd86d68aa70574a73867b28963bacad481d50c4e19e43308057175605ac036c2f52896078c15382a914e2564c925842100da003c3dd841682bb189c02b8bab03c619ec154855302d6539c62c8a71064e011401c815d0bc23d022c4cad50b0312f456645538cf6015c3138bab03c60aa401081d101961dc491d874103aa2c84018855194e204841d0401f803e0074008890911d5150e17182dd00611506a88828e875b0eb47134533899a314a294ceb1064e0ca457c44c98b42167c0f793b0893b233424e84c88a170b3c7c745078d9e245a189c78f1ba221fc18944ab80c20f42019c0331a363c340138f9489531eec4d381ec88d3125c03185d6878704b40bc8dce83770fc462b40898112243a041cd391592011202ec95d010610fc24686630cf2020ca31867b26023af4a2e863d0952129c1fd87d90786523405e81bb12d621041c5805d2b2d0f0e3b0876b0c7a021407a8fd70d0232cc3c24083891a257498094970c7a0f0c041850f193a13146414083891a19ec3b08d6b285a3af4a2e863d0a0e142c255808303de079c23485a281073af4255876b28ba12340418841017a03d42cd95d90aed142e2a895dd071602f2283cebd091a574c72484a710821f64a678682878712344ab85fd1d7a104c21288892ba639242538841299e0f0c33d85370fb113de07f803887a310342b9841086773bb419d83d083d707ac25e892e89c718a442e8d8b0ee2508c2ba44db89b6) (q (ReplayFast.packedGroup 6 0x6e0d0867b007e014c6b580990f7625249ef8b6f003617fc33183b71bce0a2415a82af00da0e82157c67b0f764664157406d807e014c28d806900da55c215ac67b1ad6068400d85ff076e00fc04c8b6f00a61eec9ef86631bce002c1d085032896539c75b42898cf635ac0d0801b0bfe0edc01f809916de014c3dd93df0cc6379ca1f84210a360e8200dc03f0cf6068404c8b6f129250b41d986290c4e10fc3dd828900360abe1538416851300fc7de83d0813300fc1548d6b0af214f41578c59074229c41938123197200e436294e705120262157c03f0cf60aa46b580530af214f424880692166140c1d0428981e603d44a68d11033100fe01f8020846b0df4018408d8c4e512c02b848f1dd6434a01fc1430ee200343b780cb010a00fca1684631ad60bcc0f1808d04ae512c775891f01cf2d3c50784fc811b050c3b8803f05e61dbc23181e30552204c6b586250cf250b40468715010a07443ad835501961d9421f83e51aca25e45c08031237615440ea403f811a1c540a18771001a074433880e7087e06242bc883b055200fa073c62502861dc400687150ce210e49ae848b03a60aa4181408d82861dc400681d10eb61d943128085088611142c28057011a19c424983e10796074c154801f01ce0cda046c44504ae015c22181430ede1dc423181e30ee20aa440987a70ede118c153808d0eb61c4c04281d106aa032c91d833717021db401894cf08ce08d2141cb9904df14ec022422d8a760da2102c00d23b907ce5cc80448383003c3d440f982d63f9a06bc2a9153501be31287e70ced00260378bb700122f0c2e2818d03820aa40378c4481a715ac01c4009951200245e480d701f22f3c0698b9b03e62f440328179086653245e5833116fa2f0c2ad813d1202499c1e641f381ae03e45e780d31736086c3df8a8917861b24102831907824ee41ae8b8b0e52353a069c0d3064e2a22069c06f176e034c11640f980122f2436f8a89027a08443d88569178501be5e1806f0f622a24108800928222f22037c00917922a242ad813d179e01bc3df81f301ae09bc5e8828317160e1c14485a90b962f0c5e581750a5a4b9445388a3111e225407c42898e72035c544800917921ddc3668bc31bbe04b44b784eb0e462f2a141cbcf03e6035c0b9839b00de00245e48a89042204f41b382a9054a281c5bb8bc3018e16ec99b92a484df2f3c0f980d700de00245e48a890ab60dbc5c5800917922a242ad89bb114a1ffc2e087bf042213a41c0833f17960c743a18b7d07de4b6435e92be83e701bc3df800917922a2409e828317a209bc5c581f3277109be0378a8905062f441378729040a0c745be85d317861af46a741f3863207ca141c26f00de1efc0048bc900ca17440bc94c912ca09841988bcb171639945be426f80de0d74435420580122f24544813d03e751345e1406f97362a240378327045901be0f9835d040a0abc5e5806f0f7605e480e41f397361ee454482111552214445481f3179633545e141f3973600245e48a890ab630cc2d482050f7204f40f9806f80de2f420f9c065268a07cc50081171d71081606b81c10b762f0a0e0cb9b00122f24544855b038230ca051c475220d00260048a8880df16e45e14009840a2f3c195826f0146311450083fb178601bc1418009087d0a0e2dc85ab17a24d145e5400984de028c62283df07c20f4c50083fb00de08b45cd821b05062f442e894c90716112400493a4850708145e7821104de028c50083fb178623844538887061a333c360851d16f909be14480a381460aa45cd40d38b6e2f0a051c205179e0c3407495ab109a1fdc41b88d904de104c0518b7d0dea0cb411685a91092209c428887700de14844ad82a716ee0d7c5de84fd0e121a2406980b31d7208ec32984a5101e111c021849681470cb409d80a30e0e17b49fb90cf10e909be137806e840b01bc102828304df09bc5d442af8b562f0a144cba9099a281a141c205019d09be1639341013508165e182050f761efc5e88b9b06ea4f82102cbc30ae61ba4037858b0e320c640bc8bd10b721f4c11688a717361fdc5f8831716f901be5e180d700de2f443e98563114e1fdc443938d09b60c5c28f8bcf17522df426a857324c101be06b8bc30d962e6c03786f50dd23afc137406f80de0c745be83191dda093406b8bc30d962e6c1958bcf0f7a256c1288b9d0ba6162c1d6877112222ea41ea840926d60b743ca406f81ae2f0c3658b9b05c20cd417080d717861b2c5cd8563023e08145e7806f0d8a49641978b7c84df047c10286f50dd22df45e7806f061a04ec92c82af05121af495a8b8a845b0fc45e185631511070e01a877683830dcc5cd41b587720aaa000c00105ad06a623680bd1909037e06e843e80030004172828281bb25fc3138057096612c4257809d1ffa037c3cb878901ba0f844bd897f01c6008c68682b50e362e642bc80451392134475f40dd8352189c06e9582835306cc4a4808a80f301e49c941938c5221a20a3c2a50da104be4ed89df138a272c0f089c6821b134470440f987921dfc16440d5a89610fa05dc22d088a110c1ef83e100c2191405d80ab090e3e6c15380f301ea043412783d9056a4ab205dc4430c8a018422283e107be08b4aa182a7049e01f418880bb25fa0f6419d8e01144a11ac06a826f08bd01f6775954300c2) (ReplayFast.packedGroup 6 0xdec51a40d9827e0b6c23683191cf2069444e88a107d623f40788a1b1ba63a445178a311f4600144288d9f113103460558a290342015c86e4081834202ac040805708a502060558a2901560204199891901020ccc05581a1035a0aac14b825704aa03441809597069e07b41ab82b90cca12cc4bf842505b6065c991867329ae036430a40d186663a142bb8af320d5020605581a1035a0954acb82ab096602ac0d082ab052e020493280d10f4a10940cbc2db091213e47ef4081815606841558257052e0c6440d86d92bd2123424481170ea206a4040854f066e053c0cb8bad18a2148c528921d0f5a03c44ba41a99c962d8c16c91ee83430cd42bf83b504ae0cbc0d481a1040a445c43141a1877a0a941da81a104ae239c19783350286483c7bd84030b66226a0d4c3351a710686197833504ae0ed40d08205222e34e443141a1866a06841da8257065e02ac0a1920f019606a407ec0fd145106a624b8de50fde546c69c89be834302ac33d8515040a032c3b782f30351065e338897f032e12a439c8276816307ec2388bcc815700843128143015606ec39386d68157006c01081a102861dc447380cb055202140e8885d06aa2e04abb81f50062049400682550c4a1e5c5d580b1015643a4a198337220224c20d0c01b0042189412081a11ad60bcc20e424180421894aa18eeb04aa006c15482410ee219c406581d1259a003466d8337170206ec0968911157e402c018424182860082116c63904c50366304824d06d5025e05e9577012e0362102c20505520b6a102c7bd065e0cd433983b504ae15fc69c886311f6182409685d1040908a6071872e8377217438941b38eb6135a0cbc44b02f21eec51482db0ba2098415595970d264f6c124824704aa0f720c9c12d13aa00e20bec32702fa2e0a0c8c1912251034e19580d28323064400d8c828323132c65f4137810e10d423840fd92fe092c253818881ef3bb42bb40e781ee4872064c5af1b0d031636494c28183142c51a82a918ae0cb42b786f90376240c2918caf19422b2c06088ad10a656ac1548c568183086410887b10ac217a403881950b5602cc3378ca8813317fc30686631ff9023623983c680fb006c0d9405388fa1d5a01fc4cd0996276a014cc8d187d007e14d945a80370aa400d801f00521b5403e944b087e02ac0588801105200fc029808d04823ef415380f301ea1e62046c01b00fa02c49b940538036007c01486d500fa512c0588053007e4dcc059839316520314288822d006101f6029801f00521b5488b801b007e550c15482a7011a01f4222843f092e198c06085790f8219dc29b862903da501c53183130e8901f6046801b00a6007c01486d5222e00fc042862703b202941f082a900fa298a046c01b05523bac029801f010a023431383e103b201f47ee408d80360a9c154954300a6007c01486d5007e111421f8497018215e485987c107f614dca00819303da2034a0380111ba22c8a029c01f00521b54414801b08da00fc20980850b5212242478495088a10fcaa182a90a9e0a9c2bc90b30f820fec29b819308c221a4a0381ed00a617349538dd1011a11c404c82fb1e1e30cc3808c7c81333e6421e8c62811b2a3425a901080a71c94234950f0e862ca46198c7118da12f463f4029803e006c01f82a90052252403680530c52189c12091d72682211c3ef8517072e33f2029c03f00522dbc154801f00360214029843f091e0f849b98b2300fb0e5c67995011d71014e00f8801222e19dc33192ad007e00a438f806d10520f4497e81c08053163400fc01b007e19cc338801f0f7644dc4d391e50766217418a85850c7e10fc1f087a8803f00a4154801e805300fc029801b01964d0475c8221054e44dca1f879f0481007e00d86710ce600fc0428029088a110c89b848509260f84aa1801f011a2e640228a9b191e01f497e408d87c2128445e40298af200a406d83fb0a124c72014c03f0af200a404c801b03d6023489b837a811b00a43b08771007e014c2bc801b0ce202143cb838d025a0b7c21f848509264c7caa18eeb0a9a0d6ca68808c81331d843b5801b0ce219cc01f86f524da3bb4a0787d906820e341a2829e805300fc0298579001a00a406480e7013210e4096851b0a75039e0068579007e02346a340c9807e014c2bc802925ee39cc006801b08da021407380c9224646947a0917901fa42cc2988485231e13948ca40fd807e014c04c84390a0604dc5dd40e78052003401f80530af2006c3388673010a49b4776808d013210e420085030c2a4e5c0c8812d006209441b4408d803642cc0468a24819300a401f801b010a03248598353288e0f849198564819300fc02985790052003400d8673010a026421c84010a061cd402a828b28b6032405887a8819303a4775918106b203240c887050dfd026600d86710ce610fc78b84932a8500a601f80530af2006c3388673001a3a2c2908085062a04b436b81970d5a1abc957830524da00c454d917922f63cec8ba9145223a00a428080fd04520154145825f10760f148b8401b80360264222843f0c4a21744098bab0aea37f204cc01b007e021433d942d1ad606842cb805301961dc4a258eeb123e1084073406d8ae61c7a00dc1a1007e19ec0298d6b0036518c2218679076e111433182a72896492c2108eeb0026096496f84f107b1)))) (q (q (ReplayFast.packedGroup 6 0x2d7c02a8a53001202543a383830b8213340a98c9d18e6023c4dd88a50ffe04340b740ab99de00240108b5f06fa02ac004802116be0df4677805514a602541038c7306520ebc064c84d10a21fdc401817d15d502ae575812d1c12034a04ec5770089023e729809715e1008602a8a53015633c40888c73021e131c2668191193a2bac047809d19c600841f885a902a9027602a8a53099a32742638191013a043c0888c73015633c409e855b0192023c8ef811707e216a42d781cd027e33a2047c08f18e5032602a8a530fe61fdc44588a702760324674411180aa294c08884cd1939044604e80ab10d6015436a808a815702ac03e94c88157015452984cd193a0194575810f18e60aac9878021109a223c02a8a532b5a4f6c67183ed07324cec6778c1f02f2133a04ec05514a6133464e84c70322043c4de809d19e20e2c1c495970556059412a82492b5a13d42bc409d95d604841ae805518e6008452984cd193a131c0c8810f00120ec4055884d0b5216bc4478ce9013a115c99e8ce3022204f49f1412186ba015452984cd193a131c0c8810f070a002457583b5026a051c6238729043601545298215137a05440b8817719d2173404e84570a6a04840e5416580aa043c575806507160e24acb802104aa01120aac5af013a33a20a9ccf10b821eac02a8a53042a2bac9f5936d034e0c9c42681db01e21fdc0b24143870e01f496540ed95d60154529821502ce1fcc3fa87f70ffe043c453888b00aa294c10a813b19d20324678814316be1fc42d881750efa067c07687d08287019403e80388277229c02a8a53042a4c8c22b86d1073e031c40281711a1233c44dd8d8716be16a4088809d267a4f8c671413595d604d409d813d183e338c936909d07f6490c93f85cd0139048609081430b52071c5e284d919dd050e145942b188e1d1c02a8a53028633a422e8457272a4864a2185f70001050e394825d041a16bc0bb902f2246054c0a84121832201542638a5280ab006c02a40d182e6311a02acc9d00aa130c0c84073825a382401c4055855231cc02a800901a20484039800b25864d149878c4712ee334a039c121043202cc068817f0b9a073c0048aeb18e6083c678866900e60e3a09fc457022101ce424882710a221dc4268831043202cc0bf85cd039e0d744b4811700aa0a2c57580732642500498f82ad19a624dc223832705e24d5c00d8add04fa327420f84151dc104860048aeb18e6083c5af812119e219a442888a9027e26ea090cc7300122d7c1bb80d115d6050c66984bb0241050e2e59321071a0f5209fcaeb0ada048600d8c9c81a300246398aeb19d203445af83772792367c42840d199d200246398aeb003632740688c47258633c42b68d3481a34bb402a40ab804230ca04ec3fb08ae4cf204bc3351c4100862a782111ca62bc42b68c9d00421af404b8cf1137a178404e810f07420aa42228feb18e60f84004890906f2139c2608ce8813b1ba4921943113b234aa010c71f1e3e008440c810e812f05e486b408f864e2baa040c6590a3501f6040807d0156095c02b862712fe023c04b8351013a123c1f080d1222e39f40ec94230286150493b8de70142043c89784b30452145c4bd8a0e81a3027404b808100fa02ac313897f0ce2034419a91db03660aaa068c09d015602041a88097011e095c209897f01a228040878a4b0d8a2e6412a844302423fdc88a90ef24063dcc01380f1009e0a0403591cb0fae25ec91b85188243217447b87710b663b32081c24b01b90346040807d0156015c25982ab010201f404e86710c4e02ac4bf805707fa185407183e1091e0d4404b808f04ae2e641da83bd0116177c2d9828c813b023c040807d0156189c4bf8d6b285a560c51f94b9063e02740d683bf066a0cbc43e4097810201f421c854f011e02ac04b80df1402043c2bc831906660cd44e9834b19c2048c1b883ab128a21343fb81690276308425e8c14812f5364047c08100fa02ac02b862712fe025c04780d108724e449fa833713a628fc500810f02460f8409086d51b1607f40658103046a2612090c0ab076a2462068c097010201f4055862712fe03440538a3f021e123c1f080a1051e18b43388e8a81a302ac040809724c2023c03e862712fe1b549ba86d703a61c9ca188337054a54d2047c097010201f405580570c4e25fc2b992c70ef61ba476486f107f620e40f781e703ee043c24783e1092610c444683db011e02841178e7c812f020403e80ab00ae189c49b8121066a03440a186ad02f21dc404b40d1810201f4090857301561ba441c83e1091e029c86b810f149a1b240684121810201f449b80ab0916029c525810f0d8a001c09189d281a3020403e8937000e02ac12b80570c4e25fc2218fb1144a1fb428693fa814f0fec06f409792fe339c4e989e5130a043c09080308103034412a80970102029c2124097834202ac15580d9012d03f633d80cb0179036651482db091a12ca04bc25701560684155828b0102050c06587710ede3c1404b80fd092d020612b808106ba02ac0d0831914520b6c067846d01a2095415581ad2b2e0a2c25986932646096c1a1805d006606a406c81170696053c09f85f10756212c4118287050a03c47ae8cff0f4222447818639047e0554131413f94620d744bf8a1b145e3e8c426884b0fee233c8ef93dd145a) (q (ReplayFast.packedGroup 6 0x9647b181370859020e3b8800d00fa19c43458083018e01f43878a28818f1dc403e800d018e2b2409d40838ee2003403e86710eca1a2c12586990105044e3b8800d0226110c61780990cf1044e06581d500d21d6c3b286bd00fa153c4448bab285a204c2ba86dd0226322c34a857b0412312c38e83231c59044e5d582f3095e006c51f410380fa01940f940e3998a4eba06eca9b018715fc0a4408d98da306c1908ae4808701b402182db019e28a424284b30ce2123c473897f0c4e01f423b8e6307d20164028800f0022004c8f28ab7104a1d843b580c305562bbca64857f0116113c2c382d10d72132404640c38c2a3ff432088b6811b01f427f81df0b061f7421a8b42811700fc0a7406d811a010c0618103087201f4036862700860234061810304b2015c1fd812712fe0ff427a848f07c2022c3c880e31ad217cc1b18cf9003a532409584ed1732016402286af014234b41958a54818701b404580978f221e243cb807d04b20a6c460406d80da0232045c08d07c2189c91a8059023a010c0468671091e015c4bf862700fa016404b881d021e030c21c80dd23ca022a06ec07d08460962045c97f01160dec43040c38ce201f42218259031219144af80a0812f0164046804300ae189c338897f00fa025c30487270d6613d4220409780fa25fc30a83fd097e07a403e87bd132a4b2c0a193610ec21bcc160408d80ae010c313807d147e2eac6b5924b08422074009805903d2265425f405188ee1abc4918ffd26fe030a021c051145211dc02c9427011a239c39886272846076473e80cf273a010c0ae872d141d023633d848f0c4e508c02888e70e62398c39e881d14510146028867b0926123c313867728461cc44bf807d011a0e4450f80970a2e163438f8b99008a47fc9008ff31ede1c040788a5914a90236046867b0926123c3138e7d021e293450089850086171c4768a0e811b19ec036c62707c248d2028c6270cf60f8491a8627284619ec1f08493091e1cc44bf858d008628045c38229020e0162021c7310c4e19ec2478051092639f4a11806d103a1cf4021950100b101b60878a4d03021b2426e40518cf6123c31381d928461cc40288517273a270a028c6270e6239f433d848f09260164ae88829284601f426e8a0f00a25674036810f014e287c38f8b991d2d0146313807d07c228a4259881d03e207a425f825900a20fca036c67b0926123c88b862703b2508c398807d2b3a01b450f8113014101b66ea8a4b0e3e01b421c8de7086e13848378763011a41ca05fcedd1e4209f4784400385560804001406180fa096202cc07d00b200040a988ed0541016602c858d019604b202cc9372a22189c03e92150112016400a95db087212142498413003603741fa897f08da01f408781810ed619c468a8a4b0d8a253c032819c80b3544403e8089242a24dc02186270e3e398c00d897f00ae0fd405f825902a20184322849302ae12cc053912d055601642ae88111732387c29341578c8a25fc20883d903020dec86d82f8817f544449b8e6300ae01f400d897f0e3e02240218627052a28fc5258181074619c405f814482ab0a840a9c3a500720ba416990a682a301f4000951101124854034932708fe02a20a6c07d134e40120a3c071186504fe0d88030820b003c082413d8666510209dcaf30afa011209ac56305fd049e12c80610c8a4bf4259824e80ab0aa402a406180c2110a090d1170585045e00d808a808301041294111892a05ac33d410d86522b8a084c6430fb1024e42e862511e900ae9c59370804b4ef412c401580fa512c0158093248233ec00a810900d2256423980251ec9024e0158069289601f4210809308fe04267738ed905ca3b72049d44b0c4e492c0158015012500ae210944b05ea539c0158069021a04249048f9f1f2e3de47d089dd024d0426a25806900560434a73847312b20422086c07d1f2211fc23990c3217a00d4398402b8056539ca25806900ae043433d807d05a200d2015d4e700d20bd403e93310826006c01580dd00364a12015c61d00560444168803905de4642088d48b16c222e425c8e30802b4cc400d862724960054009867b285a35acac192c9054615cc3b58918821b043484382ef2409043608684791f120bbc7fd410da3ea0bbc83a4109a1ca0b9c80440ed808a00e427d85132339034e091846481a342bc16790ee81930324534831b14cd0326193831d1625031e36b93750d5a0d2205fc349173102ae48881fe812f183422c8ce6812b0c2c27c81090a1d023e488875c80ab023c01086f9012a082c4f680ab14ae275402a80bf149e025c0a6810f0996490c51540bf8b820ea455a813d0ab626ec45388a50fee223c3ff88cf1406059c0b787550eb2009c3bf87810d8e10bc05f852e815702ac1c3809513da04b44ea803106fa280a055c095143227b43df812d13aa0d9c018809706621dc4984409787522ad450a831d066a064a04ac08f00421efc5018335054a4ee4a6486d11432295c0f084c514a2043c0c88d0710ba2dba047c4d1004101561c089ec804300845af805514a6002404a808f18e60ddc3dc80c90425023e0698cf1015600845af805514a6002404a8207066a043457582a50da20e7c06384c7099a064464e8097011e338c09e8073025a0df4076803102ae0e1c068410d95d6008492740d38042) (ReplayFast.packedGroup 6 0x6c074935100923c2484b90c721860174132861f217a215c736924d0272423a024c0c526a200ec0388005003603a467f885f01fe03d407987e10002113c035823110de0124176403b80e200140628085001a058490a803b03ea01ec35b403380660314074809b22de42dc0158e89184e45c204dc01b000a0174a8b8abf016602e459f407180660014062801b0d7a44dc12c82a700e2026ca4b87712a2e527462681951d8e2cfa04dce89226e031412c82a700e2026c2fd80e922de32f40154033818a021400d80e906ba00347448259054e00cc038809b013e462479e911f04f63bdc8bf409faaba20fc0658e5a8137031407490b91e124314ab290ba80e3189400d93bd044e191435780cc806700140628e8901e6044400d8033218601c47824033818a3a2404282eb202209ec8924005800a3a241ae8eeb00363c145d6821902d6073a002c2a7018a00cc7759543010a006c0748e89001203dc0c6809b11a63a3405f8c4d157e2f7c10788cb005e17e430d852104b2217c6e9833d277a1fa4002809f1f8903de00d82ec818b006c074804f0552094474494431dd6046c089832521f6009c8b7802b0c3639b2011c94325b6008a05cc11f09ed01c67f58070816702cc07b409b81364d045d1409d828e54aa043ca71064e3162036c71f129210e4aee402f805e0272033c14f03360cac09d40378c4a4f0c2f98314805b21742d988f6805700b4798807d1e7600ac1668030805700b40158f0b00fa50f47ab402d80563c2ca1f802b1e1600dc03e8f3b288602940168f46806f010c7a380372aee009c03680431e8e00ac7858067045a0312036c02700563c2c03e8f3b0c521be438093a11ea1019e0158f0b08da11bc79986631e9100ae033802b010a010a015c067001a01f43328f3b05ca0b2c2a18f511e6248b431284510d5e01bca5c82f90055019e0338f472aee08cc006807d1e7601b4aae808705ca0b2c2a18f511e6200ec91686a310ba01ec9f38cea80db01f479d847d08f611bc76f8f4d1e92049c08880b880cf3c8c013807d008601b407480671dbe5584236847f0cf609fc7a6412785c600c2062c2511e39030665780c1159501ce096813e8013002403e8ac7024e01cc09b87bf00fa0084a6493b9018a32b2093c00900fa00845638563008a04dc6298135271e16e45a281ab195900260108ac70ac605045a281270012314a093c141168a2b1c0938cad025630ec0b980210b761a1446e83670ef21ff4152883d17524d1c5f1412b968a2b1c1c3812b07a9049e563802102821f4c45287ff168a2b1c0108381024e0aa43038a3082832b1c09b807d0042019465681410f7e4ee4062cba9018a30ea0a0cac7064e314a004d2f5001104de6558ac7065601f45638e2f09a504ae1be8008824f171c9c440f781aa30ba027c2a9009e0e5c314804f284619dc33181e3222e20a433d801b287e3ae407b81151cae065455f888901a624c2027c07d05521dac3b8801b014a242c6528045084a1c7c564404182820c9c540402d855200b4154825107a6013c21284e30552094402783d323de049c02082e7031d049e20983192a860c3c11e41258a6e0a72027c25707a6550c02781252abe3a6c564412580362a72029c571156a0c745fc404f9dda2a74222843f07f615cc0f5402d8036094412b83d3024a55dc016861b00a60f4cabb8ac90456013c54e40539e763f0402990fa82373bac08d41259dd6044c192811ba87e35f2089c0850c524b047ee40f98ace1c84abb40f7843202cc9a08eeb023503be07c8e26819b575495640af825a03da03dc7fb0fdd013e0ac890d2abd013605783a6804f009c027807d22f64344026803b05960b948aa91d10b1a032c91c404d80fa150c8bd4027804e010c8d9804f00fa45ec7a790d11fb2013489881130a85013e05286292366013c236846f0cf2198c8de404f84a255dc7a791b304ae013ca218fd8809f440c027917b01e2014cae185eb0c3e1f5c3f091d1246e217ca1e8243112e00c417b850522aa13bc8e14027805a019c013802d1fb23b0c23f8731239a01f40b54027805a009c7ec80678036239a013c02d004e019c042913080cf01ec03a802d01de00c412b917b1e9e03a4128910300ce1f6c3f280cd091e4732077c0ef005901ee016825722f618bc7a7815b26a600c2016cf4f005a46cc214807d003645ec03d847d00ea1a546258163028d01ee03e802d0cf605ac09391cc805b46cc074846d00f6440c7a795772ac64344881804f005a10a423680e9003639b4035861f0fc2474442f943d07ae00c4884812480f73d3c09b91bd0036050c8d98429010a44c432e807b10da04aa0a1c49909364ef48db4137a366094435590d11e9e44c4026848d1fb104ae12890d0824f16a47ec867b00e2024603e801b017a03f41388e270265009e03e90d11e9e009c048917b00d212148de804301e2021489884710cba09ac17182e500b20ce401886a323a1044e7ec8085008646cc7a782690c76440a017c55f0aae00ba07bc1b1072e00c2063c6292655014603e811300a2020c063959d08ee016400986af01f603dc16140c78106044c3b880cb0eca01f444480c7049628a2063c699025a06c47828030810701b421f40518226014421d806d803601b2028c771001a01f433880831112239c242959d08ee3dec02c80510022))) (q (ReplayFast.packedGroup 6 0x10941a381ed118212b401bc1bd000900d69ed804e802b010c05d867b002a1dc4023804900fa00d40f492cb0082021c07a4035817619ec00a8143008e0bcc024807d087e2074092800f04723ef200ac67b0176011c024878f0f0e50b40a1807d002a01743508035008203a402a803700ca1ddc2ea8d6b00fa04b439f82c100f101963ba8131069a34c201bc05500fa1a840f881e907e64b2c12c87a90eea04b43148013023a146a01ac143017601742b98015285a35ac15280350c523d6406d928d087d00d6152867b00fa01743508d6b01ea09641238a870286011c33d80bb00921e1c02e8037002a15cc03e86a1006a00ec1a68d6b0eea1e0c09f8143002a01f420c40358f1e1e1c03e8065006a3a540e1819104e6360202ec0bb00ee050c00a867b008e01246b5805d0c523ccc4ab8089008217749b9800f00260b14128878700fa10fc1f293690249022615280879eb218a46b5814301b603840728125087d017605d8143002a19ec02380490f1e1e1c6b5807d04b2017433d80bb017a01040438037008e012403e825906ba000c3c787870e9e0c24073408780fa096405d8077017a050c00a867b008e01243c787871ad6021c001843f0e9e0c24044800108fe507c20c8190810f09643c7878700bb09140b6404980fa23a440987d90179011e05d95830f2e204ca16807d0cbe19ec04380bd1e66096479b921f00ee046c2ee88c707720a6c02480371ad610fca0384ad0cce011c408404980fa532408d8258806f02ec33d8049006e198c02e92790b9e024201bc0bb0cf601f402494c90082053c14c83f901fa050ca25809d285a035425983d1006e02f20a7c07d26c9053603e814781f209620a1c0bb0283010c22240df8fc60a9448e409981be02642fb413f804213140c8413d8cee508c5fa410f821e2e92012c5f10049019e366875b022a047a006c533001900de42083651a221042002c00500cd002e0058036805b002c0164043800a010a09cc0050d2104de005814c80070014001408b800a022a09ac0050335036600280d88133002c04c40a7800a029a07ec00501f900fe002803e825f0014097406f801601ba099c0050ca904c600281b481bf001406f412b801612a2093c00b0311047e002824a80ef001403b411d80160f9a08dc00511ad045600588f68227001448c4111800a2952087c005052104360028eb2819f001406740a38016028a080c00b105503e60028cf881ef002c34540f5800a12fa079c00b0c1d03be00591e481d3001422a40db800a12da06bc00b06f5033600281008193002c0d140c5801622da05fc00b25f502f600281328177001416d40b98016061a05bc00513a502ce0058f5a8157002c745409f80164a1a04ec0051505026e0028a4c811f00144c2408d800a043a043c00b1b550216005860480f7002c70f407580163452039c00b0d7d01c60028a5080db0014af9406b800a2802034c00b123d015e00595d4809f0014514404d80161cd2025c005016d012600280bc80830014155403b800a087a019c00b0c2900ae0028a2a804b001450d4023800a28d200dc005139d00360028a22801725fc002c07d00161314002400b800a006c2618008800b0aa400580050a5212f40068023021a49c2011c32704d90036006802526820e34002800b1536013c024913704b202ec01183df0371008e4869465054e00ac306921b1421002e012800d009e00141548023047a44dc153940707be002c9a0802b1ac601b2005c0050552008c11e8025001a013c12c80bb0a9e014c55384bd06ba01040bd8c3325ea16e4064800b0119008e012893b00960014005821900661bac57b82a9001a013c92f838f00760adc011404b855200341cb8771099d00ce01282a9001a4d0449d86eb072e023c3504025801a013c01282a900661bac034893b009650342228259087e12ac0268397011e133a026c0db009a4e1a025c2a900ea00341ae809d0ac6080a019c00505521242012c2a900ea0034027835d000a01a47c6952b028e0c842b681d6801b0034002802500160aa424e8aa704424d042e684bd0b5201040bd8053011a085c1bc93791e5a2b7a006c025055200340028033221208849a085cd0b52497c01d8a8d0a52151c25e8f5304da49c201dc90d0dd604f4158955f26b2047421f84ab017500ce0128219055200340028491010e1bac06d938715ee0acc8494025803600cc01282a9001a001492f804901b61bac3dd871b200a1b3caf180aa80670aa4002823d004a0aa4006800501922a6c24e8aa701de1eec36684bd00a61b3c2c585bb005601040bd8377026230ca015c0db0145009602b86f9009600cc24c80250056001401384350076006c154822480af012c06b8004809700cc06d80250552003400d867b222e24342cb80f900e5012629484cb159100ee07486370ca100ce15480050036497a012c2a90acd001600280a5000a00cc00d803b00920094034402fa1860bbc8d34025805e123c02b86a71dd6550cacf83e321a60164512872d296200944a481e2805f1a9c0178eeb2a863b24313811500ae434c51280588093006c025403ba8960012019c01b000a512c002806905523bac0198085091e3c3ca048b3b25820c92019c42d270e0b82002c2a91d1200ec0388005018a00cc85c836d231500ce01d803300e2001408880c5010a) (q (ReplayFast.packedGroup 6 0x14364801f89a2008a002c0430116048c19380070052007c002402980fa10aa013c57f00010016000807d287e4c3488b838f0a060b5407a82668007013c00191171b6620a40218001000a026c04680b701a639dc1e8843e800b000c88b8db3022e0d74046809b14b602da001c06b00061dc4065808f000a50f4318808c800b000c0658771004e01f40968154800700540278027006219cc00280290ec2013c01680150ce219cc03e8585012e000c12c8085052650a2002c0430002510c21f9373001e0044002403180fa01e4a1f9214805b1d943b58030804f013c013802d0eca00c63dd8116805b009c00a86710ce6013c03e8029005a01d408b402d8d5e1d6c08a402780fa005403186730ce21d243b58761004e00a6041804e804f010c2c2803312be0e7404b943f0a36023200fc3b9036e00ea00ec07d242a106402a8cf2803718940288092800b049403e8e27022e1dd43b0876b0fb203145d59523090241f2000c1410002001403e80a50e3e34e4212800900fa001438f804509a20432000c01b000a01f438f801d242a000412c8131044e009c00f88290c7e0422013d26d1b8204ec0a280d0803f093c08283f28037050403e801b008609641528245084a01f412c823b000a1c7c00e8c07242a485c000842701fe033407880a8803718a40a0800500fa1c7c00e80a526e650fc007801b054a09448f38665017e037200dc14300fa0504002871f054a006c20d8ac900fa00140a4401b800a007403e840b081a2ed441480d700f10016476801b002a189400e807d0282009c3de86712596079c1528a11000a182439386ad0cd602cc08f840f003e0702002c625003a006c00a80270ce201f496581e7028203dc01b875b006604549d38004804f009c00d87bf0da9009e03e801b004e0f040f486250279009e0a0804e803705042c687710196007401b814300362e0478292e9005a106a00dc58d019601f4013950f287a08cc3b880310052453c86f8a6b14fa006c00487b70439009e3128047004e0f0c33c40278b1a1dc400e80370196189403e867101ee01245c0802724422b22013c58d00fa1dc4065801d00922e04013846d008e00dc3b78d27267e09e403e877101961fbc78740498ce201f497481290309011e00e858d0ee201f40aa4037814a016200ec07d003a18a400a9373002600dc357951b008e010417c806f0cca19c417e86eb1089011e00e9373002600dca8d86af002a2fc404386d4806f00749b98013001e50fc03e80a504a2510c0238049006e20a488b8eed088a103c16292c923aa106c2cc8e050266057a024c047003a01f438f943f014a094400a803500c6524470080811a5a111403b813a808f007403e871f287e029400a804700c6143c29d84450185011e00e807d0e3e4dcc009943f014a18a43e08037222e508c1e7804723aa14ec09d4037a22e0aea00ec037003a0b0ca8d82bf002a01740a0804880bb445c01ac07d0069012601b801d2a3601f438f804900c200dc00e82c30d66180430482bf24ca06f42a4945b003e07bc0fc82931eee1dac3e0403580c6177200ec06100ca092403e80370286017400e801324ca0a6c15280350c1a1804039810100932a6c09d403580c201941248143006a19cc3388032806b00dc160806500c20a6443782a5053600747b1810b02860174932803b006a3c542a4874b0f0e1e3c9e1880b10820122032c03700c2050c00c806480bb006402e80658082093ca38860900ca20a202ec29b054a0a64437803b00f6052c02e407b820e518c93282bd014601ec3a58223153601f4076808c80f74bf42214037806e00540a6807b010e01841848bf128c6211443483bb022d021e03e86730ce200cc126909b03ce042c4ca407b829a005403e8609222e1abc35c80c900c653249308b99025a01140508aed00ef0cac088406580fa018c07d85dc808f01f407c8eed0082005438f8117008e040c88b80df01c6019431383e128461ac2032c065038a2e648ea826e80cb02541414047871a0e5c15c87390ce619c403d876b090600ca01bc047006e199406c88b4808f012400a86250d5e011c11b8bf10299011e03e80fb04b100de00a807d029a00dc12c86af17e203ec9e14037829a01f400a848d092a124c3088259084a00dc4e690ff1c8e380435c90f7263e177402387a319f900de03e8036809301f438f807d00920194094866500fa09d400b801d0f95019602481e500fa01dc032807d0cca0a9413a87e30d0e2ada03bc665260a01f403b821b06c2066203bc07d00cb04a4020404980fa01940a38065009201f4a64821b222e096418388e503e201dc226810721ed01de03e94c9222e0a9410d801509be07242cc848f0b9a0d747008f2b084a043a032c04900fa0194a6482a51052445c6c7825880cb01f406e405da7560b042ac91170ed603aa024c07d002a012488b806304b2017406e82a50bba51c202ec07d0092096435c80f9054a49849cf807d0086001620d80048093005403e804700920194031805d0d49019603e8047002a01741628f69016233f424784250182033c09a8ecd06fe046202ec01316390126023807d04b22adc07c86da808f01f400a8ed504b2011c07a838d01f20e5c08d81390e721dac06b8b70808f3b5403e801507720eec15288c5049a0c1c18481990a4a00cc3138673072a) (ReplayFast.packedGroup 5 0x15000e001400480410006002c0008673080a0134349812b024e035c0894009802a001c00286710ce6000c005840500660024000800d0d9a15fa006c015000e00140018671001219cc0058405009a101c3de80f3000214c403e8063094e533425694c9006614e405580350eee1aec1dc886f0332062c008807f2b3d002e03e8007002a001400193db0082047c3de93df002a001c01380098006000423683fb0036029a002c003000a0fec04c4007802a005c0028003222e026400c942303b2027c09e84b303d201040058007000215d46c54007802e001488b80150006006409e81e90132027c2598041001601f40008439001a003c236800904a200f49b980c7002616a427980230ba601542eb81212af22dec80d866d015a0e14aa08021000d002e001807d07821e1c3df800b022d006600e80178006008c00a86730ce201f403380ee801f006400a807d003e003c00b8029004a00ac33184570cee475c95c402ba22e01f493b8b6f022d009600c801f001e005400b8829222e217402b9276802f1cdc001802d08ae34243bb94cd0306520a007c019002a0094014802b001e115c9908497072a20a488b8015016a06bc9b980690011003e414807d25fa104412c800f002e017c02d80c71082012a015c019003e009421f8029a22e1cc431381d924ed009600a807d0ee219c433980ef004715e4000401f802a001400081370af9006600f801326e60062010c0f102b604ba003c007059e40e200cc0150b96007c00c8d750011007e00080150b96445c964848900fa15e4049894916de577c0014019802a12242e588290026006405c801d8c4a18a4004c001000a00240008005000619ec04c8439001a0ffc1fd911700fa25245b7801d264612cc27584890a3601540108259003e014c01c84d100e200ba00ec06d082d00360028001000619ec04c843907f601f4a1f800d0b1a096400f81bf091200140008003013250fc03e800d04b210e42c6801f222e1b6c6658f6316de507c00e401f8ba603e2006c001000a0026001951f013100160008093000a000c03e882900121efc2e9894927be15140ee8663257219da004c00500120eec000807d194900260068009003e04d436180cf06fe01f48be832b01150036021858d00fa3a248f782e505ce2d8ca1f818e800b010c000807d000a008c744802509960032012c327007d008e9e7854f0012009400f80230a0e1c2c09a40238c4a21a2002c015000a010c001807d00823a248f784b301b20b9424480c716c50016002802b09a20022002c005168e02ba002c009004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36839 : (runProg 6 (evenMask 217) (s36839,get4 s36839 0) p36839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7041,(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4791 u86 86),Z7845,(R u79 Z757 79)⟩,⟨Z1799,Z5609,Z1799,Z1799⟩,⟨(R u113 Z2527 113),Z6304,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,Z7163,(R u65 Z226 65)⟩,⟨Z1093,(R (R Z4944 u76 76) u86 86),Z1093,Z1093⟩,⟨Z1942,Z5753,Z1942,Z1942⟩,⟨Z2806,Z6532,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3927,Z7349,(R u1 Z426 1)⟩,⟨Z1371,(R Z5079 u86 86),Z1371,Z1371⟩,⟨Z2143,Z5886,Z2143,Z2143⟩,⟨Z3086,(R Z6747 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4482,Z7644,(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),(R Z5352 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z6891,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,Z7064,(R u65 Z31 65)⟩,⟨Z811,(R Z4852 u106 106),Z811,Z811⟩,⟨Z1826,(R Z5640 u120 120),Z1826,Z1826⟩,⟨(R u49 Z2550 49),Z6410,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z270,Z3756,Z7198,Z270⟩,⟨Z1171,(R Z4983 u76 76),Z1171,Z1171⟩,⟨(R u40 Z1984 40),(R Z5773 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u49 Z2921 49),(R Z6590 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,(R (R Z4060 u76 76) u86 86),Z7429,Z472⟩,⟨Z1400,Z5129,Z1400,Z1400⟩,⟨Z2189,(R Z5978 u68 68),Z2189,Z2189⟩,⟨(R Z3122 u116 116),(R Z6781 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z694,(R Z4580 u120 120),(R Z7679 u116 116),Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5373 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2343,Z6156,Z2343,Z2343⟩,⟨(R u127 Z3262 127),Z6916,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,Z7106,(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4874,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5682,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2634 113),Z6450,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3799,Z7233,(R Z299 u86 86)⟩,⟨(R Z1283 u90 90),(R (R Z5014 u76 76) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u40 Z2040 40),(R Z5800 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2977,Z6670,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z525 15),(R Z4179 u120 120),Z7485,(R u15 Z525 15)⟩,⟨Z1471,(R Z5150 u106 106),Z1471,Z1471⟩,⟨Z2231,(R (R Z6020 u68 68) u116 116),Z2231,Z2231⟩,⟨(R u127 Z3165 127),(R Z6825 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,(R Z4698 u120 120),Z7718,Z714⟩,⟨Z1655,(R (R Z5398 u86 86) u106 106),Z1655,Z1655⟩,⟨(R u48 Z2364 48),Z6196,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6971,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7125 u116 116),(R u65 Z130 65)⟩,⟨Z1027,(R Z4902 u120 120),Z1027,Z1027⟩,⟨Z1911,Z5723,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6490,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3866,Z7264,(R u79 Z343 79)⟩,⟨(R u26 Z1301 26),(R (R Z5033 u76 76) u120 120),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨(R u63 Z3025 63),(R Z6721 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z582,Z4318,Z7611,Z582⟩,⟨Z1502,(R Z5176 u106 106),Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z6068,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u118 Z3212 118),(R (R Z6853 u68 68) u116 116),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4752 u86 86),(R Z7756 u116 116),(R u15 Z738 15)⟩,⟨Z1751,(R Z5466 u106 106),Z1751,Z1751⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6242,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3359,Z6996,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7045,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4797 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,Z5617,Z1812,Z1812⟩,⟨(R u113 Z2531 113),Z6312,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,Z7169,(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R (R Z4949 u76 76) u86 86) u120 120),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u118 Z1958 118),(R Z5758 u120 120),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z2826 63),Z6548,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3986 u86 86),Z7361,(R u65 Z441 65)⟩,⟨Z1382,(R Z5083 u86 86),Z1382,Z1382⟩,⟨Z2147,Z5922,Z2147,Z2147⟩,⟨Z3096,(R Z6752 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),Z4518,(R Z7649 u116 116),(R u79 Z660 79)⟩,⟨Z1536,(R Z5358 u86 86),Z1536,Z1536⟩,⟨Z2303,Z6125,Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R Z6898 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,Z7071,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4860,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1831 40),Z5654,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6418,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨Z275,Z3762,Z7216,Z275⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4989 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2016,Z5782,Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6606,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4126 u86 86),Z7435,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1407 26),Z5137,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2210 u47 47),(R Z5986 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3128 63),(R Z6789 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,Z4591,(R Z7686 u116 116),Z702⟩,⟨Z1606,(R (R Z5379 u86 86) u120 120),Z1606,Z1606⟩,⟨Z2348,Z6168,Z2348,Z2348⟩,⟨(R u63 Z3266 63),Z6934,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7110,Z88⟩,⟨(R u84 Z950 84),(R Z4880 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1873,(R Z5699 u120 120),Z1873,Z1873⟩,⟨Z2664,Z6458,Z2664,Z2664⟩⟩,⟨⟨(R u15 Z309 15),Z3831,Z7238,(R u15 Z309 15)⟩,⟨(R u26 Z1289 26),(R Z5019 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u40 Z2046 40),Z5809,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u26 Z2984 26),Z6686,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4266 u86 86),Z7574,(R u79 Z555 79)⟩,⟨Z1481,Z5157,Z1481,Z1481⟩,⟨Z2238,Z6032,Z2238,Z2238⟩,⟨Z3183,(R Z6831 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z718,(R Z4738 u76 76),(R Z7724 u116 116),Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5405 u86 86) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2373,Z6204,Z2373,Z2373⟩,⟨Z3320,Z6976,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z163,Z3649,Z7133,Z163⟩,⟨Z1046,(R Z4910 u76 76),Z1046,Z1046⟩,⟨Z1922,(R Z5729 u120 120),Z1922,Z1922⟩,⟨(R u113 Z2739 113),Z6498,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z353,Z3875,Z7282,Z353⟩,⟨(R u26 Z1305 26),(R (R Z5037 u76 76) u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2125,(R (R Z5844 u106 106) u120 120),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z6731 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z588,(R Z4342 u106 106),Z7626,Z588⟩,⟨(R u26 Z1507 26),(R Z5184 u120 120),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2258,Z6084,Z2258,Z2258⟩,⟨(R u118 Z3217 118),(R Z6862 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4759,Z7762,(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),(R Z5488 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6252,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3380,Z7011,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7050 u116 116),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4828,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1817,Z5623,Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6336,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3722,Z7177,Z247⟩,⟨(R Z1154 u24 24),(R Z4955 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1968,Z5763,Z1968,Z1968⟩,⟨(R u127 Z2850 127),(R Z6560 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4006,Z7387,(R u65 Z450 65)⟩,⟨Z1389,(R Z5095 u106 106),Z1389,Z1389⟩,⟨Z2151,(R Z5956 u68 68),Z2151,Z2151⟩,⟨Z3109,(R Z6756 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z680,(R Z4542 u120 120),Z7659,Z680⟩,⟨(R Z1549 u90 90),(R Z5363 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2319 u47 47),Z6132,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),Z6905,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z7079 u116 116),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4865 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1835 40),(R Z5660 u120 120),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2594,Z6430,Z2594,Z2594⟩⟩,⟨⟨Z286,Z3767,Z7223,Z286⟩,⟨(R u26 Z1238 26),(R Z5003 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2025 u104 104),(R Z5789 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6618 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4150,(R Z7441 u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨Z1427,(R Z5141 u106 106),Z1427,Z1427⟩,⟨Z2217,(R Z5994 u68 68),Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R Z6807 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z706,(R Z4611 u120 120),Z7693,Z706⟩,⟨(R Z1630 u24 24),(R (R Z5383 u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 Z2352 48),Z6176,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6941,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R Z7115 u116 116),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4884 u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1893,Z5712,Z1893,Z1893⟩,⟨(R Z2672 u20 20),Z6470,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7245 u116 116),(R u15 Z318 15)⟩,⟨(R u26 Z1293 26),(R Z5023 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5818 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3012 u106 106),Z6700,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z567,(R Z4278 u86 86),Z7583,Z567⟩,⟨Z1492,(R Z5162 u120 120),Z1492,Z1492⟩,⟨(R u48 Z2243 48),Z6050,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3199 u54 54),(R Z6838 u68 68),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z722,(R Z4742 u76 76),(R Z7731 u116 116),Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5416 u86 86) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2394,Z6216,Z2394,Z2394⟩,⟨Z3325,Z6981,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3665,Z7144,(R Z167 u20 20)⟩,⟨(R Z1070 u86 86),(R (R Z4914 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1926 40),(R Z5733 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u118 Z2787 118),Z6512,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u40 Z366 40),Z3880,Z7289,(R u40 Z366 40)⟩,⟨(R u26 Z1309 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2134 u106 106),(R (R Z5851 u106 106) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6737 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4362,Z7634,Z618⟩,⟨(R u26 Z1511 26),Z5192,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2262,Z6098,Z2262,Z2262⟩,⟨(R u118 Z3221 118),(R (R Z6875 u68 68) u116 116),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z748 79),Z4763,(R Z7788 u116 116),(R u79 Z748 79)⟩,⟨Z1783,Z5596,Z1783,Z1783⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7026,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7057,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4842 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨(R u49 Z2543 49),Z6402,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z263,Z3739,Z7191,Z263⟩,⟨(R u88 Z1161 88),(R Z4979 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,(R Z5768 u106 106),Z1977,Z1977⟩,⟨(R u40 Z2876 40),Z6578,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4038 u120 120),Z7417,(R u26 Z462 26)⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨Z2155,(R Z5964 u68 68),Z2155,Z2155⟩,⟨(R Z3118 u116 116),(R Z6763 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z690,Z4566,Z7673,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5368 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2338,Z6146,Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z6911,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,Z7097,(R u1 Z45 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4869 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1846,(R Z5665 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2598 49),(R Z6438 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z295,Z3793,Z7228,Z295⟩,⟨Z1274,(R (R Z5009 u76 76) u120 120),Z1274,Z1274⟩,⟨(R u40 Z2034 40),Z5794,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2958 113),Z6656,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4163 u106 106),Z7456,(R u15 Z517 15)⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨Z2224,(R Z6008 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3154 127),(R Z6817 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z710,(R Z4649 u106 106),Z7707,Z710⟩,⟨(R u88 Z1646 88),(R Z5388 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u48 Z2360 48),Z6188,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6959,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7120,(R u65 Z126 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4892,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1900,Z5717,Z1900,Z1900⟩,⟨(R u49 Z2713 49),Z6478,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3860,(R Z7254 u116 116),(R u79 Z334 79)⟩,⟨(R u26 Z1297 26),(R Z5028 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2086,Z5823,Z2086,Z2086⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6714 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z576,(R Z4294 u86 86),Z7593,Z576⟩,⟨Z1497,(R Z5169 u120 120),Z1497,Z1497⟩,⟨(R u48 Z2248 48),Z6058,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3203 u54 54),(R Z6844 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4746 u76 76),Z7743,(R u15 Z728 15)⟩,⟨Z1735,(R Z5461 u120 120),Z1735,Z1735⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6224 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3352,(R Z6989 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3690,Z7158,(R u1 Z201 1)⟩,⟨Z1075,(R (R Z4939 u76 76) u86 86),Z1075,Z1075⟩,⟨Z1933,(R Z5740 u120 120),Z1933,Z1933⟩,⟨(R (R u118 (R Z2802 u86 86) 118) u120 120),Z6520,(R (R u118 (R Z2802 u86 86) 118) u120 120),(R (R u118 (R Z2802 u86 86) 118) u120 120)⟩⟩,⟨⟨Z406,Z3885,Z7331,Z406⟩,⟨Z1364,(R (R Z5054 u76 76) u120 120),Z1364,Z1364⟩,⟨Z2139,(R Z5860 u120 120),Z2139,Z2139⟩,⟨Z3071,(R Z6742 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4458 u120 120),Z7639,(R u79 Z645 79)⟩,⟨Z1515,(R Z5340 u86 86),Z1515,Z1515⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6106,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3232 63),Z6884,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4786 u86 86),Z7836,(R u79 Z752 79)⟩,⟨Z1789,(R Z5601 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2520 49),Z6290,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3437,Z7033,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7042,(R u1 Z4 1)⟩,⟨Z758,(R (R Z4792 u86 86) u106 106),(R Z7847 u116 116),Z758⟩,⟨Z1800,(R Z5610 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2528 113),Z6306,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R Z7164 u116 116),(R u65 Z227 65)⟩,⟨(R Z1097 u24 24),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1955,(R Z5754 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2814 63),Z6536,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3943,(R Z7350 u116 116),(R u65 Z434 65)⟩,⟨Z1375,(R Z5080 u86 86),Z1375,Z1375⟩,⟨Z2144,Z5890,Z2144,Z2144⟩,⟨Z3087,(R Z6748 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4494,Z7646,(R u79 Z657 79)⟩,⟨Z1520,(R Z5353 u86 86),Z1520,Z1520⟩,⟨Z2300,Z6121,Z2300,Z2300⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6895,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7067,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4856 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R Z5644 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2551 49),Z6412,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z271,Z3758,(R Z7199 u116 116),Z271⟩,⟨Z1181,(R (R Z4984 u76 76) u106 106),Z1181,Z1181⟩,⟨Z1989,(R Z5776 u120 120),Z1989,Z1989⟩,⟨(R u49 Z2926 49),(R Z6592 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4062 u76 76),Z7430,(R u26 Z475 26)⟩,⟨Z1401,(R Z5131 u106 106),Z1401,Z1401⟩,⟨Z2191,(R Z5980 u68 68),Z2191,Z2191⟩,⟨(R Z3123 u116 116),(R Z6782 u68 68),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z695,Z4586,Z7681,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5374 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2344,(R Z6158 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3263 127),Z6917,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7107,(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R Z4876 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5687 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),Z6452,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3800,Z7234,Z300⟩,⟨(R Z1285 u90 90),(R Z5015 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5801 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u26 Z2978 26),Z6672,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4254 u86 86),(R Z7487 u116 116),(R u15 Z531 15)⟩,⟨Z1478,Z5152,Z1478,Z1478⟩,⟨Z2235,(R Z6026 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,(R Z4733 u76 76),(R Z7720 u116 116),Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2365,Z6198,Z2365,Z2365⟩,⟨Z3317,Z6972,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3644,Z7127,(R Z139 u68 68)⟩,⟨Z1032,Z4903,Z1032,Z1032⟩,⟨Z1918,(R Z5725 u106 106),Z1918,Z1918⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6492,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,Z7267,(R u79 Z344 79)⟩,⟨(R u26 Z1302 26),(R Z5034 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2108,(R (R Z5840 u106 106) u120 120),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z6726 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z585,Z4322,Z7619,Z585⟩,⟨Z1503,(R Z5177 u106 106),Z1503,Z1503⟩,⟨(R u48 Z2255 48),Z6072,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3213,(R Z6855 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4756,Z7758,(R (R u15 Z741 15) u47 47)⟩,⟨Z1757,(R Z5470 u120 120),Z1757,Z1757⟩,⟨(R u48 Z2466 48),Z6244,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z7047,(R u1 Z15 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4803,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1813,(R Z5618 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2533 113),Z6320,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3716,(R Z7171 u116 116),(R u65 Z238 65)⟩,⟨Z1129,(R (R Z4950 u76 76) u86 86),Z1129,Z1129⟩,⟨Z1959,Z5759,Z1959,Z1959⟩,⟨(R u127 Z2846 127),Z6552,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,Z7365,(R u65 Z446 65)⟩,⟨Z1383,(R (R Z5085 u86 86) u120 120),Z1383,Z1383⟩,⟨Z2148,Z5930,Z2148,Z2148⟩,⟨Z3100,(R Z6753 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z669,Z4522,Z7651,Z669⟩,⟨Z1542,(R (R Z5360 u86 86) u120 120),Z1542,Z1542⟩,⟨Z2304,Z6126,Z2304,Z2304⟩,⟨(R u127 Z3251 127),Z6900,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,Z7072,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4861 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1832,Z5655,Z1832,Z1832⟩,⟨(R u113 Z2575 113),Z6420,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z277,Z3763,Z7217,Z277⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4993 u76 76),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2019,(R Z5786 u120 120),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4130,Z7438,(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1410 26),Z5138,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2211 u47 47),(R Z5988 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3137 63),(R (R Z6790 u68 68) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z703,(R Z4593 u106 106),Z7689,Z703⟩,⟨(R Z1627 u24 24),(R Z5380 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2349 48),Z6170,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6935,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z7112,(R u1 Z89 1)⟩,⟨(R u84 Z951 84),Z4881,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1885,Z5708,Z1885,Z1885⟩,⟨Z2668,Z6460,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z314 15),Z3832,Z7240,(R u15 Z314 15)⟩,⟨(R u26 Z1290 26),(R Z5020 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5810,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2986,Z6688,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z556 79),(R Z4267 u86 86),Z7577,(R u79 Z556 79)⟩,⟨Z1482,(R Z5158 u106 106),Z1482,Z1482⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨Z3189,(R Z6834 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z719,(R Z4739 u76 76),Z7726,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5409 u86 86) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,Z6210,Z2382,Z2382⟩,⟨Z3321,Z6977,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,(R Z7134 u116 116),(R Z164 u20 20)⟩,⟨Z1048,(R Z4911 u76 76),Z1048,Z1048⟩,⟨Z1923,Z5730,Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6500,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z354,Z3876,Z7283,Z354⟩,⟨(R u26 Z1306 26),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2130 u106 106),(R Z5845 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6733 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z589,Z4346,Z7629,Z589⟩,⟨Z1508,Z5185,Z1508,Z1508⟩,⟨(R u48 Z2259 48),Z6088,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u118 Z3218 118),(R Z6870 u68 68),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4760,(R Z7763 u116 116),(R u79 Z745 79)⟩,⟨(R Z1763 u106 106),(R Z5489 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3413,Z7012,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7052,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),Z4829,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,(R Z5625 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2538 113),(R Z6338 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z255,Z3724,Z7183,Z255⟩,⟨(R u88 Z1156 88),(R Z4957 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u118 Z1969 118),(R Z5765 u120 120),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4012,(R Z7389 u116 116),(R u65 Z452 65)⟩,⟨Z1390,Z5116,Z1390,Z1390⟩,⟨Z2152,(R Z5958 u68 68),Z2152,Z2152⟩,⟨Z3110,(R Z6759 u68 68),Z3110,Z3110⟩⟩,⟨⟨Z686,Z4554,Z7662,Z686⟩,⟨(R Z1550 u86 86),(R Z5364 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2326,Z6136,Z2326,Z2326⟩,⟨(R u127 Z3255 127),Z6906,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7081,(R u1 Z42 1)⟩,⟨Z864,Z4866,Z864,Z864⟩,⟨(R u40 Z1836 40),Z5661,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2595 49),Z6432,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z288,Z3769,(R Z7224 u116 116),Z288⟩,⟨(R u26 Z1241 26),(R Z5004 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2027 u104 104),Z5790,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6620 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4154,Z7443,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u84 Z1429 84),Z5142,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2218,(R Z5996 u68 68),Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R Z6808 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z707,(R Z4621 u106 106),(R Z7694 u116 116),Z707⟩,⟨(R Z1631 u24 24),(R Z5384 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2355,Z6182,Z2355,Z2355⟩,⟨(R u63 Z3271 63),Z6942,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z7117,(R u1 Z101 1)⟩,⟨(R u84 Z998 84),(R (R Z4886 u106 106) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1894,(R Z5714 u120 120),Z1894,Z1894⟩,⟨(R Z2673 u20 20),Z6472,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7247,(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),(R Z5024 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u40 Z2053 40),(R (R Z5820 u106 106) u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z3013 u90 90),(R Z6706 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z568,(R Z4279 u86 86),Z7584,Z568⟩,⟨Z1494,Z5163,Z1494,Z1494⟩,⟨Z2245,Z6052,Z2245,Z2245⟩,⟨Z3200,(R Z6839 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z723,(R Z4743 u76 76),Z7733,Z723⟩,⟨Z1712,(R Z5417 u86 86),Z1712,Z1712⟩,⟨(R (R Z2395 u106 106) u112 112),Z6218,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3326,Z6982,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z194,Z3666,Z7148,Z194⟩,⟨(R Z1071 u86 86),(R Z4916 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1928 40),(R (R Z5735 u106 106) u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u118 Z2796 118),Z6514,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3881,(R Z7291 u116 116),(R u88 Z382 88)⟩,⟨(R u26 Z1311 26),(R Z5045 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2135,(R Z5852 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z6738 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4366,Z7635,(R u15 Z621 15)⟩,⟨(R u26 Z1512 26),(R Z5315 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2276,Z6100,Z2276,Z2276⟩,⟨Z3222,(R Z6877 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),(R Z4765 u120 120),(R Z7809 u116 116),(R u79 Z749 79)⟩,⟨Z1785,Z5598,Z1785,Z1785⟩,⟨(R u49 Z2516 49),Z6276,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3432,Z7027,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7058,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4849,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1823 40),Z5631,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2544 49),Z6404,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z264,Z3741,Z7192,Z264⟩,⟨(R u88 Z1162 88),(R Z4980 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1978 40),(R Z5769 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6580,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u26 Z469 26),Z4042,Z7422,(R u26 Z469 26)⟩,⟨(R u26 Z1395 26),(R Z5124 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2156,(R Z5968 u68 68),Z2156,Z2156⟩,⟨(R Z3119 u116 116),(R Z6766 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z691,Z4568,Z7674,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5370 u86 86) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2339,Z6148,Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z6912,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,Z7098,(R u65 Z66 65)⟩,⟨Z917,Z4870,Z917,Z917⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5669 u120 120),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R Z6440 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3794,Z7229,(R Z296 u86 86)⟩,⟨Z1277,(R Z5010 u76 76),Z1277,Z1277⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5796 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2961,Z6658,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z4170,Z7479,(R u15 Z518 15)⟩,⟨Z1452,Z5147,Z1452,Z1452⟩,⟨Z2225,(R Z6012 u68 68),Z2225,Z2225⟩,⟨(R u127 Z3162 127),(R Z6818 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,(R Z4654 u106 106),Z7708,Z711⟩,⟨(R u88 Z1647 88),(R (R Z5390 u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u48 Z2361 48),Z6190,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3291 127),Z6960,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z7122,(R u65 Z127 65)⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨Z1901,(R Z5718 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2717 49),Z6480,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3861,Z7256,(R u79 Z335 79)⟩,⟨(R u26 Z1298 26),(R (R Z5029 u76 76) u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2095,Z5831,Z2095,Z2095⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6716 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z579,(R (R Z4302 u86 86) u120 120),(R Z7594 u116 116),Z579⟩,⟨Z1499,(R Z5172 u106 106),Z1499,Z1499⟩,⟨(R u48 Z2249 48),Z6060,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3208 118),(R (R Z6845 u68 68) u116 116),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4748 u76 76) u120 120),Z7744,(R u15 Z731 15)⟩,⟨Z1736,Z5462,Z1736,Z1736⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6230,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,Z6991,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3691,Z7159,(R u1 Z213 1)⟩,⟨Z1081,(R (R Z4941 u76 76) u86 86),Z1081,Z1081⟩,⟨(R u40 Z1935 40),(R Z5744 u120 120),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u120 120),(R Z6522 u116 116),(R (R u118 (R Z2803 u86 86) 118) u120 120),(R (R u118 (R Z2803 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7332,(R u1 Z414 1)⟩,⟨Z1366,(R Z5076 u86 86),Z1366,Z1366⟩,⟨Z2140,(R Z5867 u120 120),Z2140,Z2140⟩,⟨Z3073,(R Z6743 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R Z7640 u116 116),(R u79 Z646 79)⟩,⟨Z1516,(R Z5341 u86 86),Z1516,Z1516⟩,⟨(R (R Z2292 u76 76) u106 106),Z6108,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),Z6885,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4788 u86 86),Z7839,(R u79 Z753 79)⟩,⟨Z1796,(R Z5605 u120 120),Z1796,Z1796⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R Z7035 u116 116),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7043,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R Z4794 u86 86),(R Z7850 u116 116),(R u15 Z759 15)⟩,⟨Z1808,(R Z5614 u120 120),Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6308,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,Z7166,(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z4946 u76 76) u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u118 Z1956 118),Z5755,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2815 63),Z6538,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3955,Z7356,(R u65 Z437 65)⟩,⟨Z1377,(R (R Z5081 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2145,Z5914,Z2145,Z2145⟩,⟨Z3091,(R Z6749 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),(R Z4502 u120 120),Z7647,(R u79 Z658 79)⟩,⟨Z1529,(R Z5354 u86 86),Z1529,Z1529⟩,⟨Z2301,Z6122,Z2301,Z2301⟩,⟨(R u127 Z3248 127),Z6896,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z7069,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4857,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1829 40),(R Z5650 u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6414,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z272,Z3759,Z7201,Z272⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4985 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2003 u47 47),Z5777,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u49 Z2929 49),Z6598,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4082 u76 76),Z7433,(R u26 Z478 26)⟩,⟨Z1404,(R Z5135 u120 120),Z1404,Z1404⟩,⟨Z2203,(R Z5982 u68 68),Z2203,Z2203⟩,⟨Z3124,(R Z6783 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z696,Z4589,(R Z7682 u116 116),Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5375 u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2345,(R Z6160 u116 116),Z2345,Z2345⟩,⟨Z3264,Z6921,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7108,(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4877,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5688 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2636 113),Z6454,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3823,(R Z7235 u116 116),(R u15 Z302 15)⟩,⟨(R Z1286 u90 90),(R Z5016 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5805,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u26 Z2981 26),Z6676,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4262 u86 86),Z7567,(R u79 Z550 79)⟩,⟨Z1479,(R Z5154 u120 120),Z1479,Z1479⟩,⟨Z2236,(R Z6028 u68 68),Z2236,Z2236⟩,⟨Z3175,(R Z6828 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z716,(R (R Z4735 u76 76) u86 86),Z7722,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5401 u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2366,Z6200,Z2366,Z2366⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z150,Z3645,Z7131,Z150⟩,⟨Z1033,(R (R Z4905 u76 76) u86 86),Z1033,Z1033⟩,⟨Z1919,Z5726,Z1919,Z1919⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6494,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,Z7271,(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),(R Z5035 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2121,(R Z5841 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z6727 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z586,Z4326,Z7622,Z586⟩,⟨(R u26 Z1505 26),Z5178,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2256,Z6080,Z2256,Z2256⟩,⟨(R u118 Z3214 118),(R Z6857 u68 68),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4757,Z7759,(R u79 Z742 79)⟩,⟨(R Z1759 u106 106),(R Z5474 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6248,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z7048,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4806 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z5619,Z1814,Z1814⟩,⟨(R u113 Z2534 113),Z6326,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3718,Z7173,(R u65 Z239 65)⟩,⟨Z1141,(R (R Z4951 u76 76) u86 86),Z1141,Z1141⟩,⟨(R u118 Z1960 118),(R Z5761 u106 106),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2847 127),Z6556,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,Z7373,(R u65 Z447 65)⟩,⟨Z1387,(R Z5086 u86 86),Z1387,Z1387⟩,⟨Z2149,(R Z5942 u116 116),Z2149,Z2149⟩,⟨Z3101,(R Z6754 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z671,(R Z4526 u106 106),Z7655,Z671⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5361 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2313,Z6128,Z2313,Z2313⟩,⟨(R u127 Z3252 127),Z6901,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,Z7073,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4862,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,(R Z5656 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2576 113),Z6426,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z282,Z3764,Z7218,Z282⟩,⟨Z1235,(R (R Z4995 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2022,(R Z5787 u120 120),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6612,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4142,Z7439,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1413,Z5139,Z1413,Z1413⟩,⟨(R Z2212 u47 47),(R Z5990 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3138 63),(R Z6792 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z704,(R Z4609 u120 120),Z7691,Z704⟩,⟨(R Z1628 u24 24),(R Z5381 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 Z2350 48),Z6172,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3268 63),Z6936,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7113,(R u1 Z90 1)⟩,⟨(R u84 Z952 84),Z4882,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1886,Z5709,Z1886,Z1886⟩,⟨(R Z2670 u20 20),Z6462,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u15 Z315 15),Z3843,Z7243,(R u15 Z315 15)⟩,⟨(R u26 Z1291 26),(R Z5021 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5814 u120 120),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2992,(R Z6692 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R Z4270 u86 86),Z7578,(R u79 Z557 79)⟩,⟨Z1490,Z5159,Z1490,Z1490⟩,⟨Z2241,Z6036,Z2241,Z2241⟩,⟨Z3196,(R Z6835 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z720,(R Z4740 u76 76),(R Z7727 u116 116),Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5411 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2383,Z6212,Z2383,Z2383⟩,⟨Z3323,Z6978,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3661,Z7136,(R Z165 u20 20)⟩,⟨Z1063,(R Z4912 u76 76),Z1063,Z1063⟩,⟨Z1924,Z5731,Z1924,Z1924⟩,⟨(R u113 Z2744 113),Z6504,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3878,(R Z7284 u116 116),(R u40 Z357 40)⟩,⟨(R u26 Z1307 26),(R (R Z5040 u76 76) u106 106),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2131 u106 106),(R Z5846 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6735 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z590,Z4350,(R Z7631 u116 116),Z590⟩,⟨Z1509,Z5186,Z1509,Z1509⟩,⟨(R u48 Z2260 48),(R Z6090 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3219,(R Z6873 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z746 79),(R Z4761 u106 106),Z7765,(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5491 u106 106) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2510 49),Z6260,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z7015,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7053,(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4831 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1819 40),Z5626,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2540 113),(R Z6340 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z261,Z3733,Z7189,Z261⟩,⟨(R u88 Z1158 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u118 Z1970 118),Z5766,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2855 u120 120),Z6568,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z455,Z4018,Z7391,Z455⟩,⟨Z1392,Z5118,Z1392,Z1392⟩,⟨Z2153,(R Z5960 u68 68),Z2153,Z2153⟩,⟨Z3113,(R Z6760 u68 68),Z3113,Z3113⟩⟩,⟨⟨Z688,Z4560,Z7663,Z688⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5365 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z6907,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,Z7095,(R u1 Z43 1)⟩,⟨(R u26 Z882 26),Z4867,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u40 Z1837 40),Z5662,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2596 49),Z6434,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z291,Z3773,Z7226,Z291⟩,⟨Z1247,(R (R Z5005 u76 76) u106 106),Z1247,Z1247⟩,⟨(R Z2028 u104 104),Z5791,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),Z6626,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4161 u106 106),Z7448,Z512⟩,⟨(R u84 Z1438 84),Z5143,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2219,(R Z6000 u68 68),Z2219,Z2219⟩,⟨(R u127 Z3152 127),(R Z6813 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z708,(R Z4622 u106 106),Z7696,Z708⟩,⟨(R u88 Z1643 88),(R Z5385 u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2358,Z6184,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6943 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z7118,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1896,Z5715,Z1896,Z1896⟩,⟨Z2700,Z6474,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3858,Z7251,(R u79 Z328 79)⟩,⟨(R u26 Z1295 26),(R (R Z5026 u76 76) u120 120),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2083,(R Z5821 u106 106),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6708 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z569,(R (R Z4286 u86 86) u106 106),(R Z7585 u116 116),Z569⟩,⟨Z1495,(R Z5165 u106 106),Z1495,Z1495⟩,⟨Z2246,Z6054,Z2246,Z2246⟩,⟨(R Z3201 u54 54),(R Z6842 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4744 u76 76) u106 106),Z7736,(R u15 Z726 15)⟩,⟨Z1733,(R Z5447 u106 106),Z1733,Z1733⟩,⟨(R (R Z2396 u106 106) u112 112),Z6220,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3328,Z6987,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3668,(R Z7149 u116 116),(R u1 Z199 1)⟩,⟨(R Z1072 u86 86),(R (R Z4918 u76 76) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1929,(R Z5736 u106 106),Z1929,Z1929⟩,⟨(R (R u118 Z2800 118) u120 120),Z6516,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨(R u88 Z393 88),Z3882,Z7296,(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5048 u76 76) u120 120),Z1341,Z1341⟩,⟨Z2137,(R Z5854 u120 120),Z2137,Z2137⟩,⟨(R u127 Z3063 127),(R Z6739 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4423,Z7637,(R u15 Z622 15)⟩,⟨(R u26 Z1513 26),(R Z5318 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6102,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u118 Z3223 118),(R Z6880 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z750 79),Z4766,(R Z7816 u116 116),(R u79 Z750 79)⟩,⟨Z1787,Z5599,Z1787,Z1787⟩,⟨(R u49 Z2517 49),Z6280,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3433,(R Z7028 u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7062,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4850,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1824 40),(R Z5633 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2545 49),Z6406,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z267,Z3745,Z7196,Z267⟩,⟨(R u88 Z1165 88),(R Z4981 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z1980 40),(R (R Z5771 u106 106) u120 120),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2912,Z6584,Z2912,Z2912⟩⟩,⟨⟨Z470,(R Z4052 u76 76),Z7423,Z470⟩,⟨(R u26 Z1397 26),Z5127,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2157,(R Z5970 u68 68),Z2157,Z2157⟩,⟨Z3120,(R Z6768 u68 68),Z3120,Z3120⟩⟩,⟨⟨Z692,Z4569,Z7677,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5371 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2340,Z6150,Z2340,Z2340⟩,⟨(R u127 Z3260 127),Z6913,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7102,(R u65 Z67 65)⟩,⟨Z934,Z4871,Z934,Z934⟩,⟨(R (R Z1866 u68 68) u104 104),Z5674,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3795,Z7230,(R Z297 u86 86)⟩,⟨Z1280,(R Z5012 u76 76),Z1280,Z1280⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5797 u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),(R Z4177 u120 120),(R Z7480 u116 116),(R u15 Z519 15)⟩,⟨Z1465,Z5148,Z1465,Z1465⟩,⟨Z2229,(R Z6016 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z6819 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,(R (R Z4662 u106 106) u120 120),(R Z7709 u116 116),Z712⟩,⟨(R u88 Z1649 88),(R (R Z5394 u86 86) u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 Z2362 48),Z6192,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3294 127),Z6966,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7123,(R u65 Z128 65)⟩,⟨Z1025,Z4897,Z1025,Z1025⟩,⟨Z1905,Z5720,Z1905,Z1905⟩,⟨(R u49 Z2719 49),(R Z6482 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3863,Z7260,(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),(R Z5030 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2096,(R Z5835 u120 120),Z2096,Z2096⟩,⟨Z3018,(R Z6719 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z580,(R Z4306 u86 86),Z7596,Z580⟩,⟨Z1500,(R Z5173 u106 106),Z1500,Z1500⟩,⟨Z2252,Z6062,Z2252,Z2252⟩,⟨Z3210,(R Z6847 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),(R Z4749 u76 76),Z7754,(R u15 Z732 15)⟩,⟨Z1737,Z5464,Z1737,Z1737⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6232,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R Z7160 u116 116),(R u65 Z221 65)⟩,⟨Z1082,(R (R Z4942 u76 76) u86 86),Z1082,Z1082⟩,⟨(R u40 Z1937 40),(R Z5750 u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u118 (R Z2804 u86 86) 118),(R Z6524 u116 116),(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3903,Z7338,(R u1 Z415 1)⟩,⟨Z1369,(R Z5077 u86 86),Z1369,Z1369⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨Z3082,(R Z6744 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),Z4474,Z7642,(R u79 Z647 79)⟩,⟨(R u26 Z1517 26),(R (R Z5349 u86 86) u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6112,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3236 63),Z6889,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4789 u86 86),(R Z7841 u116 116),(R u79 Z754 79)⟩,⟨Z1797,Z5606,Z1797,Z1797⟩,⟨(R u113 Z2525 113),Z6298,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7044,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),(R (R Z4796 u86 86) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z5615,Z1809,Z1809⟩,⟨(R u113 Z2530 113),Z6310,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R Z7167 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4947 u76 76) u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨(R u63 Z2820 63),Z6540,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,Z7357,(R u65 Z440 65)⟩,⟨Z1381,(R Z5082 u86 86),Z1381,Z1381⟩,⟨Z2146,Z5918,Z2146,Z2146⟩,⟨Z3094,(R Z6751 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4514,Z7648,(R u79 Z659 79)⟩,⟨Z1530,(R (R Z5356 u86 86) u106 106),Z1530,Z1530⟩,⟨Z2302,Z6124,Z2302,Z2302⟩,⟨(R u127 Z3249 127),Z6897,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,Z7070,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4859,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1830 40),Z5653,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6416,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z273,Z3760,Z7215,Z273⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4988 u76 76) u120 120),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2015,(R Z5780 u120 120),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6600,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,(R Z4086 u76 76),Z7434,Z481⟩,⟨(R u26 Z1406 26),Z5136,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2204,(R Z5984 u68 68),Z2204,Z2204⟩,⟨(R u63 Z3127 63),(R Z6788 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4590,Z7684,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5376 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2347,Z6166,Z2347,Z2347⟩,⟨(R u63 Z3265 63),Z6931,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3613,Z7109,(R Z87 u68 68)⟩,⟨(R u84 Z949 84),Z4878,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1871,(R (R Z5690 u106 106) u120 120),Z1871,Z1871⟩,⟨(R Z2645 u116 116),Z6456,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,Z7237,(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5018 u76 76) u120 120),Z1287,Z1287⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5808 u120 120),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u26 Z2983 26),(R Z6680 u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4263 u86 86),Z7573,(R u79 Z551 79)⟩,⟨Z1480,Z5156,Z1480,Z1480⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3177,(R Z6829 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z717,(R Z4736 u76 76),Z7723,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5402 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2367,Z6202,Z2367,Z2367⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,Z7132,(R Z162 u20 20)⟩,⟨Z1039,(R Z4908 u76 76),Z1039,Z1039⟩,⟨Z1920,Z5727,Z1920,Z1920⟩,⟨(R u113 Z2738 113),Z6496,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z349,Z3874,Z7279,Z349⟩,⟨(R u26 Z1304 26),(R (R Z5036 u76 76) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2122,(R Z5842 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z6730 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z587,Z4338,Z7623,Z587⟩,⟨(R u26 Z1506 26),(R Z5180 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2257,Z6082,Z2257,Z2257⟩,⟨Z3216,(R Z6858 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z743 79),Z4758,(R Z7760 u116 116),(R u79 Z743 79)⟩,⟨Z1761,(R Z5481 u106 106),Z1761,Z1761⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6250,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3378,Z7010,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z7049,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4827,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R Z5622 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2536 113),Z6328,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3719,Z7176,Z244⟩,⟨(R Z1153 u24 24),(R Z4953 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u118 Z1967 118),Z5762,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2849 127),(R Z6558 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,Z7376,(R u65 Z449 65)⟩,⟨Z1388,(R Z5087 u86 86),Z1388,Z1388⟩,⟨Z2150,(R Z5954 u68 68),Z2150,Z2150⟩,⟨Z3107,(R Z6755 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z678,Z4534,Z7656,Z678⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5362 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2318 u47 47),Z6130,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),Z6904,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,Z7078,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4863,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨(R u113 Z2577 113),Z6428,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z284,Z3765,Z7222,Z284⟩,⟨(R u26 Z1236 26),(R Z5002 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2024 u104 104),Z5788,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z6616,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4146,Z7440,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u84 Z1425 84),Z5140,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2214 u47 47),(R Z5992 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3139 63),(R Z6806 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z705,(R Z4610 u120 120),Z7692,Z705⟩,⟨Z1629,(R Z5382 u86 86),Z1629,Z1629⟩,⟨(R u48 Z2351 48),Z6174,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3269 63),Z6940,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7114,(R u1 Z91 1)⟩,⟨Z969,(R Z4883 u106 106),Z969,Z969⟩,⟨Z1887,(R Z5710 u106 106),Z1887,Z1887⟩,⟨(R Z2671 u20 20),Z6464,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,Z7244,(R u15 Z317 15)⟩,⟨(R u26 Z1292 26),(R (R Z5022 u76 76) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u40 Z2049 40),(R Z5817 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3002,Z6698,Z3002,Z3002⟩⟩,⟨⟨(R Z562 u76 76),(R Z4274 u86 86),Z7580,(R Z562 u76 76)⟩,⟨Z1491,Z5160,Z1491,Z1491⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨(R Z3198 u54 54),(R (R Z6836 u68 68) u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z721,(R Z4741 u76 76),Z7729,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5415 u86 86) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2384,Z6214,Z2384,Z2384⟩,⟨Z3324,(R Z6979 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3663,Z7141,(R Z166 u20 20)⟩,⟨Z1069,(R Z4913 u76 76),Z1069,Z1069⟩,⟨(R u40 Z1925 40),(R Z5732 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2745 113),Z6510,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3879,Z7286,Z364⟩,⟨(R u26 Z1308 26),(R (R Z5041 u76 76) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2133 u106 106),(R (R Z5850 u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6736 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z591,(R Z4358 u120 120),Z7633,Z591⟩,⟨Z1510,(R Z5191 u120 120),Z1510,Z1510⟩,⟨(R u48 Z2261 48),(R Z6092 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3220 118),(R Z6874 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4762,(R Z7767 u116 116),(R u79 Z747 79)⟩,⟨Z1782,(R Z5492 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2514 49),Z6264,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,Z7023,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7056,(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4836,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1821,Z5627,Z1821,Z1821⟩,⟨Z2541,Z6346,Z2541,Z2541⟩⟩,⟨⟨Z262,Z3735,Z7190,Z262⟩,⟨(R u88 Z1159 88),(R Z4964 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1972 u104 104),Z5767,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2865 40),Z6572,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z459,Z4030,Z7412,Z459⟩,⟨Z1393,(R Z5120 u106 106),Z1393,Z1393⟩,⟨Z2154,(R Z5962 u68 68),Z2154,Z2154⟩,⟨Z3116,(R (R Z6761 u68 68) u116 116),Z3116,Z3116⟩⟩,⟨⟨Z689,(R Z4562 u106 106),Z7666,Z689⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5366 u86 86) u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2330,Z6140,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6908,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,Z7096,(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z4868,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,Z5663,Z1838,Z1838⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3774,Z7227,(R Z294 u86 86)⟩,⟨Z1273,(R Z5006 u76 76),Z1273,Z1273⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5793 u120 120),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4162 u106 106),(R Z7450 u116 116),(R u15 Z513 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5145 u120 120),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2223,(R Z6006 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3153 127),(R (R Z6815 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z709,(R Z4638 u120 120),(R Z7702 u116 116),Z709⟩,⟨Z1645,(R (R Z5387 u86 86) u120 120),Z1645,Z1645⟩,⟨(R u48 Z2359 48),Z6186,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3273 63),Z6945,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z7119,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4888 u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1899,Z5716,Z1899,Z1899⟩,⟨(R u49 Z2712 49),Z6476,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3859,Z7253,(R u79 Z331 79)⟩,⟨(R u26 Z1296 26),(R Z5027 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2084,(R Z5822 u106 106),Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6713 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z573,(R Z4290 u86 86),Z7587,Z573⟩,⟨Z1496,Z5167,Z1496,Z1496⟩,⟨(R u48 Z2247 48),Z6056,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3202 u54 54),(R Z6843 u68 68),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4745 u76 76),(R Z7738 u116 116),(R u15 Z727 15)⟩,⟨Z1734,(R Z5457 u106 106),Z1734,Z1734⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6222 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3686,Z7151,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z4920 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,(R Z5737 u106 106),Z1931,Z1931⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z6518,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3883,Z7321,(R (R Z401 u68 68) u104 104)⟩,⟨Z1343,(R Z5050 u76 76),Z1343,Z1343⟩,⟨Z2138,Z5855,Z2138,Z2138⟩,⟨Z3068,(R Z6740 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),Z4450,Z7638,(R u15 Z634 15)⟩,⟨Z1514,(R (R Z5324 u86 86) u120 120),Z1514,Z1514⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6104,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3226,(R (R Z6882 u68 68) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z751 79),Z4767,Z7833,(R u79 Z751 79)⟩,⟨Z1788,Z5600,Z1788,Z1788⟩,⟨(R u49 Z2518 49),(R Z6284 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,Z7030,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,Z7063,(R u65 Z29 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4851,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1825 40),(R (R Z5635 u106 106) u120 120),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2549 49),Z6408,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z269,Z3746,Z7197,Z269⟩,⟨Z1168,(R Z4982 u76 76),Z1168,Z1168⟩,⟨(R u40 Z1983 40),(R Z5772 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2920 49),Z6588,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4058 u76 76) u86 86),Z7424,(R u26 Z471 26)⟩,⟨(R u26 Z1398 26),Z5128,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2159,(R Z5972 u68 68),Z2159,Z2159⟩,⟨(R Z3121 u116 116),(R Z6778 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z693,Z4571,Z7678,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5372 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2342,Z6152,Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z6914 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7104 u116 116),(R u65 Z68 65)⟩,⟨(R Z939 u20 20),(R Z4873 u120 120),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5680 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z6448,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3797,Z7232,(R Z298 u86 86)⟩,⟨(R Z1282 u90 90),(R Z5013 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z5799 u106 106) u120 120),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2968,(R Z6664 u116 116),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z524 15),(R Z4178 u120 120),(R Z7483 u116 116),(R u15 Z524 15)⟩,⟨Z1470,Z5149,Z1470,Z1470⟩,⟨Z2230,(R (R Z6018 u68 68) u116 116),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z6824 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,(R Z4665 u106 106),Z7711,Z713⟩,⟨(R u88 Z1650 88),(R (R Z5397 u86 86) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 Z2363 48),Z6194,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3297 127),Z6970,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7124,(R u65 Z129 65)⟩,⟨Z1026,(R Z4901 u120 120),Z1026,Z1026⟩,⟨Z1906,(R Z5722 u120 120),Z1906,Z1906⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6484 u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R Z7262 u116 116),(R u79 Z341 79)⟩,⟨(R u26 Z1300 26),(R Z5031 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2104,(R Z5836 u120 120),Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z6720 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z581,(R Z4308 u86 86),Z7604,Z581⟩,⟨(R u26 Z1501 26),(R (R Z5175 u106 106) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u48 Z2253 48),Z6064,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u118 Z3211 118),(R Z6851 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4750 u76 76),Z7755,(R u15 Z735 15)⟩,⟨Z1750,Z5465,Z1750,Z1750⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6236,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3699,Z7162,(R u65 Z225 65)⟩,⟨Z1084,(R (R Z4943 u76 76) u86 86),Z1084,Z1084⟩,⟨(R u40 Z1939 40),(R Z5751 u120 120),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),Z6530,(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3911 u86 86),Z7343,(R u1 Z424 1)⟩,⟨Z1370,(R Z5078 u86 86),Z1370,Z1370⟩,⟨Z2142,Z5882,Z2142,Z2142⟩,⟨Z3085,(R (R Z6745 u68 68) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),Z4478,Z7643,(R u79 Z648 79)⟩,⟨(R u26 Z1518 26),(R Z5350 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6118,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z6890,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4790 u86 86),(R Z7843 u116 116),(R u79 Z755 79)⟩,⟨Z1798,Z5608,Z1798,Z1798⟩,⟨(R u113 Z2526 113),Z6302,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7040,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36839 ok36839)
