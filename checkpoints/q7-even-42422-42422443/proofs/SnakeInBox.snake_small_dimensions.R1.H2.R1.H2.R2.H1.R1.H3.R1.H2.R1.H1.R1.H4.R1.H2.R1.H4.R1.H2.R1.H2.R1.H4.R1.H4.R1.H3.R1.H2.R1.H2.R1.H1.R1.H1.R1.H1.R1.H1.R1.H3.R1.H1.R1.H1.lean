import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s22437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 927836090902626320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071978770998051014) (lf 16375513183) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124990184) (lf 127557845188696) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 927827290380107804) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254343) (lf 93467883945996) (lf 65426915254343) (lf 65426915254343)) (lf 16980599027)) (node (node (lf 1812111379) (lf 548904) (lf 1812111379) (lf 1812111379)) (node (lf 1573049) (lf 14631141466) (lf 1573049) (lf 1573049)) (node (lf 106390194929471083827036192) (lf 972870983906312228) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 17249050865)) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 1135039055815114848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638249700) (lf 134151828045866) (lf 15638249700) (lf 15638249700)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 85764591550488) (lf 57728185999399) (lf 57728185999399)) (node (lf 102158438020455122562727954) (lf 115455097012306) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 9002902918560800620594) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559941) (lf 102265520603160) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825508373) (lf 131951865233436) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769431) (lf 882786895388770324) (lf 66526963769431) (lf 66526963769431)) (lf 68726792364093)) (node (node (lf 5704491029) (lf 113261241720910) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150619963546) (lf 1080959575597514798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 882803388063301668) (lf 1925315) (lf 1925315)) (lf 3293449)) (node (node (lf 6936696433977169445004) (lf 16107462768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 12818939916) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 111063023042616) (lf 15772246187) (lf 15772246187)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810658) (lf 117659287601176) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995625029) (lf 9127100424) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 9002920938456868274236) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 138551552344088) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 13825065000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 127553281785876) (lf 67626072629275) (lf 67626072629275)) (lf 1153060609606910140)) (node (node (lf 14429642887) (lf 13087653934) (lf 14429642887) (lf 14429642887)) (node (lf 103916399599773) (lf 116562057658446) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906709733) (lf 1098987168514752548) (lf 15906709733) (lf 15906709733)) (lf 3244315)) (node (node (lf 1319063) (lf 116561319755860) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 111057050353700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091565) (lf 129754989428796) (lf 139104396091565) (lf 139104396091565)) (lf 3293515))) (node (node (node (lf 13355835527) (lf 11544059971) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 14362001432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307530437) (lf 115457848393736) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926621122649) (lf 9002983996548232970314) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 7600842263877932630150) (lf 981874339434151964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 138546787385384) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492374438441861204) (lf 9002893894868871446548) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2023663)) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 14630715482) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 11140825126) (lf 15638257831) (lf 15638257831)) (lf 3326245)) (node (node (lf 6509830169) (lf 131954482544752) (lf 6509830169) (lf 6509830169)) (node (lf 15906463941) (lf 13288333382) (lf 15906463941) (lf 15906463941)) (node (lf 16040911055) (lf 134153707094086) (lf 16040911055) (lf 16040911055)) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 783705508053106704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 909835989198389318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 15838576732) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033385995) (lf 981874338628845584) (lf 5033385995) (lf 5033385995)) (node (lf 3825623077) (lf 1134992876326158364) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038939215052822) (lf 107761535320076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16846315739)) (node (node (lf 10403094675) (lf 10939531304) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 16912842876) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 13153894436) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 51131384569877) (lf 981890282822516800) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 860268901815189512) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 101167015591986) (lf 8255283307) (lf 8255283307)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 981870486713761816) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361361107) (lf 1044953867785855064) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131093) (lf 9002956961756329164850) (lf 8121131093) (lf 8121131093))) (node (node (lf 1206980094170578948) (lf 1335320) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7852236837) (lf 85769960816668) (lf 7852236837) (lf 7852236837)) (node (lf 53332287332377) (lf 1098959680723779604) (lf 53332287332377) (lf 53332287332377)) (lf 114852675792889672121417788)) (node (node (lf 85771907383428) (lf 117660831809622) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026781) (lf 1135002771931463726) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 846777889042399268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 846763051944411276) (lf 16912769148) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687948871) (lf 1044912086343999500) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930661) (lf 12348784696) (lf 68727060930661) (lf 68727060930661)) (lf 3260741))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 11677319192) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 1044909887320260616) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896983) (lf 7969939299124273365052) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 786472) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 7231925398996240449556) (lf 999919527894007962) (lf 999919527894007962)) (lf 1056879)) (node (node (lf 48929945346069) (lf 12215148598) (lf 48929945346069) (lf 48929945346069)) (node (lf 139101174472877) (lf 13825409102) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 115454895603748) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 1269903) (lf 1135024764781297750) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 127550328922148) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484269) (lf 13153992772) (lf 16980484269) (lf 16980484269)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 10939531331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 983064) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 129751499767816) (lf 117112149942421) (lf 117112149942421)) (node (lf 66527500640313) (lf 8707908156658962727000) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389081661512728588) (lf 107212853477404) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825541145) (lf 12483657786) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1098959680724140052) (lf 1826911) (lf 1826911)) (lf 9445859000902036996286)) (node (node (lf 3959644171) (lf 954865386523361338) (lf 3959644171) (lf 3959644171)) (node (lf 1581121) (lf 16912449632) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 6936777503711955402790) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 10805813393) (lf 963849490866044944) (lf 10805813393) (lf 10805813393)) (node (lf 15839346884) (lf 778320) (lf 15839346884) (lf 15839346884)) (node (lf 1974385) (lf 134153975529546) (lf 1974385) (lf 1974385)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 119856431841296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 1062958376529264710) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395719213236274) (lf 134156257230956) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476770955) (lf 1134996725959720976) (lf 11476770955) (lf 11476770955)) (node (lf 4094058517) (lf 1135001674567352348) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002144061571270) (lf 127552744914956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2072701)) (node (node (lf 12013756563) (lf 107214062059566) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 117659287879766) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 14093533220) (lf 1990885) (lf 1990885)) (lf 3285391)) (node (node (lf 85837127663781805736280076) (lf 1135012670153392192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 882810539452432392) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 118759201898546) (lf 16040960235) (lf 16040960235)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 327704) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 1062977062656868447) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 7969903268128231079992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537246859) (lf 116561319460888) (lf 10537246859) (lf 10537246859)) (node (lf 11363716799950966112276) (lf 116559775957032) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 14564376788) (lf 101165002326036) (lf 14564376788) (lf 14564376788)) (lf 139105067180221)) (node (node (lf 116558702747780) (lf 11543511107) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723570860061) (lf 119859250413626) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 103359462211620) (lf 7047258181) (lf 7047258181)) (lf 3408145)) (node (node (lf 778273) (lf 113262784675918) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 9932890132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 107764756545596) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 103365704237196) (lf 95665565057048) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076821) (lf 7969741112153366380552) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 9002983988851651575868) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 864780749122306076) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 954876376337989672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 9002812830075578630164) (lf 53332555817045) (lf 53332555817045)) (lf 115457138689183988937637950)) (node (node (lf 48932092846101) (lf 963870386754863158) (lf 48932092846101) (lf 48932092846101)) (node (lf 1135012671898730668) (lf 14228062292) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274567) (lf 1062968266563715108) (lf 7047274567) (lf 7047274567)) (lf 3473695)) (node (node (lf 1826959) (lf 119859854639194) (lf 1826959) (lf 1826959)) (node (lf 12175328519691862294538) (lf 891817740988891178) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 127556503011396) (lf 7584210991) (lf 7584210991)) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 107212047581200) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260750) (lf 1135024762163740696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 9002839845076273135624) (lf 134704738771093) (lf 134704738771093)) (lf 113643491687329514818043960)) (node (node (lf 88520417976457) (lf 1134996726765027356) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524816023593) (lf 12886310976) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 9002983966861419020308) (lf 778319) (lf 778319)) (lf 8658067553)) (node (node (lf 10537361547) (lf 981891933633462330) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 954876377143345230) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 97867943788586) (lf 66528037642281) (lf 66528037642281)) (lf 3326251)) (node (node (lf 1335331) (lf 6420169578360718196752) (lf 1335331) (lf 1335331)) (node (lf 15839297676) (lf 14496292952) (lf 15839297676) (lf 15839297676)) (node (lf 13577312605488510992464) (lf 15570108496) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 138548129792016) (lf 31338833174565) (lf 31338833174565)) (node (lf 63227757748243) (lf 115461539381328) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662515) (lf 846774591849726002) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 11544059928) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 105563585773596) (lf 7852154901) (lf 7852154901)) (node (lf 9076798001593970114710) (lf 972854491500707852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889558109)) (node (node (lf 1946361877) (lf 107214867365946) (lf 1946361877) (lf 1946361877)) (node (lf 138001394393259) (lf 117659421818926) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 15838576676) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 88521223348365) (lf 14362894422) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259480481796) (lf 1062924286098661384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 134152364916786) (lf 16040943819) (lf 16040943819)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 100067101294616) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 6567707497755597504520) (lf 1744981) (lf 1744981)) (node (lf 138554908754132) (lf 8707908139066776682552) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 95118293082253) (lf 13087014936) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258007) (lf 954865381221548072) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 9932767252) (lf 1794139) (lf 1794139)) (lf 139104664527037)) (node (node (lf 3691175955) (lf 13087637624) (lf 3691175955) (lf 3691175955)) (node (lf 8389107741) (lf 12885688384) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1044942872669356068) (lf 7315693605) (lf 7315693605)) (lf 3227925)) (node (node (lf 188431) (lf 1135020368882270286) (lf 188431) (lf 188431)) (node (lf 127008023044231) (lf 1098959680724262932) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726061) (lf 115461338054716) (lf 15906726061) (lf 15906726061)) (lf 3342663))) (node (node (node (lf 10134560903) (lf 89619861889040) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961356) (lf 105559559241752) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045637) (lf 103363220307976) (lf 64327672045637) (lf 64327672045637)) (node (lf 1112522164304265398) (lf 1098986069003305028) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892706443) (lf 927848736091652124) (lf 13892706443) (lf 13892706443)) (node (lf 3825655849) (lf 119853210615848) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057749) (lf 7969840197942238478356) (lf 68725987057749) (lf 68725987057749)) (lf 2105535)) (node (node (lf 84628054252200188107210760) (lf 107214598307894) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 532543) (lf 131955757547606) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 103365233573926) (lf 6912794663) (lf 6912794663)) (lf 3195173)) (node (node (lf 4362346525) (lf 10939727968) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 12617244732) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 118760544075846) (lf 16175194319) (lf 16175194319)) (lf 3277139))) (node (node (node (lf 79174032212100) (lf 819744752043212816) (lf 79174032212100) (lf 79174032212100)) (node (lf 7718002739) (lf 138546787385368) (lf 7718002739) (lf 7718002739)) (node (lf 1098995421161226388) (lf 7969660049559096819724) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389615707)) (node (node (lf 87970662170764) (lf 102265520603176) (lf 87970662170764) (lf 87970662170764)) (node (lf 12886417590) (lf 105564659974208) (lf 12886417590) (lf 12886417590)) (node (lf 53332555800657) (lf 846767993437601828) (lf 53332555800657) (lf 53332555800657)) (lf 8658034753)) (node (node (lf 12550627467) (lf 102265521111098) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 9298122900026426048596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860028456) (lf 11409162282) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375413)) (node (node (lf 1368227) (lf 954842291477217296) (lf 1368227) (lf 1368227)) (node (lf 100949364644900102929465358) (lf 15570821224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 14093615186) (lf 132507192107241) (lf 132507192107241)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 94567664451600) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 909834883244310596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 129756868477016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2885787659) (lf 927831143100301328) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 954848888546983964) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106488855) (lf 97865930522636) (lf 48934106488855) (lf 48934106488855)) (lf 16980599019)) (node (node (lf 5570207763) (lf 1597480) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1409120) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 11945787428) (lf 843877) (lf 843877)) (lf 17249050817)) (node (node (lf 51129237069837) (lf 13087801408) (lf 51129237069837) (lf 51129237069837)) (node (lf 1597507) (lf 138546787582048) (lf 1597507) (lf 1597507)) (node (lf 16108036326) (lf 7969822195638356869162) (lf 16108036326) (lf 16108036326)) (lf 3473719))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 94568469200920) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953392339) (lf 1044950569250971730) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566579) (lf 7969903264829696196658) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887580933094851559428) (lf 107214866432024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852204069) (lf 10469965852) (lf 7852204069) (lf 7852204069)) (node (lf 53332287348761) (lf 891794094777729044) (lf 53332287348761) (lf 53332287348761)) (lf 114852675792889672658419804)) (node (node (lf 83418980732527781374738436) (lf 113262785298510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 95665565466670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 891810587452260388) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 720662262378037388) (lf 16107724912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369543813) (lf 891789698409218060) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234301610) (lf 12348686392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 119858310889496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045651) (lf 801715503818375176) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 972880879511273532) (lf 8121147507) (lf 8121147507))) (node (node (lf 11611119757) (lf 89620666974236) (lf 11611119757) (lf 11611119757)) (node (lf 101717107957927) (lf 14227767336) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 129752305074196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1139548161054703804)) (node (node (lf 14429905047) (lf 107214061633582) (lf 14429905047) (lf 14429905047)) (node (lf 139100906021037) (lf 117661569302606) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 972888576092618788) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 1319055) (lf 1135023667417153620) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 115455096930340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177901) (lf 134153036005436) (lf 16175177901) (lf 16175177901)) (lf 3342667))) (node (node (node (lf 11208417415) (lf 105564055560256) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 14630469656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771155) (lf 118756383326216) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528306077785) (lf 127550328897616) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 131949449314344) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 9002902902068126203924) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2023615)) (node (node (lf 6107144219) (lf 12483584058) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 138553095848026) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 127554489745446) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 4362346513) (lf 1135039058432458864) (lf 4362346513) (lf 4362346513)) (node (lf 13624713357) (lf 13556768842) (lf 13624713357) (lf 13624713357)) (node (lf 16040911023) (lf 118760812511306) (lf 16040911023) (lf 16040911023)) (lf 3211609)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192783) (lf 108864469598278) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896979) (lf 16375513180) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 89619862126608) (lf 5033517067) (lf 5033517067)) (node (lf 3825623061) (lf 837764099160358940) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748167) (lf 9395896332) (lf 119311441748167) (lf 119311441748167)) (lf 16846250203)) (node (node (lf 12013707411) (lf 131952334995496) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 113261241172046) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 13288128548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3219847)) (node (node (lf 51131384569869) (lf 105564055797824) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 74773166325768) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 103366038880306) (lf 7315742795) (lf 7315742795)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3195253) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 85768349646872) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410819158163) (lf 1062968266563772504) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566565) (lf 972875382221635634) (lf 8389566565) (lf 8389566565))) (node (node (lf 1206980094371930116) (lf 1597464) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852236821) (lf 1134992876326813724) (lf 7852236821) (lf 7852236821)) (node (lf 66526426865689) (lf 91269397528596) (lf 66526426865689) (lf 66526426865689)) (lf 114852675792886373586534460)) (node (node (lf 116558702747794) (lf 119858311487578) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723839311931) (lf 864791192066850870) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 101160438923300) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 846764701413179532) (lf 16913031292) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834057990151) (lf 105013292859412) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639371844329750628) (lf 127555697705016) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 954858784151683096) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135158293) (lf 1098953083654012936) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 9002956967253887303740) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 16107044904) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868826) (lf 7305712375291212873748) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1007735)) (node (node (lf 18143619751945) (lf 13087719478) (lf 18143619751945) (lf 18143619751945)) (node (lf 139101174472861) (lf 138552290541646) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 1098993765584617508) (lf 16443547845) (lf 16443547845)) (lf 3522845)) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694914) (lf 129749620613156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9298240007368016167084) (lf 115461874925636) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490127))) (node (node (node (lf 1122313) (lf 13087211555) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 16912449560) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 134149546344456) (lf 134704470319253) (lf 134704470319253)) (node (lf 113643749955258445950943320) (lf 9003074076237361938520) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035389081661512728584) (lf 1080971123422527516) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8120639529) (lf 954865387127341114) (lf 8120639529) (lf 8120639529)) (node (lf 794719) (lf 7969939277134040809492) (lf 794719) (lf 794719)) (lf 2105473)) (node (node (lf 6107389979) (lf 954870335869190202) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 16107110512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 6936804525309719674918) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 12953329821) (lf 79171279847440) (lf 12953329821) (lf 12953329821)) (node (lf 13557596300) (lf 14093639762) (lf 13557596300) (lf 13557596300)) (node (lf 62129856946281) (lf 14093533264) (lf 62129856946281) (lf 62129856946281)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 9664462864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1513271053890756686) (lf 1062958370959122502) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577896691) (lf 6936804531906789441586) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 89620666875928) (lf 13624254603) (lf 13624254603)) (node (lf 7852236851) (lf 8855220867485170778140) (lf 7852236851) (lf 7852236851)) (node (lf 8191327264458147414166) (lf 129751768203276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727732084845)) (node (node (lf 14161436819) (lf 100067102187574) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 131952938975328) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 14496235556) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 86322065875085) (lf 13825761358) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 891817738707189768) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 11946131506) (lf 16846266603) (lf 16846266603)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3309943) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 116553870016536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 76974940848136) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 972878680488017976) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11610988683) (lf 117658683621400) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 11543511080) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 103364025614356) (lf 14564376788) (lf 14564376788)) (lf 141304224719085)) (node (node (lf 1237015) (lf 13087637600) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 131953878499386) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 972880879511109668) (lf 7047258149) (lf 7047258149)) (lf 3457297)) (node (node (lf 221207) (lf 1080977173353726030) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 81370236551188) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 108864268189756) (lf 139104396091627) (lf 139104396091627)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 129754989961386) (lf 864791188308672536) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610181) (lf 8560036922513145774088) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 1098981670956793916) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 10940022812) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 113257751363624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 6936804515414115024916) (lf 68725987057755) (lf 68725987057755)) (lf 2105595)) (node (node (lf 48932092846089) (lf 981884785264377910) (lf 48932092846089) (lf 48932092846089)) (node (lf 1135012671898730652) (lf 138552693194836) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 1098997064119549988) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 8191210140627507527822) (lf 1135026963804553306) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 105014769614890) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 129755526299716) (lf 7449731119) (lf 7449731119)) (lf 3244369))) (node (node (node (lf 9740061028098481635332) (lf 734172510832263184) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664227982) (lf 119853210615832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 8560262102494514708488) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445145505848)) (node (node (lf 720655664502898824) (lf 1135014318951071772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023577) (lf 954868685662224448) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 11140382756) (lf 1827035) (lf 1827035)) (lf 8658067521)) (node (node (lf 12550643867) (lf 102265520914490) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 963883576398102606) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 101166478721066) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359023)) (node (node (lf 303139) (lf 85771570872336) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 14967046232) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 15838576720) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342685)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 963849491537641488) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 118753631862864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 7969840214434912895026) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 13087637528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107685) (lf 113260167282716) (lf 4094107685) (lf 4094107685)) (node (lf 1777753) (lf 9932406804) (lf 1777753) (lf 1777753)) (lf 68727329366109)) (node (node (lf 1677893637) (lf 105564660326464) (lf 1677893637) (lf 1677893637)) (node (lf 7010609527555859234970) (lf 954858786567913518) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 16375513124) (lf 1892547) (lf 1892547)) (lf 3457287)) (node (node (lf 103914654638229) (lf 14631329882) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940565910645915652) (lf 1098983321566609416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 103366441533496) (lf 16040943787) (lf 16040943787)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 129204361732267) (lf 105564659515416) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133264076883) (lf 6789068426640514777096) (lf 51133264076883) (lf 51133264076883)) (node (lf 134706416615636) (lf 9003074058645175894072) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10537279629) (lf 10939727896) (lf 10537279629) (lf 10537279629)) (node (lf 65424633159703) (lf 102261024309288) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 115458653700116) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975724)) (node (node (lf 12282159251) (lf 138550009159804) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 1062957271447273508) (lf 7852564549) (lf 7852564549)) (lf 3326229)) (node (node (lf 778263) (lf 963886881576763476) (lf 778263) (lf 778263)) (node (lf 1035945575865442498) (lf 778276) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091621) (lf 118759872987196) (lf 139104396091621) (lf 139104396091621)) (lf 3162443))) (node (node (node (lf 11208302727) (lf 89620667195420) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 105561169854488) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 107761266884616) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 8707908145663846449220) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 11745222791) (lf 11745222791)) (node (lf 3825655833) (lf 1135026961187029032) (lf 3825655833) (lf 3825655833)) (node (lf 53332555767837) (lf 9002857866071852417044) (lf 53332555767837) (lf 53332555767837)) (lf 2056439)) (node (node (lf 84628054252200188107194376) (lf 107214598504502) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516155) (lf 14362280022) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 107763280150566) (lf 16040927463) (lf 16040927463)) (lf 3227941)) (node (node (lf 6509830173) (lf 13087211616) (lf 6509830173) (lf 6509830173)) (node (lf 15772246155) (lf 13154902084) (lf 15772246155) (lf 15772246155)) (node (lf 16175194287) (lf 13288308806) (lf 16175194287) (lf 16175194287)) (lf 3342675))) (node (node (node (lf 9195012228) (lf 837759150552727568) (lf 9195012228) (lf 9195012228)) (node (lf 102816619585683) (lf 783712100156768284) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098997070629994644) (lf 9395535884) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 8389615675)) (node (node (lf 87970662170760) (lf 105564055535656) (lf 87970662170760) (lf 87970662170760)) (node (lf 12886417590) (lf 13825835086) (lf 12886417590) (lf 12886417590)) (node (lf 106390194929471084095537232) (lf 972868784883023908) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 8657969249)) (node (node (lf 14698111115) (lf 107214866939962) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151800) (lf 981902372954128470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 118758665027626) (lf 131957033582820) (lf 131957033582820)) (lf 3391797)) (node (node (lf 1400995) (lf 79171279978512) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929432590) (lf 15570108511) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419347177) (lf 127557442535506) (lf 141303419347177) (lf 141303419347177)) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 1080958478233501712) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 972885278027612228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 134154915053656) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033271307) (lf 954852740864573456) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 981870486713860124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003799) (lf 101164465455116) (lf 65426781003799) (lf 65426781003799)) (lf 16980599003)) (node (node (lf 5570453523) (lf 113260637044776) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 16107536496) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 12348489764) (lf 876645) (lf 876645)) (lf 17248952513)) (node (node (lf 33537050976269) (lf 927847087293972544) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1135039055815180400) (lf 565315) (lf 565315)) (node (lf 16108036324) (lf 972870984175124522) (lf 16108036324) (lf 16108036324)) (lf 3506487))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 783712100156669976) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092925651) (lf 1062964968028889170) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 1098976173398556722) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1206973497100812292) (lf 105564055535640) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852204053) (lf 138548935098396) (lf 7852204053) (lf 7852204053)) (node (lf 66526426882073) (lf 81369229459476) (lf 66526426882073) (lf 66526426882073)) (lf 114852675792889672658419772)) (node (node (lf 117108525670547) (lf 116561320181844) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 1080959576134516782) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 97861903990820) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 846764701413228692) (lf 1335416) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1026937276495052932) (lf 945832893937762316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 115461069619256) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 11543511064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995624981) (lf 828737101985251336) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 103360267681852) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 94568940011548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669491) (lf 14362001448) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 134150351650836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609204256956)) (node (node (lf 963870385950048390) (lf 878304194132918326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021021) (lf 13825212494) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 134148203872292) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 1564833) (lf 981902379597906006) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 118753631862820) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 108864805060676) (lf 16980484325) (lf 16980484325)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 786456) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530389) (lf 9127559176) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306077753) (lf 1099008059235991632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 89620667432988) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543129) (lf 11678351406) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 7969903248337021779988) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1958111)) (node (node (lf 3959644179) (lf 927843788759089210) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 16107044960) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3227943)) (node (node (lf 6509830161) (lf 138551552344184) (lf 6509830161) (lf 6509830161)) (node (lf 15906463885) (lf 655423) (lf 15906463885) (lf 15906463885)) (node (lf 16040714415) (lf 13556744266) (lf 16040714415) (lf 16040714415)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 113259361976336) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412305) (lf 108858027245638) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896947) (lf 129757942218856) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 89619862323216) (lf 9597722763) (lf 9597722763)) (node (lf 7852204083) (lf 11544002588) (lf 7852204083) (lf 7852204083)) (node (lf 135804250415303) (lf 118756651761676) (lf 135804250415303) (lf 135804250415303)) (lf 16846119099)) (node (node (lf 14161191059) (lf 10939727912) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 1080977171810222158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 13556596772) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 85835946946058649289785356) (lf 105559559266368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 860280996443275272) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 107764085456946) (lf 7315742763) (lf 7315742763)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1134992876326060056) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 127550328922204) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566549) (lf 9002983983354093436978) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321394720907) (lf 113260637044760) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852040213) (lf 102266124582952) (lf 7852040213) (lf 7852040213)) (node (lf 66526963769369) (lf 6936723450620822208532) (lf 66526963769369) (lf 66526963769369)) (lf 139105067245805)) (node (node (lf 116558232961156) (lf 119859855065178) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094124061) (lf 981884780768084022) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 1044936275599491108) (lf 7315726437) (lf 7315726437)) (lf 3326221)) (node (node (lf 270363) (lf 963883580894396494) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 81370236092436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868458) (lf 129754720993336) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 95663954444312) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076869) (lf 91268592222216) (lf 51133264076869) (lf 51133264076869)) (node (lf 113038991888536552793096246) (lf 972880879779774524) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5301985295) (lf 837759151358033948) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 983080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331803290) (lf 7748434233061047418900) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 974959)) (node (node (lf 31337759285257) (lf 927841589735833654) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100905906333) (lf 14227865684) (lf 139100905906333) (lf 139100905906333)) (node (lf 7449944167) (lf 118753430536228) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 1237135) (lf 119857706958938) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 860288695038050342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 118760409858116) (lf 1957999) (lf 1957999)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 138549404860483) (lf 13745036271623) (lf 13745036271623)) (node (lf 855780147877691534) (lf 116556286296088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771141) (lf 9002812823478508863496) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445950943288) (lf 9003074085033454960744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389081661512712200) (lf 89620667629596) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8120639513) (lf 981886984891613242) (lf 8120639513) (lf 8120639513)) (node (lf 778331) (lf 9002956945263654748180) (lf 778331) (lf 778331)) (lf 8658067577)) (node (node (lf 85232590957988797898440714) (lf 963877535123947578) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705601592) (lf 138554572243056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 8560118003799113007142) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331)) (node (node (lf 12953329809) (lf 79172890460176) (lf 12953329809) (lf 12953329809)) (node (lf 15839346828) (lf 14496235583) (lf 15839346828) (lf 15839346828)) (node (lf 62129722695761) (lf 14496235600) (lf 62129722695761) (lf 62129722695761)) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 131951059927056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513262256791076880) (lf 111063492853834) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846332147) (lf 828760193340211250) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 107212852920344) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 783712105122873372) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571222) (lf 134149814779916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732084829)) (node (node (lf 1220629) (lf 107214598930486) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 11543707744) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 753700) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 103914386186389) (lf 13826023502) (lf 103914386186389) (lf 103914386186389)) (node (lf 1459221260487139394) (lf 74773166784520) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726091) (lf 127555295051826) (lf 15906726091) (lf 15906726091)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 8053391384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 666607514057605128) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513980628) (lf 1098979471933440056) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86321394720901) (lf 117660831105048) (lf 86321394720901) (lf 86321394720901)) (node (lf 30239992635415) (lf 11677319208) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777878) (lf 107762072190996) (lf 1777878) (lf 1777878)) (lf 141304224719037)) (node (node (lf 3691192343) (lf 131952939393136) (lf 3691192343) (lf 3691192343)) (node (lf 8389140541) (lf 12483231802) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 945863679390810148) (lf 7852630117) (lf 7852630117)) (lf 3490065)) (node (node (lf 221199) (lf 113262784872526) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1044916484390510612) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 111063291478076) (lf 16175177963) (lf 16175177963)) (lf 3260743))) (node (node (node (lf 79187223900077411688054791) (lf 3506559) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 129753983303820) (lf 100063611633688) (lf 129753983303820) (lf 129753983303820)) (node (lf 48933972254741) (lf 97865662087176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7969939303522319876164) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 13087506460) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 1080980466318344232) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 828743700665794580) (lf 53332555816989) (lf 53332555816989)) (lf 2105591)) (node (node (lf 84628054252200188107210772) (lf 981891933365026870) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1135011022429847708) (lf 119861129461846) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986798663) (lf 1062977062656868388) (lf 7986798663) (lf 7986798663)) (lf 3522847)) (node (node (lf 2214830105) (lf 1135026965952036954) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 12819251250) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 134153572876356) (lf 16175194347) (lf 16175194347)) (lf 3162451))) (node (node (node (lf 79174032212100) (lf 89619861667856) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 1135026961187029016) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 9002983960264349253640) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 113643749955257345633878072)) (node (node (lf 720655664502898824) (lf 11544059944) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279021593) (lf 981890283426496576) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 801731996492808228) (lf 1827031) (lf 1827031)) (lf 8658034801)) (node (node (lf 14698127515) (lf 107214866743354) (lf 14698127515) (lf 14698127515)) (node (lf 106115557171361) (lf 113257751511118) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196222757368004648) (lf 103365502009386) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506479)) (node (node (lf 319523) (lf 864770297587630096) (lf 319523) (lf 319523)) (node (lf 44535523139655) (lf 778332) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 16375513168) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 963849493148254224) (lf 57727112241189) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 12818546768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315699) (lf 7969876243231931924530) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 107214061027352) (lf 1155085) (lf 1155085)) (node (lf 4094107669) (lf 119857237147676) (lf 4094107669) (lf 4094107669)) (node (lf 53332287348821) (lf 801722100888141844) (lf 53332287348821) (lf 53332287348821)) (lf 68727329366077)) (node (node (lf 5704458261) (lf 1409187) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 963865984212058158) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 828760191729549348) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 103914654638221) (lf 1335392) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 666609717040283660) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 107764488110136) (lf 16846250187) (lf 16846250187)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 1409048) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933972369477) (lf 9002677715489687502856) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135041812513980628) (lf 7969876248729490063420) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 11611021453) (lf 13087211544) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407855654) (lf 12885426216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978123) (lf 118757188632596) (lf 67626206978123) (lf 67626206978123)) (lf 9445872513900345131196)) (node (node (lf 14429642899) (lf 138551552737404) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187741) (lf 138551351017536) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 1098986069003108388) (lf 7852564517) (lf 7852564517)) (lf 3424537)) (node (node (lf 86441664369572614215221262) (lf 981901280086278228) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 105015708942372) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177957) (lf 12617220156) (lf 16175177957) (lf 16175177957)) (lf 3195211))) (node (node (node (lf 13355786375) (lf 10939293736) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 13825064984) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 108860778528776) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393817) (lf 1098987168514932806) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13892706439) (lf 963859940924637212) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 131948912312360) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057693) (lf 7748515297854340235284) (lf 68725987057693) (lf 68725987057693)) (lf 2056431)) (node (node (lf 1269787) (lf 1135007172595253302) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 14630518874) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 11140726822) (lf 16577798375) (lf 16577798375)) (lf 3260709)) (node (node (lf 2214797329) (lf 138549404860512) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 13154115652) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 127556637229126) (lf 16040943823) (lf 16040943823)) (lf 3359063))) (node (node (node (lf 9664798854) (lf 864780748316999696) (lf 9664798854) (lf 9664798854)) (node (lf 133603213631667) (lf 837755296490520604) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 972854491231846412) (lf 1761367) (lf 1761367)) (lf 8255332443)) (node (node (lf 87970662154376) (lf 327715) (lf 87970662154376) (lf 87970662154376)) (node (lf 1515702) (lf 14228488276) (lf 1515702) (lf 1515702)) (node (lf 106390194929471084095537184) (lf 1044926379994693668) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8657969217)) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 119854821277786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131957033582820) (lf 11409260586) (lf 131957033582820) (lf 131957033582820)) (lf 3359031)) (node (node (lf 1466531) (lf 1134986279256391696) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 15839256684) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 134154512400466) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3473761))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 95667175669776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 1044942872669577284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663525096) (lf 15570108508) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2885902347) (lf 963859940119330832) (lf 2885902347) (lf 2885902347)) (node (lf 4094107699) (lf 85768349745180) (lf 4094107699) (lf 4094107699)) (node (lf 103366625961301253300994070) (lf 103363488743436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980598971)) (node (node (lf 10134659219) (lf 119857706909736) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 1409144) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 12616957988) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 51129237020685) (lf 963875884313002048) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 127556167467103) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 9002983978956046925866) (lf 7449976939) (lf 7449976939)) (lf 3522871))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 10469212184) (lf 57728185999397) (lf 57728185999397)) (node (lf 118211795902611) (lf 118753631895640) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389599349) (lf 7969939293626715226162) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094371930122) (lf 107215269134360) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4093943829) (lf 981870488727535644) (lf 4093943829) (lf 4093943829)) (node (lf 66526963769429) (lf 972858889278357524) (lf 66526963769429) (lf 66526963769429)) (lf 114852675792889672658288700)) (node (node (lf 117108525670533) (lf 117659288232022) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575931) (lf 9298239972726016966702) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 972875381952888868) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 846764701413228684) (lf 1597560) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 972854491702034444) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 118759604551736) (lf 68727060930667) (lf 68727060930667)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 11543707672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 972852292208590856) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147447) (lf 1098981670956695612) (lf 8121147447) (lf 8121147447))) (node (node (lf 1171471) (lf 107213927710748) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 14630469672) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868874) (lf 6789203541226405904404) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1056887)) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557073053) (lf 131955220676686) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 972892974139195428) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 1269911) (lf 117660831187030) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 6376095780) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 111063828348996) (lf 15906676909) (lf 15906676909)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 113260637044803) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 16107044888) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 127552476479496) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305946681) (lf 9002984000946279481426) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44532435656717) (lf 85768349966364) (lf 44532435656717) (lf 44532435656717)) (node (lf 8120705081) (lf 100067101835318) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 9002920916466635718676) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1958079)) (node (node (lf 6107127827) (lf 927848738104918074) (lf 6107127827) (lf 6107127827)) (node (lf 1564847) (lf 983136) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 134151559610406) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 6510092321) (lf 9663873040) (lf 6510092321) (lf 6510092321)) (node (lf 15906414733) (lf 1564752) (lf 15906414733) (lf 15906414733)) (node (lf 8855513644349823500462) (lf 129755928952906) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 116557896908816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434513) (lf 1044943972181205062) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 134155988795496) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 107212048367632) (lf 10403029131) (lf 10403029131)) (node (lf 4094058533) (lf 954857689472204828) (lf 4094058533) (lf 4094058533)) (node (lf 119311441649815) (lf 9395994636) (lf 119311441649815) (lf 119311441649815)) (lf 9298289549712696230074)) (node (node (lf 12013723795) (lf 138549404860456) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 117659287683158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 655396) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 85837127663781805736280084) (lf 107215269593152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 12818907144) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 11946033202) (lf 7181262891) (lf 7181262891)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3342709) (lf 4630585349) (lf 4630585349)) (node (lf 32438747488267) (lf 105557411561496) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 129749620613212) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 7969876246530466807864) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940491) (lf 113262784528408) (lf 9731940491) (lf 9731940491)) (node (lf 11363716799950966112292) (lf 1409064) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12691900407449987498068) (lf 97866467393556) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 139105067245757)) (node (node (lf 954848892909928580) (lf 11544060000) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107771) (lf 1135007169977778230) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 1098979471933243428) (lf 7852597349) (lf 7852597349)) (lf 3375377)) (node (node (lf 270359) (lf 113260637192270) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 765693306889125908) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 134152767569976) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162439))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884109) (lf 1080959575597105176) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327672078421) (lf 6789149491433807593480) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 8707836083671761879100) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 878304192388087836) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 16912449576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 7969795161945964691476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 909375)) (node (node (lf 48929945329673) (lf 954870335600754742) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044787617948) (lf 131955623329876) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7986815079) (lf 1044953867785797668) (lf 7986815079) (lf 7986815079)) (lf 3440927)) (node (node (lf 1564815) (lf 119859854442586) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 846770194809847850) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 13154091076) (lf 7584211023) (lf 7584211023)) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 89619861536784) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664260774) (lf 1135023662652096536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 8560117987306438590472) (lf 119311307415701) (lf 119311307415701)) (lf 113643749955258445950812216)) (node (node (lf 79724190736521) (lf 107212853674012) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953443865) (lf 102266124894266) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 972858889547218964) (lf 778327) (lf 778327)) (lf 8658067569)) (node (node (lf 10537361555) (lf 981886984287633466) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 16912449656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 8560262118987189125158) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 105563922071696) (lf 702640709391581200) (lf 105563922071696) (lf 105563922071696)) (node (lf 129755929673868) (lf 14497079384) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991999184976) (lf 753744) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 9664659472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 1044946171204460618) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7969822200036403380274) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 10939072536) (lf 11476885643) (lf 11476885643)) (node (lf 7852154917) (lf 819740900531290140) (lf 7852154917) (lf 7852154917)) (node (lf 9076798002144061472918) (lf 7969840193544191967244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732019293)) (node (node (lf 1946329107) (lf 102266125443130) (lf 1946329107) (lf 1946329107)) (node (lf 103916399583387) (lf 837765196256067630) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 15570108452) (lf 1925351) (lf 1925351)) (lf 3326211)) (node (node (lf 103914386186381) (lf 14228676692) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459212463387459588) (lf 1044909887320743944) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726059) (lf 129754318340146) (lf 15906726059) (lf 15906726059)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 102816082665643) (lf 138546786926616) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 81372987424776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 9002983986652628320312) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940485) (lf 119859854393368) (lf 9731940485) (lf 9731940485)) (node (lf 65424633258023) (lf 12482723880) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777876) (lf 108861583835156) (lf 1777876) (lf 1777876)) (lf 141304224653501)) (node (node (lf 5838675991) (lf 11544060024) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311901) (lf 113262583201856) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 972885277557686308) (lf 7315693637) (lf 7315693637)) (lf 3522833)) (node (node (lf 778267) (lf 1135020366734786638) (lf 778267) (lf 778267)) (node (lf 118211393151111) (lf 1062930883168428052) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 12617121852) (lf 16980484331) (lf 16980484331)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 12885426200) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 101164197019656) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 9002983993249698086980) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 116556286296104) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 846758099175309332) (lf 68725718605853) (lf 68725718605853)) (lf 2105583)) (node (node (lf 84628054252196339615170568) (lf 100066497658934) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135012671898615964) (lf 14362083414) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7986798631) (lf 101166210285606) (lf 7986798631) (lf 7986798631)) (lf 3178789)) (node (node (lf 2214830097) (lf 131954482479200) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 12819300408) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 13288210502) (lf 16175194343) (lf 16175194343)) (lf 3227987))) (node (node (node (lf 79174032212100) (lf 94568939913232) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959840787) (lf 131948912312344) (lf 3959840787) (lf 3959840787)) (node (lf 972894631594852500) (lf 81373255860236) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056315)) (node (node (lf 79724123619464) (lf 100066497314856) (lf 79724123619464) (lf 79724123619464)) (node (lf 12886417590) (lf 105564659777600) (lf 12886417590) (lf 12886417590)) (node (lf 1827023) (lf 828753594659684388) (lf 1827023) (lf 1827023)) (lf 8658034785)) (node (node (lf 14698111123) (lf 1080966176089964602) (lf 14698111123) (lf 14698111123)) (node (lf 141300197728441) (lf 1135020364117311566) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282196226605860044840) (lf 107763548586026) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3522863)) (node (node (lf 352291) (lf 9664004112) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 15570108479) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188991568) (lf 118761349382226) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 79172891050000) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 134153237332048) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 9002893911361545863218) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 107214597963800) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852236857) (lf 10469769244) (lf 7852236857) (lf 7852236857)) (node (lf 66526426882133) (lf 828743699055018004) (lf 66526426882133) (lf 66526426882133)) (lf 68727329235005)) (node (node (lf 1946329093) (lf 1597612) (lf 1946329093) (lf 1946329093)) (node (lf 9224227824150620029082) (lf 963865985822670894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 846774590507466788) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 103914386137229) (lf 1597536) (lf 103914386137229) (lf 103914386137229)) (node (lf 15369674949) (lf 860280996711710732) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 108863999754296) (lf 16846250155) (lf 16846250155)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 116559775957016) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610195) (lf 747672307484622856) (lf 64327403610195) (lf 64327403610195)) (node (lf 138554908639444) (lf 7969903270327254335548) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10537246853) (lf 138549404860440) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 954868679756480552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 9932865556) (lf 51133398212635) (lf 51133398212635)) (lf 1153060609606975676)) (node (node (lf 12282159239) (lf 11678277678) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472891) (lf 954868682172563520) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 972886377069330468) (lf 6778560549) (lf 6778560549)) (lf 3490073)) (node (node (lf 1319067) (lf 116561319559252) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 108858027065380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980517101) (lf 127555966140476) (lf 16980517101) (lf 16980517101)) (lf 3244363))) (node (node (node (lf 11208351879) (lf 13087637539) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 14227767320) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 9127460872) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440295513) (lf 972888576361168970) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892968591) (lf 963877533110681628) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558569) (lf 8053850152) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556701) (lf 7969876226739257507860) (lf 68725718556701) (lf 68725718556701)) (lf 2056383)) (node (node (lf 1946378259) (lf 1135014320695902262) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 131956025983066) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 118758396592166) (lf 15638257863) (lf 15638257863)) (lf 3309861)) (node (node (lf 4362346521) (lf 138551552344160) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 13289119814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 129755660517446) (lf 16040943791) (lf 16040943791)) (lf 3424599))) (node (node (node (lf 9664798852) (lf 10939924496) (lf 9664798852) (lf 9664798852)) (node (lf 837769598262853778) (lf 10469310492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 91268860657676) (lf 48934106587207) (lf 48934106587207)) (lf 8255135803)) (node (node (lf 1204243) (lf 1335336) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 14362706006) (lf 12886417590) (lf 12886417590)) (node (lf 106390194929471084095471648) (lf 11408850980) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8657838145)) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 1135026961187274842) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131957033582820) (lf 127554758180906) (lf 131957033582820) (lf 131957033582820)) (lf 3408183)) (node (node (lf 2751766533) (lf 11543904272) (lf 2751766533) (lf 2751766533)) (node (lf 131405532684431) (lf 15838576735) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837160) (lf 14496268376) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p22437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4e1b282d286470d8c191431d86c60c7218dc363063508560fc8214842307e4108421783f2085a122c1fb048909fe0fe827e850707f4141420f83f2083a1e0c38f0781126627a8498892f13d424b449589ea1252167c365059d29561b18a54850307f4140428583fa0a12123c1fb048d0efe1c783be87770e3c1dd43bd871e0ef221ac3930869124627a8490892713d4249437b86c20dea1bcc36106f13d962ec8a5a899f13cc26744cb89e6132a264c4f30991133627984cc87870e3c1e14f1783f63c5a77bc1eb1ded3a5e27a8e969d8707f47614e9f86ca3a7a2d8c1f90b613d8e2a186369ec303ec02f82129ebf05547aec7fb0e7b20e439e4f5b9a363d6634d8d149eaf043409741d183a21ba27aac5190c6d1e0641c87809ea7176c2ff4f5180de315a7a7c17303413d360f5837e9e97017c7a4821284d71ba413581d28787019c2b583c29e93036c06b802487370e141cd4f478a3600641094e5589d61bfc27e4cdd997e36f40c28c8e847b05e411e444b889610fc22b845319b9112e72a844b088e337a72acceb08be3952219c39308653d161b380d302613d0e0b0818e9e8315042c04f358dee129c26d8f351e7f076c401818f0e971e843a54f2f83ce3cba79ec687063914062758500874b01041d24f3b8ac2160279cc5d70baa14a279bc7fb106f20e441b4f3589d6076c26d84fc9e6715842be44338c3e044c2194f3194d201bc50b4f2f89d61bfc27e8ecd06e10c7e1b1831e8ee31e4c3b84f2d8022006403a4d359a6a110421d8d369a6b351c2268d349e5715a42b286e89e530e4c08684329e4f1a1c18f4ec58e023b121bec70306f93c961c984328e431fd43904f23807e01ea790c2d1027e01ea78fc38f0abe0efa746c1f90ac208423b9ce8d0ee51c6606482628c1b155c30682b70a16082438c880c9e3b07a41a28f1886430d8c1904f1b86c61a1c1904f1982e6069a78bc5a10132091278ac6ed0c4e1a9a789c1e9017203e2139c36704e53c461b081eb06f13c3e1378f0d8bc6177c2944397870a0e5a785c1f7010608d2784c4a509462d9a783c53107353c1662b80e519093c0e6588c57029e369a780c6ef0d4d3bfe1b186150c320c7277ec1f7011608d21cec53707391dae29b858d070a07dc0418035046a1dac1ce47ab8fea1eaa576c5470d7218da39dc7930e7520262b58aec8edb129c27e47658e061b02399c41103ca1bec27585d106be032418187f70ffa213c411874d0ee6213439988211df6098c07480eb0be617d411685530096020c014858d0a5a08d43b7876d0fea20c438988090eca001c28582090272192c0de86d102ba19dc1904efb8ba20d7c06482609df3034c07c4ef786963bd6381837e9de71bcc1b74ef189d61bec20884fe9ddf07b41bf4eed870a14dc1cc40fd811608ca07bc0fd038603da775c0d501e93ba6684821b1ab510de0898436857f0d7415f471f8e3e1e92764c3591d913b9e01783989dcb1e54771c84f0ee53b863fc8edf908e1d12340c6830d0214a276ecd0f1aba086c62f421383f2084a576c1f915d90e061b083809db7150c2be4ed98d0a1b0276bc1ed01f93b560b184c49da717442fa440589ee037c2024ed18d1210a42654ecf89d6079c76484ff1d9b1e743ffc8010ffd3b2e0f680fa9d93079c1b94ec78cfe05ac1864ec58baa1ba2761c61f02260a0a0d5c0d303da03ca0d4c1a9037e06aa753c50b1d4e16ba760c55900a60eca75fc20100e23af63ac871f90821c7a75dc5db0c053ae60218eb7833e04a275ac6870dd13ace38086ba9d633a843ad4eaf8d0a1aea756c18102513aae1148200902f1a6c2d7470f8e1e205c2d54ea98e121e8a753c813107e2012752c3990b5e3a8e3d38ea19062205a74ec19d01e203123b5ce9d0ed538de14b8e369d3f195c0a182ce9d3b20fc3d14e9b8026002c03b4e998bf617e43744e978cae050c24a47bb81521eec41f87249d2b061c0554e938e7e200441d4e918bb2180a098c5db04e504ae34284ca80ff04c4006812a80fb01fc004807c8b6315841638063042916b62d885050b59181e08481288c03180436b86068d8b162c2d745078a0e15ca084c109020e074a202c5e5080909c61b382708d871b0c36986c49cfb07f473e476989ee101238cc7190ed11ede3fa87b69d1f1b442fa884d1d1b213c40f47af907e1eea384c7090f5d3a2e41f876a9d131ec43de47c18b1a1f023ecc0c5003604a2388c7110fb1203e2ba870b8e16203a284c5750a1218ba3d8c70b0f611f0640985ae84db0d9c13647158e2a1f02743c6f50cdd3a162378e828ec720fc3b14e83871a0e92740c10d08ca04ba076c0ed1cff1ff4595c8230e652bde09e814100492bd609f813b00490dfe1b0837e95e703240754aef8c0615043024aed80ce085252dc4f307a6101252ac33d03d60dfa529c789109e210a1b8c35906e118fe08582828c7318fc288863885af0b5c52a82ed05ba294a52ac2d716560b6c52d42d785ce0b5c1728a5495d72bcc1938aed15de13445754af395e62bd42688af69cfb042c30c82829cef07040e381a69ceb05cc0b88e768db3070c0e481a6840307cc100423d8db21b4c11e8320853f39d414f829b1a3539ee36c86d302e60c7a73ccd07052e362a73bc10b004a14941424e759a0a0aa46d74e7385ca0b9c45e4e71808604ba737c1e706dd) (q (ReplayFast.packedGroup 6 0x3eea7bac0df1ee940ae05290298e5a1eb20afc11702bd409e38587a49dd702ec7755025807e3b3c0125023839203ea7d5c6851f5540862398e829f1b079c7c6501f821604b23efc50f0a3e18ea243c4a3026e140424387df0ff540763f487f8a0370dc480cc1910e921e7280bc0cb01d13f9638085c11d753eee7dd823706fe06fc0e18fe4a02b082c13d80249ddf1c147774fe382c23f8a809c16f02e200927f1c3311fc540460f68ef4a01f05d40d3474d96561d32806c7e90f8d402e40f85f2a01305bc09281a49ebb14047ae815aa00f1b5436d86c0a00b16bc801c72d1035400632786e89fff174c1fc4ffd8c361ba27fdc1eb1ff31c141bf42618ba609827fbc1eb1e313fd638587589fe71e747f8c7ff0a011d3e38a874e9fdf017403b4fed8846132c36d84949d2b03242e88e949fd70cdc37983709fd303240744fe789ba1bc427f4fbb846e1b4c36b832103923eea769c7fd10422cac3fb8ee3019217447698719044603aa7f2cfbb0dba0c827f1c67b061d3f862cb82409fbf152c7414fdd8de63f627edc7050c093f661b886a91faf20743cb4f918e023e427b2cf6507a6037406c84c908560092393c0a90aea1c2c3934fd58d0a3f4e0ba8faa9eff3dfc2f94fd18a023d740ac4fcf817e049c0d14f3d8df63cf477845df84da09cc2ef82449f9b1a147d84fcb8ec21eb27e4cee30e5d3df61b78f7d02b13f1e06683fa9f8b1a34267415f82be063a7e1c5c30c013f062088f8c9f13173c7c44fbf81923ef61b88f9d01d1212e2e8884a9f7708dc138484b9f42209c2f9474b8e96212a7b5c1911ed603a2789c0d31e253ee602d82129f6f3cf427f4fb58ac2084a7d9c17509993ec621184c69f5f173c1fc40f5839203d27d6c16309ae19e42624fab87a613327d4ceb10b5d3e560ed8f949f4f03547d2c0bb01f13e8e41285f48d930f4c2fbc17d0d1a13322f8c5f70d9217c27d0c1d91f3f1bf41b84f9d8e6a1e727cdc0d304e13e6637f83709f2f171431986ba9f2b3bc47c9cee103213e462df8e909f1f034c7bb4f8d8dfe0dc47c5cecd09fd3e2606583f89f0f150c2c04f85904217d27c1c0bd07e13e0634284cc904f1e7c4134f7f9ef214027bec73f0f393dee27f8f798ffe20927bbc5db04e13dd62f282709ee7174c1314f718a8a3dbe2af85809edb03ac73ace750be93dae59587469ed31c443d44f4b8cf2130a79ec6a91e4320743fc4f0f9de23c1e73f80ea9de7088c68b4ee78ee21d4276ac7170fed3b3e02b805903a53b16389874e9d4b15042be40ed882203b47784e9d837a201a74ac0e90be639d639b88269cdf17642034af3819603aa42bcd090a76346a42ac5db04dd214e089861f050921460048015025d213e35385350d511cce1b1873284d70d9c135452f870a3a92284c52f0a1121361b28f208c1b07d4306484786ce3c3a422c1f91e951db637b876c908300c474a48178a6a205a41fc3591d9d20e60fe8e74906700bc78348318d063b1238cc35f0e3120b61ac8ef2873b0e141ce4829870a3b9a07ec58f01f9208e3828602900313b476a47f5807a3a721b9c35906e509861af8260846b07dc11a423383ee08ca3f5c1e315e513fe27584fe875b0e1c1d643b3870e0eca160c35d058108260fa8208840f07d4103426386be098a1e7c389079d0af61ae82bc86170d6c18547a186b239ba1b7c35906dd0db61ac836c86d70d641b54399870a0e621cac3850729107e1c5841e875f0e1c1d743b1870e0ec220dc38b083510761c5841c898b13b426243f989e20fe23a0c7a10e811e7e3d0879e8f231e843c847878f421e1a3bbc7a10eed1cde3d08736837b20040de474990021d223e5c8010f951e4e40087ea8e6b200439a473f90021cfa003c793000d1d863c987608e5b1e4c39647238f261c8a389c7f50e251cae3fa872a80ab208c02a4821904620823e4c8230f911f7e41c87de903b211c42247e9908e1fa23c5c8470f151dee423877a8eab213c3aa4717909e1c5a3f3c84f0fcd1f7642787dc8f8b213c3e24789909e1e223bec84f0ef9203640e882c8fe320743f847e5903a1f920b6c83102d91fbe41887ee8fa720c43e947bf90621efa394c8310e511f8e42087e28fa321043e84753907e1d4a383c83f0e0d1f5641f87d48da3214c368480b90ae1b42403c8550da1201642886d08eab2134368464d90661932308c8290c21142e403850a8ea720142854751901a142a3a7c80b0a1506f63a981bc8e9b1d440de47418eaa06f238dc74f03791c5e3a681bc82db1d040b640558e360152003c717000d1c4e38980068e1b1c3400347078e0e001a3a2c1db09d613fc3fc88470e8a05840c788450cf61a9c3fb884f0f120a64186c35b06190c3e1ad830e898713b4261448789de121a244c4ef09110fee27883fa879b0e241e643d187120f421e5c389079510861c5842089fb13ac27e44fb89d613ea72ac1e71ca913ce1b18f3c874b0e341d2412b89e604aa1bec36106f93c9e1b18f269e3b02ec78e4ef183ca3bc2764c6ff1d913bf62c78efc9df307b477c44378c3e10da763c35b1d8d3b061c38ec09da313cc768413186ce04c27b3c5451d0909be1b3826e881313dc204424383f6090a120c1fb0481131e27984c687bf0e441ef463f83fa18fa201c4f70805100627b8400880f13dc20342cd86ca0b32168c36505a1) (ReplayFast.packedGroup 6 0x10da61cc4f50969307e37986791fb11db627584d90c4a1db4516cf370cdd28ae71d8a9a945328a45168a2a983b1c0475a4a1da04e15ca07ac1bf01e9286e50d8a1c983315845ea478b8f160c3260acc15052e0a6461a4c1598720ab46214c1186223c5a605c6dd098d302618882c304fd2ff634284c697f3146410a4b8d8a5a2e345efcff504012f6e07280aa9037154440d4bd5858608525e9c55320c12f462a88574979b0b0c1414bbd8cae425a5d0cf6907352e7e01d8f20973720f43374b938c2e18ea5c8c1d920351086082860f08412e3e2c685ae907b1e7c41e48178b1a205a5c4c08509760f423a9c551009a15cc038840f0761085e3a98bd5042e2f3250fceb10b55206e02691148ea72ef45fc853303e62e245cd8a1f008a0f8c40d83870aa22e3c10087570eb61d64750870b17222e3460a8c1d0b161b143a9869b0c1e307c60c854b08ce3a0a5c8cb9b2226287a40dcb9b143e0f8c1f38b89177a2fe42998bcd21e630446058c090bda162c2d5881b0ec2080411490bd1725287e5e690f3171e287c5ef4b8f97f22ef45e682291721287e5fc8a1f17122ef429982010eb21c2c5f38b8d8aa217b42b94a1f97fa2e845e690bd17122ef45fc853306c60d9c5c78229143e08043af872b21f602945c6808122152e365c48bbd17f214cc5e690f3173e2f445c68bd3009a08a40728ebe97372f6c5c48bbd17f214cc5cd82291f9644325cdcbcd172342f45c74b89977a00b401d8027052e445c5c48b91218a2e6a88bd0bd179944561fa83b0a21b2ef4016839897f344345fc511387ce2ff2888c5510ae5400e05490030d89443e74483ce97571dbc39590e0971300dc5d58b88a21b0d945e683671d19442e2cb8246a1a3434410051098b1e3b9c77e471b8f021c6a883c137212a3a4e74981548ee742ec3b98718977b0d941b082d7177944160268072a207147c31b4bbd85f62ef2880c617021a11ac79250ff80120054096421786c60d941b3828104fe146400a8216a1fb024412350fb8106029287cc5a10132091a87bcff50ae52eae016802b17553fc67f88784943f03945f34a1b894a12b450d4a1d943a27b42518a1e9d7b3af410050f589e203340de50f386ca0d9c878c56b00ce085a874c08521d143be2a883aca1db01741e050eb8116163c1e850e98ebe1cac0544f67808e3d9a873c777101543961b183671fc1438e30c8280a1c3020c05450df803604b286ec58d1e151ca6394875aa1b7011c86250d98a8a3a0a86bc6b90c71435630b90d38a8618ea868c75f0f560e62867c551009a0eca794c48b1e5143363078105083d432e23590c9821a04b2863c54b08da0e92862c54b20412f361b2836105f60b5c5e650c3808e3a0a860c545074942fe1b2836105ed42f61b2836700b6083a85dc5d10be542e619a882c9f7b0d6c33d8754968f1bf40f18fbc941b2d1c5068b45081e284a506c411081628325a3ca15168e10345b250b780760e547e5cfcb040110c628c83bf086142d60fd81f904dd10c621884989ffb18747fe50b38cf61aa266accd51c6a0ab46954239804a3d2411c50b18c6218cc7864fff819a3ffa857c6d50dc217fa824c4d30cf21bc40ed8fe706724122856c0bb215707a40d350a9809600bc039871f072d429e0be868d0995412e378904aa14b033c06880249f3b3e741b950a382c219ec18650a18caa0b4a84fc6f109a613fa84ec34706fd426e0f2840d202d426613985df0dae2952849c4dd03213e4e1128d169e4314fc1cd46ab9e421aaa736cc571b5608a468245ef8ff61ff441b88210ce61b342f74b4996922daa71dc40b154138e60ed816309aa3e4c27e466985c2424a160c2e1026a191c16046678cd238e43338e6c8cd3198c3348e3a9e1329947848b56a117422c5344c798312062c63c5097828612627e8c1e11fa128b62698a2c9f6f19e47db4b5b83c20562530d09716b612b453050978942128c53450958c8a19ba849c135210d4246020807aa11f108c2484171834e3c640b88244a11b12a45a8508b894e297a844c00b002601ea843c6f703c212b47e8508589ae0f42841c1df066a1bcc172836ea1030d8c0b981d2a0ff05cc190507d89b212a47974b4988162d2283dc5e501be101a83cca1716d610445b350778336042283ac09120e7165c1214f9983ce3e62838cb67142e10345a4506f869a17240618258a0db05cc793506b8c3218ea805c1e31df61bf4771879506e516163aa900a8b07160c2868584a0d3032c0eb840d1fce39fe73f80e8a0cf036c10582728e9b1d34074414983ca13ac075872f16561c5c3fe81490a01419621184949dab13ac25181371daa140282bd05702ee09fa831c5470c6d41860258208a08b179482250579d86415c140505f8b3e091282ec11903aa063a82dc6790d51416614b8c6aa0af18742655055807e01da829c7c90ff9414606183411e3105be0b781250345413e085827ea09b050c24b504b89fa412679086a69f6f1bc47db43d987b2108c36d84caa08f0e4c1c884c8a08b037c13943d98846132424a83d915ed410e2028f171ee9410600a8128a07f0f4c36986d7207b133481dc1c90ed140e63a58190a06f1cf438d503584260b42819c04301891d1626e8744847308e41385031839213323a7c3fb07f215443a783d0a05f15ac03383c0a05b108c1e04fbb8676))) (q (ReplayFast.packedGroup 6 0x14a28e4cb0308162bea8e3c899113614a249cc937127214a2499c92f126614a2547c03d00f528fe29c82008e3b07ec0fc871c8d8f2a3c51f8121144519d657b84968ce319d43638670a38b03840e9466f8ff61fe441b881d0cde1b2c78a4b53812a090a541cb6f0c522d4a3a5c11d1505063e353874b031d470e41b881d2371461e1799186a373189c8dc51bf896a46fc25b4fd18de23f428e0c461093146fe2118bbc9ec33ee47b051478c66451a749ce930cdd46f61888240a37712b4899c6f70a013cfe0a182d28d571bdc31384dd10660ce43554a8f82322a3a103c2071ebd305679f84fe940310442058a0095c71bdc5714071809a433c89980709077305441d51b98d4a1b2c33751b785fa39aa8dac05d080542f633c90bc9f4b07a47d251b396d612ac5a751b189ba0cdc8c251af838e0b4a7c5c13522c5133626684c702ee3c923d0c6ff1f161e82244c64509113fc60f082c099971bec2804ca39996328a160c2c1095a3fc28d6c0b715e946ae32382e10ce540de81b81549a471bcc69146938d261d528d4c4b7084612d28d3c14305a1466600a8076a1a300ec8684b0f961e2c4282dc111233131b63f487968e5300cc87d8729040130f60b1903920b5305660a8c3d052a31b20adc423214d055e0ad81af02ad46960d9818ea3473c5c1f74cdb8c4e046466d51a18de21d127bec3bf01b609b26a0c0630429348e0ef8f7c9947350465182991a45463e047918ea33f016424c519d9462046453f519b82fa0c8a625c06704250b1e03182c6945b299c5b584ad16c920ee60a8c4a8e7f0dbc41e86728e3f012c38f416d8c5204742558cf082b3189c5168500823745641f4406d8c4e1bb406584f103ba19bc41d88350e7e1f2c0de8fbd0eaa05540ac83f90202022433c8119023601b40b6870ca3330c4c142508ba11a422a103c02b040d465e37686270cdd465682682fc8b6316c40e9519380b6016416951918dee0784256850094eb002453a4a41948a12845204cf595e20b9451e4b0f895a12945874b15853233d2588ca47162a128c588518f832e03128c1c04323051d9e3b387b71d810b1e1638214a31b00bc2974ff383ce3fca8c5c3170489461e0ef91869ebf3d7c2805189867e0a128c3c4ad1fe5461672a8ecd0f413fce37f8ff30f4139ae0f683808ccb19947355183833e1f628c0c01b01892a3e08e8a8e8157191c33940a78156000c053471f805e1c7a8bfc05d1e3d2c362068b0c8e3f01c438f8828a2fb3cdc2804a3b85ea28ea38ec0d304d9081e02582070e3a01c20d0c1e9034145ee02e83be943b28741cc517983d203ca89ac2c3226a2f528bbc6dd0dae1b02884c3892211441e2529106847342d411c4f5d83c23d7276ac1e11da940560fe90148a5f14dc297436b83c60daa5c6c033171918be29a862ea2eb00d41cc476d8dda1db25edc02917b53ede2698fb6a16f14fc85b47738ba21dca849c1db2125212e37e884a9f7f078c7df4745865e1d128b9c4530a7539fe0f28e7ea28313548a051718066080260ec363183945be29b86c4a1eb0d7c87a508d895a42327f4c1e31fd13f060f28fc0a25f14fc89750a38e0a0e0245ac65711693aae0168eaa97a7088c5e94feb8662428a794c4651e513f9e0ec8fea9067076c7f34385870a20ca07ec1f701f91e8637f87a0a0eb093483a4e6f81aa39ba8b6c1bf039203e28b5d16b22da25f419488f0a2db0cac19b88cca2d725844c8833111a145a629888288a7714ec1cd504d8cae41328b3c5431e7545962ad855d0dd13cf626e8f3ca13b07ac84e476d894e1db28b1c647057d414e048808d04e10fee27f905307f545860208076a2bf0a841528c4aa2bb0f7c1f4515b80ca0ef2218c015027a10c28acc59907bd455e2b183bea2ab01840e94f9384563e4a8a9cb6916a612a45354e2198c60394646436b86d63b9438c4ce383d203440e94ccb99960a5c14a8ce29997332c1568e20a12f3ff414244f789ee03540e948b5a12e050c2318496916722cc45a8528a27f128489f47d78fde1f5a158c275056145461a49010a29f1774294514d8dba1da273fc0c9082239fc778483f8dfe20fa8a5c0cb081e173c1fd5149812209128a3c6d70dba1aea775c1e91dd53f2e2e78fcaa283058c8a0514583b6063a8a1c1e5081a427a8a0c1db032144fe37b90949007200c3cf8ec8a06711fc8664c39833e0244124903297e730e45f9513d8c3218da89dc5330ae538e637b8e38a2730b0c17e51378a9611cc8355135802a0a0a38ec7630e3944ce39187b8a263016c848512f80760e62076c1e501d918be34d862ea25b1eb439690faa257042c094512987ea0ec2103c5530096088c1034eab8a663aaa893c533040144962cb8244a2470e2c2238832a243079c37f83731d9a395288fd0290731447623a812ca23700fc621511980ba3c8a88bc047222b152474151138b2e172a886c4bb0841442e30c90f382160a12862c2c31cf942f641b88048763014c2ac83b0a1531eec1e850618a9611b486150278a320a0a80dc6910c6d3f6618183529faf02642d083de969318641424a7996922d9a53ac013018929ce10d90a8945328a453c8a7309ba29d253cc4d509ae29e2130c0cd04c11f8e3f187a49f971bec2088ef11f0b3de42fa4f219f0a1e6a75acfd70d4d38ee15982fc9887016c03d44378726) (q (ReplayFast.packedGroup 6 0x33ca2cac59507bd49e62b386e8a4ef45942bd4e73a05e09cc2f28e7280f3003c00b8078a4eb078c413527383c60dc2873c4f106be174c8738262a4e3172c1f7525b8a3218ea926c391071a148428985cb07d10186030840088b737246f7845b1971115e92d924d08ad247648e891f004949be28c920088bb11746e78e0b08be32fa936c45b1b9549ae28685170b9537e603c805700ba101a587c40f168d1b9e6d58b0f1a0901861e080610ed106be6e78df9089232fa0d6c1af035a1b9a917c7990f2a1e043c4922f057d49a606181a8a4cf1b743698602859b0c04166526584c23ffc3e58774a4c7061c0c58cb2a4c30e3c9304ae195c2135c54351758a6245d26aac53f1aa9478632791e09f170b847c54fc78ba63f1a218c64f086145ce01791729f671a147d951a78cae469a625c56b189541b61a2906c87b3411c1ec4f65a08e3d928cfc05d233d3e867d08cca9ac7358c10c8d1696232d945af84d515412c3e10e8d5694db0bbc1788a6c94832c445878a40a4c3158c294525f9d460e52896c035225a0e6292ec00d002a01ea92dc45708a6115466252598a52471c49984a3124d495e007801700f5455e02e9156a4ab344c700821d1abd494e78b83eaa393158c1fe917a9a97016c92847ef89c21fbc3d34ca99a9632a2773cee71b7d117622e8cc508b232d222ec45d08b637527bdcd0f1be208746ae4ee79a0e08746ac4ec58dea441a2b2c565042103f62c78ee701f935b637d8f7b0be534b655e8acd05e628c267bccf718ad33f68e48b0498a331cc628821d188d31be7068c6904523462629cac11592102c5654827904e3e7a160c2c114cd209e4138f78989f014c7624c4d83f6094a624c225189930fe67e8c4f189230fc1108c44989f313c113821918a5313e6278c6e99fb33dc115821f044a33f267bcd6d19ee088c6964d6d8452086c6b64d558a6e14c46aa4e5b8a6614e429f8e5aa4a315941094c4f843a313a42bc8570a7a14fc6ea4d4b8892352a926ce0508be32f222bcdd51b9a115c65a4ef39de6319c9268c409de749447798cf2a4a308a410d8d62a49f319c1138c40a49b08a410e8c4ca497318c6af92498436344a923cbbd096949168f3902301f613dc900524398c6344c1148e00a4832b3456484a1158948fe5668ac9095a28c291ecacd1586129c56452258c3e4892802c58d010640140524a8b95162bc291dc48b09613e8637d8f849e431bf47908fa0a38312dc8a2d1c1096942360b184d522892ce625d899a966f2ce459b8b3aa117422c8468a6486e71bf41b952399b9a43446895237892e263a7bcc6fd0be517c67bc85f0966f102c59b4f7f8df63dfa91ac1e70dfe14047668f98a35b02bc8d6417989e605e47935233960612b451e5211896e109c25a517d8936384a89fc5472279056637b81588f171bdc250917d227d1b9e3c59162812b1b9c372859b048e484404a81d28f230d6c32382dd04ea202c3c387912463458c917c1b30619189631284a709b2412a8fec34904b120f641e9196a3bb170c9044b2983f60942036c2ed094a191409b806c962f0bb48fe420980a608223a2c6fb08222c5c3a28b28a28f0bb425681548f171e2c3bf473b8e762042709c675131d34a68a391dd1e71334e6698e13052a34a2916c1e70a0148ae40e86a2a4530d242e48764a44f042c8ed5225822610d2868c53f21a1488e01e807687f71bc41fd4069876e01a2910d1a516d948162fc92049d7b3af4039508da11642342558b4c963f128c58f4b1d895a129458e521f90a6442c23b521d87020704168473f83b21cfa51fc033147d0b061608a64a423025c908521b896e369a90cc4ad13393896712828f1a8938666988e19052e391a90bc76317a5485606a84028e7f1be439f4ebf805a3afa909c2d71b4d48462cd8246a41f41344c7520d8a86453a784c1e9017203ca739c5630775179e28685e6931f29847844675840e19d2453ce73131e0bb445351e78382479a905c12908f148260fd82549633128458c5207817a03da902c541229d179e28785e6a0330ccc552436f83b20ccc80c836e811f023c04681d2a4070444189827ea40301841df51ffa1163c22811c1bf204547f625691a4a11b42345b3519b83f607f44c4919b12c147960e091e4a3f704640ea86ed0c4e47c28ddc13305a519be31386f70cdd297619f8b328583102c52e40ab83c246ec3fd8837095a1bdc09a82c1015619a28fcc91f123a14a28fbc6b90c790dbe0ec833306dd47d60f2840d0a0147ce28c851f0bcd47c609a86471d2547be1c9838f177a24a28f6c6191e4d47ae1c8838d0b7e0fa2545c333064e2a2a8f4c2cf059a04fc109417982f2090a0aac6f1023213740aa51e7839a03ea81bc137206d05be05d80f701f245b40b781a3007e42928f2c1cd01f1478e25b849497370bcc8418627173547862128494831f137c0c751a58dda076c8d251df877e2ef27d3c1e91f4d477636e86d70c621aea214c42907a6131a8edc043025147660fc81fd0599475e36e86d70d7d469619c91d682ab075427e87fb0ff21cf476f91a502a9475e26e91d58c4e19be33784fca29f156c2bd44c18bc2453a1fcc4c107f1474e57f8b07093e2bf28e8cb07147a12ac57e51cf87260e3c4948bbd1229473624a849102820efa103c393071e1242055c2070155472e0fe83930c3e) (ReplayFast.packedGroup 6 0xc27684eb09de2dec342843907a6133430b87e2809312bc1e683d3009207247d581cf09d2000c9438439211618d425b854b0a8e150c602823518550f363708049039a0ffc24c91a9092d0f2e2a18634809310e425b84af14b60f2c1e980488797000c21686170dc2081c2ee85e1083614a2024c0030a96150c2678235180601246034235879a0f2c60b8bc10bda08d21e6c7af0f461ef43e883cd225e2f22267c0030a8e2ffa216c6e10fae12541fe84ce883713ac4ce43dd82ee0092001c4f109d62d14257841b000613ac54d83930d1610b44ce84c116860ed4344852907ba40f25a1c4c10802101c1ee81cd20be14a254dca9b095d133e0e381cd229a133a3ebc493092207343708406883713b4275841b16b9139620084030dc2073424c441b883613943f68b430fae10e491d4b4388362a6e27287e28fdb100420186dd20611f8e26384c90dba40ea20dc4f109d630043eb87e308351f960be8fc48fc7139434291a9098d1f5e27284f109de13ac3eb84af0fc62dcc5b88fcd16ed1f8e27284af23521f8c3b481c909911f8e25791a909ca302a3ebcc0109da13ac3eb862716f91f5e60084f109d61f5c3138b748faf139434587d70ed210040e4848b09911f5e272868b0dba3ec42758b4c8d1713bc2758b568d131a2434585288f9f17643b444e589e213ac25783d31689138606a8406895f13b42758b5c888717648a7441b8c5a2dda209c7010c0501262f68048875f01047f743a3808a3a0a024c4f109d60f2c20987d10f79000e00180490a8a15241d786010bda0e8a1d7c54917fd0e8e2758b648093000c60080490a8a2f245d480330a9230c427884ed09de13ac1cf83a308360604616869b09ca1fb43f987090e5a02a45ed80a7000a2e5c07183af1fde303a20dcba9186213c42768c2d07da110c611841b15360f4c54e441b830e3d5c5da4049800615142a48c310a5630041f18c2d182e1a6c1e587af10261b12001c00317b9009e0cf92268007300429580270006012401c87cf08b213841ca87a3095e1f5420d47cf8a2214ac6178bb3079a13843e787d1184e1c243d290ef072a30342238f2918410126001852b170e01241cc84af8f461e9438487d121de0f346128c131856122c5aa83e907a61f921e6c4f109d64a7a024c4ef09d6114c33184af0735000e288852b09e213b42708b430f461c243d790ef0fc60f1402483cd000602040458b8717761f5c5c58be08faf0ab43eb82a9049e09345e74b8b8a562e1c2708beb17e214442878f2909162d542fb8245055a2eba5aac4ed09de2d525a1d12f072a11645e347e397c214ac2708be317e22d0c5c58d490fc62f0a5c5c03b170e2faa5a1c4ed09de122c3f283d316a91f9627884ef16851f8e20d87110f520e52270c4ef09d6114c3318395095f1f8c257404989e213b495040279802009c5fd8541009213823ebcba5173a2e8c7948ba689c314ac4148b99171600ec77640498f521fc40248b99172a11643f240498f461c24288852b09e213bc0178b870092114c22c845f184e30845d98f2925323032024c7a90fe22ffc3f28bf4804f3004270852b09e213bc013804900ba1f5c1ca87a30f521c243f883af0fca30323ebc02700ba012427084f109de11643eb87a30e120ebc9518bbe8faf44bc5e34027804e41543eb8bba8fcb13b427592a48faf0ab45d844e1804e1f5c89787a30e1213842a087e520aa0ab45db47e589e213bc024805d075e304a270c7d7055a2ed4295803b170e308c01f912f0f521fc427684eb185a138422c84e31852060474044e1a25e1ea43f887e509da13bc2758453095e189c2704b87888e2f2a3ebcb871791009e07180270092017427884ef09d64a5c20a87cf0e120ebc5df402781c6144427884ef09d61f5c229845f088e009c94b84150f9e1f4438487a51dda00041d78bbf175a2f0c7948bc4804f038c29584f109d6009c94483988faf038c29587d697970e6c7b4841b89da13bc304841a804f00ec0138b878a822f2a3ebc4f109d610543e98394804f00e401a80270a2a144c2748b8717522ed407880ef021202bc012444389da13bc3048443254e1f5c20d52a789da13ac34d844309c1024e0498024a54700ec27684eb25460e743d487f1181a4a9634d84e0a547116460643cb89e213b42c583caa1df13c427790eea54302141e6529f8bda104a94ec709219d4a6e27884eb16894a6602683aea52f13c4275912f25131f4c20a423589e213ac94440879d16021c11a81650e0d4a56381837aa527162c1e8529189ba0cdc7e0528f8df613fa07ec1f701f91e860f387a09993019c9474ca199420ab414b8cc8a51f15ac1df528b9612189c583505f8ca6125a690c31920bd328665082991a4109be2ed8131251609ba946c5170a1e16025a8cffd05012a0e541862d0c4e2d42314d28d138618a44f2528d8c5a189c4e045b18b6204c26a4c459088e3522945c0d704894a2689787d30825294e376867b1fc6294c35347d38fa61e9a943c6150c261ba2214c68908513dce0668f72a50b174c1028718a507173c20785f29f3b078c7ce52818c8a1294339527f83c601bc7cecf9d01d5122609b84a5091149f637d927c8cd71bd4208927d0ff61ff441b88210cd61b342fa527d83ca1044280527b85e63b2286cc1e90345358e02290d88dcf1b9c6b182270442)))) (q (q (ReplayFast.packedGroup 6 0x183c29f80fc936714942898637119f00440118129071a0e4c23c48cb919e23cc02a88ca927b0ce449e46e581a61b9413981ed0022310c07d46e581a607b400886e506ce29dc303839307221f9429285130c6e0e341c989b294ef07b400f852106aa091453b837e8bbf09bc0e889831766404419f801f0a4245441228f9b0dca034c2ef87031cd607b41b380230a3605fc16381d284df07444c18bc917563bdc2928513003e14841c683930c6e2e9c19e82451f1e09bc4d9c4790c5226ca5d3c0d3003e2f2484c81e90032148428d837f06f21b5c5ea8f9b174e09125e4c0d30032004403d8f08974f0cf45d34bc583ba01bc0754bc38dea032c20785cf0ae23db25e0c2c9042926d625689b4977722dc3f288a293ab0e3c1c98135026e1d1e4ac8bbd138d074644089830e8e3bdc0e8496780aa227a137c5130a420e341c8834713a907464b38bab06ce149400c801f0a42146c5dd85db0e0a106c52a82450d1e09bc1388215059207425ddd24d071a0e4406183ea97331494289838d072618dc23a496792ce07ac1bc81eb214614942898521071a0e441c983470c6e11e44eac19f24e126f60f5834b06f9259e4b38bc493670e341c8839308ba37a47058dfd097626f24b3c0c3068e2e623a3c9831776007c00880c512ce235404e838d07221d1c4d989d50b920fa24eac9d513bd2ed61a486c29367260c5dd809d003e004406288d512ce1d1c5d889b31f760e341c883e9049e172472289d7865a25fa471c023071a00441c98bb48e8f2ec44d98fbb11c61d1a4b3cbc104922f0a3a3c1d70e8e1e344ba906912cd1d1e0eb87471dbe2cac3fc8833202e26c24a2c945114625ec8fd897e93670e341c883e90b8626cc4eb840f136126ce206841113652f1e4658bbd11bd2f160118019003e004448e4bc387220e4c82384c703921b741384bc187220e4c82384c7037e1b4c1bf49d589aa27525dfcd931c160a5c68a4bbb871a0e441f548e391c6135c26e89ce91c723a426988e290033ebc8068800976f067c23c418f824218b40c74bb5825211da5d9c39107262ff25d8c5e5071e0e4406f8408975f030c1f74bad8bb210025d5c175208d2ea684d8fc904c1270625689c097470e3c1c98135026e2e8a5d3ce7b1e992e962d283e89747253c5de89ba973b0aa46934b998046004409681a8972f2d24429811102552e5619586249723092c1ab4b8b8abe3d025c3c3411e9d2dee25a925496f3159c32b90ec96ef102c5604b7583b6135460a4b73951e0fc25b8c05d21212d5e83284508b2717648ab441d994210722c8c5910b261ba25aad1b113dd2d1604791c494df29bc1bf4b1399e2329c14b8cce961b171c2dc8528940b28145868b129687143c8814b0f9cb6355469d852d1a712a6e1a38f108ccb19947344a778dae3e6a538c24b20e5106628f841894df070c1394a598daa1b843024a1f8b82094a4c6c597049a172a498c8531d3d239e0698272908716fc301482d83b6135427f47e38b2e09348a447db83ca44ca3ebc5bf0e023d4a3e8caaf13fe01bc51e47b58cae3cfa3cccd99052a331220ec41d1a791e5e5d590dc883308ec423438b809a0e2c38487070832433a3c8c5190a2215ea38dc1350e363e2a3c6c161066206423c3c4d718791e0e06181a68efb13d480047798a3214442c0464d9fc605843c7874901f20274849442b8e26193220dc1eb083505de0bb842b09911dc6084812c8ea30d7409a87408e771bcc0b184d717211ce60658b0e8e230c0416844c589fe4074262470f843e088c33946a58e0a0dea345c6870ec919b61a492948c6b0a6468d4611a4d63a922f8c7051cd5178e2b28e8d0c09177620885f11de1015619780548ae7086410d8c568a1731246ab44e98ba2127e37d927d08223e1223fc6e11a960b42051d0290145117e0fd825688a30fac2ca83f0883b328470f829519c1029e01a911f014d0eb61d6849f095629c21d6cb79094a29ba185c51d0a2a15f215ec5170a1e15ea157d04d1896469a018c031030a02a2119c539143e28fa0fac01b001604a20ddc24b21c906de9318c770312321a0dac47f1d8106b60fa8c4e82d340ac414416588fe433a0aec6f305ce20b43cc91c30f2d04e609c8cd1088e333209cc45f089238a2091c53304523aac7fa8bd080ab0b7413a86470cf61bb4313922f09d206b43bc8835108620b415882af232e19b435386a5022a00dc0f984510a5a04e43c68feb1d8e0c3418581b5036606dc0ae816502d216348b187910f061e1c2f5854d037608a410e805502461c3c39c4055895a129415e80550f6a1ec438882330a150af6473898d126207ac1a381a480ab01543ed87510467107430840558ee2001c11980550ba60eb20ddc03721ee080209cc6270cf61bb413a82dd09d2210c35285a50d4e191c41a866d0a5a15bc3bc82b1232e0abc01b922f035a20b43c082bd1f16458c10e8553037604e43c885cd0bd615cc52c85dd14ed15ce22884dd02461cec2b945dd8e0a17fa0d6c2dd04ea06b2274c77d0f1248c2267c4dd03b6412a266d27d1d9a0dca257c3670bc61ba2216cf390c090f7630b84670c6905ee0bd83dc812700f4049441b868e3fe21ffd0390d4d000e94d84af207e000a1e6c1ed06f108d623684b6800712bc345800309d60f4c3f18423169901261e9903c800710e400186390092) (q (ReplayFast.packedGroup 6 0x3d1c3229095106a1e247de830f04be359a26fc38d07262eda25dcbab003e149428986370a42146c1c88393127224b43138e4b1c8212ec729401f866a260c00f852101fa090c1928339065e231c48c907f0da62952268c2f1236112ae1c783930c8a191c3a343ad8dde1bb44f0435986b20d7c1fb43ab87220e4c5dd43a986623d0a1aec6450c8e473a182c38f072619143238bc6857f081c00c42b1840e0e3c1c9910723e227145de895484df48ac3fc420780460e34008839309360eac137830508ee0454094839309360e341d5826f060a11dc1038b9884df0ea41d54207893609bc1c78393177a1494011838d002204b4141847520da188410382d5137a0b5a103c3ab09360e3c1c9826f0926081c3708391039a102426886db098e04cc3208bbd06ba22f44ad89d112f607840b58275057e1e143bf90f50ef6250c158832701f90d761d5849b071e0e4c1378493040e1b841c881cd0812134427886db098e04cc3208bbd095a1bdc44f88b711460d7433f827522c61dfc3c0877b100a0ac42e9832707590eae24d838f072609bc2498133177a008c1c680111172276c4ac84ab05c20eac23a84770c42045473e84df13be04a4836897504ea458c3bf877b05620c9c77b898289bf0e4c1c6849b1172276c25583ab08ea1494289901a84df09bc26f89c68a5f10044574505871e0e4420592151329137e45c84a513b513464d889b5115d112e68290d11b390ea625483a8889319ec33c8970883b149428985210a3624cc00f852107a3096412a833b048d0f3e37e85f4875b03f444e43ab938226fa1d4c4a711790c164e088b084df266425188aa841325ec3f289d0831f00ec29f8ba1221900c60b9831a8033006419280310a4a008c2898521071a146c1c8839304de063c1a2834d06963ecc1428933125a260c1828289230a13441f489250d7211d20c7c5250a2618dc1c6839308ea0c94104806b00460044096818f124a270c45883a9068e2e8c16a8d23130509be29280230a260044471812f075618f413743ab871a0064471839107561ae41f443ab8022008c0978525031e249446d88b1068604641428b1287531494011838d07220eac15182891c5a398472b8285225e0c0c18887a30752361a1d5c52500460e341c883ad1c5e0a14897830306221e8c74583aa875b38dc70b43ab9c623bf46c1401980621494289838d003238f489787a71d420eac31b83931c920e4471f838d1c7a1a445d9916f1c9a393c25d85c912590eae1c6802300220e4c72882ad223a336200cc01900621494289801f0a42146c1c8828f054e0f3c89787a31d160eac463893d065a0ccc5d980fd125a090c49984d51cbe3bf46c243ab871a0e441d580bd07de17241d688d4879f0e340088e1d2256337a1d5cf2d04110c161c883931c56389c25d8e22820b1ccc2088ed2803300c4104801900220e441d58305051e0a9c711810519c90eae104801900220e4c14782a71c4e0414675430580622eac59c82090032004414782a71c5633bc082c839215a3cb2018c01f0a420e441c98d431a8e0c1468083ab060a340408283cf1a660e4c6a383911a860e3469b802300220f4463e808500621c9439687af0f5a0e642828b891a9900c601880a91d5a329a1e8c3051a0204141e78d330722350c1c68d370a4a144c1268d510b1614bc348869d0c6e354a1e7c38d1a6e008c0088035007231f465383cf018604a21e7c3931a8e0e446a1801f0a420eae12287e5083a24b2082c3051a020e3469b80230032007c0088105006a31f4124891c820b0eac1828d01071e34fc1c98d470722350c1c68d37003e14841c183cf0492217c121824517621f941888923125a349c1e483c702090f3e1c8838d060a340448f824b07dd0eae1c6839307550c161c78d3f0726351c1c88d43071a34dc2928023070607dc045858f07a21dbc77e8303050a349c1828d33089204141d5cd351a99041608283970f461ebc3ea8707079e0eac8664449871a34dc0118011006a00e463e8eb7194d0f461c88d430b1e022c1c98d470e2a0f4420ec4bb1a990fde07e8940875b0ce44d543a99d163bf2137c18f132d08b694e87a28413318c28989031a2649241148d5f1e7638020eac4bb21d507462ac8208831f0e341c9844b1cae33c42248e6682db2ecc00f838d0176114209cc0bd04a103f62ef81d104de260c5d8802300220e3c1c981ed0dca3eec09481391dde0de416a80fd11b223bc44a88f311d623a420588cb0c4e07845de878b11bd03f60f6837f0dae3e6c11685250a2618dc7dd816d01fa277c4ed8cdb117105b619c89d681fb3eec07e897f12f6451c45140fd8a4a144c31b81ed01a60e341c9864d13ca11e407e4139934e14942898637064a004401181290dca3eec1c78393136603f446d8895119605b45de84b281fb18a429285130c6e3eec1c7839301fa25fc4b588a30dda048425582ed03aa441c4a28bbd12d903f629280231f760a1407e813912ce230209cc16103aa04646688275129e257c33d86ed031d03f60b0835b0a4a008c7dd82851762096c1c7839107262ef465180fd05da075408c8ce7177204e44dc89cb075a0fdc81b41398232075417681610cf61bb40c79107137503f61c6841d071e328c29285130a420e0c28d8391072623044578a5f1166137c090813919520ea45298ced19ce) (ReplayFast.packedGroup 6 0x1bcc09c88751ab22f646ba8d8b0192078c1d6825f060e1e743ca81bd1f7a04cc15c864105a623da1fcc3f91235137e2bf8ee6863b1e743ca820587260d7c0fe81f903f635646ba8d8b040a097c12e830712263ef40de82d98c8246ea128c90f065623e2103c0c31199076628a851d0b0101e603c890f0a0a25740fe81fb063605cc4788393040a007c4c881f90666356203cc1fd03f60c6c0b9801f00f2076419a88d083b30e4c00f81fd03f60c6c0b9807903b21414103820502ba0cdc4c484d703f23582103c947066e23220ecc8fb066e230a03cc01f0726076403c820504a223d20ecc1fd03f60c6c0b9831d0cee14140ae89471226254c46481d909ae081a03cc1f919f207f46b481fb063605cc18e86770a0a057400f807904a20b6417b8d6a84a307f40fd831b02e6057447d890711861bcc0ec8250840f1cec28d8fdc80f3246c47a892b118a0b7c26b8297040d007e1c981fd004207e40fd800f00f204e427788f51276081426f801f118a142c19c8119025232b226fc07902720e4c27788f5040a07f40fc891709be09d46b444ef80f204e42778505122513be03c813912260e4c29285d100f204e41af81fd03f21ed447a893b1132245c49386ef0cf613bc49b8645100a20dc2b882f52501149603c8eef027224d2282c1fd03f207ec18e831b0db646ba267c93700aa245a03cc50500f20ea405584ce8a430c2c779451383d6403a282c3a9015614141c981fb10ea242c48781e50ba2104428988f90a42230c0f585251cfe146c6b6452589a6241c0ba87828a4319ec0fd833109ba058479e8f950a37169404e82568a27104442e839303fa07c40fd801f0e6620cc461450b8a4e1454291851d238d08c6118860c8a0b24bc0558909002e003c03a84cf8a2a14742be84ce89fb005c0fc800f1a0e356403a821b18b102ae0fd80aa871f02741c744fb922e0cb446244df92760cbc48b44cf83f23bca25dc6fb0b9e39d484d44ab8902221a23fc0c324110ade18482b5056e3a7222fc64105a511264c588a50946261a20ecfc11f1a102c44143f98656245a194c8c50652245a1fbc5270a2a18da1d6c32b24e50eae177927e8753149c28a85230a3a47e21c9c93f07231c7485a81f903f6215400b851503f2003c8a7807780ee3bcc47f425183f6094c12885a5013a1e1a1c7c5a524110e3606185c308bd0e160fe81fb068613ca1c1c09d24110d7605c8b2886b30d240fd8a1e82fb07ec2e48252827307ec09c415d82fa0572182c4ad0cdd0afe111822919f50ac65b48a9f09ae2d7210ec5db08fd08262a98533043a15d2103c6f31d6a0db20dbce791b8506c62c6918c82db06dc66e415d83fa07ec3468322829b07640eb887c826b05340a88c6281fb104474a40cb8dfe0572055c5c304a501c6065840d1e0e47d2018c5730a1500ae37884fc803319ec0f38b948023004425b82be8023269c00c91eb002100661c7839301fa2ef44cf801900222ecc1c884e5036200c407186f71766081c015919109f622dc26a816d112900ae3fb87c50ff620dc37b82071156252c4ca813505c2191c7f891ab0cd2055c387802b015601c47e341b18dee13ac50681b111021fdc0f288ab1346266c1ac894b132a1f1409a86470b9e032c38b83f90ea906c610391910fb621c20aec8032459055e0f08f5e81fb0064008838d07220fa42e48928806314144d14019840e0064011c47d0969004600889aa803f0cf4018401181fa007c1048011117a22e4103841d232e20d4376835f071e0e4427591a5112a2eac45b86790eaa17342e9852e8023007c10480fd0a4a144c31b8439040e0e341c78393060a05744c1835d0dda189c00881e1119e2eac23c81150562441c26984fd1cba39643fd873d106e055c338822d0709004629285130c6e008c1c680110726482c00f80fd060a05744c1835d0dda08241af820717560ea42e88383036212ac4e790bd232d0ea60f583471ff2268a1c1c15d1306007c07e830506ba189c37682090a4a144c31b8207071a0e4c23c811509562754749435d91de07ac1a38ff9075a27844ed8bab13a221ac103838303c2134c27e835d065e25ec0b98105034e02e4447435d840e2eac4e884d309fa1fe440e8679071a0e4426f86a882bb0c1400f82090a4a144c31b8207066a05741ae88ee860b1494289863708910826103839107260b544538305117a2a6c4ed88ef0de2078419c84dd023213f43fc8edf211a0ea4104430585aa081c31382ed11722a6c44a8339099e19ec33c83aa81fb14942898637040e0c1445e8943097603f21aecbab13a2276c2699184860b007c29285130c6e0fdc0ae835d1171057619a86ed040e0e341c88b9b0892077c182815d09bf16945d7435d866a081c1c6839103ce2e940ae401f803e0d744c144bba1061e743ff844911de2eac4ed89d109a63952224c023071a00441c981812415107629285130a42146c1c783930c8a191c4598bbd113d0d7637982070a4a144c290851b113624e41ae8b9a803f1494289863700460e340088393241607ac22483790892144c00f81eb1756149431b84df0a420da407e8513040e149428d83810dd61c142e5841d113624e449681e109a60bb48ea44498a26007c290836901fa2eac2928637040e146c16a84bb067a112449c8911125a2464376862709da01540b5891523de))) (q (ReplayFast.packedGroup 6 0x97c4688863130a482404e80e90e9a2ea43978731045e3b8c3e28edf1ee63ffc0c69141009e047c08b863487070e4c00f83250dfe0e0c7df406d87260d7c0fe81f103f2235c42d88d10ba60d6447888ed1126015403688c90f6a2372255c359234222420b3c01f02ce0d2c4d4801f02ce0d1c43b892f003e0cf41a381810696258c4c9867b0de213ac1c9835f03fa07e42e984ab100e148c49387b5099d148e29385150a461474322893889570e4c2e9867b0de2079427580c906be1ffc39a87cb228647d484d8af31ffe3f1c014804d0956191c240880b0eee19ba323cec10766155487344ab810a19343dc41679342007c192839302ce220c445887d09e2174c37f92351f323e343ce87950f963ffc7e383c505b2224426c84d3110a22240ba815d099221ec21184ab1f790b6600f8205869a21da0b3c01f0c8e19c40b389dd069a24ba0b3c01f02ce26dc1a6892082cf0e4c00f83250dfe3efc7cc879d0e6a1fac01487951dc61f2c7c692350302174c7ff8fc704c23dcc0428167097a19ba0b3c04d0712007c1928f990f3e1bfc0f284eb072603241af81f11016120476087b90f66001c3df90eb02ce0b6410289488ce3007c4c8834d1235191e323899d0ce22602224c1f903fa1ed422446718de2060400f8325072607f40fc92351f323e347df879d0f2a134c39a87cb1dc61fac337894d0f6a22b425189ac8cdf00a41c98fff04c2022c3dd90ea8c9b1cb40544647803e0c941c9864d131626bc37984f10ba649cc3ca864712e60d0449746479f7a191c4ec464d8726007c19286f10c9a48d47cc8f8d1f7e1e743ca84d30e6a1f2c77187eb0052264c334cfff1f8e09847b9928521d61f0c3de87230f6244142518ec08c9b007c32689610682246a326c3030d22007c1a885c308fd133e49d84cf122509de0b081d709e20e4c064801f064a0d7c0f880e90e9a1cbc3988ee30f121f1476f82611ee63fac7ff878d031a08bc027827709ae047c31ac70d0f7e43aa314c54723ed18962a085ca80cb01948aa460f89be068a306c0990b42090a2efc0dd0049173e0f286248b9b134c56344c582c6076c262457d88220794787457988d643522bbc36d106215ea2b9c047021a11a409641d18ece0742281c5790a0615da2b1c56324f115660ba8f6507a602fc1f5452f85ce20f485c401180222c3220cc0110831024e00880928a530044344417b802205ea216c0110859149600890128a3700448d6450b802234a2260c011098105be008816e8a0b00448584239802208e227ec011214913ee0088f0c89db004480a44df80224092266c0111089117e0088f38884b004442343cf80221a021c6c01115e90dce0088af6804b0044012436d802214a21aec69b0b59028e051839a865318d4681432783f2495c7794309803e0e141a688cc860f07f40fc82ad16290ad62658450831f11040c742578ba20f3a128c1e7099905ae212816a843f1c1475d400380062fa20fbc0031835078e008825b07263d220bec6ed2371055619c815482d714648ef40c583ee4422055c03119e6341410f8c4080f300440fe81f90f6a149c28a85230a3a496200fc07906da02ac062801f07260d7c0fe81f9071a16fc0be8257200e13b40b581e310ee03240f28251013a0c1c49085d3081a426c3a6872f02663b8c3c482d30e323b1c15a8912860f01e47c8801e84a3007c06280790b7e1b0c28a800f035240841f841e3803e01e438080c50b7e3b6400e85231f4e02ec1ef83ec80f301e4062835d015614540fc851d09be23d203cc0c5003e3bdc0fd832900f104e66dc84411b6101e6055807906da0e4c1af81fd03f207ec43b8935123603242e881e30dfa3e7c6ba8d5917b21e5418383090e2e0adc3aa813308be244a055c3a9027202aa103c0d50ed102ae1038327015505f600f8701018a0e342df8ed9125502ae128817d0156246a12bc0c5071a24ba103c1fd03f6007c279817d122e03140c081fd03f6007c27985c1040e095a0bec0c5003e3bdc0be4251803e3bdc062417d82fa0c9c0be81fd03f6007c279839310f625dc4b981e30ba2104448b825106e60b9c4bc44ef802e07e400780751de50fe6010800f02510eb608c886e86db07f40fd801f09e6258a0bec17d12350ca612985c9003d0c767cc8ee504c5097e4b0816111a10316062801f0b923134062425d88223b52062c0c503fa07ec00f84f3072607e448b88c5125e05840ed831d00f23564184825f04ba09d448982d91236404427e88f4863b07f40fd801f09e613ea16cc4eb07260d7c0fe81f90dfe3e643ce8795037a0b643aa430f8e02210a062c01f003a003c187901102fa031446281fb1aea32040c58d7c861f07f40fd801f09e605f448d83291ae905f60be801e861b0c3415cc4dd05710c3647084d311c90ae626b89cc84a31e6c410879d0e6a0e4c0fd8f790a363fa2118c6770cf219ec8cd42058f2a3b8c3ce835f0192078c38c82bb0379077e1868231061d01e60fe8d8a803f007c03c81df1322246c4b0832f1652007c47d80bd09f9077e15c813904a201e400f85270a2a148c0fc851d1276245c1fc86f31ab22f64683821906da1e743ca820503be471a15cc25100f2007c15c893b122e21dc1fc86f303c649cc5ec831c8573007c59484fd018645aa128c07907260d7c0fe81f903f6243c47a88f904a2) (q (ReplayFast.packedGroup 6 0x107491a8f9903ce209c26c84d30d2e126c3ce8795110a22243aa87cb0c823f1c1d38481211e221a02ac87d013e21cc43b806d234221ea027c051003a1bec1c985d10bd2007c19280c903ca013c05485f31efe03f47db8825103e1cd43e58ee301d600a403c80a100a901e61c98985089219a44a34055803a079402886fb0726013c05480fd019217442f988250e6a03ac014881f1dc61f2c6b684dd003e0c947db8f7f022e0e4c02a80790cd2244a08bc1e50df60e4c05480fd019217442f988250e6a03ac014881f1dc61f2c6b684dd003e0c947db8f7f0ee613ac1a3830700aa3ef48a5866909020742054c0a90b4a0e4c26e8e7f013a079437d88331da6482447a40a98726174406486fb00aa02a47d18393019217440f280a90eea098c77d85a70b521bec275814d0f9a1cdc07580e90446012c42e8116829b0e4c06485d101521dd41318efb0b4e16a437d84eb06be07c47c4914b0712022c029814d0446045c84d8e7f0e5e134c34b87550e9e192c32481d0829b0e4c3ba8efb1f12022c1c480c90ba2098c2a9856f0b4e16a437d84eb06be07c42be84d30d2e0c9c875874f100e1ef4321880e822f1e3c00f832507260d7c0f8802904461e5c870867b0e4a201c04381de8153169c0f287ff0e6a1f2c84f80eb01d200a47c480852151015600f88d7130a0d1c490404f872601442e8801d01921bec275801f064a0d7c9489275168e107491a8f99063a16a434b879d0f2a1e6c3aa87351dc620842ab87eb1df6095c01482230106197c393401d822e0e4c02a80c900a2013c2e8801f064a00744689275168e169404e92091189007600e801f07520d0408b805500a2013c1c980c90ba2007c19281f1135226044c98963115221943779275168e49cc278867b07560b942d485a70f2a402c1b58f9d0f123ef41178029009602a40ef80870e49045e02788d3003e0d1c02885e90a2a14742bf84ef11e9007602788d3003e008400b801d001e0d3448e4055809e014400f887300aa0814448405580aa027e00f834710ed015643b887d0726174402a879b10423de42d2847e80ab420c437404f80a2013c04f888310f613c408b88910dde0e4c2e8814d106a057443c8055111905760fe81f90f6a221c437888d094a19141769196829b07f40fc87891f7a3fac13a88790f6a221c322888c822f21dc0b0885903020e4c2e8801f064a07f40f886910692053443e83f91e421bf44258371075a14b43ce87950e921f2c771818d1ffe3f1c130858f0aa24014753803304f2327204fc3a9003e045c1a4805113020e4c06485d1003e0c9404f411780a2013c4c981810042003c08b83f70252057445f411789e2075c1c985d106be07f40fc86ef022e058433d886904ee027490485a50ee64a0c2c288250c8243d409982bb05a6255a0aec1fd0232047e6628caf052e326a08bc1810a4e008428a800f0252228431b89790232189c66240cd8c4e031668d81290f3102861858326813f49d41c78b46809f013c1d483851351013e02886ef06060e4c2e8801f064a028443b80c903ae2484430825f09e2058c33c84d71ed6200404f804f22962264062905c81430144377815d06060e4c2e8801f064a0d7c19d814d022e220c444887d09e203340b1867909ae307c1b888010b521e743ca87930f963b8c3aa8f4b1f8e09842aa80a0822f057415c839301921bbc0ae83030ba2007c192811710c626144c4823109e2058c40083c9009e452c062905d1149031637783930ba2007c192835f0e861d2477187e70eaa212477d8f4b0aaa213c050c60b0189013e0b183930192007c192835f03e21f1c3e687c91dbe1fa440e87770e821b440af81911e963c54131804f0aae0aec050860b090a10aa08bc39301921bbc2e8801f064a07c493a8b4724e6169c04f80a10f3a1e543a487350f963b8c0af87eb1df6098c0258f0b0ede1c4c1c3914b10cd01464d0816700a2047c0d6899d003e07941838309022e0d6419d897d09ba007c192897911420bb4182411783ca13ac1c980c9003e0c941af8863130a25842e9815d070a26244c8816309aa20cc3788231022e3eda184c01f064a0e4c37f8f8d1f323efc26e84d509b61e7404e87cb061225944be896f12d23ffc38085c10d0a3abc1e283ef08ce131a184c15d070a274a183c01f064a2334184815d067623c4468830d1f1906b60288167035a24bc469825f003e0c9426a8f8d123506b64978167023e014446281ad04bf245c0ae892a835b079427583930192007c192835f02c6135448b892110c20cfc2e9893b10661bc47db8679022f0fec82487f7098a2dd42c587550c56045a08fc05102ce21cc445887b00da21da08bc623060e0f2408f81170aaa06b2036c15d111213540b1801f064a0cec1c2887d11221bfc3d09049054a2dd2028c1671342007c192839306be0ea402888731106222c0ed8161095613c4066887d246a3e647c6879d09ba135426d87cb037a224444488851ffe3f1c2418685078a3ec444340518752059c4d0801f064a0e4c1af81f10192267427581e504be0d642e19209013a03a4397873116563b8c3e28edf0ffa01b40b0883322821c5c0c689b710da047c08b8fff1f8e0984028822f0c6901b61b4806c84bf059c12f8fd9003d097e4ce81e509d60e4c06483a90606059c4d0801f064a0d7c0f885c10706) (ReplayFast.packedGroup 6 0xffa194c3c70651015e02b91b487bb152c1ee441d83d205cc0d14413879e1aea1fdc2a1054a346a1fcc45f0c050eb61d689fe82f705ec26541c5838a073c07c409b8136009218bc31705aa01f41fd913100820fe21fdc5f10b050fe6183855d109a0b5a04cc0b307da026412a43f78daa1b843014145821e05121e4c2a1054a35121d9c6a10d3e399218bc31700f90eb61d68afa862f0c5c8488057076603e40f683008767160c18b83e70a8a0eca1e3c2ad0f310ece2c0855b10460c0218bd17f2122016418b84b5212245fc02c8317131e369a1d6c40d16050eae758835c87530a8c6744395a4662c1a1c7c2a31be90e2e64d83858546331218bd0c10a8a0c5c2c084610aba12621c1c2ad19ad07c60f8828286e327dc2068ac086d728645a5840d16d10d7e946824282db06a40b68a8c86b3214c2fb8436869b0d843828222864f0a9c1548cc480db2c1c5848aff15e201b4581431d89ba134c54e430b8a8a110c020830a862f417c183430da3223b3493d430b89c237e2184cacb13ee2b242708b76860f15142c043058622214a17cc06300be05a216cc1130c3e2f32039c02f00e504b624a813d0259095e343833f0d7d09162ed870506c207b42f880d3048a095c30242459f1e3bbc3828317012e4494122928d1ea50b3668d8e0f045231aa15dc1690a4a060a15cc0f101de05740b4409f8b863e0a032c09f00c90ade04f85628567027c3074279813e15da13bc09f16a109d604f8b4484d7027c2c84263813e1dc2130c09f095d097e04f909684bb027c93b4257813e16c2047c09f011d08c604f9286845f027c6714223813e4592102c09f183907c604f8ffc83cf027c83b41df813e42020e9c09f09bd074604f8ece837b027c13541ad813e20c20c8c09f1e55063604f8e988307027c3034109813e04220b7c09f0dd105a604f81d282cf3e4c927415f83d205ba0aec09f0326181a0abc09f00ca0efa0a6c09f03f21ab435985b71e560db209bc4f90fde0e52099c05b1f69045e3ac870b222103f61a3830080eb151c03a40eb93d627a425089ec81d3002482040cd94c629942698a6a819334b4062c2e905c6295a054c03f0251028628b8fb8813f13d44c78bf2810f134c54240758b2e1ae412585ca80e703940b4406d83ce1284322852e80ab04dc0ab405182ea3d941d08558805316d42de836c8043008452584ad1635008625384a914a1003e2a1913c8003000400785d9004207643024021801e00a40fe81f90daa1c141668072802f0ab4663400f90fe008400b81f9001e243403a852080430084014830100da0bb4028402180420152036c01703f2003c03a8521112d01560148017001e01d402a806c8043021c1c980c900520d7c00f81fd03f20d241a3833b013e1bd4010862712ba25f447887b502c227744e4825d117d00860fe8021001e031204fc01f068e0d240fe8021001e03344f14087810e0b7416d88ba810f0acc01482fd00a101e66c78df5052e343a03bcc7b19060a5c64a407385f20b5c0284071992a03946fa406d83fa007202ac89900de23d2028c1fd009f36bc68282971b1100a600080170a2a07e428e800f005215ec03b40298bb2007c293851515da104c31b401d9882416462a400190fe00044ce840d1325000600f832507260d7c02885d1003a13ac37d804f00da03240f28055000249d45a38f99063a1e743ca879b0e6a3b8c41087eb1df6095c014804b0b1a14b42a982230b5e204c40c88151d161d8c390872b0e1643745e9807321c215d40b082b70e3501560f280c90df613ac2e887cd0f8a1ddc39b881f1df6098c07580e9217617d402580290b1a14b411185af1026206474587630e421cac86e8bd300e643840b0875080030144027806d013e00740f283930df613ac2e88f89229601540008d6d1efe12f425f80a880030e4c07e83c707920e2406481f100023bc42be8e7f1f961fdc014804d0a5a15443f385af1d4e204c33e80870716130a000c39301fa079426a84bd097e000484d807916561ff46654001871207941c980c90df613ac2e8801f064a0d7c00084e9199601c429687f71da600a40268ee30f121d543cb81df04c500061d386fb09d60e4c2e8835f03fa07e424d80010bea3a3c412881f0c82120487a8ee30266028413140018ade14b42a883270d8a204c40c88150e121cac38590e10aea000425083b281fb0f240f280c90df6174477d8ba90eea3b8c3ff8735103e20b407590bb0bea00a429690028153126c1d383930ba20d7c0fe81f90ee617cc2c288250c82120487a813301430aec169849712a101e60f2839301921bec27585d106be426c25d874d0e5e15bc2418ee30eaa0c9c13182bb03a101560368051009e027c7c4801d07261bec2e880790eea209477d90bb0bea14b402a409f813e007a03cc393003e01e404fc9b7130a0d24490407983ca032439a80e901d600a437d87ff09fe49f4275835f1f12452c0428079090612740de818309ce19343f940798192174403c881f1dc63bec13190eb1d123b0203cc5d1217617d49498e89219d01b6027801f112201b443e834910ed01b60278891110600741c980510ba2007c192841d1f32079c413879d0f2a1e6c3e58ee310423ffc13082570a5a0b6443984d500ab43ac3d787c0809f014400e86fb09d60e4c2e8801f064a0d7c027888300aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1062212c3910849023e30e808e862f1bd4297430b86160c5a12bc70304ad00a601481d983b200020c8c2030321055e0ab917c897f1bd42f740a78a62029a23bccb11a0a0ab46d744319d3e08348e5424580b60004122441d9baa34241568cb486d3380c6e68d7b0ed6323209ec13d19a905fe547925d02fe07421afc2cf23b20e321a5c5550b010cde12a831104b10ca656b8abf05e628ca0b5c4b502d612da187c4b524222ef20d0c34310a611da0abc9a5243222a2088c49b246d027e088816880b706840ab85a3013e016a178ca7f159e0cdc55e42dfa112497403d84b503a2467c8d4817e85a709fc218828084f3108c264424588be158a10ecb6f1546468459a4097812e091a0ecc05b017a47720d0d20700b5055e7e1805a823712fc0b740f9822a0ca202dc05b155d00c60188d04815f1c04360408f862a0a02036c2f90425016e036805b011e176c2eb839505be0d9405781f90b1e16fc17883010c02369c3bc8278815f3bcc2f1924a80db016c38082df06ca01b401e80f1011e1b842ed8d4b21124974547884d03a2464c1808eef067e0d2c5a4817f0b7e3aba047c30f00b501b60368eef00b60cfc16f824524ba0e548f2830f0dc2352c2c982d310a60a145de877916f501b616f805b0e024794036884280b702bc1ca805b0bb2176c2eb82df06ca03dc81191e701f207b42c78157011e492c779860b237e17e408d40f9815e0e541b440af85be016c37080af1dde07b407c8365151e15448c9819706260d5207cc05b015e07b492b925d01f213f402081a10bf20fc20d0c05b0dae02bc73582d524ae176c6a5839524aa12dc0af8154815f016c2ed908924ae0b7c3708d4b0aae016c16f91e500db0c0410e405b85be01b402d80f72046479c05d80b7083a4a340ec9267015e3e3c7a2914906ae08fa057c2df00da016c8f380f7083a0e540ec926709a24a3417880af0176408c2b7835f0342312c73783570642146c8df915c8a3741345458606834301b402d82df083a0e540d0924a83b3076494685411e7617c220ec0f70e0a3bbc735841d104513462a28f711e76182c92540b5815a02d4012405b80da134402d85a316e601b426884e98ac23d02268c2df24ae13a41fb882309a2146c38844d189d2208c1fb84d105bd13a6036928d24ae497416f83650a8217ec7a084ab044614847778e6b083a479416984e904bd148616f9257251a150425590890a42155e01e85a68a430b7c92b928d095613468f28710883b02ec2ab406d872a01b47ed836981ee2c1c5848b0315e2134405d8a8c86a30c5412f406d94b20da4036803d151e310c02e856c80db0b7c52c8fdb06d2422428b91e506a215ac737806d0a4246fc1ef406da0be01b21a8cfdb06a10da67ed82f1072a0d447dc8c4301a600f407c81e902a90d4618086e685bf0b7c2e78af085bf0e541a8836905fe107416f8bd71b4e178e3bc81d904f31c0425b85bf24ce0fdc1118f9704f1107638087d70bc61b9a1a8c35106d20bfc16f83690c1e0d5c6cd435186d210747d280bb06a21b6220ecfa50176034420e8f2301ed0b7e17782df14710afe62882bf1ade086c6a7460f866a0ccc5484607960e181c3228afe82ab28f45848b0302aa2a32305c4b50cae4702178c2f115f20bbc52342f185e228ea303caf1160e1cfc54645f5840608440c8c217032113b63da8c4b17790c766ba8db71ab236cc0458db4847f0c7c11f84ec85630ac418e8aa509aa2d8a2f9cacf1592137453f45f189561c422e9ca7f14622b3c0aa8ac88ba335846f78d7d1bca022c6ed416782ce39b22e7c705236d063e6ce8da11b5236246d2818f1a0908666878d5d0432368a2ddcd091baa0a5c6c645b59dd2316a2d8c46d0c7116ae1c682fe8b5314fc10d871e8b1f07b47b0408b8b1e022c1fa910f2251169e1c687108b470c5c7b8830a8b3f2af40658ac883430c040d0459d945e0b9c51a422b9a9e08ac62345919a0e36fc1148c588907157432c442d8e021af21e4ccb3055a370a1d4c7010b7610b201cc0391935071e16785910daa1b84577413d89060f241d4409b838e073409e81410742026a2c8c4ab059d15fe2fd82231e8115f604b918a897712ec509457b86220a0428f91488aef07ac85145638b460db22acca4d163a2c8a2abc2fd016e02bc2df83550a823d040ec8f3b069a0e3427445559e7642822a8c1d1151d14de37a86728a5f1bdc3768b808a4f150c357825c8a471504752926b0d6e1ac412e451d8db61472290c4b7228a0faa120c59f048114762d184aa8a2b12d40a1816889ff1c042ff43198a8e2d0c2e542418632090227ac9311d2d13c617c820e89df409c1df44e98db60c5416944e7895605ba26fc05f04290a666978d1d0532327a267cabd1fe62b22265c0471d09131624d920e8987064410a44bf8efa194c1b644bd83ca173c365876c897727cc50c89e7162e285a257c6670cc912ae32a865106d903ae50d80ea894b16740b744a18d621adc0b7449d9d3e12d20e7c0fb039e49120d0d1a7096903d607a81a0890b15a45e0414581a60d9c05a817320da077c27682f906e60512241c3c91949024604885a11e2e429c1ef441589f2113420a87d3072d0e0e1c18e4689031acc118447f8aa214c450e444983da03e221bc10b004910ae34d86a11b850ffe2c6853724be16aa1e3c1630cf2) (q (ReplayFast.packedGroup 6 0xa7e19f8aac838b0dc4564417f853e05fc0e28dc2826b369c09a8cbc844b343c62f82251b450eee7828da28707088c1b642d1a34e0eec8ad856705a108ae6d3822b044e0e0a0a9c2711eea073402f9201098505460a98151186d14762a28f3289f347a474644e394ce15c4534449180de07745e144779a82125a1c1c22518e50d9671a82971a550c4e81782ff9d2e202424884930ad23502174c16b072a369a110c2af041e312c108814120bd05ae110816b15990b7e1468d028573034c5a9422185d20bac53441c58546341a0cbc09f050905fe14f8d9a82af130420040f181e22cf419c8a9882ab147c2c940f1866a4062077c3831a61016635986ad09cd0106020836506c2071485f804180822a3c02c807d007a0ae417f807d00b6160c02080f1151e074402c805d01de038c01e8c43211205541e68381032e1b5436b815702fe12d425b82df09320c4c23180f882ff369c6f68d5f1c020884184415580fa010405e82ff08ee0bf425b84b5093601f4020908901e22a3c02e80bb05aa46fc45a817f04ae055223bc041151e017403e803d18860bf402d8583098a495465e80bb23390bfe23b807d00b601042c180c9017600f462184f905fe138c65844f980822a3c02c803d18861c4432b84b489c71b9c8ce4477808201f402d8583019200f462183010dce114691f8da688931abc111419d8bda330a0cbc19d032e05a220ac98d09423c9a1e8c6e10a390e2e2868f5486a70a148f9825e855732e41558df48617154464d422fa16e341204fc10f013d08661b281c585ae2f5a0b5c2ed1461056e5578b070ae22c1209bc54704d61ab42e5413384aa0d4c12c40a7996a110465d40a1996e16746f0407b871611da029c2a7052a362a020c04100f6014c03e91e522da343c5f390c7045e17c2020c07b1bda48fc03d805316e20c2c0208c431ef5014e053807b00a6322c6e4807d01c63be405083cd0c4635e46d18d0f0a7e1ca410c8227026637c2050c0a100fa029c22480cf1df2038c03d8dc900a6322c01a8d0f026e1cb43d6912e826f322c0b590fb0c1a35e2050c07d014e181c0f68ef922da038c03d8dc9191600d402983c50a42343c29f8def02b6160c0e283990f5a1cb41e8813700f6014c3038449019e37bc2ca8d0f22da038c17e80a109663b441e88cb908e211946fa90a7052e43cc6c743d19082322a0e2cdef1a1e322c88c8c4b1972068c7bd81870e522a049328a7a82b701ec6e480a700fa11240678d0f1bde37b42268b9f0f5a1cb40f6916d01c6322c1b0925724ba074c4208cb8826f00fc65c40a7819201ec1808da280f704dc03e916d038a029c020807b019104de053804116e20c2c0ad805307c2173c62186e6814f14842c180a707a204da15ac6b9252904de1f88137014e01f422480cf02b639ac369805322da16548d482b48583172412a8259068643e2053c0c900fa47948b681c502b6038c1178cb11b3a36ac6428da9030e029a09bc13705820f46303807c858314842c1807d026e014c77c815b079a188c0718521058229e41768530826f01f409b83f301c6056c0648da71b3a36a42b18414826f0fc403e80e302b6014c2908b3705820b946d38d9d190a00d4682853f225e1eb43d4872d0fe204dc87d8d72826f3f5c25c8da909f2113409b84e30d2206040c58b911b3505ae12a85a107a1056e0ad84b700fa0c041b091e522da07b427b85210582056c92b925d0b4e010484481d301c6160c8458cbd1c0232346e68119014d056e03e830124ae49742d3804122da0d840f681d123ca13dc84480530b460bf425a816b02b646fc228415b877e332428b90a107be056c14245a380fa0c0492b925d0b4e01041b091e522da07b427b908903a614841608fcf0b46046465e82fd0c16263a311c60d067643e2252c5990949183e1a385128c0f0354224442f8dae3d32050c449019e3be48f28657093202842d381f90c0d0286217811307be02843da460b8cae2d5a1fdc119197d014e029807d24ae49742d3804107d50e2e1fd838a8b3b0ab468545518556346a297c1e9170d08be92e822f00f90fd614982a91a490826104853317bd0f26290858280a70fb4064805307d6431c2a483a508de495c2a88476845f3c8c11780a8823f047c68b43878be2343a163c2ad1971098613082c703790d4e11b835281ff0f24683407b83da074403d405380fa0fac5b8830b00824854305852f1bda344c6468dd91bc649546af81f3006602141c383f500a644a42ce89050f72169c07f80068c1744c41f5459d9bc637b46ec83f51c02344c1808da7044e16741768ad28c0f07f43da44c38222131436a86db09850256201840120f6070c0e68094866f0cdc142452f96e20c2c297923f05fa1b9a2f8ccb90bdf0ab46fa411f99820ab470740f981f2047a2f1c60f15e1139e1b284e6847732640c28cee841b08ec10645638076158a2e7cdad190a368c6d58d9f171a34122d5c173012d169e27e844887633aa41d845a394562a7a2c9c5110b95163e26084068af713ec1394563806a31ea2abd067047115562b88daa8aa3422417f8b71008216ac305408b9b46355c6cf8d7301163682298cd9d190a36ac6b9853122590836106836c8a5f2dc4262452180b601f2251ccc11a2e0a546ca414d8b8a053202ac4a300a9146e124857a89a314e45c744198a1e) (ReplayFast.packedGroup 6 0x2b2226bcb2f152e135c596464b96ce15c45b24649958e135453f45eb8bd61a4a280c6f10a0118fe2df863888ab372422a8dec8b370a3c6574363986e18fc63540539966014c68341f186c607c2070ce051b220a5c689408d811a038222ac455197115ee2e180b28a5f14bc6dd45539a1e36dc1538cb88a5f32f41488d90872338046af8553227508f63018dee839709ec11e415d839605721a8c3910af50766369835080a307640284527817214ba20cc391083109a62cd8268886f07f421b41458002016c4d041058df60412056c0ad028908fe11f8320895f1ad429343c789ae0f1a0aec1bf02b910c621891a686a31b741a843a987521802217c2d5095d0ffe1ff8aa91556134c553440f940a2804501840f16150ef621783bc834f14940d346478daa3d32321c127024a00921ffc3ff09ba13545bf41798b2e05e47f044f389e6165c0bc46078c0e359a134c26916a50a4e1498d0282371b5408d464182ce3ccc055409f813e09fa31fc2ad1881187e30f81130c69177e2028c4b0bbd18d62b484c10ed108f611e80248c0f32ac1568cf28c0731940728c8e8ba7332420286068b2b0a5c6ca407180e231aa059c041016515665e6851917a9138e2329246897f066c0ca81d0884b00348cc43f5858a0c540b743bd8ad2101a1dccdd1216e345a1dbc6031a290e366e490b71a1d0d8e1b1827e857743c4126cf750499036e73980db01be0ef2137cc6b05263152126c425199214347be421d9a36359c10d8c6a80cb0664032417d8ab205f458c8a5082fb156458e8b1e812b43e404a40b38b0602ca0acc6ad0d660972088cdb71bea0aa468740b3860202cc1278ed7060202cc1a3833b0692092c0888a0d1eea164c7798c4b05aa0bf425d8643098a1922088c5a505aa12ec31f86430ba6087425684e3144d02ce18080b3017a3b5a059c15901860f9406080b3049a16e42e385c90b4a0b540be8111141a164c32584051de6312c2628594822305f400f82d505fa12ac1c684bb0c7e174c7798635022105f65098ac9153e29945b4806f067231620acc5c906020d842d28647213a07ac36a86d3057605645068fd30c8605f471084b71cee0eda0beca1913ce285c50881e10cf2134c313826e82b30d840f5909d0daa0aec32182d50b4a0ee40f2909d0dd6172428087fd0c822cac0ac8acd16de3cc45e281b91fa1056628087f9103a1fec41b83f50c4e05640be86cb065e1a8c26985131fee2cc21facb6d07ea2b3a1dcca1513ce285c4fb8571232212b425f42bb803e126c845898f24d21b6473b8127057604448f083b90021191e2e486470c8612ec32684111459190e3218a128c9b0b54325c4bb0c9310445b68b6b234a2a82323c5c9003e169416a84bb0c860bf42e9849b2116263c262923f02864784008856b1de5174e0f283170ba614043fd87fd0c821cf4595806f16b606e45e244e394ce138c53584dd0bb9190e5648b6514ca2d9c037857118cd19065338a3109c612fc53443ff87fe2e0a31fcacf159a2b243558a7e8c6b1094625462b9baa346c16690d083bf077c12340978b2e069c78c80968c4706bc222926c8c3b093407b460b8522014c6814607a05e3a5c8784603a16e373a2efc4030802037492845cfa1a237121e1c48b078510967ba8cc9084a49bc13645cb8392070c0d1443b8876372a2d3cd0f1be208a462f45a3950638122d0cd1521a2373a2cecd151c0e08a463245959896083c2b2805f0811164e4fb8acb08222b221dbc01f24d21b6409382bb096a11941db8498862f0c5c37886fb170915a606c85de81df03bc87982db85b638622a8c00b21bd14c6827863f0c3a41fa28fca5f158601bc50744c99d2e47fa228c17509910fd62b884be85b70fd471242ab85560b6c1498b9c85b738b41478d528557394470d82971a65046e36d86e10dc6046a077c2ab01dd054e0a982db05da2b9a224c4491f0d109e006918085a70b4c3014397802a038404f4365876a12c216ec76902ae03741e0426f8de209bc0154217951a0cc457441d59b86370434d8dbc80d30504034415394720b74523408b948a291c5118e39148500c60b580310b86022c1dd805b13fd022e01885c30062054c6d38d9d18ae12dc25a802f0872085c6b98d9d07ca0e5c6d0808b1b521e8c24587af03aa369210bcda300b641d482283ac81e327d44fd8b5513f900c61f881531b4e12dc21c80f1006217a4124821681e303c412c803085a73a448ac406981ba01a2078d26700620b4c06180af01e2366a018c031155d0b4e0a986a50e0a0e040f582d319ee0d941698cf7155d0d961a485d285a71c141c081eb0d4a054c02d860307ee3a446d3855b243a12d423e842706760b4c0188f87038a0d92213cd9d18ae355c6d6802f1dda1e8c3848ec11b3e3c7c53a83f080cb04940c9806500490ffe26b8b7c810f1374043415382a6126c2e182e882a7126c0a98600865318c4319836c845f08bc6ce42ff98e20ab461d4221865229b452f82f5167d085e6d68d9d07fe35ca0a9c16b0ef20ba422882030ac2085c6d3908b131e088417f85db02a6109c11b82851d3e20241fb847688a302ac2284477a09a11da11cc01b047110365078b4d081a2d02261c54521850eae29c83ab040105463e88cf518ad04d67818151026901b60c8806c86e3016c2c142d199920b421b2c3651c29))) (q (ReplayFast.packedGroup 6 0x36746cf8dab045a45a20bcc5df141905c61b683cf04d61b020a5c6e3091500ae26c802a828f1b840f84141867e1a2a09ac6df03b1002e02d800a820b0794082412389820b72032c04300c903be35a844881a3007c0d340b783fa187a056c3250c15027e0fd820c80a305d40a28fd51fa60f4c0288b6d0dba11440bb8b65016e1bc404f8417084602b450a8b59081207941d3848714cd02de0ba815f141a3f4c1e986dd02ee296c056c1c31f9e15a2051c0c30c1d027e1e9820680570784254802a8103011c2348f56801701042cb808105723b2c005830105d10206020861c80b3123406d400b80161714040800b0b92033c02091e720460f9405b840500b2048c3c8838280b307ec2cb80ef0fc61a1c040836704ce33242508415047e12d4761865080170164005824b016605fa005c5970c4a002c020859d155d002e889854900161f8c929400b80160ac48d490a6812f0a8c6d14081a0ea033a03ac041240d002e03a85c900163c747f0400b8016034c03a85c921ca07a42cb80810afa1452005c0751dee034c2e490e503d2165c0408345013e0bdc16b8f17224a068c005855108de19dc0c7408181a601d42e481e900b2165c0fd817123ae1f8c056827280eb165c03a8081049615f406980bb22f20d9c05d90d903d20744791408180ea07a42cb8f13017605c203ac5970b5641d4855824b00ea2d4c8bc407580ea10e483a818100b2038c2cb824b05b246f4538852b0a920204051407581a2165c258809700e903462cb800b007e41cc2938246812f07a400980d10282077a03ac1fb0a4a41d40f4859700ea092c0dd8b5304c6436203ad07503d2025a02cc0410a8e1874889807503f6016407b90750fc6408c8f684fa80b3151c30e911321ca12040a681fb0b2e016403a88e702f2090c00d82828247034c1a8410180b633f2044c4950926159c1df404b83ea10da003c0410bc210042af856b1de6178420083b52482048c16a80410bc21da40638401076a157c2b583a703ee32f46f18bed1a26357c6318037071207cc0258a31158a2b340a581470c8a12243f087dd0e8220d40448101000e20441c882ad1d0d048e02085e10802157c2b58c3f026a28c208bc3e70c010136114804d005a19c41008ebf0246045c0ee87570dea441c94e42338a6617b4283823283a70a246cc419381ca3afa0aac51900b6000425590a1040a0a12077c11b0969024623884b680d3010c3ec847108ca000410c8043033e02c403280690d8616dc2e2809080d308640cc8193000202c432182f9008601940cf900903a611bc2158068812312d41b9865080d308640cc8193000202c432182f9008601940cf900903a602440aa8471096a138c0348283141a0b6a048c46f07d208640cc8193000202c432182f9008601940cf900903a611c423284b509c601a41b98091141a126418d864f01dd10ae01884e31ff60bea0eac1d5085614d221dc44108763732220c441089a37da1b0c04302bb07240ae4219a17e0d8410c467d88de01fa0acc54703060562298d20d0a86185c22f431b82e614c418d4269880209a4201467382321d2a164c6db0daa064416441f18daa0b140f84187872a061a2fcc5c300b601f45c58779005215842fc82e9232a263a2fcd24b155d16ce20585610155162e2c18f3b006113f6023846f203d0c9e35c8318810b28fc29c858b010a13f43ab86690f5e421208bc5330452045c755430b817a2c1207fc0ff064e0c2a2b1c40b089512ce18084b2885b499c21645178096086c338450fa116486a259c0c923fe12cc6d344138a2e143c3ef8412834745242be81a2814716ec03b8563014513f601990e922e113b6019802d1865135e690826902dd102e020816687ff28a41ff84ad05c2135a1c1cef3155d06ae288850d2269061e0d481871519060e38085430d5a16cc2fc84810705043676190a720ad03ee7fd858281e701bc0208c6281ab2d948908b3a819f010407b40558ce607b407d8041030603cc0d580cf01a210dc06a810d09da015206ac04103da03cc09484fd068e23d202ac04103da060c07980d51592045416a8054830703ec5648673022a07b41b082d5033e3ae40138183021a034c06a84ed00ab016c33e805b14622b2c5608ac508160152276c4ed05f903ee564805b15961bec518801f0ce6045416a80fb019e034406a84fd086e2b04086840b00aa0bf456280d309d903ee0f6804101f519f633e86fb15c519f656e86f515bd19e60208ed68cef11948644673808600fc07b4355a0663da45cf42d98496444a097cf810bee0d52070c0e10ce6446c92a923881c3010491c924b22ce38146898bef055203846dd8c1905860b64085920300120be423a819b025d19ce921923884ef05bc16282768ce300b475e466f960a27fc2088b028a37365462a82291a050b26164821089e731ec61982291921122e17c848488f3178c2798a8a84770d1c12c4187830e31e411d418799b2325c0c38e4c8577146c15d435988f611e4245835888571a7c2158e108a6b382434e8e0a8a5b14d42968e0e8cd314e47d48a3e87830adc1e045379e6e14da332cb6d0ae22dba32fcb610ae22d7a32cca7f154615c4550402583f2019c01246538a1a496a328c11b093105e60bc9112842f085c584464b8c962b22326cb6b154248845b241378db61b4c09b46498c92) (q (ReplayFast.packedGroup 6 0x117c08482810caa07f422f85810bfd0206040800d1fbe020413d811b0c32152c0fe845f0212044c087801506221ad4357846d09fe05a414c84830112091208dc081001a152c741818f02120204089810f002a0d0c2a5809308da07f41f6811b0cde08c208dc11b01130f54044418f8c32416c04081130256006c09dc54b012607f4260915907d9020630c854b01261ad435781fd07da020422f829d014f05a42c040818126186414183ed014e0d0c2a5905b02a207f409d84c1065604ac0408467037504ee049861905060fb41a1854b0d6a1abc0fe810909ce104c32b83d508da090a053c54b0126186435a86af03fa04ec0c880a682770d0c188854b01261ad4357861903fa04ec0b481ad0caa15b422f84c1045a1a442078c8b1be6343c0ee8d78827718642a5809303fa029e1b683db07d9024e04980a70d6a18640fe863307f1029e049861903fa434c1d4409382a204ec1a18427012639c4124825b0a86063c3649225014e084c1168ab08427054409d83430622063c7ba825b0a1a29d4109418f84b6150c124815102760d0c21380931ce21864141833f013a0c9412e82c304da11f402082e902ce086405383c30192063a136cf25014e102c10c425d8a860d0c2138e710c320a0c19f8311013a0c94116825d0212195c79280a70431097637085e704da0734388425b812641aa124c093062d06ee363840f1971024e30c815102760d0c213828303fa18cc04983e3008a06ec23686351d2e090e5068231948237b2117cc5b216e3102049c6330c32054409d8343084e0a0c53a833f0d6a1abc0fe862107d2024c11782310652139c930855b116a08b412142318b320af412e8ef30192112a117c6b50d5e07f40c882cb04620ca20d2c191042504ee0a88619050a109c1a48249050204ec00a905b03fa08bc2a583e307a20424260825b03de0692117c1510c320a14213834900362e5c140885322161ad435783e905a60c6c0848263059619540538edb0dce0324117431b82a21864142842704920d241f48b97003607f4140813b002a1b842cc91590bc20ca47ba831a8663434468c432b8c3207f41f891590a961302159c49b0991096e12d839309f5054677b8301008241bc159815086370c043299034862f152c1d142f99b2e346414a8cc285bb12d432b81088007000c2c242db80063a3a084c6b50d5e02fa056cdff15d636ea01cc109244500de01b80391a1100de01d80371969014e02980ad0b36326a16cccb905730ab468742b781f20b0c03d42338b7e28320d7c51f0465029e31180a7035d0ace05d80ce853b0f842fe410182020eb214cc54302e60db2143c02d0436080213bc5470d6616dc0d6836c84eb11ac30b862884d73a5c31b82fb0716185438291cd0bb202fa0ebc1d7078d061e2a290db04d616042c185d70aba1c0405f86af030d056635c801f02b109ae2e4826b0e0209643578169060d09ae0f38258802f0a643cc8297002d08665688ad5157e1ce44fc4171843205c20acc21902b109a610c84be830708640c14267843215fa131c21904ed097e10c83c084bb08641fa406584320192077c21901dd01b610c806c832f08640cb4137843204da118c2190949088e10c84a083cf086425741db8432148a0e8c21909e106b610c82b6834b086413a41a38432097a0c6c21904b905ce10c823082df086427b41698432088a0afc21903cd042610c81d081eb08640d640df84320632065c219021102fe10c816e817308640b440a380de295a02ac779079500663258acf1596006402a89f70b26079406580a3156e02fc05c928e817f0cf40b981eb09a6037c0d28ac7017e17dc8538677219648fc1f283b31c85028e065864b00aa27dc0f2859300322b3c051809d01ea48fc28040f5959a192c0ad87f9103a19ec56583470c4e037c1978f0081bf134c2898ac6819701542c989f700322b345658acf0c960c5c27586590be620cc3fb87f9103a02e455b835b0cf60cc485986a70cb617aa05ccaaf120223f47dd833b020a2ad202acacd159e192c5188055162e196202ac019155e0d1c05c805480332b34567864b157a037c91f80c92362196400c8173019608640f488ff18a602ec775925d21120aca00ccabd159e23fc55b801902be2b0a06fcabd159a192c2c9830d1461028e5668acf0c96028c55e832b230e28c2051c64b159e076c32c8acb01be2ad455783470146030c0d184d31cfe27dc02ac3cd0082015407a40df8c962b3c0ed865901be02ec77c40df81be160c7dd8df10c96098c5678267156d098e7dd866504c6099e0ed86590186322a0edc4dd03b620cc770878c84c72cd42b88b3281bf160c5578b0302b62c2413185e501be296c58084d31cc5098e5838b0513fe2bec2488a3c848705ac121424b88da3f7a123c21906a6006c1cb424394fe2b344fb8acb158a28c48ce81d71d8908fe8a491a2829b0cb465941318432053206bc2190e0a176c0988a6f01ae135a119c233047e090a119c0f718be08cc121c639150631aa11fcc5f046602f457e4233969a283c20684111f222d3a116c0411de5083683d860d04d107ee1198ff5147d07de023912a83eb0a6c143829d193907ce023804307e107c629c85331c19078652f81211441077e23484c283bb163433441d98ac213e20ddc4671725069e1a483008347197c563418f98ae) (ReplayFast.packedGroup 6 0x4c20dac0970a86343c6d182890536363c09d8db6812f343c6fa8097008237d40888deb004637b409a8dc918be45cc3d4880d0f4e3a8430484750ade2f940da8df30d3618bc8c6835d0cba19842c4858705b506d62fc80b315f904d60888deb1a1e008c6f681350bf2436c6fa80410a7a317c28e8d5d1ee2375c0da87b90ec20a1a09ac13502d3436c6fa41359a1e37cc29c86210082317c1518da3026a1d7c1548db700f205a40efc2871ab905a608580470ac20b0c0d0851d099a3ddc10841358f6e343c6f9804118be00b42a281350bd20eac79d8edc826b04446f580230a8a37b428e8d5d036a04c67b78dd68223343c08885791bea077c6f78df30d36008c6f6844f1b922e7c3d38ea105520a5c2688db71b1e0c146bc4111804617e409885790166076c08841319b46343c1c78da31a1e09d414d8db68207130c6e440238046040c68785f1197210e40b4845a8047040c0488df50046011c6e484591bdd000e2a6854f0005040e0818cb9026204d402380238cee008a09ac0410269051e68785a7216d04c60818cb9004611942bc8df500fe054454141038262045402085a71a1e008c2f884631585008e02081fd004637d42368439020604d62d3838c820707f40118df508e204c465c402383fa343c011846f058d008e0118621070e010462f8d0f005a040c6f885a7224d040e68782a31b46188403c81110216009c09a814707e2037c05981da804737ac30481fd08721d5c3ea820d08de32e40818023083d08363af87ab03fa10e40208c5f1b9200bc29d41fd841a32e468781fd0bdd08360208c5f1a1e00b41068df10b4e449c1068df103fa37d46f5804118be1d7c3d5821322463722109c1fd09fa01e2106c1fd00f237ac0fe8df51ece37242238041041a0e3489c8224841b37d47b38dc9088e010476e8f67071907f60fe8deb012232e42228dee83fb01040fe8edd22ce169a0fec1fd012232e20fec38d02d3152c687829520d6363a098c1311a1e04542a982951b1e04e600d800e82630ae46fa40ad8d72054435986ad0b8a16dc1f98001041a07f4056836d0262163c0ab816903920f841f28f1b151636c46d98c871b7e35641d89174815b41ec0fe820d0d7218c430b8eff02721fb427284b723fe02b209cc6190c2e18c435c815107c211e46de813915f907f635c81510d661714000837f0386163c318861900fe12dc845852e82f308b40bc85a683f71b1c03f8cb083df0a5c6cb405780ae45820f6c0eb1f69066e2b08306832b054431c40b9832a066c05c41e984b205b205fc0bf062a068a0f3c2c30575074e15181d2812b41ec04a41e187c615147b88443080103ae07581e10e0a044a075c1e10e0a1b542ed805b03ce3dc40f480eb0742422a075c2e901d6004c11c40eb8082000433a80eb01920eea0f4c1e103ce3dc436a85db00b6000482980451c25079e020803103d2078436a856103ce202406d82e9046e13d20f4c1e10daa01040188561049a079e23b898e83c317e475d41dd845207ea0ecc62d1989073e3088541229e088a0ddc2a90525049e0ec80150509043e093810f05fd049e622915f1869035e06b885481a30b542bb80c8816b07a4804801f016a06a409380d083730f2463141b380163e6a0d0c10b1811065e2b8818f8082319a0c1cf630a861c040c183f8831b19cc0f04149880e073424b413b803644f2094cf6707e1046e01f905504d204a2087c2a1070900f603484271ce100e601e8e9b231e1fd401c40d38822079437b806f095a0bd47d090871eba1b3c0dc81b30291022600d90110601020675184d08037022400d90e3067e0204045c2fb2425020600d90e306860e5200dc0890036042416282e901160204319801b02120b14044834923fe044a040c01b02120b1404580890c321ad435c86af064a034c040805b03ce263c174834306920a1400a825f00b6038c020822b01920c2426740d38112186431d810f0036042416282e880371ae406980810126022c044861920b6046c3198433025604ec142801b06560fba09dc34306220c0c21991d31bfe10ec1b4411b8d72034c04080930116022430c863b0872043c90f8303062229041b4410f81120d0c88581a081a7022c04486b5131e016c0f386190d5e034c087833f0602044e0648da6821f263c3708285002a043c92e81a5057e1c44086c349155d034e30c81fd01a6141425981ed067e065a045c657021202248268e9710a61864089808b086a17dc1fe8cc9239207f41a185310705022e0448e970c32044c8c4904d0cae04240fe863309820c04168408981160b7435a808901161abc30c81fd021a130425a84b7116a06b48bd81cf05a20dd4180410d8c6612da044c6b90111022e04586b9096e11b41f8408ba1c60d0c19f8345021a39f4192809d05ae0bec24d8a8d0116046465840898102024c1f840818c320204142800d0496063430c8081050204ec08482cb0a961ad435781fd09ce098c08d8089031e06445bc83d502ad064661f8592831f186404082810276042416586b50d5e098c08d80410502214c74b82e9187e49041a480c91c65063630c8081050204ec08482cb0a961ad435781fd09ce098c0448151031e063420c834e831f091c0f7818d86920ba209dc61901020a1400d8b970275046e044854b0d6a1abc0c640898c3202042a586b503fa)))) (q (q (ReplayFast.packedGroup 6 0xf9c05d803700da1b741908a8b0b222aba036c041019e0f9c0058037070606cc05e804100b6033c1f3800b006e02ec01190230072312c270806d24d63c6c545859118a501b602d80cf017a01041f3800b006e02ec011803904220b0c62981cb0b2100e606780bb017a0d5c06783e70072010435b86b1044601cc81180410016016c036803723ce008c779816f18a501ce1f380410016016c0e1803704e2008c1648ef302aa314a01cc0cf01760104811805b017a0d3c36e800b025e0c8a01bc5830b8617ec2a080a7004615bc04480df0d6201cc06f805b0ade02248c1824f01f200e402d85bf006e0574902814b1716099c2fd80bf061e023a01cc07b049e03e409781db006f0f9c01b885708ba10741cd87a50e161eb439187a30e120f94011824f0072047c01b845d10ae03e403d8363033202840f38359045a2b0a0ccc753103608a4686412f87ce0f9412780e3008202f405d902305ee04bc16282c30332073c1168648812f083c02f809683bf422c2d1416b82d61c142fc86050bb205b405e85c302b106e63c88b8b02ad05ae0b6857b02da02f40b5416d82da1724174418b9896202481784311d2d05b617485c30082160c0b38583247e00647004159875a008a0aac3e5040d052e2fc8610826f1be4173836e81e72da425680f3143204dc0a540f396d212b40798ace82972da42568b3d05e60c046d34137817a0bb46d3411184a6037a007c15501be094c12c814b251a43f4933800f00ca000c088400f826e003a0aac5c301bd04de06f8779026d03fe12c80ff04a504de2e0805b0002060c21640ffa51a029c79d8687208a43f206fc0df00b61f441ca81b881bf037c02d813702aa003c7b3803d07e1037e0a580df0c1a41d42b7808907d63d9c07f40df826e057406f8b8b09d205540ac83e5063a085c2e8868d05610566020815500b62a343e88c591866062c0ef41378b7e15bc2168235026d05567fd830082970c042ed8705043e13a45374137826e022438086c11f0e1a1c2a18f3b251a45dc180870102a2016c537837f05fa43f40e08253084e055209bc089026204dc12c816d01220e5407041378e02150c056c6af014d02260ac8089015a02442df8136815b052c6df80ad1b2a0a44660414b815a1ae409b8091094504de83186130c2e02242a38e0104d6263a056c547011216fc89e4089816604dc0a58327003e07cc30c831904ee0224056803e83e736fc6ca828f1a2d05667c381590715046e212811a83db07b4566419f844e00b4755851704121d5c17092168333373c68a8c650b5235820b4c0b901d105762ae8f40825b12d46d34017802e0574151816882133f9c6368fac81f73e1c1c5855d0ab60422058c04d1b89020e0cf80fb06010196180819f0106007c09680b100c904b60cf81990106402400f8043077a02f40cf8ffb007d020e02190c90086407c041819f025a0bec15981f2825b020c021901f025a47fc0cf81f382a218e4155412d833e010c323812c8107030c25b80bb00d101ce9458dd500b632546c08857010601f40398c6a801f014c00780fe83db199c2178da683bf1f44632402f805e00ec620414b82b21842036c14b00d906ee0dd8e7883a710f41aa40d38ae2034a0aac50d02a9072e1928478836b007c0e5406d84c201b20bbc651096905ae337802282d30a341528c9c82bb33146cc828b002d056e0008a0d07a61fb4024850d073e0fa41f585c702b61b747e984c714ea40b20adc3d314b601840e4827880930f4c0bb8429098218d402483a10a520fa41f580c124d5012e0748003009504e628584fe826b152c835403f941a008a001c139007e04d40b38043000600340ad8779066d056e01f8135028f059c05585611f0e013a09ac04702d6112a07bc1ed0061000e01f8047026a00fc0b385c3007e010c00180f70b25013e02781d305be346a09cc57b03e504d62a0858a82630e2c7c3411182ba44ac18f410380ea040a05ec103017a19e2081c37100820e54557805b1de6490c0ad82fd1a2e0b0c28d84a3052e024416640cd852a30da05ac2b70c0d025e6258565080d01e603c8ac90b9a2b3a03cc06f019901766598cd305420a2c68f40338c32006c31e40239a1e000c0198df50046152c65c8553052a04ec6c740238082000c6e4802308aa051c0118ded000632e462f814f08aa37240198df51a1e29cc14a8d5d1b1e18640fc854303063cca019c2d90007008c6f680971be204c4001866302d1000e098805d07ce04c402e80791b1e44dc6fa8def0b4a025c08881031a1e37c42998be50006343c6458033012e04448938df080071d743ac880d0e16142428185750d321a5400140798262343c14b816880bb04d403c80231bda025c6f881351bea198c6f981310222040c6878533027211a46f58def0c1218bc417882b0ec21c2c51f8bd11916375c0da8c5f00ba07dc01380b5075d06d60118ded012e37c409a8df50cc6040c6f98131027237bc2348deb0c1218bc41787611d56343a09cc131008e407a09ad0db0263025c08881030719044602085a68207008c6f681031b9211346f74103804637b486d8df5089e37ba04bc0231bda04446f58097087210f408140979bde010404b81b51a1e04d46e4853f022237ac62f8b9f0f5a1d840988db7051e363c86281de82631e8c3ea8543004637b409c8d8f2066) (q (ReplayFast.packedGroup 6 0x1abc006805b012601b40398701008a00c40d285f50012004c857835e808b016c000800d008a04e47ef40738e0200347a98055003e03aa036c01f004901865b780f314d501661778f508057003474840178506005a008cb6b14ce0bb4008802b14ce46cc90d402b80c22a8416a8b6500b22cec764879d0ffe00445a78a67005601b2030c2d516ca01640088b4f09b60354533405980c201645504061817a28540308b65064a0b540088b4f02a22db425e8b6a80b32d94030832505aa00445a7818102422dac2538f3500b21932030c011096e299c0398061167602240408b6c8113002c361408180222d3c19a907d16c901860398011169e299c0308aa1017a020487f905502a22db431680bd142a00448d98c7500de2b2a040c011169e02840364073802201840ca8aa080c300445a7818102422d9453384b700fe12a465e401180c22a84028808100220ce45b6805d828201cc12b401180ba00440308b111b79020602e801100c22c445508b33065a36f202ec08100ba022400880611542299c588918307f502260088b5f00c22a841928b65013a45043a1878900ba2854588805106920cec5b68b331a2a1bc40eb82971d8d0206533805d002201845888aa10102109405483fa8103017450a801100c22c4411e406d82a22db2030cb0500a207ac5b2801116be0d1c8288b3302a22db4269832f1b790146020805116ca2cec0088b5f16da134c19a8a2d1e5d014602e8a1516ca2cec008805102a22a8458883330c063e32028c09d02a22dac59d801116be2a845888163026d004603080e3007e01b45b6814500c22d9400880510d922a848d08b3280db01b459d808106922c12040cef715421c0c34287650d7e002c5b5837d037e299c095811905da108c8808cb080e7002c15a406d828a01845b2801116d60c34533401181c600445064061942a017618580ce80b3058452e401181c610a41e9903f02b61fb45fe8685035a108c00840579c1a383c34d8e0680930a8c7074007801a001a01cc081073900de5648abd0be60bc47c64035a47e044a019c54b027500a62368134804b003430040119f2e048a006c00d00da2eb41f2800b002217e40118a5900da00342ec814901de2eb42e186050e020f147ed805b0b4a0f4c15880df006e323a008c5c300b6008c006802507ca2eb40058011008200a2012c0110046016c01280350e0a00e40194035801616fc07a403381ae0712012c033002200342f4800b01a2035c6428d9d006a009201bc5e301ce00da019c023001a0f845d680330022016c005802982ce0712008c00b00aa01040088f6700f500462de800b0b15003602b8041002200a40058cc905a200c488a8009001a13bc02e401197160044020802900b6002c024846f199230fc0e2813c80af00a4008800b008218fc2368049999200c2014c041005100ce03580a480532e2c2ec85bf0022126c02d800b0052312c018822d0a920f9c26583e114b23f6c3e781cd0b961c4416b83bb01e100a6008800b00b2036c822848f076a20241678fc3208609f401440118b860042012cd9f1b5611fc6ce400780021524003823307c206e41f08549004a0e940bc8592804b001c11983e10b6e009401983af000e08cc1f0800b0b26177c61f403388c2152400080b30805009600385c90023002c1744007941a0f8402b8007141a00042a48049004a0042003c02507c2152488b83a500ba283433785b9000e1b742f091cb098e00462c180dc800f16e450680010ed210040e680070022472c030861b23c5001e1b28006804b15240058025222e022402e803300f500960008549141a0f841f380730982017430c802480e701cc3b4402587c228340008549001601cc3b484030dae1b742f083a100ba02dc03d83a1141a11bc0928057004a029c0c840f58bc60d5c0648d9a80bb017400590db009d017600580ff00ba005c07a80fa81ff07d465882a70522347207dc00b21ae005a07ac00b08da05b2077c0d101b1037e4f98a0b1432042450840dd8b260ac42ce40a5a18e029206cc98f0259035e005840a81ab2d9425480d480cf12e4570808709aa2a22012c0670ba60efc1eb8024818307240f181d0817f04cc1ab40bb80160fc2056c335146d0296020800b021e152426540a1823a076204ac06523b5009e03d8027009d007e05080a5003e150c2c0855b0716194c2af855d0a3201542c78157039a025410282fd0696487c1f18186812b150c2c0838b0142157c052801f0a32163c06e81cd03860dc483d81571e76002c77a82fb2142008c33782c101fe094c06081b5012902860508371007d02962a1830106ee02b40984005800a0292059c1cd02ed015611a80550082150c7c3928d0b06162c005838b0ab6157410283f1047e3f9487e4055816601042a185830b160154077800b022102ce020854308da160c2c580a181f6003a04dd00701e9023e2b08581011e069c04d408f8b06023c2a085111fca0fdc0938fb481371504361408f8a820d0c361408987ce152486181a880e703742e580d90c8501b62e1805b02b100de5788b09183e2c02005c02300da00dc2bd800b075a17647ed830080db002c2bd866e806f15ec2c1800b00022e2c2fc84e904ce037c0ae84b5096e0c0406b8241006e0f9c1f0809b238100e62ec86048017016c0598039017a010400580cf2046) (ReplayFast.packedGroup 6 0x2a200bc041006a005c3618633000200940678022804b00041808640802f00d48bb86c30c6218cc129866d1dea48a40a082fd03861a0c87e809f04e500567b3803f00aa005c01280151a36000c7ac8003188234240d88cfe804b000401f8055002e038c0ea86c3004601440084017807e04a200ac0150186012c009807f08e2013a00ac013004e01a40ca803c8027010400580030122002402180650cfa01fc8958013087242dc2dd401380ca01fc21c91db020e03a41b0803d0132010c74080910a7207fc2dd8bbf07361e8c3ea801301c6005414b80391ae1005600080911bfa0b3410e8d99060212147da82bd0f2210841bb837506760d2425c868f0379004e0dd81b7051e3662004c0030012188415182a9002630cc03b8c85190e13f46448c8f08b200e485b8c810436068463f401380120a5c31080030252005427e8d950026007200ac12900120a5c1518563002a08b489c851a802b002415181290ac6000c51f875b1d420aa431090d10b7636c42d08817010a35dc6e38c1101fa012a004c0030012024400a800d0c5500566358f671c1e004e0ee8022801313b400185391866325402a84f304021d7c3d5906110523222001c003008231a2001c0031926003468c81f100d631bc7068eab0ebe1cac0028022800700340358c6f00060024036846f018a00340358c6f00da0f8c6f380231a3238346d68eab01be1d5c6b287090bbe206c6648dde801300340358c6f00da000c006806b18de002486d81ec8013000c68c8065002600247084013a1b6000a006c0010b0500260fb81ee8007000c0068e0d00123462006c0410ade31bc68c800d21a2374a007ce3b17a500366618d19055a0a9c17c8e1100663702004ccc3003e0ab470840039a32330c1508dac8003009400780010ef215847c3800305fa08546a084df002a05a400b40038062003c2b08f87033601041058003056e0024180802b0045002604180f68007003c018820b0bb615847c3819b0ef201040008009001a0954047823704ca00ec00190f30aae057c065801306ea127407b403b801e15847c382b68063003c2b08f87040600047da8e8d027e017c0b480b48027002400680be801f009400785210062004c18385d701160322009c0ab01f6002404480e51909003e17e80130046003c015c70500560402009c025003e004c382804508361484015803a80b7007487983628077002401180a700ce01c2009c2fd001f0c048d3800e80030004012400f81920362000c7790002003c0bf40098082016c17e800900b600940098083003e0ada004c05b004a008c00f800906021c1401580b301e603ac313821c8027004c03d80d08027016c0098025003e00247da8015012a066c23d81de8027016c00780d100f6016c3828023004a0dd4009802b069a0c1c059805b004a007c10e924b0b6a114c06d80b708f603a4046803a81b7016c012801f00ca11ec06d40d18602016e02d8031004a15847c3802680b7016c1cf8023004a16040f085b30165016e07f850f01a212dc01880250ac203dc4288f8700b503fe6b1811681cb039401140fb8082315a07ac49f19961b3429b40f185ca20fa06fc533033d036e02080de8183070c06040c580ca01fa057c0350475020e0068082812f007c62b408b801a208a03dc00d043d00060008024801f003c012406781d6189c079405196d21044049403f801a160a01ac035001a036c0114035806a01ec2a3800b00a219b489f849d0c7210e400686370b62015454d803f0852019c04b880920f5019e1168067076d01ee028800b011601ec0bf804f0676413a045c00b00a200d424e800b1536012c03d4051801a160c0058023019e0314008855501e100d601a800d0016160c020816b05ae022c6d58c57211648fc057857100a100d62e380f50b7205ac07d800b031608b401a40f582d6002c07a40fb80162e2c0b580f5898a044a06ac0f5198102a613f8281002a2fe204cc0650095020e7b383f1008602a40418e81007a4a347b380fb10461b742ec809907d20f7c07480d481f70c04054cf6707e212dc94683c91ece00c42b0804300d2030c8ed912b01d2041c054821481eb0674011406d8662374a02dc05b00d9001e02d800681e7016c1b540f180b641e2077c05b023500f602d803c807f016c01f40eb80b641c2073c05b02f1038e02d8c38811b016c04640df80b606ba000c0010305037602d851e81b7016c33740d7800205c2034c05b00d10356000817a819f016c2c940bd80b6109a05bc05b081902ce02d81c4815f016c79840a98002071a053c05b0975029600083d88143016c4f7409d80b627c204dc05b1415024e02d8a188113016c4fb408780b6279a040c05b140d01f602d8a1280eb016c50b407380b62822000c00100b7040c1b8805a80cf019c56d808715b1009e013817e80b7102c03a8aae8077032c04a403980761a6c22c8038805b17b40084005805a03940028192808b01f403989bd008a1c0402d8001001a0dec1c0801b03820ba402a84ff215e142c167815303f501f63368073801200348fe800d008a007c02d800102a213fc2eb85d50652474403f86c7096e32f2036c457035d00260048045801a3acc009c00d24cd002602d807d00da01cc006800922ee02bc04d868721fa13fc006805504a60ba2004c7010d5e00242a180a68013))) (q (ReplayFast.packedGroup 5 0xdec36a804118ae000c631802102fa419415783ff18c900ae0158c58806331640c48c64805700ac61b8119030a062402180ed010d00ae025800704dd008e55a8033013a28940698a948037005400d8ae4801f00f455a800f16450056040802f156a2924020830100b1004e6d380031961002e0048001001615c400c400b8bba00ec3354003808200c400a800302ce011c002c02b0045000e00a8005000e002c00180131eb603bc36180088063010400a8d170026059c01c906121a2374200ac3c9002900ae01a8030805300040148087095a01d2014c02b14c20c0424d802f05d241bc02084110052012403c883f1f8203c417180ac80930ba4837802f18ae012417182e5015901261748c5918ae0d0427a82d680571044017849b0dfe47fc02091d101ba41bc8a9822118ae3e7406382f7018641bc74b8143066a31641a080b910a600ac1ee883a805f00bc55e80a3013500be02083010192315a014c1751fda07047e780a4804f1b0c803863301ad006e06180ae80231a7c335400f801a065a004cb690012126c0304009812600042088b6f03ca002407a8571159d00265b782eb159d001600580030046001400085ed1ba2345c00980d5054e36fc251811f0c32006c31b8639087200bc0d5800e800b002c00180230002009c2f68d170012001401484a2800b015c002400180020042023c001159500660008018808b000406740438002293a01fc001164900f60008b2080670004549402d80022c9a003c033008a03a4547804708d611cc21c800b0122007c01e8003005a001c1dc403d803e002c0238473161e045431082d5007a00bc1cc87a30e1200fc0218d0b1bba08a462e4047806601fa022c03300fe11cc05d400f80162c3c11682010eae1d8c85b83b918b6003c6ad40438b9e342a01fc09108e6038400f800b161e11ac21c81150c420b54022803f077237ec0218d16808b024423980e108d610e400f8c4118c208bc021c1d3045a431428d403f809a0594688403d9ba234240588c5a8067002c032819508e60fc2003c007004500b6189822c800f0004016400598ce009c6488e0f000e002c001852d1a2e00cc700811f008e0aa414b85731b7e36546fd810b0c1210fc7038005147e08b416185590182018c0b4400597ee002c001875f0eba1d6c395880d1d4218bc5c785af0b5a198432e8d7f0b12161c0d082db045a0012019cd17004e383c003800b006500ee34e8dbe804f0f8c01180010082039c06740078082009c0038039809236aa019c009055a3302003c00102ce2b2c0118007006317b400140278002008c0138d16805700d41f84027800e00b400140258586) (q (ReplayFast.packedGroup 4 0xa003c00f000e000c0048041003a08a4006800a801f000c007801f00120104008851b04520332008c00901f2007c251400b8012002a007c0f900130034020800f001a0bf41618008801f059c001400b8b2a383a004c22d00072abc0058013001e01140238ac90112002453f88fd120220cc8d08003156d002e0448aaf0026003c1a3800d001600646df400b80260d1c006800f008e2b3491f8ac900120064008800a8027003c0098ac9008e0224208803680270114696859f247a10e40148ac8801f00540178301001e28c400a802f05ca03ec0a880470026053c08c82510141004e00a8a31005e0b9400984ad159900560a8801514622a1c08c8ab30cda0d2401a8141176a2aec003814c802b28c40a8801700364a5417e805d14fa005408c807f1572136c65f401b86920a7a00bc10d0606054494a82fd002a01fc0c68cb3065a29fa00acef503824a540a88703006a1b0c8bb800702e6009c00a90a1034607a400b80bc802b001c012805280073eec19d81050005003e0208a6500fa016456440038006292455a806f0101000e5728015001e000c1a4833b068e010455a801b05d600840c78571005a00cc58b80428043025c3bc805a803700fc03987451529000e00d8ae5001e00540208023005619b40018031186d000e00a83790382) (ReplayFast.packedGroup 0 0xd0006001400040039a2e001c0048041028e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22437 : (runProg 6 (evenMask 217) (s22437,get4 s22437 0) p22437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h26 h36 h76 h82 h84 h88 h90 h100 h102 h104 h110 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u22 22),(R Z4791 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z6399 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7558 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z194,(R (R Z4012 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1283 u90 90),(R Z5065 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2197,(R (R Z6932 u24 24) u88 88),Z2197,Z2197⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5377 u22 22) u36 36) u100 100),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2479,(R Z7197 u82 82),Z2479,Z2479⟩,(R u127 Z3292 127)⟩,⟨⟨Z671,(R (R Z4514 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1657 u88 88),(R Z5870 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z7410 u24 24) u88 88),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R (R Z4904 u76 76) u84 84),Z979,Z979⟩,⟨Z2108,(R Z6659 u110 110),Z2108,Z2108⟩,⟨Z2965,Z7604,Z2965,Z2965⟩⟩,⟨⟨Z258,(R Z4074 u76 76),Z258,Z258⟩,⟨(R u26 Z1302 26),(R (R Z5154 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2248,(R Z7043 u82 82),Z2248,Z2248⟩,Z3197⟩,⟨⟨(R u26 Z478 26),(R Z4282 u22 22),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1497,(R Z5503 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2535 113),(R Z7217 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3357⟩,⟨⟨Z718,(R (R Z4578 u36 36) u100 100),Z718,Z718⟩,⟨(R u102 Z1756 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2745 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1071,(R (R Z4946 u22 22) u76 76),Z1071,Z1071⟩,⟨Z2141,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2141,Z2141⟩,⟨Z3018,Z7711,Z3018,Z3018⟩⟩,⟨⟨(R u102 Z292 102),(R Z4120 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1366,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1366,Z1366⟩,⟨Z2315,(R (R Z7092 u24 24) u88 88),Z2315,Z2315⟩,(R Z3227 u110 110)⟩,⟨⟨(R u79 Z556 79),(R (R Z4332 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1534,(R (R Z5761 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2568 113),(R Z7264 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3445⟩,⟨⟨(R u79 Z743 79),(R Z4668 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z6203 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2794,(R (R Z7520 u24 24) u88 88),Z2794,Z2794⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3911 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2164,(R (R Z6800 u24 24) u88 88),Z2164,Z2164⟩,⟨Z3083,Z7811,Z3083,Z3083⟩⟩,⟨⟨Z349,Z4170,Z349,Z349⟩,⟨Z1404,(R (R Z5309 u84 84) u112 112),Z1404,Z1404⟩,⟨(R Z2369 u38 38),Z7136,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z621 15),Z4470,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3496⟩,⟨⟨(R u15 Z765 15),(R Z4724 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1956 102),(R (R Z6367 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2849 127),(R (R Z7538 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z4811 u124 124),Z941,Z941⟩,⟨Z2029,Z6570,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1290 26),(R Z5072 u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2214,(R (R Z6949 u24 24) u88 88),Z2214,Z2214⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4238 u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1465,(R (R (R Z5381 u22 22) u36 36) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨Z690,Z4534,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R Z4916 u76 76),Z986,Z986⟩,⟨Z2115,Z6679,Z2115,Z2115⟩,⟨(R u26 Z2981 26),Z7622,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4082 u36 36) u76 76) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1306 26),(R (R Z5188 u112 112) u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2255,(R Z7052 u82 82),Z2255,Z2255⟩,Z3201⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4292 u22 22),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1503,(R Z5508 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z7227 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3375⟩,⟨⟨(R Z722 u110 110),(R (R Z4586 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1782,Z6091,Z1782,Z1782⟩,⟨Z2764,(R (R (R Z7508 u24 24) u88 88) u110 110),Z2764,Z2764⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨Z1110,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1110,Z1110⟩,⟨Z2145,(R Z6761 u82 82),Z2145,Z2145⟩,⟨(R u63 Z3030 63),Z7718,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4138,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z1376,Z1376⟩,⟨(R Z2343 u110 110),Z7097,(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3234 63)⟩,⟨⟨Z569,(R (R Z4430 u36 36) u100 100),Z569,Z569⟩,⟨Z1541,(R (R (R Z5766 u36 36) u100 100) u124 124),Z1541,Z1541⟩,⟨(R u113 Z2573 113),(R (R Z7279 u82 82) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3456⟩,⟨⟨(R u79 Z748 79),Z4690,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z6223 u82 82),Z1886,Z1886⟩,⟨(R u102 Z2799 102),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z3959 u112 112),Z139,Z139⟩,⟨Z1171,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1171,Z1171⟩,⟨Z2171,(R (R Z6804 u24 24) u88 88),Z2171,Z2171⟩,⟨Z3091,Z7846,Z3091,Z3091⟩⟩,⟨⟨(R Z377 u24 24),(R Z4176 u112 112),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1408 26),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2401,(R Z7157 u104 104),Z2401,Z2401⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z632 15),Z4486,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1606,(R (R (R Z5785 u36 36) u100 100) u112 112),Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z7321,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3506⟩,⟨⟨(R u79 Z786 79),(R Z4745 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2859,(R (R Z7545 u24 24) u88 88),Z2859,Z2859⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z965 u84 84),(R (R Z4863 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,Z6594,Z2050,Z2050⟩,⟨Z2935,(R (R Z7566 u24 24) u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1294 26),(R Z5087 u22 22),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2236,(R (R Z6956 u24 24) u88 88),Z2236,Z2236⟩,Z3177⟩,⟨⟨(R u65 Z449 65),(R Z4256 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R (R Z5406 u22 22) u124 124),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3324⟩,⟨⟨Z695,Z4550,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),Z1038,Z1038⟩,⟨Z2125,Z6703,Z2125,Z2125⟩,⟨Z2997,Z7662,Z2997,Z2997⟩⟩,⟨⟨(R u102 Z282 102),(R Z4096 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1311 26),(R (R Z5201 u22 22) u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7083 u24 24) u88 88),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3212⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4299 u22 22) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1510,(R (R Z5667 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R (R Z7241 u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3393⟩,⟨⟨(R u15 Z730 15),(R Z4636 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),(R (R Z6115 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7512 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4964 u76 76) u124 124),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2149,Z6774,Z2149,Z2149⟩,⟨(R u127 Z3057 127),Z7726,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4146,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,(R Z5285 u84 84),Z1392,Z1392⟩,⟨Z2349,Z7106,Z2349,Z2349⟩,(R u63 Z3247 63)⟩,⟨⟨Z581,Z4446,Z581,Z581⟩,⟨(R Z1548 u90 90),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2597 49),(R Z7285 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3464⟩,⟨⟨(R u79 Z755 79),(R Z4704 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z6314,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z7528 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3976 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5046 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2178,Z6828,Z2178,Z2178⟩,Z3095⟩,⟨⟨Z390,Z4186,Z390,Z390⟩,⟨Z1412,(R (R (R Z5363 u22 22) u36 36) u100 100),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7166,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z646 79),Z4496,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5819 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,(R (R Z7398 u24 24) u88 88),Z2665,Z2665⟩,Z3525⟩,⟨⟨Z811,Z4753,Z811,Z811⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z6383 u24 24) u88 88),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2882 u24 24),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,(R (R Z4867 u36 36) u100 100),Z972,Z972⟩,⟨Z2099,(R Z6630 u104 104),Z2099,Z2099⟩,⟨(R u113 Z2947 113),(R Z7581 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4058 u22 22) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1298 26),(R (R Z5138 u36 36) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2241,(R Z7027 u110 110),Z2241,Z2241⟩,Z3189⟩,⟨⟨(R u26 Z471 26),(R Z4268 u22 22),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1482,(R (R Z5467 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3328⟩,⟨⟨Z708,(R (R Z4568 u36 36) u100 100),Z708,Z708⟩,⟨(R (R Z1735 u36 36) u38 38),Z6023,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,(R (R Z4939 u22 22) u76 76),Z1052,Z1052⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨(R (R Z3014 u90 90) u124 124),Z7685,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z287,(R (R Z4108 u76 76) u112 112),Z287,Z287⟩,⟨Z1357,(R Z5251 u84 84),Z1357,Z1357⟩,⟨Z2295,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2295,Z2295⟩,Z3221⟩,⟨⟨(R u15 Z524 15),(R (R Z4308 u22 22) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1519 26),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2548 49),(R Z7254 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3415⟩,⟨⟨(R u15 Z735 15),Z4648,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1811,Z6167,Z1811,Z1811⟩,⟨(R u102 Z2789 102),(R (R Z7516 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5008 u76 76) u112 112),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2153,(R (R Z6795 u24 24) u88 88),Z2153,Z2153⟩,⟨(R Z3068 u124 124),(R Z7765 u110 110),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4160,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1396 26),(R (R Z5303 u84 84) u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2360,Z7123,Z2360,Z2360⟩,(R u127 Z3252 127)⟩,⟨⟨Z590,(R Z4456 u112 112),Z590,Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5776 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3489⟩,⟨⟨(R u15 Z761 15),(R (R Z4714 u112 112) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),(R (R Z6359 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),(R (R Z7534 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3998,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u26 Z1242 26),(R (R Z5053 u76 76) u112 112),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2187 u110 110),Z6896,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4206 u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5371 u22 22) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2465,(R Z7177 u82 82),Z2465,Z2465⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z658 79),(R Z4506 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1653 u88 88),Z5842,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2673 u36 36),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4777 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2001,(R (R Z6390 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2886,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2886,Z2886⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z4795 u22 22) u112 112),Z917,Z917⟩,⟨(R Z2025 u104 104),Z6539,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7559 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4018,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R Z5066 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2198,(R (R Z6946 u24 24) u88 88),Z2198,Z2198⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,(R (R (R (R Z5378 u22 22) u36 36) u100 100) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z680,(R (R Z4516 u36 36) u100 100),Z680,Z680⟩,⟨Z1659,(R (R Z5871 u112 112) u124 124),Z1659,Z1659⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z7429,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z4905 u22 22) u76 76),Z980,Z980⟩,⟨Z2110,Z6663,Z2110,Z2110⟩,⟨(R u26 Z2972 26),Z7607,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4076 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1303 26),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2249,(R Z7044 u82 82),Z2249,Z2249⟩,Z3198⟩,⟨⟨Z481,(R Z4284 u22 22),Z481,Z481⟩,⟨Z1499,(R (R Z5504 u112 112) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z7218 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3359⟩,⟨⟨(R Z719 u110 110),(R (R Z4580 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u102 Z1757 102),Z6067,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2750,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2750,Z2750⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z4947 u22 22) u76 76),Z1072,Z1072⟩,⟨Z2142,(R Z6751 u82 82),Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R Z7713 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4122 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1369,(R (R (R Z5270 u36 36) u84 84) u100 100),Z1369,Z1369⟩,⟨Z2318,(R (R Z7093 u24 24) u88 88),Z2318,Z2318⟩,(R Z3228 u110 110)⟩,⟨⟨(R u79 Z557 79),(R Z4364 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1535,(R (R Z5762 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2569 113),(R Z7267 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3451⟩,⟨⟨(R u79 Z744 79),Z4672,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z6211 u82 82),Z1817,Z1817⟩,⟨(R u102 Z2795 102),(R (R Z7521 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3931,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2165,(R (R Z6801 u24 24) u88 88),Z2165,Z2165⟩,⟨Z3085,(R (R Z7827 u104 104) u110 110),Z3085,Z3085⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R u26 Z1405 26),(R (R Z5310 u84 84) u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2370 u38 38),Z7144,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4474 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u15 Z766 15),Z4726,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1957 102),(R (R Z6371 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2850 127),(R (R Z7541 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R (R Z4849 u36 36) u100 100),Z960,Z960⟩,⟨Z2038,(R Z6574 u104 104),Z2038,Z2038⟩,⟨(R u49 Z2926 49),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4034 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1291 26),(R Z5076 u22 22),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2217,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2217,Z2217⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z440 65),(R Z4242 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1469,(R (R Z5393 u22 22) u112 112),Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3320⟩,⟨⟨Z691,(R Z4538 u112 112),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5963 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R (R Z4917 u76 76) u112 112),Z990,Z990⟩,⟨Z2116,Z6683,Z2116,Z2116⟩,⟨(R u26 Z2983 26),(R Z7623 u110 110),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1307 26),(R Z5192 u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2258,(R (R Z7054 u24 24) u88 88),Z2258,Z2258⟩,Z3203⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4294 u22 22),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1504,(R Z5606 u124 124),Z1504,Z1504⟩,⟨Z2541,(R (R Z7231 u82 82) u104 104),Z2541,Z2541⟩,Z3378⟩,⟨⟨(R Z723 u110 110),(R (R Z4588 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1783,(R Z6102 u82 82),Z1783,Z1783⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7509 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z4959 u76 76),Z1111,Z1111⟩,⟨Z2146,(R Z6763 u82 82),Z2146,Z2146⟩,⟨(R u63 Z3031 63),Z7722,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1382,Z1382⟩,⟨(R Z2344 u110 110),Z7098,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3237 63)⟩,⟨⟨Z576,(R (R Z4432 u36 36) u100 100),Z576,Z576⟩,⟨Z1542,(R (R Z5767 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2575 113),(R Z7282 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3458⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u38 38),(R Z6227 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2801,(R (R Z7525 u24 24) u88 88),Z2801,Z2801⟩,Z3686⟩⟩,⟨⟨⟨Z141,(R Z3966 u124 124),Z141,Z141⟩,⟨Z1174,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1174,Z1174⟩,⟨Z2172,(R (R Z6805 u24 24) u88 88),Z2172,Z2172⟩,⟨Z3092,Z7848,Z3092,Z3092⟩⟩,⟨⟨(R Z378 u24 24),Z4180,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1409 26),(R Z5356 u22 22),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7158,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3264⟩,⟨⟨(R u15 Z634 15),Z4488,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z7332,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3517⟩,⟨⟨(R u79 Z787 79),(R (R Z4747 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6379 u24 24) u88 88),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2860,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2860,Z2860⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6595,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z7567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4050 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1295 26),Z5099,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2237,(R (R Z6957 u24 24) u88 88),Z2237,Z2237⟩,Z3182⟩,⟨⟨(R u65 Z452 65),(R Z4262 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R (R Z5412 u22 22) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3325⟩,⟨⟨Z702,(R (R Z4558 u36 36) u100 100),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R (R Z4930 u76 76) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,(R (R Z6717 u24 24) u88 88),Z2133,Z2133⟩,⟨Z3008,(R Z7668 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u102 Z283 102),(R Z4098 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1341,(R (R (R Z5204 u22 22) u84 84) u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R Z7084 u24 24) u88 88),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,Z3214⟩,⟨⟨Z512,(R (R Z4300 u22 22) u112 112),Z512,Z512⟩,⟨(R u26 Z1512 26),(R (R Z5669 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2545 49),(R Z7243 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3395⟩,⟨⟨(R u15 Z731 15),Z4640,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),(R Z6155 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,(R (R Z7513 u24 24) u88 88),Z2781,Z2781⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4980 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2150,Z6776,Z2150,Z2150⟩,⟨(R u127 Z3061 127),(R Z7729 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4150 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,(R (R Z5290 u84 84) u124 124),Z1393,Z1393⟩,⟨Z2351,Z7107,Z2351,Z2351⟩,(R u127 Z3248 127)⟩,⟨⟨Z585,Z4450,Z585,Z585⟩,⟨(R Z1549 u90 90),(R (R Z5773 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2598 49),(R Z7286 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨(R u79 Z757 79),Z4706,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),(R Z6322 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R (R Z7529 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3691⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3978,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1180 u88 88),(R (R Z5047 u76 76) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z6875,Z2182,Z2182⟩,Z3096⟩,⟨⟨(R Z400 u88 88),Z4188,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1413,(R Z5366 u22 22),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z647 79),(R Z4498 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R Z5824 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2670 u36 36),(R (R Z7399 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4758 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R (R Z6384 u24 24) u88 88),Z1977,Z1977⟩,⟨(R Z2883 u24 24),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R Z4890 u112 112),Z973,Z973⟩,⟨Z2104,(R Z6635 u104 104),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z7583,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R (R Z4060 u22 22) u76 76),Z244,Z244⟩,⟨(R u26 Z1299 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2242,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2242,Z2242⟩,Z3194⟩,⟨⟨(R u26 Z473 26),(R Z4270 u22 22),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1494,(R Z5492 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3345⟩,⟨⟨Z709,(R (R Z4572 u36 36) u100 100),Z709,Z709⟩,⟨(R Z1736 u36 36),Z6026,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1053,(R (R Z4941 u22 22) u76 76),Z1053,Z1053⟩,⟨Z2137,Z6736,Z2137,Z2137⟩,⟨(R (R Z3015 u90 90) u124 124),Z7687,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4114 u76 76) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1361,(R (R Z5254 u84 84) u112 112),Z1361,Z1361⟩,⟨Z2300,(R (R Z7089 u24 24) u88 88),Z2300,Z2300⟩,(R Z3224 u110 110)⟩,⟨⟨(R u79 Z550 79),(R Z4310 u22 22),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1528,(R (R Z5714 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u49 Z2549 49),(R Z7255 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3420⟩,⟨⟨(R u15 Z737 15),Z4652,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2790,(R (R Z7517 u24 24) u88 88),Z2790,Z2790⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1129,(R (R Z5010 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2154,(R (R Z6796 u24 24) u88 88),Z2154,Z2154⟩,⟨Z3073,Z7766,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z343 79),Z4164,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1397 26),(R Z5306 u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2361,Z7127,Z2361,Z2361⟩,(R u127 Z3253 127)⟩,⟨⟨Z591,(R Z4464 u124 124),Z591,Z591⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3491⟩,⟨⟨(R u15 Z762 15),(R (R Z4716 u112 112) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1907 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2841 127),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3706⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4002,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1273,(R Z5058 u84 84),Z1273,Z1273⟩,⟨(R Z2188 u110 110),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4210 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z5374 u22 22) u36 36) u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2475,(R Z7183 u82 82),Z2475,Z2475⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z659 79),(R Z4508 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1654 u88 88),(R Z5853 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7406 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4780 u84 84) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2002,(R (R Z6391 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2896,(R (R Z7554 u24 24) u88 88),Z2896,Z2896⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z4796 u22 22),Z922,Z922⟩,⟨(R Z2027 u104 104),Z6551,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7560 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z4022,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R Z5068 u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2205,(R (R Z6947 u24 24) u88 88),Z2205,Z2205⟩,(R u127 Z3153 127)⟩,⟨⟨(R u1 Z426 1),(R Z4222 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R (R (R Z5379 u22 22) u36 36) u100 100),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z688,Z4522,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5872 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z7479 u110 110),(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z984,(R Z4906 u76 76),Z984,Z984⟩,⟨Z2112,Z6667,Z2112,Z2112⟩,⟨Z2977,(R Z7617 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4078 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1304 26),(R (R Z5156 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2252,(R (R Z7046 u82 82) u104 104),Z2252,Z2252⟩,Z3199⟩,⟨⟨Z492,(R Z4288 u22 22),Z492,Z492⟩,⟨Z1500,(R Z5506 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3372⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4582 u36 36) u100 100) u124 124),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1762 u100 100),Z6079,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2753,(R (R Z7506 u24 24) u88 88),Z2753,Z2753⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R (R (R Z4948 u22 22) u76 76) u112 112),Z1074,Z1074⟩,⟨Z2143,(R Z6752 u82 82),Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R (R Z7714 u104 104) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z294,(R Z4126 u22 22),Z294,Z294⟩,⟨Z1371,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1371,Z1371⟩,⟨Z2319,(R (R Z7094 u24 24) u88 88),Z2319,Z2319⟩,(R Z3229 u110 110)⟩,⟨⟨(R Z562 u76 76),Z4424,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1536,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2570 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3452⟩,⟨⟨(R u79 Z745 79),Z4676,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z6215 u82 82),Z1871,Z1871⟩,⟨(R u102 Z2796 102),(R (R Z7522 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3935 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1167,Z1167⟩,⟨Z2166,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2166,Z2166⟩,⟨Z3086,(R Z7832 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z366,(R Z4174 u112 112),Z366,Z366⟩,⟨(R u26 Z1406 26),(R (R (R Z5317 u22 22) u36 36) u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2372 u38 38),Z7147,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z630 15),Z4482,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3501⟩,⟨⟨(R u15 Z767 15),(R Z4732 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1960 102),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R Z4860 u36 36) u100 100),Z961,Z961⟩,⟨Z2039,(R Z6587 u110 110),Z2039,Z2039⟩,⟨(R u49 Z2927 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4042 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1292 26),(R (R (R Z5078 u22 22) u36 36) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2223,(R (R Z6954 u24 24) u88 88),Z2223,Z2223⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4246 u84 84) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R Z5394 u22 22),Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3321⟩,⟨⟨Z692,(R Z4539 u112 112),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5970,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z4920 u76 76),Z1023,Z1023⟩,⟨Z2121,(R Z6691 u110 110),Z2121,Z2121⟩,⟨(R u26 Z2984 26),Z7626,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z275,(R Z4090 u76 76),Z275,Z275⟩,⟨(R u26 Z1308 26),(R (R Z5196 u22 22) u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2261,Z7057,Z2261,Z2261⟩,Z3208⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4296 u22 22),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),(R Z5643 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),(R Z7235 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3380⟩,⟨⟨(R u15 Z726 15),Z4626,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),(R Z6103 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7510 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,(R (R Z4962 u76 76) u112 112),Z1112,Z1112⟩,⟨Z2147,(R (R Z6765 u24 24) u88 88),Z2147,Z2147⟩,⟨Z3042,(R Z7723 u110 110),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z320 15),Z4142,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,(R (R (R (R Z5275 u36 36) u84 84) u100 100) u124 124),Z1389,Z1389⟩,⟨(R Z2345 u110 110),Z7101,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3241 63)⟩,⟨⟨Z579,Z4438,Z579,Z579⟩,⟨Z1546,(R (R (R Z5770 u36 36) u100 100) u112 112),Z1546,Z1546⟩,⟨(R u49 Z2595 49),(R (R Z7283 u82 82) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3460⟩,⟨⟨(R u79 Z751 79),(R Z4694 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),Z6246,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,(R (R Z7526 u24 24) u88 88),Z2806,Z2806⟩,Z3688⟩⟩,⟨⟨⟨Z146,Z3971,Z146,Z146⟩,⟨(R Z1176 u88 88),(R (R Z5040 u76 76) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2176,Z6817,Z2176,Z2176⟩,⟨Z3093,Z7852,Z3093,Z3093⟩⟩,⟨⟨(R Z379 u24 24),(R Z4182 u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1410 26),(R Z5358 u22 22),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨Z643,Z4492,Z643,Z643⟩,⟨(R Z1628 u24 24),(R (R Z5787 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,Z7340,Z2645,Z2645⟩,Z3521⟩,⟨⟨(R u79 Z792 79),(R (R Z4749 u76 76) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6381 u24 24) u88 88),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2871,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2871,Z2871⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z4865 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6602 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R Z7571 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1296 26),(R Z5100 u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2238,(R (R Z6958 u24 24) u88 88),Z2238,Z2238⟩,Z3183⟩,⟨⟨Z459,(R Z4264 u22 22),Z459,Z459⟩,⟨Z1480,(R (R (R Z5413 u22 22) u112 112) u124 124),Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3326⟩,⟨⟨Z703,(R (R Z4560 u36 36) u100 100),Z703,Z703⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6015 u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,(R Z6731 u82 82),Z2134,Z2134⟩,⟨(R Z3012 u124 124),(R Z7672 u104 104),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z284,(R Z4100 u76 76),Z284,Z284⟩,⟨Z1355,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1355,Z1355⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R Z7085 u24 24) u88 88),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3216⟩,⟨⟨(R u15 Z518 15),(R Z4302 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1513 26),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2546 49),(R Z7251 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3397⟩,⟨⟨(R u15 Z732 15),(R Z4644 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z6159,Z1808,Z1808⟩,⟨(R u102 Z2782 102),(R (R Z7514 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3647⟩⟩,⟨⟨⟨Z113,Z3885,Z113,Z113⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4989 u76 76) u124 124),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2151,(R (R Z6793 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z7754,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4152 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,(R Z5295 u84 84),Z1394,Z1394⟩,⟨Z2352,(R Z7111 u104 104),Z2352,Z2352⟩,(R u127 Z3249 127)⟩,⟨⟨Z588,Z4452,Z588,Z588⟩,⟨(R Z1551 u90 90),(R (R Z5774 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2608 49),(R Z7290 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3467⟩,⟨⟨(R u15 Z759 15),Z4708,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),(R (R Z6350 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),(R (R Z7530 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3982 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u26 Z1236 26),(R Z5050 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2183 u110 110),Z6877,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3097⟩,⟨⟨(R Z401 u104 104),(R (R Z4190 u22 22) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1414,(R Z5368 u22 22),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7175 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z648 79),(R Z4500 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1644,(R (R Z5833 u112 112) u124 124),Z1644,Z1644⟩,⟨(R Z2671 u36 36),(R (R Z7400 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4773 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1978,(R (R (R Z6387 u24 24) u88 88) u110 110),Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R Z4892 u124 124),Z974,Z974⟩,⟨Z2105,(R (R Z6638 u104 104) u110 110),Z2105,Z2105⟩,⟨(R u113 Z2956 113),Z7592,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,(R Z4064 u76 76),Z247,Z247⟩,⟨(R u26 Z1300 26),(R (R Z5152 u36 36) u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2243,(R Z7040 u82 82),Z2243,Z2243⟩,Z3195⟩,⟨⟨(R u26 Z475 26),(R (R (R Z4274 u22 22) u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1495,(R Z5495 u112 112),Z1495,Z1495⟩,⟨(R u113 Z2533 113),(R Z7215 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3351⟩,⟨⟨Z711,(R (R (R Z4574 u36 36) u100 100) u112 112),Z711,Z711⟩,⟨(R Z1737 u38 38),Z6031,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1057,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),Z1057,Z1057⟩,⟨Z2138,Z6747,Z2138,Z2138⟩,⟨(R Z3016 u90 90),Z7692,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4116 u76 76) u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1363,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1363,Z1363⟩,⟨Z2303,(R (R Z7090 u24 24) u88 88),Z2303,Z2303⟩,Z3225⟩,⟨⟨(R u79 Z551 79),(R Z4312 u22 22),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1529,(R (R Z5716 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2550 49),(R Z7256 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3434⟩,⟨⟨(R u15 Z741 15),Z4656,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z6186 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2791 102),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3907 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1141,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1141,Z1141⟩,⟨Z2155,(R (R Z6797 u24 24) u88 88),Z2155,Z2155⟩,⟨Z3074,(R Z7793 u110 110),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z344 79),Z4166,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1398 26),(R (R Z5307 u84 84) u112 112),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2364,Z7131,Z2364,Z2364⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,Z4466,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3493⟩,⟨⟨(R u15 Z763 15),(R Z4718 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R (R Z6363 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R Z7536 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4006,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1274,(R Z5061 u84 84),Z1274,Z1274⟩,⟨Z2189,(R Z6912 u82 82),Z2189,Z2189⟩,(R u63 Z3136 63)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4213 u36 36) u84 84) u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5375 u22 22) u36 36) u100 100),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2477,(R Z7185 u82 82),Z2477,Z2477⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z660 79),Z4510,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R (R Z5864 u112 112) u124 124),Z1655,Z1655⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R (R Z7407 u24 24) u88 88) u110 110),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4783 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,(R (R Z6394 u24 24) u88 88),Z2015,Z2015⟩,⟨(R Z2906 u104 104),(R (R Z7556 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4803 u36 36) u100 100),Z940,Z940⟩,⟨(R Z2028 u104 104),Z6559,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7561 u24 24) u88 88) u110 110),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1289 26),(R (R Z5069 u84 84) u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2211,(R (R Z6948 u24 24) u88 88),Z2211,Z2211⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z434 65),(R Z4234 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R (R (R (R Z5380 u22 22) u36 36) u100 100) u124 124),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3317⟩,⟨⟨Z689,Z4530,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5943,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),Z7482,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3579⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z985,(R (R (R Z4911 u36 36) u76 76) u100 100),Z985,Z985⟩,⟨Z2113,(R Z6675 u110 110),Z2113,Z2113⟩,⟨(R u26 Z2978 26),Z7618,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4080 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1305 26),(R Z5185 u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2254,(R Z7048 u82 82),Z2254,Z2254⟩,Z3200⟩,⟨⟨Z503,(R Z4290 u22 22),Z503,Z503⟩,⟨(R u26 Z1501 26),Z5507,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2538 113),(R Z7222 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3373⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4584 u36 36) u100 100) u124 124),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1765,Z6083,Z1765,Z1765⟩,⟨Z2755,(R (R Z7507 u24 24) u88 88),Z2755,Z2755⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R (R (R Z4950 u22 22) u76 76) u124 124),Z1075,Z1075⟩,⟨Z2144,(R Z6759 u82 82),Z2144,Z2144⟩,⟨(R u63 Z3025 63),(R Z7717 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z300,(R Z4128 u22 22),Z300,Z300⟩,⟨Z1375,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1375,Z1375⟩,⟨(R Z2342 u110 110),Z7095,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3233 63)⟩,⟨⟨Z567,Z4426,Z567,Z567⟩,⟨Z1540,(R (R Z5765 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2572 113),(R Z7278 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3455⟩,⟨⟨(R u79 Z747 79),(R Z4680 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R (R Z6219 u82 82) u110 110),Z1885,Z1885⟩,⟨(R u102 Z2798 102),(R (R Z7523 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3943,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨Z2170,(R (R Z6803 u24 24) u88 88),Z2170,Z2170⟩,⟨Z3087,Z7836,Z3087,Z3087⟩⟩,⟨⟨Z368,(R Z4175 u112 112),Z368,Z368⟩,⟨(R u26 Z1407 26),(R (R Z5350 u22 22) u124 124),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2373 u38 38),Z7151,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z631 15),Z4484,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1969 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,(R (R Z7544 u24 24) u88 88),Z2855,Z2855⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z4861 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2040,Z6591,Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4044 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1293 26),(R Z5081 u22 22),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2224,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2224,Z2224⟩,Z3175⟩,⟨⟨(R u65 Z446 65),(R Z4250 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z5404 u22 22) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3322⟩,⟨⟨Z694,(R Z4548 u124 124),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1037,(R (R Z4926 u76 76) u84 84),Z1037,Z1037⟩,⟨Z2122,(R Z6695 u110 110),Z2122,Z2122⟩,⟨Z2986,Z7647,Z2986,Z2986⟩⟩,⟨⟨(R u102 Z277 102),(R Z4092 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1310 26),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u100 100),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2263 u36 36),(R (R Z7082 u24 24) u88 88),(R Z2263 u36 36),(R Z2263 u36 36)⟩,Z3210⟩,⟨⟨(R Z510 u90 90),(R (R Z4298 u22 22) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1507 26),(R Z5649 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2543 49),(R Z7237 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3392⟩,⟨⟨(R u15 Z727 15),(R Z4634 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),Z6111,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7511 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1122,(R Z4963 u76 76),Z1122,Z1122⟩,⟨Z2148,Z6767,Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z7725,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4144,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1390,Z1390⟩,⟨Z2347,Z7102,Z2347,Z2347⟩,(R u63 Z3245 63)⟩,⟨⟨Z580,Z4444,Z580,Z580⟩,⟨(R Z1547 u90 90),(R (R Z5771 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2596 49),(R Z7284 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3463⟩,⟨⟨(R u79 Z754 79),(R Z4696 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z6307,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3689⟩⟩,⟨⟨⟨Z158,(R Z3974 u76 76),Z158,Z158⟩,⟨(R Z1177 u88 88),(R Z5041 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2177,Z6826,Z2177,Z2177⟩,Z3094⟩,⟨⟨Z380,(R Z4184 u124 124),Z380,Z380⟩,⟨Z1411,(R (R Z5359 u22 22) u112 112),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7163 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z645 79),Z4494,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1629,Z1629⟩,⟨Z2647,Z7389,Z2647,Z2647⟩,Z3524⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4751 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6382 u24 24) u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2880,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z2880,Z2880⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R (R Z4866 u36 36) u100 100) u124 124),Z969,Z969⟩,⟨Z2083,Z6619,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z7573,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4054 u76 76) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1297 26),(R Z5123 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2240,Z6987,Z2240,Z2240⟩,Z3185⟩,⟨⟨(R u26 Z465 26),(R Z4266 u22 22),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1481,(R Z5452 u124 124),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3327⟩,⟨⟨Z705,(R (R Z4564 u36 36) u100 100),Z705,Z705⟩,⟨(R (R Z1734 u36 36) u38 38),Z6019,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1051,(R (R Z4936 u76 76) u84 84),Z1051,Z1051⟩,⟨Z2135,(R (R Z6734 u24 24) u88 88),Z2135,Z2135⟩,⟨(R (R Z3013 u90 90) u124 124),Z7681,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4104 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1356,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1356,Z1356⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R Z7086 u24 24) u88 88),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3218⟩,⟨⟨(R u15 Z519 15),(R (R Z4306 u22 22) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1516,(R (R Z5709 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z7252 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3399⟩,⟨⟨(R u15 Z734 15),Z4646,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1809,Z6163,Z1809,Z1809⟩,⟨(R u102 Z2787 102),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1127 u82 82),(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2152,(R (R Z6794 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u127 Z3063 127),Z7762,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4158,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1395 26),(R (R Z5296 u84 84) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,(R Z7121 u104 104),Z2358,Z2358⟩,(R u127 Z3250 127)⟩,⟨⟨Z589,(R Z4454 u112 112),Z589,Z589⟩,⟨(R Z1552 u90 90),(R (R (R Z5775 u36 36) u100 100) u112 112),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3488⟩,⟨⟨(R u15 Z760 15),(R Z4712 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),(R (R Z6354 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z3986 u22 22),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 Z1241 26),(R (R Z5051 u76 76) u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2184 u110 110),(R (R Z6887 u24 24) u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3124⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4202 u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5369 u22 22) u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7176 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z657 79),Z4502,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1645,(R Z5834 u112 112),Z1645,Z1645⟩,⟨(R Z2672 u36 36),(R (R Z7401 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R (R Z6389 u24 24) u88 88),Z1990,Z1990⟩,⟨(R Z2885 u24 24),(R (R Z7552 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R (R Z4899 u112 112) u124 124),Z978,Z978⟩,⟨Z2107,(R Z6650 u104 104),Z2107,Z2107⟩,⟨(R u113 Z2958 113),Z7596,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,(R Z4072 u76 76),Z249,Z249⟩,⟨(R u26 Z1301 26),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2245,(R Z7041 u82 82),Z2245,Z2245⟩,Z3196⟩,⟨⟨(R u26 Z476 26),(R (R (R Z4276 u22 22) u36 36) u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1496,(R Z5497 u124 124),Z1496,Z1496⟩,⟨(R u113 Z2534 113),(R Z7216 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨Z714,(R (R (R Z4576 u36 36) u100 100) u112 112),Z714,Z714⟩,⟨(R u102 Z1755 102),Z6042,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2744 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,(R (R Z4945 u22 22) u76 76),Z1063,Z1063⟩,⟨Z2139,(R Z6748 u82 82),Z2139,Z2139⟩,⟨(R (R Z3017 u90 90) u124 124),Z7707,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4118 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1364,(R Z5261 u84 84),Z1364,Z1364⟩,⟨Z2304,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2304,Z2304⟩,(R Z3226 u110 110)⟩,⟨⟨(R u79 Z555 79),(R (R Z4330 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1530,(R Z5736 u124 124),Z1530,Z1530⟩,⟨(R u49 Z2551 49),(R Z7260 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3437⟩,⟨⟨(R u79 Z742 79),(R Z4660 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z6199 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z7519 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3910 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1142,Z1142⟩,⟨Z2156,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2156,Z2156⟩,⟨Z3079,(R Z7808 u110 110),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z346 79),Z4168,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1399,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1399,Z1399⟩,⟨Z2367,Z7132,Z2367,Z2367⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z619 15),Z4468,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3495⟩,⟨⟨(R u15 Z764 15),(R Z4720 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R (R Z6366 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R (R Z7537 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3719⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4010 u36 36) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1282 u90 90),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,(R (R Z6918 u24 24) u88 88),Z2191,Z2191⟩,(R u63 Z3140 63)⟩,⟨⟨Z406,(R (R (R Z4214 u36 36) u84 84) u100 100),Z406,Z406⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5376 u22 22) u36 36) u100 100),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2478,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2478,Z2478⟩,(R u63 Z3274 63)⟩,⟨⟨Z669,Z4512,Z669,Z669⟩,⟨(R Z1656 u88 88),(R Z5868 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7408 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3574⟩,⟨⟨(R u26 Z878 26),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2022,(R (R Z6395 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2907 u88 88),(R (R (R Z7557 u24 24) u88 88) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22437 ok22437)
