import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39950 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309941) (lf 1044956066809086032) (lf 155653)) (node (lf 1315106069458231300) (lf 860264503768612872) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 5436432397) (lf 127550328922192) (lf 5436432397) (lf 5436432397)) (node (lf 16040943823) (lf 990873288056635412) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 9298122862643030704144) (lf 5033517067) (lf 5033517067)) (node (lf 129204361732267) (lf 1044912086343999500) (lf 129204361732267) (lf 129204361732267)) (node (lf 46734814781461) (lf 765686706665242632) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 990907372917112868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 113261241024556) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 945860936248999974) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 8117234002149041668108) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 1098976173398310960) (lf 2023663) (lf 2023663))) (node (node (lf 51129237069845) (lf 136351656640566) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916332482716) (lf 1044940129259290680) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 891789697402585100) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 8560181064089500958776) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 882780300131205128) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532684431) (lf 1099005860212703327) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255348851) (lf 1044926379994693668) (lf 8255348851) (lf 8255348851))) (node (node (lf 3020136461) (lf 113260167282716) (lf 3020136461) (lf 3020136461)) (node (lf 33538124898317) (lf 1004410478975811604) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832803989) (lf 990866690986606600) (lf 14832803989) (lf 14832803989)) (node (lf 17249018089) (lf 8117414160427787976742) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946329107) (lf 100067235512366) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418983) (lf 990885382885965866) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890978005) (lf 6936723446222775697420) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249018081) (lf 1098981670956531760) (lf 17249018081) (lf 17249018081))) (node (node (lf 121508719730843) (lf 131955623329876) (lf 121508719730843) (lf 121508719730843)) (node (lf 1736901) (lf 1004413780731969604) (lf 1736901) (lf 1736901)) (node (lf 15503777959) (lf 945837291111481364) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 8117450201319434911804) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 8855193839290336739344) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 1098983321566609416) (lf 57728185999399) (lf 57728185999399)) (node (lf 663569) (lf 666607514862911496) (lf 663569) (lf 663569)) (node (lf 68727597867093) (lf 127550328537124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 8265123215508996046876) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 1044916484390510612) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430036119) (lf 7305757404690416893960) (lf 14430036119) (lf 14430036119)) (node (lf 16846250171) (lf 9003056034351061729318) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 123157516910646) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 14965932080) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 801717702841729036) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 990907372917112880) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615890572) (lf 9150548944137946316878) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117661570228358) (lf 909835989198389318) (lf 117661570228358) (lf 117661570228358)) (node (lf 136355080093864) (lf 81369229557780) (lf 136355080093864) (lf 136355080093864)) (node (lf 3408215) (lf 8117459212916736180292) (lf 3408215) (lf 3408215)))) (node (node (node (lf 139273) (lf 113259361976336) (lf 139273) (lf 139273)) (node (lf 101166412513416) (lf 891817738975625228) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 882780298319003656) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 891820483057057828) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 113260972589096) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695672337) (lf 6375997476) (lf 62125695672337) (lf 62125695672337)) (node (lf 104576584825608357357961242) (lf 909801896888844296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549853) (lf 8560136020396645777450) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959660571) (lf 119860592590926) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 990896933328093234) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 828739302619283468) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 1098976173398556722) (lf 3227941) (lf 3227941))) (node (node (lf 1826959) (lf 8855446079352376918102) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 945866978798223434) (lf 1663051) (lf 1663051)) (node (lf 16175161517) (lf 7231970434992514236436) (lf 16175161517) (lf 16175161517)) (node (lf 3162467) (lf 909835981749305414) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 9003002015344788996178) (lf 1106053)) (node (lf 56627600613383) (lf 1004384089891045384) (lf 56627600613383) (lf 56627600613383)) (node (lf 6241787973) (lf 134155384815696) (lf 6241787973) (lf 6241787973)) (node (lf 16040714415) (lf 8560235087493820203028) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 9298140877041540218896) (lf 13624254603) (lf 13624254603)) (node (lf 129205167055019) (lf 105013292859412) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 7231889363602151653384) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554793) (lf 1099005860212703268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 123156845821996) (lf 5570453523) (lf 5570453523)) (node (lf 133053390676114) (lf 1099000915765919782) (lf 133053390676114) (lf 133053390676114)) (node (lf 6241869853) (lf 765688905285795852) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 909828284765110320) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477261) (lf 123157785346106) (lf 33537319477261) (lf 33537319477261)) (node (lf 1135011022429847708) (lf 891817742196850748) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274567) (lf 8560199054298754662412) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 8560199078488010473528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583082487942) (lf 1004411577682149384) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1071978770998018190) (lf 6789032397843495747592) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 882798990016725028) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049483) (lf 131951865233436) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538124849165) (lf 909808494965243924) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206597) (lf 801715505831755784) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302812360888) (lf 7748515307749944885286) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 117108525670533) (lf 123156980039726) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 105015708942384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733455517) (lf 8117315066942334484492) (lf 121510733455517) (lf 121510733455517)) (node (lf 3219847) (lf 945863679390810160) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638221) (lf 136354072559706) (lf 103914654638221) (lf 103914654638221)) (node (lf 14228693124) (lf 945863686705791044) (lf 14228693124) (lf 14228693124)) (node (lf 7047274537) (lf 7231871355800711905300) (lf 7047274537) (lf 7047274537)) (node (lf 3359055) (lf 8560181066288524214332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 7822194185559232315408) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 1004384090159480844) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223377) (lf 7305577260705321746440) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798484) (lf 846777889042399268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 95668786282536) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 105014769303588) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101255893) (lf 9002857859474782650376) (lf 15101255893) (lf 15101255893)) (node (lf 68727732084797) (lf 882798990016774186) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429905047) (lf 116560715481146) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 134153237332016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 909804095509233676) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 1099005860212703280) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 9150566958536455831630) (lf 1319067) (lf 1319067)) (node (lf 5436399685) (lf 122608834707526) (lf 5436399685) (lf 5436399685)) (node (lf 7181262891) (lf 801722102901522452) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 8117477227315245695044) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92918464454789) (lf 123154966773776) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 1004413776973873164) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 990866690986508296) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 990899676335603748) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072140) (lf 123156577386536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 91882494582086001678942224) (lf 120952655151140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 138003542139083) (lf 1044909887320621064) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 891806190077001770) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537361555) (lf 131955623329876) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 882810542673657912) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 7305757406889440149516) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 7453331383668640809016) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 105012488036360) (lf 2214830097) (lf 2214830097)) (node (lf 58829979607051) (lf 1044946171204460618) (lf 58829979607051) (lf 58829979607051)) (node (lf 138554573144236) (lf 7305793440084505690132) (lf 138554573144236) (lf 138554573144236)) (node (lf 3211625) (lf 1098987168514834502) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109426215) (lf 1004393985495842824) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1495245659191148556) (lf 1044950569250971730) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 62129454063665) (lf 9003056024455457079316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 92369446043676) (lf 13624369291) (lf 13624369291)) (node (lf 1053944578930204810) (lf 860280997248581652) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916741) (lf 8560054936911655288840) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 91264834207782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 113261241024556) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 882810541734133802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 882782497342259212) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067553) (lf 1044936275599491120) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 117661569302606) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 990895278490615868) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 1098955282677628940) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 1098979471933440056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 8264843985735028801552) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 74773166686216) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465169) (lf 7453115184498247565320) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 1044928579017981988) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992653) (lf 122605479264276) (lf 12684992653) (lf 12684992653)) (node (lf 9003002017000365523092) (lf 6936804508817045258248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255135803) (lf 891803991053746214) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558232961156) (lf 123156980039726) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639543) (lf 122608700391472) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 6789167508031340363788) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326211) (lf 108857020432432) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912925767) (lf 990899676537126980) (lf 6912925767) (lf 6912925767)) (node (lf 108807751488355205487820840) (lf 765693303735009300) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162451) (lf 990895278289190972) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 860280996711710732) (lf 31339370061833) (lf 31339370061833)) (node (lf 50033618231379) (lf 8117233999950018412552) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 945857082320945188) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 113260972589096) (lf 11745222795) (lf 11745222795)) (node (lf 26941189365801) (lf 105015977410596) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354475983060) (lf 8117450172732132589576) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599029) (lf 1044928579018031146) (lf 16980599029) (lf 16980599029))) (node (node (lf 2214764553) (lf 1736788) (lf 2214764553) (lf 2214764553)) (node (lf 138001394393267) (lf 882803389875388466) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1098955282677366796) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 882803388868755506) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 9298239990318203011150) (lf 1826977) (lf 1826977)) (node (lf 5436399625) (lf 1044943978019749958) (lf 5436399625) (lf 5436399625)) (node (lf 1925323) (lf 7231952420594004721684) (lf 1925323) (lf 1925323)) (node (lf 3318163) (lf 1044942872669454404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92368171745412) (lf 7822347307946563190800) (lf 92368171745412) (lf 92368171745412)) (node (lf 32438747488267) (lf 122604942393356) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089988771796639890) (lf 747672308155727880) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577781975) (lf 1044943972181000228) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 8855364989270316662824) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284424723) (lf 860285396503117862) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675210) (lf 9003001974662858768392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 990885382684540970) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 131956428636256) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 891813887665029176) (lf 68723570860061) (lf 68723570860061)) (node (lf 1594336947366314084) (lf 8117414146134136815628) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3195179) (lf 7305793459875714990136) (lf 3195179) (lf 3195179))) (node (node (lf 6509830161) (lf 105015306608690) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 115461539381328) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 8560172037099036901396) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 1044946171204337738) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 860285394489851912) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 1044957723861254236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194345) (lf 882796790993436708) (lf 16175194345) (lf 16175194345))) (node (node (lf 24740957888523) (lf 94568469331996) (lf 24740957888523) (lf 24740957888523)) (node (lf 33538393350187) (lf 860290892853379092) (lf 33538393350187) (lf 33538393350187)) (node (lf 134705007206611) (lf 846751500763267080) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283577) (lf 7231952430489609371686) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 131952938975276) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 105014769614890) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 990868890009763852) (lf 8389369941) (lf 8389369941)) (node (lf 17249050873) (lf 909830483788398640) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186389) (lf 136353267253326) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 891820484734795844) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 9003056020057410568204) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 9003002001051137835064) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 92368640737296) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061863) (lf 990866690986729480) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192783) (lf 8559919828922833928200) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 107756703318052) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907479523466) (lf 8855364982673246896156) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189316623) (lf 990896931314827284) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134471) (lf 8117396129536604045320) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 945847186716491814) (lf 16980598971) (lf 16980598971))) (node (node (lf 188423) (lf 102266795671606) (lf 188423) (lf 188423)) (node (lf 12416630952) (lf 111063492804656) (lf 12416630952) (lf 12416630952)) (node (lf 9298167940976811344028) (lf 765688907835981836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3375377) (lf 115454224498736) (lf 3375377) (lf 3375377))) (node (node (lf 8117288054694580748428) (lf 8855392031758801862734) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 1044957722250641476) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 828743699055116308) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293523) (lf 9003056046445689634876) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 860290892316508172) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668838203410) (lf 765686706262540296) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 136355885498580) (lf 909830483788398628) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 13892968591) (lf 123156577386536) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688745) (lf 108864469516324) (lf 62125695688745) (lf 62125695688745)) (node (lf 16644833494) (lf 891787498379329544) (lf 16644833494) (lf 16644833494)) (node (lf 17249050869) (lf 7231970447087142141994) (lf 17249050869) (lf 17249050869))) (node (node (lf 1261038684136980500) (lf 1966192) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 102816351084699) (lf 909832140035276850) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 6936804511016068513804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 9002902918560800620594) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 8855446078252865290324) (lf 1826971) (lf 1826971)) (node (lf 7046995977) (lf 1099000917913403462) (lf 7046995977) (lf 7046995977)) (node (lf 16846250187) (lf 7748461254658811691028) (lf 16846250187) (lf 16846250187)) (node (lf 3473761) (lf 9002956971651933814852) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1812045835) (lf 8855391997673941401616) (lf 1812045835) (lf 1812045835)) (node (lf 10994736874783114616842) (lf 990896930777956364) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 51132995625029) (lf 7305658325498614562824) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 115454224498724) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170760) (lf 95669054717996) (lf 87970662170760) (lf 87970662170760)) (node (lf 1378164162030886930) (lf 882810541465698342) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956382669815962) (lf 6789068428839538032652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 828760191729549360) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 116560447045686) (lf 14698373275) (lf 14698373275)) (node (lf 103916399599773) (lf 101161445752888) (lf 103916399599773) (lf 103916399599773)) (node (lf 16242262246) (lf 7453367388276404027404) (lf 16242262246) (lf 16242262246)) (node (lf 3211569) (lf 8117450199120411656248) (lf 3211569) (lf 3211569))) (node (node (lf 123156108116112) (lf 115461539487826) (lf 123156108116112) (lf 123156108116112)) (node (lf 128657491845258) (lf 120959097602128) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194347) (lf 909808493958610964) (lf 16175194347) (lf 16175194347)) (node (lf 3506545) (lf 9003056054142271029322) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155655) (lf 3342709) (lf 1098999263142838352) (lf 155655)) (node (lf 1315106069726666756) (lf 630578720997998600) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6241738821) (lf 127558314950736) (lf 6241738821) (lf 6241738821)) (node (lf 16040943791) (lf 1044916484390387732) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 8265123208911926280208) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 1044957718492545036) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158293) (lf 6567806576947399835656) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 1044950569250865188) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 116559775957036) (lf 5570207763) (lf 5570207763)) (node (lf 102266796662930) (lf 1004418176765280294) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 8559955859918876213260) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 846777889042399280) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025421) (lf 138550679928886) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 1098983324787834936) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564517) (lf 8560181039900245147660) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 9002902921859335503928) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 1004410478170505224) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 5460866824533992112136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 93461709930532) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 116558702215196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 891817739512496148) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443416773) (lf 1044909887320358920) (lf 16443416773) (lf 16443416773)) (node (lf 141303956185273) (lf 8560136018197622521894) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704491029) (lf 102266258800686) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 1044940128319766570) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218715) (lf 7231871351402665394188) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248952545) (lf 891820483057057840) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 119861129461846) (lf 88521223348365) (lf 88521223348365)) (node (lf 14228693124) (lf 107764957970500) (lf 14228693124) (lf 14228693124)) (node (lf 9076870068535266164902) (lf 990873288056274964) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260747) (lf 8560172059089269456956) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764852231) (lf 94567664025616) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 1098953083654496264) (lf 57727112241161) (lf 57727112241161)) (node (lf 7584096337) (lf 6789068426640514777096) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250681444) (lf 134148203610148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239499) (lf 9298140883638609985564) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971431) (lf 1098983322371915796) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650839) (lf 846751502105542664) (lf 16577650839) (lf 16577650839)) (node (lf 16846119099) (lf 801734195516145706) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 131953610063926) (lf 14429642899) (lf 14429642899)) (node (lf 16644513960) (lf 115461539381296) (lf 16644513960) (lf 16644513960)) (node (lf 794719) (lf 828739301008605196) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 1098993765584617520) (lf 3293461) (lf 3293461))) (node (node (lf 778273) (lf 9298122896727891165262) (lf 778273) (lf 778273)) (node (lf 126457663250566) (lf 1004413780866187334) (lf 126457663250566) (lf 126457663250566)) (node (lf 136355549880488) (lf 945837291111579668) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2751602697) (lf 116557896908816) (lf 2751602697) (lf 2751602697)) (node (lf 127555698237606) (lf 891789698409218060) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361361107) (lf 891787497707962376) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 909834881834975268) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398541) (lf 116559507521576) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695639569) (lf 14965932068) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357895706) (lf 9002920909869565952008) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549821) (lf 7305793452179133595690) (lf 16980549821) (lf 16980549821))) (node (node (lf 6107144219) (lf 123159127523406) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 1044940128856637490) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 8117396131735627300876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260709) (lf 9003056040948131495986) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140627507527822) (lf 9298167937122211463254) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6107553867) (lf 990902975072010314) (lf 6107553867) (lf 6107553867)) (node (lf 16980467885) (lf 846758099175309332) (lf 16980467885) (lf 16980467885)) (node (lf 3260771) (lf 945864778902536262) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 9003056058540317540434) (lf 1138821)) (node (lf 30239724199943) (lf 105012487553032) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436383245) (lf 990907379560972370) (lf 5436383245) (lf 5436383245)) (node (lf 8855513644349823500462) (lf 9002956945263654748180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 8855446040869469945872) (lf 11476787339) (lf 11476787339)) (node (lf 837765199746654346) (lf 122605478903828) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64327135043605) (lf 7305676339897124077576) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 7231889380094826070054) (lf 16712130805) (lf 16712130805))) (node (node (lf 10134659219) (lf 131952938975276) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322962) (lf 105014769352746) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718605853) (lf 76969035464716) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 101160438923312) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 138550948364346) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150084252) (lf 103360469008444) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047274535) (lf 945832893065330700) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 945857082321141816) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 7822122127965194256400) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981128999046) (lf 909832137216704520) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 6936606350433440595976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 891806189405683748) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059277) (lf 1004413777510744084) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 8117369107938839773192) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056315) (lf 8560172046994641551398) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 100067235512366) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 105015977410608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 8560036924712169029644) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260675) (lf 990899676335603760) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 131956428636256) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 945863680263340100) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 7748380189865518874644) (lf 8121098345) (lf 8121098345)) (node (lf 3408207) (lf 909830484191166524) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 8264916043329066860560) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 105012755988492) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965201) (lf 7453151213295266594824) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566740) (lf 882806686598234148) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956871) (lf 100066832859176) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 12818186276) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711868629) (lf 7305793433487435923464) (lf 16711868629) (lf 16711868629)) (node (lf 68727329235005) (lf 909820588183650346) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 963870385950048390) (lf 119859250413626) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 860288695843356722) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 76971183046668) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 828760193340211250) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 9298140911126400680014) (lf 1319063) (lf 1319063)) (node (lf 7047012421) (lf 1004418178912763974) (lf 7047012421) (lf 7047012421)) (node (lf 13355992209000575352874) (lf 8117369114535909539860) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3490139) (lf 8560199085085080240196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 756683911430455428) (lf 131951059927056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127555698237576) (lf 76971183169548) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605361344659) (lf 1044909887320260616) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130743) (lf 1044942872669356068) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072136) (lf 131952670539816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11216124826914795126800) (lf 127556167467044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510733373595) (lf 1098953083654373384) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 8560181056392919564330) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 123159664394326) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 882806688410271800) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 7453331359479384997900) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 846777890384609336) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 105012756471820) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694858) (lf 1044957722653294666) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16108044460) (lf 882786896194338836) (lf 16108044460) (lf 16108044460)) (node (lf 3342697) (lf 9003056051943247773766) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253702) (lf 860280996443275272) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1695823) (lf 1098993770618060882) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 91262686642212) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624500363) (lf 8043537106642709839900) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422538) (lf 105013292957716) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16443416787) (lf 9002776794681489833992) (lf 16443416787) (lf 16443416787)) (node (lf 16712130745) (lf 990883183661023270) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 882798991828877354) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 891789696731217932) (lf 8389402717) (lf 8389402717)) (node (lf 8658034801) (lf 1098979471933243440) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 119860592590926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1044940129527726140) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 8560235083095773691916) (lf 16577798375) (lf 16577798375)) (node (lf 3277117) (lf 8117513249515194957880) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 9297861653864642740240) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174565) (lf 122604673957896) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223439) (lf 630578719991365640) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 97859890708516) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 131951865233436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103365704237196) (lf 945860935041040404) (lf 103365704237196) (lf 103365704237196)) (node (lf 1761367) (lf 7231952413996934955016) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 8560181054193896308774) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848892909928580) (lf 131953073193006) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639529) (lf 108864469516336) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 6936741460621285212172) (lf 139103053717661) (lf 139103053717661)) (node (lf 3482023) (lf 1044943972181000240) (lf 3482023) (lf 3482023))) (node (node (lf 121508719730837) (lf 138554572243056) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839052807) (lf 1004423676336767044) (lf 5839052807) (lf 5839052807)) (node (lf 136905372803303) (lf 765693305882492948) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195219) (lf 1044938474622943292) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 1179664) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 105012756086796) (lf 57728186064937) (lf 57728186064937)) (node (lf 12470512453668972429395) (lf 8559955857719852957704) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028053) (lf 1044936275599491108) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 116559507521576) (lf 13892706443) (lf 13892706443)) (node (lf 26941189365777) (lf 107764957872164) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034138836) (lf 8560172030501967134728) (lf 15034138836) (lf 15034138836)) (node (lf 139105067245789) (lf 1098971775351783466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3825475605) (lf 1753174) (lf 3825475605) (lf 3825475605)) (node (lf 103916399583387) (lf 1004410480989077554) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 7231925394598193938444) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 8560172053591711318066) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 8265105231896812109908) (lf 1269911) (lf 1269911)) (node (lf 7047012361) (lf 1044943972181205062) (lf 7047012361) (lf 7047012361)) (node (lf 1925291) (lf 7305739396888977145876) (lf 1925291) (lf 1925291)) (node (lf 3375457) (lf 1098986069003206724) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92368641532038) (lf 7896134284241535614992) (lf 92368641532038) (lf 92368641532038)) (node (lf 58827831894059) (lf 945860934504169484) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970819895442) (lf 6789149491433807593480) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577781943) (lf 111056043720740) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 8265105207707556298792) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 63225878470707) (lf 1004400584578973734) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191345281055680184474) (lf 9003056017858387312648) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 1044928579018293290) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 138553498501216) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1004411580903374904) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925351) (lf 8560136003903971360780) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 7453367412465659838520) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 105015709261880) (lf 10805813393) (lf 10805813393)) (node (lf 128657491869899) (lf 115455096930384) (lf 128657491869899) (lf 128657491869899)) (node (lf 7584211023) (lf 9002893894868871446548) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 1098989367538090058) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 860288693024784392) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 1098999268176199772) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 909818389160312868) (lf 17248952553) (lf 17248952553))) (node (node (lf 1946263563) (lf 8264916049926136627228) (lf 1946263563) (lf 1946263563)) (node (lf 26941055131661) (lf 846758100181942292) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 882780298319101960) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114409) (lf 7305739406784581795878) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161436819) (lf 136350985551916) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 93464864358442) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 1044912086343516172) (lf 6241820701) (lf 6241820701)) (node (lf 17249050865) (lf 103359462211632) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 138552290541646) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1004411581708681284) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 81367081975828) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 7305793462074738245692) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 990896930509520904) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412305) (lf 9002641686692668473352) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 111055640854564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 8043735265026314502172) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 990873288258060308) (lf 61026184060967) (lf 61026184060967)) (node (lf 16577650899) (lf 8560117987306438590472) (lf 16577650899) (lf 16577650899)) (node (lf 16846315739) (lf 990883183661285414) (lf 16846315739) (lf 16846315739))) (node (node (lf 450583) (lf 1490998) (lf 450583) (lf 450583)) (node (lf 136351858475176) (lf 5369225264) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 8117333081340843999244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457297) (lf 120952453726256) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615939732) (lf 8043744299713359953998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 1098986074036666436) (lf 118211393151111) (lf 118211393151111)) (node (lf 136355549880550) (lf 846758097833033748) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342675) (lf 7453376426261984362564) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 882810539720867852) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972421138) (lf 74770012209160) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 138554908754132) (lf 103359462211620) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7600842263877932630150) (lf 131952670539816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 122608834625572) (lf 62125695688721) (lf 62125695688721)) (node (lf 16644833492) (lf 8117459179931387346952) (lf 16644833492) (lf 16644833492)) (node (lf 141304224719069) (lf 7305757423382114566186) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1261038684136980488) (lf 2031736) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 138001260109995) (lf 105015306485810) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095471648) (lf 7231952416195958210572) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522847) (lf 9002920932959310135346) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 8265123247394833252438) (lf 1237135) (lf 1237135)) (node (lf 7047094281) (lf 111063492853834) (lf 7047094281) (lf 7047094281)) (node (lf 16846250155) (lf 8117396136133673811988) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 8560280149878373056580) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 8043744265628499492880) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380184383498) (lf 990868890211549196) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 64327672045651) (lf 747672310303211528) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393833) (lf 120952453726244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 87970662154376) (lf 7822203208151649861676) (lf 87970662154376) (lf 87970662154376)) (node (lf 102816619585683) (lf 882796792805621798) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 6936642381429482881036) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 846774590507466800) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (node (lf 139100906021037) (lf 122607895183416) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852597349) (lf 882782498147827724) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 8560172056890246201400) (lf 3244337) (lf 3244337))) (node (node (lf 1315075283132653572) (lf 120959097626716) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1053962173398212746) (lf 120952655151184) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194343) (lf 8117477200926966628372) (lf 16175194343) (lf 16175194343)) (node (lf 3539313) (lf 990907372917112912) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 1099005860212703312) (lf 155659)) (node (lf 1368103) (lf 1004379691844468744) (lf 1368103) (lf 1368103)) (node (lf 5033730061) (lf 134153237332048) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 1098959680724140052) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 8855419019271705673744) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 1098983321835044876) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045637) (lf 6789167505832317108232) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 1044956066809085988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570224147) (lf 117659287601196) (lf 5570224147) (lf 5570224147)) (node (lf 133053390700723) (lf 1044940128051331110) (lf 133053390700723) (lf 133053390700723)) (node (lf 6241869909) (lf 9002677717688710758412) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 882806686598234160) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 8265096208204882935862) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198940) (lf 882810542942093372) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 909804095912099852) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 909828285167910968) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 819750800968704134) (lf 891817738707189768) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 999912930287337614) (lf 630578717038575624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 828755793682972708) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 119857237147676) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055082509) (lf 1004411578487455764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295802005) (lf 1098953083654111240) (lf 14295802005) (lf 14295802005)) (node (lf 17249018041) (lf 7453367402570055188518) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182981046450943836164) (lf 1425454) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 1098983323848310826) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709890977949) (lf 7305658327697637818380) (lf 123709890977949) (lf 123709890977949)) (node (lf 1157563659344281824) (lf 909834881834975280) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 103914654638229) (lf 138552827412566) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613956) (lf 107758515519556) (lf 1613956) (lf 1613956)) (node (lf 1908841) (lf 1044916484390027284) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 891816085681651772) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617434119) (lf 6715389541134645952528) (lf 2617434119) (lf 2617434119)) (node (lf 31339370061861) (lf 1099000913752653832) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510223377) (lf 6936642379230459625480) (lf 6510223377) (lf 6510223377)) (node (lf 13724936103172250681428) (lf 846774590507466788) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154239495) (lf 94569274638376) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971407) (lf 105014500835364) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 8117414143935113560072) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298289549712696230074) (lf 828755793683021866) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 1523770) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 120959097602096) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 846753699786522636) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 1044956066809086000) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 8265123242996786741326) (lf 778263) (lf 778263)) (node (lf 126458200121478) (lf 108864469598278) (lf 126458200121478) (lf 126458200121478)) (node (lf 1925227) (lf 990873288056373268) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 9002902928456405270596) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335881) (lf 117657408552976) (lf 335881) (lf 335881)) (node (lf 127554691580040) (lf 909832137485139980) (lf 127554691580040) (lf 127554691580040)) (node (lf 133604958691475) (lf 909801896485879816) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130803) (lf 107757508788260) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215841098488869093392) (lf 115461539381284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733439179) (lf 945830694042075144) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664395965) (lf 882798990822244394) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6107127819) (lf 131955220676686) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029082) (lf 1098983324385181746) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8560117989505461846028) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 7231970454783723536440) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 8855446081551400173658) (lf 1318945) (lf 1318945)) (node (lf 7181393995) (lf 1004423676739420234) (lf 7181393995) (lf 7181393995)) (node (lf 16980517037) (lf 8117414150532183326740) (lf 16980517037) (lf 16980517037)) (node (lf 3309923) (lf 990900775847329862) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 9003056064037875679324) (lf 1204357)) (node (lf 56628540203047) (lf 122604673597448) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241787917) (lf 990907373118521426) (lf 6241787917) (lf 6241787917)) (node (lf 1974385) (lf 8560280123490093989908) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 9150593946049359642640) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064430763) (lf 860278798225293332) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12544308438262509879364) (lf 765686708812726280) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775554745) (lf 828753594659766310) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 138550008840236) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 860288695306485802) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 828739301008506892) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 945857082320945200) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 8265096210403906191418) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 945860937725395004) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 990868890010124300) (lf 7449927719) (lf 7449927719)) (node (lf 3522871) (lf 990893079265935416) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 7895909104260166680592) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1004413776705437704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 663631) (lf 7231754255613330292744) (lf 663631) (lf 663631)) (node (lf 16443662547) (lf 909820588183601188) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 113260167282716) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992683) (lf 105013293219860) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206549) (lf 8560090965708674318344) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615707) (lf 9002893904764476096550) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 116559910174766) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 107764957872176) (lf 1515577) (lf 1515577)) (node (lf 139103322218709) (lf 9002758782482003574796) (lf 139103322218709) (lf 139103322218709)) (node (lf 3285391) (lf 1044942872669356080) (lf 3285391) (lf 3285391))) (node (node (lf 121508719763613) (lf 136354475212896) (lf 121508719763613) (lf 121508719763613)) (node (lf 5839118407) (lf 1004418178778546244) (lf 5839118407) (lf 5839118407)) (node (lf 7584161833) (lf 8117315071340380995604) (lf 7584161833) (lf 7584161833)) (node (lf 3440975) (lf 8117477222917199183932) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208302727) (lf 9150359758868735950864) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 76972189581324) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 666607517010395144) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 891813885987192868) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 102265856147496) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 105015306240036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711950551) (lf 882780299124572168) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227619420) (lf 93463857463338) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1543675913) (lf 123157785346106) (lf 1543675913) (lf 1543675913)) (node (lf 103916399648939) (lf 860290894866645042) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 990868890009862156) (lf 1827035) (lf 1827035)) (node (lf 3522841) (lf 9002839868166017318962) (lf 3522841) (lf 3522841))) (node (node (lf 1319055) (lf 8855446074954330406990) (lf 1319055) (lf 1319055)) (node (lf 4765294601) (lf 990900782491205702) (lf 4765294601) (lf 4765294601)) (node (lf 1958123) (lf 9002812830075578630164) (lf 1958123) (lf 1958123)) (node (lf 3539291) (lf 945863679390908484) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79174032212100) (lf 136349106503696) (lf 79174032212100) (lf 79174032212100)) (node (lf 1400875) (lf 105012756348940) (lf 1400875) (lf 1400875)) (node (lf 1089990970954121427) (lf 1098953083654012936) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577880279) (lf 1098986069003108388) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 136350717116456) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124826914660876304) (lf 127550328922148) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 138003542139035) (lf 8117513223126915891208) (lf 138003542139035) (lf 138003542139035)) (node (lf 974943) (lf 909820588586516522) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 123159932829786) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 1004410481391730744) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 846753701128798220) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 8117414170323392626744) (lf 3227943) (lf 3227943))) (node (node (lf 270353) (lf 105014769737770) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 1098989372571549770) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913350828) (lf 7748515297854340235284) (lf 16913350828) (lf 16913350828)) (node (lf 3457387) (lf 945866977925791818) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 80273610948740) (lf 3375485) (lf 80273610948740) (lf 80273610948740)) (node (lf 10847144912192706764806) (lf 105012487651336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535523139655) (lf 1044956072647655516) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323012656) (lf 828753594659684388) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7453250302387237781643) (lf 8264898035527627112476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 860285395295158292) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 801715503818473480) (lf 14295916693) (lf 14295916693)) (node (lf 141303956283625) (lf 1044926379994775590) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 119858310889516) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 891817740988891178) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 909804095509135372) (lf 6510321693) (lf 6510321693)) (node (lf 8658034785) (lf 882808885621522480) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 123159127523406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 1098983325056270396) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 8560280119092047478796) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 8560235107285029503032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 6346436645261274316816) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 945830694914506760) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 7748263089678137262088) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 101158828245028) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 138548935098396) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 945837291984273428) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 7305739390291907379208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 909818389563260966) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558702747780) (lf 136351119769646) (lf 116558702747780) (lf 116558702747780)) (node (lf 1405189058262908968) (lf 108858027065392) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1135030266232520916) (lf 7231889365801174908940) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244301) (lf 111056043720752) (lf 3244301) (lf 3244301))) (node (node (lf 121508719730829) (lf 7896161339924160348238) (lf 121508719730829) (lf 121508719730829)) (node (lf 56630687883271) (lf 1044942878508122180) (lf 56630687883271) (lf 56630687883271)) (node (lf 132506789404841) (lf 8117333085738890510356) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227987) (lf 8560280145480326545468) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11208417415) (lf 113259361976336) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 860285394758287372) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470404365078758055954) (lf 9002677715489687502856) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1135043461982863572) (lf 882808885621522468) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 11745222791) (lf 117659019165736) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688749) (lf 107758515421220) (lf 62125695688749) (lf 62125695688749)) (node (lf 136354475983060) (lf 9002893888271801679880) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599005) (lf 6936804527508742930474) (lf 16980599005) (lf 16980599005))) (node (node (lf 3825377289) (lf 1785946) (lf 3825377289) (lf 3825377289)) (node (lf 138001394393259) (lf 891817741525762098) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695248) (lf 801717704855011340) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3359007) (lf 9002893911361545863218) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 8855401042256591503444) (lf 1269903) (lf 1269903)) (node (lf 7047094341) (lf 1098987173548294214) (lf 7047094341) (lf 7047094341)) (node (lf 16040943819) (lf 7453313349478921994260) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 8117513256112264724548) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92368641532036) (lf 8265069165716397735952) (lf 92368641532036) (lf 92368641532036)) (node (lf 10994520702001000833034) (lf 945832893937762316) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1089990970954113170) (lf 6936723444023752441864) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577650871) (lf 990902974870536228) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724123619464) (lf 8265123222106065813544) (lf 79724123619464) (lf 79724123619464)) (node (lf 1378133375436873746) (lf 860288695038050342) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 9224371956933029675162) (lf 666609713080860684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 1098971775352045610) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 102266795671606) (lf 12550627467) (lf 12550627467)) (node (lf 1423171021246398492) (lf 909832140437930040) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1990887) (lf 9002857861673805905932) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 882806687403638840) (lf 3359023) (lf 3359023))) (node (node (lf 15100813469) (lf 105015977697340) (lf 15100813469) (lf 15100813469)) (node (lf 119860593516682) (lf 122609640030288) (lf 119860593516682) (lf 119860593516682)) (node (lf 7584210991) (lf 891794095449096212) (lf 7584210991) (lf 7584210991)) (node (lf 3457393) (lf 8560235117180634153034) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 1004403881100640264) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 1098999263142862940) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 91264834125860) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946296333) (lf 95667980976156) (lf 1946296333) (lf 1946296333)) (node (lf 33538124898341) (lf 882810540257738772) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804037) (lf 891787497708060680) (lf 14832804037) (lf 14832804037)) (node (lf 136905641238713) (lf 828753596270444582) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7748434236364146507923) (lf 8265069181109560524844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 945860936517435434) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 1098955282677268492) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 990895278289027120) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186381) (lf 119860995244116) (lf 103914386186381) (lf 103914386186381)) (node (lf 696389) (lf 909834889686761540) (lf 696389) (lf 696389)) (node (lf 16577781959) (lf 882786895388770324) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 7453367414664683094076) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006706695) (lf 7822176171160722800656) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 1044940126038065160) (lf 57727649128487) (lf 57727649128487)) (node (lf 794705) (lf 666607514057605128) (lf 794705) (lf 794705)) (node (lf 2007157) (lf 5369102372) (lf 2007157) (lf 2007157))) (node (node (lf 774704907479523460) (lf 8265096193911231774748) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 25841409253391) (lf 1004423673115541524) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134423) (lf 9002839845076273135624) (lf 14430134423) (lf 14430134423)) (node (lf 16846315707) (lf 1044926379995037734) (lf 16846315707) (lf 16846315707))) (node (node (lf 712727) (lf 116560447045686) (lf 712727) (lf 712727)) (node (lf 16644513974) (lf 12818448432) (lf 16644513974) (lf 16644513974)) (node (lf 1135028616763703452) (lf 8560054939110678544396) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522833) (lf 127550328799280) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615939724) (lf 8265105228598277226574) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486173319) (lf 1098986069003329604) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465768) (lf 882786895388868628) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490133) (lf 891820483728162884) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 882782499154460684) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 828737101985251336) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105300) (lf 990895278289027108) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 111063492804644) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 8560181037701221892104) (lf 1794139) (lf 1794139)) (node (lf 17249050845) (lf 7453331375972059414570) (lf 17249050845) (lf 17249050845))) (node (node (lf 1261038684136964104) (lf 2064508) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 138001260109979) (lf 97862910869554) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450596896) (lf 7305739392490930634764) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178789) (lf 990889780731052082) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 8855419057754612645974) (lf 1564823) (lf 1564823)) (node (lf 1477224662940811272) (lf 111057050402890) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 15772246187) (lf 8560117993903508357140) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 9003002007648207601732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 8265105194513416765456) (lf 5033271307) (lf 5033271307)) (node (lf 102816082665643) (lf 1004423672578670604) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995624981) (lf 8117315064743311228936) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926621122665) (lf 127550328799268) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 1004410480183771174) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817045) (lf 7231790286609372577804) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 97861903990832) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 123157516910646) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 945860937456959544) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 8117450174931155845132) (lf 7047258181) (lf 7047258181)) (node (lf 3326257) (lf 9002893914660080746552) (lf 3326257) (lf 3326257))) (node (node (lf 1315106069726691365) (lf 127556167467103) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 5436432453) (lf 122610311200848) (lf 5436432453) (lf 5436432453)) (node (lf 16175194319) (lf 9002920916466635718676) (lf 16175194319) (lf 16175194319)) (node (lf 3178869) (lf 1044950569250865232) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375481) (lf 8560280157574954451026) (lf 1161938600137375748)) (node (lf 30239724216359) (lf 666607518017028104) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738765) (lf 134148203995216) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 8117513229723985657876) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 9150566924451595370512) (lf 11476770955) (lf 11476770955)) (node (lf 102816082649227) (lf 1098955282677751820) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 6936741458422261956616) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259417144) (lf 1098999263142838308) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570256915) (lf 119858310889516) (lf 5570256915) (lf 5570256915)) (node (lf 133053122240658) (lf 1098983323579875366) (lf 133053122240658) (lf 133053122240658)) (node (lf 8389369947) (lf 747674506507878412) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 891813885987192880) (lf 1958111) (lf 1958111))) (node (node (lf 33537319477269) (lf 113262180548666) (lf 33537319477269) (lf 33537319477269)) (node (lf 1135011022429847708) (lf 882808887433527356) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 8117477196528920117260) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 8117477220718175928376) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531660455) (lf 891787499385962504) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1071978770998050958) (lf 6272523563778688778248) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 846770192460890148) (lf 7718199347) (lf 7718199347))) (node (node (lf 95117487743115) (lf 123155772080156) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350157) (lf 909832138022010900) (lf 33538393350157) (lf 33538393350157)) (node (lf 16443416725) (lf 7231925392399170682888) (lf 16443416725) (lf 16443416725)) (node (lf 16712016057) (lf 882796791798988838) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525670547) (lf 116559910174766) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 105015306240048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766869) (lf 747674509326467084) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162371) (lf 107757508788272) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 131956025983066) (lf 121506840682645) (lf 121506840682645)) (node (lf 14228693124) (lf 122608700489796) (lf 14228693124) (lf 14228693124)) (node (lf 8121032807) (lf 1098959680723779604) (lf 8121032807) (lf 8121032807)) (node (lf 3391821) (lf 8117459208518689669180) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 94567664025616) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 860268902083624972) (lf 26940786647049) (lf 26940786647049)) (node (lf 7584096337) (lf 7231790284410349322248) (lf 7584096337) (lf 7584096337)) (node (lf 13724918087124272316500) (lf 1098976173398310948) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 95668786282536) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 122606686879780) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 8560136001704948105224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 846770192460939306) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 113262180548666) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 127556167467056) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 882782497342357516) (lf 778327) (lf 778327)) (node (lf 3375385) (lf 1098999263142838320) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 8855419053356566134862) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442438) (lf 108858027147334) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960491) (lf 1098959680723877908) (lf 7449960491) (lf 7449960491)) (node (lf 3539287) (lf 909834882237677636) (lf 3539287) (lf 3539287)))) (node (node (node (lf 92918464454791) (lf 119856431841296) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 909804096918732812) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 74772159692808) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 945863679390810148) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907356971112272592904) (lf 119858042454056) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11216124826914795126824) (lf 120959097602084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 138003542139091) (lf 990866690986868744) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980353213) (lf 8560172049193664806954) (lf 16980353213) (lf 16980353213))) (node (node (lf 6107389979) (lf 123159530176596) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 860290895269298232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 7231970430594467725324) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 7305757431078695960632) (lf 3326245) (lf 3326245))) (node (node (lf 270365) (lf 9150666044325327929434) (lf 270365) (lf 270365)) (node (lf 6107521035) (lf 1044946177043005514) (lf 6107521035) (lf 6107521035)) (node (lf 16913400042) (lf 8560136008302017871892) (lf 16913400042) (lf 16913400042)) (node (lf 3342691) (lf 1044943972181082182) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 10846928735012546469894) (lf 860278797419986952) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6241689613) (lf 1044950575089516626) (lf 6241689613) (lf 6241689613)) (node (lf 70926084153393) (lf 9003001981259928535060) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476885643) (lf 9298167898639304491024) (lf 11476885643) (lf 11476885643)) (node (lf 1053937981860438154) (lf 747678908379611156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832804051) (lf 8117333079141820743688) (lf 14832804051) (lf 14832804051)) (node (lf 16712130793) (lf 882796790993518630) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 860290894329774122) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057749) (lf 846753699786424332) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067577) (lf 990893079265738800) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 116562057658446) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 990896933999181884) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1044912086343876620) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 1044936275599687736) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 8043483056850111528976) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 105012487913480) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 7305541231908302716936) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 93463857414180) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611234445) (lf 81370236452884) (lf 11611234445) (lf 11611234445)) (node (lf 134704470204565) (lf 9002812823478508863496) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615675) (lf 7453376409769309945894) (lf 8389615675) (lf 8389615675))) (node (node (lf 116558702747794) (lf 119858445107246) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655849) (lf 107758515421232) (lf 3825655849) (lf 3825655849)) (node (lf 123709890928797) (lf 765688905688498188) (lf 123709890928797) (lf 123709890928797)) (node (lf 3293443) (lf 1098986069003108400) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 138553498501216) (lf 103914386137229) (lf 103914386137229)) (node (lf 5302181895) (lf 990899682979577924) (lf 5302181895) (lf 5302181895)) (node (lf 8121032745) (lf 9002758786880050085908) (lf 8121032745) (lf 8121032745)) (node (lf 3457359) (lf 945859281344397372) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 122604942032908) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 7748299118475156291592) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 101160438923300) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892722831) (lf 1376296) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 105015708942372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950549) (lf 7748515291257270468616) (lf 16711950549) (lf 16711950549)) (node (lf 14020102025499227422780) (lf 990885382684278826) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3825393685) (lf 1687630) (lf 3825393685) (lf 3825393685)) (node (lf 103916399648923) (lf 882810542271004722) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 1044912086343614476) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 7453367409167124955186) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 9298167932724164952142) (lf 1564833) (lf 1564833)) (node (lf 7047094343) (lf 990900776048754758) (lf 7047094343) (lf 7047094343)) (node (lf 2056427) (lf 6936804515414115024916) (lf 2056427) (lf 2056427)) (node (lf 3342685) (lf 990899676335702084) (lf 3342685) (lf 3342685)))) (node (node (node (lf 756683911430455428) (lf 138548129792016) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 76972189941772) (lf 32438747504683) (lf 32438747504683)) (node (lf 981902380739747986) (lf 6272640657369000624136) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880247) (lf 108857020432420) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 138549740404776) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 134153237332004) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 9002956938666584981512) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8117477213021594533930) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 138553095848026) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860077) (lf 891817741928415288) (lf 68723570860077) (lf 68723570860077)) (node (lf 942187) (lf 7748479264659274694668) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 8560136028093227171896) (lf 3162411) (lf 3162411))) (node (node (lf 794657) (lf 12818571312) (lf 794657) (lf 794657)) (node (lf 120410416439435) (lf 1098989367538212938) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913399980) (lf 8117450179329202356244) (lf 16913399980) (lf 16913399980)) (node (lf 3285391) (lf 990902974870585418) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 122604673695752) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 1044956066809110620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 846767993437601828) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 860288693830090772) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 828737101985349640) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018101) (lf 1098969576328527910) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 909832139498405930) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 76971182948364) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 891816085010481200) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 131955220676686) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 891820491177246788) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 9003001976861882023948) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 9002956965054864048184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 6420223621556246741008) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 1004418174752014344) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 8117197971152999383048) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 103358119936036) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 7896134290838605381660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 990873288056496148) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248573974) (lf 828737103596027912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 8560199068592405823526) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 138550143057966) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 122608834625584) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 7305676342096147333132) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293453) (lf 990902974870536240) (lf 3293453) (lf 3293453))) (node (node (lf 6936696433977169445004) (lf 8265096221399022469198) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504854511622) (lf 1044942872669577284) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136904835915945) (lf 9002776801278559600660) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277139) (lf 9003002003250161090620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 860288693293219852) (lf 57728185999369) (lf 57728185999369)) (node (lf 12470512451469814947858) (lf 747672307484622856) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 138555110105330) (lf 891816085010481188) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706439) (lf 119858042454056) (lf 13892706439) (lf 13892706439)) (node (lf 26941189333009) (lf 122608700391460) (lf 26941189333009) (lf 26941189333009)) (node (lf 16644751572) (lf 7453376393276635529224) (lf 16644751572) (lf 16644751572)) (node (lf 16980598973) (lf 828755795293700138) (lf 16980598973) (lf 16980598973))) (node (node (lf 1261025489326342152) (lf 1835104) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 138001394393243) (lf 1004411580500721714) (lf 138001394393243) (lf 138001394393243)) (node (lf 12986944728738600452128) (lf 9002812825677532119052) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473695) (lf 891810588123512882) (lf 3473695) (lf 3473695))) (node (node (lf 1564827) (lf 8265123246295321624660) (lf 1564827) (lf 1564827)) (node (lf 5436383241) (lf 1098987168514957382) (lf 5436383241) (lf 5436383241)) (node (lf 16040943787) (lf 828743700665794580) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 8560235113882099269700) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 7896161305839299887120) (lf 1138699) (lf 1138699)) (node (lf 10994736881380318609451) (lf 990868890009985036) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1744981) (lf 7231871349203642138632) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 1044946171204288548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87970662170764) (lf 95669054717996) (lf 87970662170764) (lf 87970662170764)) (node (lf 1378164161762451474) (lf 1004403883113906214) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029609626) (lf 666609713886167052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 9003056036550084984874) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 113261912113206) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064000028) (lf 105015709139000) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1990891) (lf 7305793435686459179020) (lf 1990891) (lf 1990891)) (node (lf 3178801) (lf 7748515317645549535288) (lf 3178801) (lf 3178801))) (node (node (lf 15100813457) (lf 107764958093380) (lf 15100813457) (lf 15100813457)) (node (lf 128656686538890) (lf 120952453726271) (lf 128656686538890) (lf 128656686538890)) (node (lf 7449731119) (lf 9002902902068126203924) (lf 7449731119) (lf 7449731119)) (node (lf 3482023) (lf 8560280153176907939914) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 882810539452432392) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 1099005865245966440) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 990883183660941348) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 1277980) (lf 3020038157) (lf 3020038157)) (node (lf 24741897609229) (lf 882786897200971796) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482325) (lf 74772159791112) (lf 16443482325) (lf 16443482325)) (node (lf 16712114361) (lf 8560118003799113007142) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 8265123224305089069100) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 990896932791222314) (lf 100617327796375) (lf 100617327796375)) (node (lf 105181121531399715726983196) (lf 6789149493632830849036) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249018097) (lf 1044938474622779440) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 123159530176596) (lf 121506572230797) (lf 121506572230797)) (node (lf 565253) (lf 909834883244310596) (lf 565253) (lf 565253)) (node (lf 16577781927) (lf 81369229459476) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 882808886426894396) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 8264898028930557345808) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1044909887320743944) (lf 31338833174537) (lf 31338833174537)) (node (lf 925777) (lf 6272559592575707807752) (lf 925777) (lf 925777)) (node (lf 68727597867123) (lf 120952453464100) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 8855401011470265925660) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 1044940126843371540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650887) (lf 7231970428395444469768) (lf 16577650887) (lf 16577650887)) (node (lf 16846250203) (lf 9002956955159259398182) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 119858981978166) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 6375997488) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 9002776796880513089548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3178773) (lf 134148203872304) (lf 3178773) (lf 3178773))) (node (node (lf 8117414155484147122316) (lf 8855401038958056620110) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200178887) (lf 1099000917779185732) (lf 126458200178887) (lf 126458200178887)) (node (lf 131957033582760) (lf 909808493555744788) (lf 131957033582760) (lf 131957033582760)) (node (lf 3359063) (lf 7748524331441874059332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 8264979093723850162192) (lf 73735) (lf 73735)) (node (lf 128105521160329) (lf 1004410478438940684) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 846751500763168776) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 1044938474622779428) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175837705) (lf 102265856147496) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672361) (lf 12818448420) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133398278219) (lf 9002902895471056437256) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050813) (lf 846770193803214890) (lf 17249050813) (lf 17249050813))) (node (node (lf 1946378251) (lf 116562057658446) (lf 1946378251) (lf 1946378251)) (node (lf 138001260044443) (lf 945860937054306354) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821469) (lf 7453313345080875483148) (lf 17248821469) (lf 17248821469)) (node (lf 3195173) (lf 1044932977064804402) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 9150566962934502342742) (lf 1564815) (lf 1564815)) (node (lf 1477237857751449608) (lf 122609103142986) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16980517099) (lf 9002839851673342902292) (lf 16980517099) (lf 16980517099)) (node (lf 3539297) (lf 9003056050843736145988) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033287691) (lf 9150548910053085855760) (lf 5033287691) (lf 5033287691)) (node (lf 96218878664843) (lf 1044940126306500620) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327135158341) (lf 8560036922513145774088) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122617) (lf 134148203872292) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1812111379) (lf 1409068) (lf 1812111379) (lf 1812111379)) (node (lf 133602945163411) (lf 91265841102886) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321755) (lf 666609716033650700) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 1044932977064558640) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025429) (lf 131953610063926) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905906333) (lf 990896933730746424) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047258149) (lf 8560172032700990390284) (lf 7047258149) (lf 7047258149)) (node (lf 3162419) (lf 891813886658396216) (lf 3162419) (lf 3162419))) (node (node (lf 10773348923201055662084) (lf 134153237332063) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6241787979) (lf 127556167467088) (lf 6241787979) (lf 6241787979)) (node (lf 16175194287) (lf 945837291111841812) (lf 16175194287) (lf 16175194287)) (node (lf 3277173) (lf 1098993765584617552) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p39950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c00344ab806e12ac1d34349871e0d221a5c38f069513862a284e0896b151c25a44b78a8e12da20cc549083115662a185588aab150c2aa45578a86155a892c54d22493a061ca8e80825f153409750f7872a43da85ac5a1216943260f890c8a1b3172486c50b98c7242e284ac54d2129414e1cc9052a07f0e5481f502f8a5640ba165c399059510ae2a8842a89e3153427844258aa21092211c551084510a62a88428864b0e5c1924329872e0ca2195c39706550da61ca836886c70e541b14361872a0d82263c54f098d0c9e1cb832689f3153427c44f58a9a13d2279c54d09e513de2a684f68ac7152c2b1506b872e41aa89cc035074912be01b84aea26f17fc30e50c582020bdc8628124a26b03e40288228a2671f5c3a4c80b0e9144c60888132a25f129c32e47c58fba1f12756c05103c536ae6d58eaca25b128403a512b8e862002894c59f0b2e1aa2893c5df0af144960bb812ea2471c2c16381e2a24301642d083c6a23f03540688014a23b371478e818b1a99446e16e82df10d53aa635b852b0dd136ae88d8dab09163aa288dc48308fe36a288cc399019a414a7eac4831fa9445e24584831fad44560bb80c903c51d4e3cb875288a3059c358845109c13a0635c83629cd33a047338d9d08fa39a22aec5430ab9444e01883a6a223165c2e0510f8bf617e42bc48098fae202c404510d8a8607ac2888558a2170ccc19888dca0134024885818f0322308a885cc51031630da884c5970b7940266228c2b031a33127eece0f1fba12048044ea18c723a8275fc16b015206da756cdaf1d7e12047564f439e5e371c2408f429d43046c2384dad8bba15e2694cdad1a52062c7504365872a0d924c0c8ed065e2602883c11108e5441687e9100a207153c2a584d4a203013411550ff8a9a153c23650fd8b3e166c38550fb84fa0d8a87cc11108e143de35c83649d033a046d084791b453a0624384811d01422e38d908aa1eb00bc03850f38652051403850f18b2a0f0a3f4c597044d1dd63f4877486cf0e541b350ef872a1ae41b350ed82da06f2875c5dd01260a42874c1f3015e03da167c399059d09d603d8274a1cf0b2c872c6070c0615e2871c07b04f53f26206840b08023f22870d0e1192e03846a150e181c6039461450df92760cc44ad50dd872a18ac3178368a1b70e54315862f06c54366040827a8e871f443a147b78b061edc3d887ef10221d8c3fe820121af0ccc32350d58d3e0d0a869c6e30cad434637290cf893e19723a2c7950e8933466768cf108fe3342362c5730aea1b12816c5a1205943362cb90aa884f152c0678426872717d439942bf8bea0e4c16d80bf057d432e06680f6a193150c38b844d0ab5404e05780a92026014400a50c78ede1d72862c0fb0e7d430e85587190e1543060fb90a68d231a44351870a8eff020413c40fb90221dfa07ac0fb039a03d285fc2d9109d42f606780f2a17715e432685e6a173046c23a431187220c4285bc05301b20f1a85ac315205942ce00a903105fe0c9a858c08907e942be2a79033002a05a40f150ad839e077c079475190321d42855c6b521531acc2bc50a7819a03e2852ce3d1d2208d464f40bd8baa182a05cc0b9001602f2851c08907ed42862ec83f3213f1aec2bc509d8ca616f284dc16309c542662fa82d90c2d40ee2a880d92075425e04483f8a12b1aec23184f4a12717442f55091819a03d23edc7dd0fb5423e019903d002942361ca86c1211717e438550898a9a0e54361870aa10f00dc1d250858ca61ba2841c63902360c1a0e0c6290af2199c32c41bf837e07240e0508189160404092507f8afe080283ec6b90e1541ee0da80baa0f31efc4118746a0ef1b9c2f75075836614f2839c17b024941c614e8202a0df0d4c0f1506d835203bc059472d8e5a1ffc324506b8cea0524193479f8f3e20443ae50698c36186438550678c6e1b0c18450658906040c09250638b06080a830c12520bf1d8c3a0c7ef0e811a2634486950e15417636385e30c86187c2bc505b827a197c0ad90598d0e415e3a587dd101941560e681cb059e1c0419450538bfe0b3a828c391027619841898687026b1e244118806825f1adc27a4075826a0034097407380ea0024039504f8b764136347904b8d421c2a824c0890ba20fdc2a884290dea1bf430c86e90bcd411e2cb825b208b0c6402a822aa08740f409550418bba024c1fb503f8d820d8a81ec10d0216078a81dc609084d0b361cc82cca0731544304842aa027065c0d180a903c6042c05a8015032e068c80947f18aa2109a3f4c8230fe11ed6408879e8edf20443b747a18e5a1eda394c7290fd11e6639487988f031e8440287b48ed71dac4098780895f12bc1d342c987320b223b8c76b10261dc281bc4a5074d1da640887688ee720143b9503582221254099473b8fb21fdc39d50338286051c00a5031828a050400a502f8d6e05bc27a502d80b208aa399c7d90e661fd430a502b821e0c1a814c06700d20052813c10f0c5e0c1a812c1cb03a606f2811d0231ef210147c35023880e103c7b9502182d605bc1fc501f839a07540de501d890a11e47cb501b862a0cf280cc57505fa08b280bc10f002921d621e8441085a21d280ac051202701540f143a9806a0ea2808c0330265403e80790110032007467a5011a01e30f40118c22a01f006c01080271849) (ReplayFast.packedGroup 6 0x1c14929c3390d5149461cb8399249f0134112524d8aea0f0c925c469098d18ce31b8632a3a7005488f91d2a493009c0fd52478e4649160fb8562a48719448725241859a0b3c140821b0af148fe0e687f0a47b174c2f35193818e464a91dc65f027a12da20bc1f10182105c2ae523982f21b0c27a52378192032c00a415f8136057c0ca523582c21abc1a452338ce60caa918c4ff07c610bc7f7522f83e211242ae413f8cc604fc18944b5827a197c25a522d9e660f34796522b8496390240fc371103d1f7e3ef922b1ca6091c788522b84aa093c71a47df992e32ec1248c5c8f1b1574915878d0fbd423e043908ea4330cc490c522b866204ec3308312902f16bc40b52298292131a913c1ef02b5486609d9218a44b046408a81e2a44716b41ef522188ba1362461c5130a2a13fc461521f806201c290ec1bd21da05ac148521b8016003c03852198e2a45e60f79178a42f002400780baa42b0e540b681e2a42714942b1521182da0d9a907c6bd0d8215e28d2c0612349439e80c90e6a41b182406c8428a4170a7c56552099c6e351414f8ec6a40f069481e5205810e480e2e9828ea4030a3c045808701ed468e1be91a2a3ff05b487b473b8c5e1962074c73b01d147f606a8221059d47d68fa8173060547ee01f8214a3cf18248f351f980c2056a8fad08323ea0c128fbc5db052147d631b84f4a3e71bec8338326a3e300bc0364417882e1ebe3d787d8a3df05a409381b8a3db043c18151eb88ea12c28f4d11f059d479e06c82cea3cb40ec87590faa3c701b48f0c011025545ee8bd87aca3bf05cc0f151dd8de21bd427b91db83aa1fc28ecc6f30dea473a40fc1610d5e207c0ca51d79b1a0a9473d4759807e162c3ac51d5806602ca8e9c27f059947460ea84f6a39b085c16582c90e0247328e7c217059e47360ed8328a1f7036487d51cb80ba08142d28268a39317fc15782cca37746ec130518183ea46028e3d03d026146461ca9190a38b00bc3fd8014a387075407c415d83d6048c0ae910ca38305bc29281bca37f043c09851bd8aee19628ddc0f904d6032c2da822d0af246e63378822a3630a0c8d851b78f861f5a3e4c7c90fa9453638e914ca2b71bf48ad51b58f7e1f4c2ae51b3844246c617d8014a35f05a40b59028a35b02948d5c0ab215d46a60b4816b0029469e0b881e2a34b04ec0ad50e7863e0c1a3d5c7c90f55018e2d6806321cd468e0b690eea34305a409381baa33f15740aed13302b946762538130a337044424a8130a33335346a384031a91465e336870aa32b0f8c8c9c5f7082d464635e83650c6718cc385518f8e521d7a8c6c04f00d9462e8c5840f080e3c928c5cf2b080a3cda8c4c6c106cd0e4e38b83930ab9461e393875d040546163cd83dea2cf0dc48b351838a2e1c442ad434b82c21abc1a551818e46158a8bfc5d3051934e61528d388f3b1e743ec517d8a5213428bdc7c3096d45e62ae913302b545de16482cf0c060a42358c6b107c6138a8bac069015a03d28b9d031065145c60638418a2df1b0c27c516d856203d28b5c0ad014e00528acd159098d45a6331813f096d459e0b0851703d61f543a8809d0329459668b8d39052e352a8b1c0330169457e35e915ea2c3032c07c515f82e20c041b4515d819a456e13e82cca2b3420c1b4481f8d9e1d4e3a9881ea2af1abc3675155819a43a28a9c04d045145462cb8228a29f04f40ad514d83ea14c42b1514b8bfa033c30e90f3085145260b784f6a28f120c7e651458b420f12079c1d501e5450e3ca881ca2831fe430a47cd82f21b0c27b474d8e9a1f3289fc0cd059944f6066910aa2773cac2058d4ca247022405d47f98e7a15723edc7fb00dd1cf63ed87f881d71cf40755115819a09f4885c5ff059943ee30482cca1e716542e050e781d61cf430b44e18d5a138285fc4051cc942ce1218e40a1371f9c367508b8d5a1b3a3fdc0490096078a3acc72f0eb11bbe0e386ee8e7b1cf43fd50858bfa10a2035c00f00d542062fe861ca0e338e42c08e42a0db145c2ac506388fe36f282ac5ff0595414608d86390611404e004801102651d2640d874902b526060199012904b0e648914823872e42ca410c39721e520661cc90e6902f0cc482848138a9a4452228c54508a1204635a908a90170e6487d4805a21626023ffc2e3217d1dfe2e4877e8fef151484d47f5839e41523f7c02720c51f762c190708fa300b483647cb805242023cbc7192109156e2a1855a86270e4418944e38a8a138a20bc549082d1d563cb87548f1b1e5c3c6474d8f2e1d3239ec7970e79071e3ee81c68f7b1f743de47958fba1f2a3a5c7dd0e95001e3ca80068efb1e543be47678f2a1d9a3c3c7950f0d1cbe3e8872e8e6f1f4439b47b98fa21ee22e5c7f70b951fb63fb87f48f5f1fdc3d7479d8fee1e723e1c80b0f851e6e405879a8fcf206440b47c990321f223d3c8190f4d1f8e41187e28e63208c39847bf90461efa3d4c8230f511e4641187908f13208c3c447e58fde1ffa3c9c7ef0f251e3e3f7878e8ef720143bd4735900a1cd23bcc8130ef11f8640887e08e4f204439347b190221ec2377c8250ddd1f8e41086ee8b971fb42e545718fc615c23f0c7e10ae11d6e3f385708eb31f942b841c78eb2071a3abc757038d1d563ad81c68e631d540e340078e62001a397c72f000d1cae39580068e4f)) (q (ReplayFast.packedGroup 6 0xc2c3178c12a59b1a6c86f52cba58a0e5c1cc87e904ba4a7496592cd144a05541e68aa2a59f19e432352cd943e055454e52cba58a0e5c1cc8597045a004400487e9045e09749668ad32596128409852cb8b06287c00e82010ec61e4c3f28b2d002200249658baf0b064b4c96a81af170a0a8c96752d5825a11dc1cb812d092a2ea43118647066222aa969cbaf02f604b423b84951752188c28e8648a5972ebc2c18a1f003a08043b187e50eca1cdc59680110012296c15280df25964b44051817b0a3a04b432484950c462ea2968c07b00fa2c449518b9ca597004400492caa59b0e5c1cc87e904ba4a749668a24a59f1b2c1bb52cd879a0f5c5e24a25944a0f2451752cb88ee04c2964c2b30ba60a4a963c6e724f54b161cb83990fd2096c5b4839707321fa412d825d14364a741e68b6ea5870cc448752c1872e437a95fc5730bd92b661128ad9257e15fc2be8ad2a57f2ed42c28aea95b3089456c8a0ea57b15cc2f352bb82121c9a95cc655254f15dc2f34159a0ae056292bc2db12592f4625984d6971317448514b158dc2195256ccb1515a64a7456c83cb15d52d8e92b88ca962b4a7437c8705162a2e245e88b9717aa4a9c3548b6307b22892953d29d072e256c340833d16dd2e265c483cb254e0e5c86f833d17014a9e1e586f90e0a1aa45b183cd14792f361cb833897270e5c19e4b898df21c145da8bbb07a6287c5b18b690d522d56340895a962b4a741cb8399162a009c5aa8b97176a0f4c2c48a1f24a201341178b2d045a08042b985750ec61d7c3c9872917261b1c37186e1170a4aec5d74b55962a4a745aa8bd107b2009c94e8397073228949539251009a08bc599822d040215cc2ba87630ebe1e4c3948b891727179c32b860d0cf216c25c4c6c70dc61b845c492bb17992d5631e8b550202009c1cb839907960f3451e9251009a08bc5a3822d040215d43b287630e861e4c95c86c70dc61b845c98c152577063c1518376a5731bfc0eb865b08ee127c2498125182a13d495bc51d0a1225ba957c6e1219d2c569578b15079a4a741ec8bd0962b18f49578b55253a0e5495d92b91546289495b8b330dc61b845c48bcd0546251447f8347081e2c541578a60a5770e5455f8a3d256e2d1c37186e117263054151894511fe0d1c2078b23055e29fa95cc3cb255f4abc94e8395172e2ed45a78a9d25721b1c37186e1170a2ebc1e98a1f24a208bc59682a303fa251447f8763068e1e4c5888377055e064452d52b9976a4a745cb92b707a6287a95bc397073201341168575094e196a95ac5770cad4ace5bf840f14ad4ac6004801102612d8e12c925096ab4abc94e8b5507962d8a92ac39724a94abe1ca839707324ab618283030aea00441164b55872a0e5c5aa52ab872a0e5c5dd8ac5169d2d565aa8ac517a94aa60438292a54f4a741cb83990b0e1624116804d14494a8e1ca8399253f17740498292a1b3007483f4bc1845a2d6600483a495bb00341d34a3b8e4e1d741004225941e2b741d08225074928ae2c1820094330d2486c422588ee4a741ca839707320024005800d002e00dc0188035044a08b411785730aea165c149830b16b228645e88b1515462b645aa857f053e04040ff87650e8604940c6849d179928665568395072e0c2c1cc829308ee28ac5058a1314320a7c08081fb0eca1d0c092818d093a28ea515c395072e0c2c1cc8293253e0fe4515840707a6127460a409b8eba1d943938743013604925acca7f14c20f4c5004b178f721d9256ed2a3074128ae5538bc1162e28ac56e8b59053e01ec020810124924a963978764a547077c384929d08521be40e783a5006200d48568875254312742b1529f8dfe075c248849d09e94a761cb83992537168402c822ca533174484b529780da4a5600780b4a527139484b529189724a3e02783c4a51b05ec3638386a51712741d146438ec61f9432152898c5a1952254c4a907514a1e1ca8397023618e4185527b8ba2179a93bc6c70bcd499e43682d31269496e1ca839924ed49661ca839922fd435e3128101065e0bdc07d87fd21ad2c1e8958646960b06bc1c04ac58c5e0c12507ca0f15892c0600981308e6b1cd43b04af988ee0e8257ad2670401283e57a8a0f15e30e5c546c6a70679283e57a925b15e249641178397160a15fc93d8af9005641fc3b187e507b2283c19e86790d3e2c1c3128647091611dc23f8a8d16024a16017926ea5070e5c940c69f067949fe0d89010a4fb18b4370865aa4f7496493cd26104c949de043828aa4eb19e419e5273897243e2938c4b924db16541e250378c4e042422b4af595ea0e5c86f90370d3649b2937c111026149b61319258a4d7128c889503795ea2c1c9358a8d24da005c015903715f149b657a8b07072e437c9358a8d24b2496c57886250b0619e411782010ec61f94323847724da444c0178af9026211fc0888b00a4db098492c526b872e437c92c925b15e218942c18679045e009c10087630fca191c23b848b07422be292dd259045e0e541cb8305210647b43178b01151a2c1c24180270b0608043b187e524b619e419e90df15e949a610192678c8e49963f28762a4b30e5c92c893aa4ab495419d52638aea1702930c0310749497e3128646a4bb1b8c1c1525b872a0e5c182861f0c5e191c5835259872e0ce457a9257865e233a92ac6f9072e) (q (ReplayFast.packedGroup 6 0x2b3452592cb15920d1c11283990cfe248a1c6c349159a2b4c1c68acf14960e545728a8915df06bc573c2b107012b965258ae520e6200494b8aef0c4a2c1c5735297872a1d32839ca4b072a1d0c839874d15dd41ce1ca87cb160e05ec1c04ae78b020e5432486c7070e06d4573840915bd2c1e1588a4a95cb41cc5728477072a2c1c57381b5070a1b94577848b15120444808507388fe4a0c5774b07890e2a240198b06981f0e5c49d4b07835e40d23a6c6e30e990e361c68a4a958b16549484a3d842215b417b438d95962b34112830f072e0e649658ac9056e24821a4c34907191d3e11c92e8871b0e541cb8303060a004c1c6474d85620e0a1c6c3950aee0e641498ac9044a0e3433fc2b715950e361cc892486ef1da4109434985de0d242c2858325550d263a692eb0cfe1d3c1bb92fb0cfe4bac3a6874f06ee291c9438a730902040c4f5802b072a0e5c3118a3d04020e343b287630e861f9409286470c92079c1a44a3d844a25d61188a5286ef4a1c112837712ea303c5628a3d04622d1a51ec481020627f40158201071a1d943a1812502aa05ec91a8a3c958b4bd460f4975844a2b1433c8b0712ea08c49794975a50e4a5c4ba802b072a0e5c10087650e8604940bd8af1246a0c2c3178a4102aa1a9c5c14b0780564a1c1ca839709162c1c10087650ec61d0c3f286470c3e0c2c07e907315e12c1e245802b044a08c41198b07052a4bc43f74b0781722d0c0bd8623160e419294bc4810d36304a562d287158a120424592f518252b160159287072e2e4c562929704021d943a192a902f6419486f8b7ca5a7003c05b52a9872a0e5c5788302a52f2b140158225040a0e541cb897504021d943a1812502f62bc4185857525be48d6016929695e3003400980b4958b4b8c11248fb846a08021bbc395072e2afc1828377152e1a9c549857725522a442ba802b044a08c414b81ff0ec21dec2dd860d25c10dde9438ab3005608941ca8397046623ec10087630ec21f943bd8377158611fc3118303060a191c00680130aea15dc33c92a9016e16ec54882950c1a4b845494377844a08cc0158a9904021d8c3c98395072e18bc185800d00262a4c151869b153202d40e781d702f606ec1bb849f0d8e195247dd287072a0e5c5628ab3158611fc549822507320ac492d80b9152206d415b8297096223ea3a7c67f00564bac943822515e208cc3a78ab325ea2b0c23f862304021d8c3f292348e9f089457882330cfe00ac10087630fca4bb497e8225005608cc10087610ef61d3a4bac0fd25a51d3e11282330e9e037411285770c5e4aa46028b49164a10fc15b829705d10d26198834906e225d297ec48b0e9e187c91ac6470cf24b023a7c395072e0c12310c6e70bd90d2631e928705de0e541cb833112ea25e40b084b109f606543a78791069248d43108648a5db077c0e780f695e319fc975874d25da2bc297dd2f515092bc60159287072e2bc497d92fd25fe122c9808a8d181d4c06100875d0f62040c1c686230a8e115a97fd2f5072e2a3460f52fd805608941028b8113e62df450d838d17060f345b7869b0b2a4b7a97dcaf100564a1c1ca839725f627cc5be838d158a2e0a97dc02b250e4bd497c89fd181e307c1c6c38d04012bc655f8af1152d4be612f839725ef1a9c1a052f5872a0e5c56252f3872a0e5c5628b48a5e32d0c4f7838ca5db0894118822f072e0ce4594467fa5d61d34943822513ee2ea454e802725da19fc1c6820125df08c4596438d8c46120c0818225071a1d743b287630f621d0c3f2845708b2419432386490cbe04f4356850b02c6079c387868720b6203401f8795038e1c9c03f84e28cff188c2418027020608941ca8397046608043ae87650ec61ec43a187e508b2419432386490a16054c198867f103e25d2976c2ef25554bae1ca839723d909ce10682730fc14ba615b82e4a5cf0adc47c52e584024b8e118823316514b8615b82e6a5530e541cc92a8a5bf09842e052dd88fe2df23a6c395072e47b43a652db88fe191a3fbc6810c8d1d3696d874d07aa2ab23a6d2db005608942c58237250e41fc3ae87650ec61d0c3f292dd09160f641ea8bf10f62040c31190650fc2115c22c86470c92079c09e83e50d5a14243fb86810e9a056a96ec395072e4b745628a84a5bb4b7496f8395072e0e6404382930aee0c1296fc3d516314b760158225046e41fc9438395072e4b745628c12a5bb08942c58395072e040c24083050c3e18bc3ae87b10fc211642e484dd25322fb296dd2871752296c112858b046e0bbc1ca839707320c0c8f68305255603f40098a9d0c3e15dc0138483052641fc588875d0f621f8422c85c909ba4a645ce52d996224b5615b8b2ca5970e541cc85d325512cce1e58b32a58b296c14f8b109403280400f801914b5280650f802514014a761698932a33b01348f84a13942a0a5c5094bd58c5a11c256cc4a3074d289608190650c92142c22c4a0f872a0e649644225941e089456c92cb144a4b141cb83990b2e08b400880090fd209745ea919d14812f5694e92d5079a2f5296ac3970732165c116801100124672962ca2525960e5c1cc8597045a0044004919d1775289696592c5144a4b5296bc69b0b754b565dd92cd872e4b32969c10325a528961cb83990fd2097494e8a25259a2b0a512c15514494b4e1ca8397250e) (ReplayFast.packedGroup 6 0x494940893c8e9b08941ca83990f0509de2c2802b152a2d3483987650e86284c0c78a6484e7161401584770e9a09dc5a68b6520e61d943b187430fca2d3454a8477150a1dcc5af90650c4609ca3b9cb4d152a1dcc0e781d7113e123c0dd4a85872a25123b9c18f0ee509de2c2802b08ee0e5413b8ac3172a0404839875d0ece2514607834725d22c9213bc225072a0e6413b8a990f074b2c5488347160e248a13bc6250b0a00ac1128397020209dc978875d0ec603ec3f282f70c8e0c3c33c833d16cd09de08086250b0a00ac13b90728e9b16140158a55148e29649718a850202080c31282778eba1d943b180fb0e861f9417c87cb04e70dc4324420d84e200ec23b838d069209cc13b874d14aa291c1068a848e9b09dc23b89750ec61f943b287430b0a00ac1ca839705621e0c1c0838302f61b1c092810116ca2d2c86f86790c9509de2c2802b072a1d3413b4a65893e2d82509c477024a040c2498b5e92eb161401592e5044924f623b8493093e2df45bf84138a124aaa13bc22514aa291c52b8101061e08cc100875d01f60bdc313849314e509ce1c682710b0a00ac01d8477069209cc52a8a4702020834542827720be104a106c62502021614015820d052a080c3ae87650ec603ec3a187e505f21f2c324864703ce4bfa106c22512ea0832139c38d04e200ec23b83490f06249c1398b6108122d6a139c2b104e6496c2c2802b044a0e6449e8b2516920a5c973493d82020ac492d82250c4a08349468231046e08d41018b4725f2284a3c1c2b125522a9c1fe8aac8ee7123c5b04413872a0e5c1018201052a08bc1c18653067509de23b8395072e04940bd841284e300ec23b838d06922d3c52d8a9d04ee09c2209c3850ca60cf213bc101044a0ac41398bbb0c4a4bbc1064273872a4972138cb4f044a2a74138830f16d204040138b8504e641cc2b3856925962c4414e834724920be410387830ee609da139cb85169e2a74080802708ee0e5c3b287630e861f94092818f175e127c5dd833d0b0618949674271844a4bbc0808027147a2eec1388b8504e64b7c0fd4273820211dc3ae876501f61d0c17b81250c4e063c5d48499175d09c60138101044a104c3b5403b871a0d24112827300762d3c52d8a9d24b6009c0808b1104e224f496a876a94c3004c05b4a3d8b06189410082f7147703ec3ae493da5de08923b5c93d0eba08042b4856505ee1dac108493d8ed203ec51e427184e2296c1a48b4f044a0c3c5b4893d17761a7c371865c927b12245d78927836a2b9a490c3950701104e92d92d884e3296c1388399124d09c692d8b1125aa0892106c0270b064a34100403b84e60e341a48225005616144908a55148e04041388a51041a295c187823304021d743b480fb05ee15b430f8627042a29cc01d804714c20e541cc84b9078a11c42b982f380260a4a106c20d090e122c53c8a850dca292a106c34914aa09c452881010b0a00ac1128395072e0e6449e8949124e0bcc10382010eba1d9c1064271820209c41128395072e0e6449e89491476249a138c1010b0a00ac2408487091629cc53c8a850c5a09c452b82f58d3e4342138c225061e08cc100875d0ed203ec3da82f705ea15bc2b68211042a09c401d804714c212e41e0846d0826137427283eb14c924864a88921152a121c2458b6125f62d92490c951163e2a5c4908487090a11e455f8ac314822aca490c951163e2a5c55184810916248460d8c1518162906316869b0cb12486245848102022c7c2c2802b044a1c240ef8ab904021d7497d8c1f1826248497c8a41007e1c9c0408bed09ca4a4c858857708da12e42144921844a0e5c1cc8b83061e248415b8b489573089411892fb16912a8e1128ab925f62b0c551823115252a8e23f8ab30b0a00ac112820126021d742b585870b1e1ed455184b9077e0f14209801108de13742728aa701020faa54bc225046e162c97a8a9715724c0497d8ac2a6031614015862508fe0804559875d0fc217142e49293154d2a5e112858b046e1614015848515864a0c54b830f04021d743b48b0704214bd611282370b0a00ac1cb8487091608043ae876915ce06d460d9281044a162c5bf830f25ea0842573c39515cd2c7e92d8a91090e122c58f92fb16494a361ca87650ec61d0c3f28125251a192292dc2ab24b54bfe28e870f103d28ee1388a3aa55317442f686e725522ab251dc5850056081c1058a3aa5fb1b8c1589296a557042495552fb872a06d43728384a5eb0adc5a252ab8c4e1162139c38d06924aac5c28a59005616145a68a9925e21d749658b0f04e61204243848b171a2e3c93e8b9484e708941ca8397073224f44a4892705e609ca978c225040208c459552ab871a0d249558a5b14aa291c015858525c6080c3ae876725e14bce1a38a5102020e5c1cc818f06e229e43708983126e0bcc106c225072a0e6410652f18202303c47f92f1068e4ba452852f1844a0e541cc892304161c9c03b8a0ea5d308941ca839905e62494106c20d04161d6c39385c500ee0a4a971c295053a496452852ab95ca4aaa96fc295053a496c58852ab86922d3c112839507324b2c588834725aa248a954c40915714a5e2e885eca0e70894100820304620a5414e925b16152c1e15b8a9295cb0e744a84acd8d3e1962525c69f0cb919fe35385ba871b0e541c68ad10692)))) (q (q (ReplayFast.packedGroup 6 0xbe2642c57f03fd320e313830f05ed2b6e2e9829094670f641e583d517922fb45194ac7958e448456d4aab893a2e521dacabd076a2aaa637c54f0aa20f641e0804f14110ed604b81d103b231bc0db8c83093a0ed2637cc6f190710145504c6f8a96153424e8536957b2af463784a5182531be637840f19051d1e3a3815a9907101c5d04afd95fa44845cd472b980604243954c81809a01c2584c54f0aa22c248908bd898df2f9460984a5080a2eca636c03707452cc61528b30957b2af42038aaa983315fc01182029807137c9554beb8c5e2ee608783088f0716143c14a838c461f0c83247b78f6e2ee42b78beb07fa300a3dbcc0318322a0c20087b6983315342a890b117d60ffc60c8c65806a4a2a395c7a10e55312e2a5854f187f12742694c3d88ee304e2a5854f09a528e60bd8a38981f1284881472f8e5e191a3a2c4950e892fb62a78551071d2eee30e85e6972b152c0e881d90a9a14dc1da81b696bf12741d04b4d812617741fd4a478c5e0c2251cc6c70a75286600780b2903b153c2a690b890370cac19e4815806e129409847e38a96153c26c47c3a25619223dbc56f17d51e5689c80f08e7b1cf430b47918dc212b432e47458a9e15343a2475b8c5a43fa3a2c11108dd1cbe33c84d88adf15342a884e38ba20fca1dac54b0a9a1b9c29a438f809e0f021a5c6c302f20d9a177c2b10171071e8c59198830b33dc6df84051b7903ce02c914481371c6c83e4099839203ca003c0310742001c24e8c69081a319a021c2950bd9001e2b78623074211dc00b8583076a0264559834b05de001c14f87ef0eba1d943b1876f0f621d0c3f2845920ca1924323817d031a1c3c35686cf103a20543ca87911432138a003c017076a15bc2c183a108ee026455986230062001c3f7875d0eca1d8c3d887430fca116422b90650c92191c2a2813d030a05f40c6870f0d5a197c367881b103a1f0c3ca84b709c601f43978043038e127451c40078696005c1da856f074211dc04c80070c4600d4018803700160a543a2809b0e8641945af8291069a1274804409b8b06200404d434b802e0ed42b78583074211dc04c80070c4600c4005834b052a0a7c1c78745852a160c311818d024a17b43a186c70b1b2004324438f88ee1d145af8291068a0be407d87fd01350d2e00b858308ee2acc31180310fde1d743b287630ed203ec3d887430fca116422b90650c92191c2a2813d030a05f40c686ad0e1e197c3a282f905ee0e3c198905b02b61d1c3c487910f7e1cc43f1813f069612dc15e858d046e1d2602382128e8b12746554099876a15bc2c180070c460e8423b8031006e005c0058099054a310204cc2030eba1ec422c84dd07f2312c26f80988ae3165c52343b5874200dc0188103093a31442068c4c841348e427a816f0709026e32486c70bd9001e1d08031006e174400381031896101c04cc49d18a1001e1d0856f0ba2188c23b8031006e005c0048007187a312c2c1807d01361d7404c409b8ae617143d887e10e4e115c25983b517290266101829f0ba630fa003c3a10ba200c45a6856f0b060e8400385c50c4611dc00b809b0fde1d743b2876301f61ec43f087430fca0bdc22b90650c92191c1988099030a1c3c2c4905a81370a7c15280310ba63202003c4770062005c5f685831566026c3b380070fde0a7c2e98c8681372fb42c180310ae617143118477002e1eec401875b08ae191c33c80990b120ed404d87ef04020a7c11785c10ba6324204cc0090ae612cc1e285d10062335c2038bba800f005c5f6858308ee2acc2e286230e8a1d9c83287ef040206140c6829f0132001c09c82090ae21f943d086490c8e1164356870f06661d243674209845e15cc018800904121edc60785d31906291c6374c0f99722d2c64247b78c4611dc018801700121edc22b84b3076a0f145dd4bed806217445a6cc65080e2d325ddc49d19b52d7e24e8c8e969b1274634456f80622eec6718c6d006e315408183a108ee005c006800b089e17441fc84dd17da1dbc3d88459255615bc2b4861f195e2acc6648b5f169a324c871834506112fb61d08031006e315408180170e7e11dc5f68124977700c41d0840717752fb60c68bbb893a33c25a6c295053e324c2e98b4c95670aa45594baf824a11645d4c7b10e7d2e561e28c488f0b1ee43c24b8d8552080a5afc5d3055a2d2c91c8290969b0d341484b4b8dce2c1a592c18b20c92c7e35b84f0960f174c15685ec95cf174c2f54ab98ce215e2559c18b20c2080a556c5d107ed2a9e2b98228954717741fc4a99a31e07fa083c6a50e1501e608380790e4d2a5e26d8a73152b1c7c3854a918a6a05bc29f4a8582de13e2539c4db0cd2134a532c30d060d29661be830894ab191c33c862302062f4422b4a47862a08aa51dc315060d284e33c84d6927b19d491447838056080a3b9c28302ea0d823b6c10905f228ec101474d84260ba43bd876c882700cc0998277802602ea139c23103fd09c62e98578841b1394883403b871a0d2401d847704e200ac2c2820d04e609dc52a8a4714b24b8c08082030eba1d943b380fb0e8604940c792f314f20be424c862714e509de13b8585005611dc3a68a9925e204043ae87650f621d0c09284770926127c5c68413171d1d3613b8585005611dc112839720e61d743b287b10e86303c187874d0202) (q (ReplayFast.packedGroup 6 0x136a1dbc58f076d4dee15b877ea6f305241945377984e34dc1e98d3ca6eb12441d15373894236fa9b8c02b04010dde1bb875ca6df00440364997932e216a3a4c58f0e914db610b833ca6d73dd465b83cd1efd4da67728ee9079a32323bcc7790ebe07fa9b3c02703fd210626780748fdb21043f68918a6cb4d1c02c860923bd4d8e26d84d9091e131a9b0c17120514d7e0da838aa69f00b49a7802d26220b229aec25326b708e4710485192b60cc4428494392b60cc44a1529da53a0b8416a884ea6b3256416a8924a6af4d5c65d823d18e54d5e12a823b1d3d4d56128823918ad02ce04280b2a6a7022405b511b8096131a420c84122360b8441d5351805a4c329a7c0d1016d4d362308014a6374c6c16a82df11914d2e1e98d12a69305e41b4531ba63623aa9a3c0590451469662b823d18d54166330905923494cc606893309cdf319c7378e64932f10dc4cb517783aa45dc164534599be33cc1e58cd4a687015c26083c4a53b4a74435531b85a224ca420d31b223621029a0cdf119a6384299fc04d00960caa99ecd1701be319a50cc19d0012286299dc36907014cde725933718b902ce0ce80b2a65300cc9944771827645e2109c77104254ce602c83c2a61b02140ce80baa30b002c98647ada30a1eb2737c3cd1cdd4cde1e68e4ca66b124449e479d8f3a15728bbc353011e45da999c35305214cc604382c8a65f231416c88f8a65b14cc05c532b83b603c2994c1af0256004c059532791f20b6c4235325836a02e2991c49f09b54c8634f84daa63f1984343531d809e43c298dc2dd11d51fb642382e311891f6606682c88c271f643f68612a6331a9c2e153178b56256a49ac9b105aa24d298ac2c30c154c4e06681f301f14c4604380b6a61f06c4209472b80fa1caa986c00f00d94c2e01680b6a61307cc0db530785f60caa93ec04f078549464778373112149060808adca4570b0c1464a8389062a0a3b6c6270ed9467e87292408fef07bc8cf44fd8af61fda228c4fd08a143fe23e90fe8b5300ac2d44ab380462aca20bc43b082d439e02a90e6a34b07b48d25105a4a24412281c591245503a60f880e8832b140c0ca50e38afe438a8cac0270401026e1ca809a964b008459246b1818e46520b3c1670d61126624c927ca5c709749714fc3828a3f0a863c675218d492e336924aa4e71254939521383ea484a8e0c1f52381460e0f59182a40b0abc9025305819e4212817c54d205d4c0e0e481d501ed3ac62c4858b1d614c0615182971dbd4bfe1e783d51cc14bee1c192f5871605b41b44af389062bca979c7df048a094c63552f189ca0fe2099d03d02654bbe0178130a5d3013c87a52e58afa00ac51452e38d36444296fc5910b261c2a954c52925510c463308310a5b314948c052d5810e020c16652cf8ab61ebc20c52a988ba4a4e0b784f4a51b00c403652818e021bf431d910ea4bb015c1e0525b83a6072c0dc524d8022050c926522b8b9a15e2914c25f00e5477e2cc83c2a3ab014c0f1488b887a110421f888a9f8708741944cdd84a2095c9154cd983e6032c0f14cd3890a122c7064ccb9996334c7e183d319b9334e6658cd9199a0f3c6694ccb99963f0c8ea8cdc9997336466551d59f860f6c7de4cdd99ba3f427e1c3d71f8546d61e583d51cdd3f9e7f383cb079240127f3cfeb07aa3fa27e1c3d9079a3f9a66ec3db07a23f0a66cccdd19d20f2c66c4cdd87aa0f2466e5199844a08dc1198b80a31f089411a8231142943663198308a1a3154406781e2a193168485550c7892648a285cc89f02462542830c5dd012614ac1fc4db38c3a09942fd822c987b0a5c9028db2979318042bc4b098ac607240e684f70dfa1fc2074c2db017e113407490c89607024427583f895fb021c1484af78a9a477a3e4c1f701ed06560b1819488a311443e48556832b07ac0ca4af3804e2a0a56ec62505ed12d638a81ef236a12d2563c2af016d2a9631786569423009c83082008eb728443ad8611079e2e9a508c3cb0c211efe3df88068e5f1fbc863877e8c231844397475b8946304a3a2c6e707151cbe2a78551158d1846609874516061d6c58486230c22284400e824f0afe152c2a7847704021d8c3f2872e8eb71844508824f0b4a1d6c5248c3d094e2a9413588d28eb71844508815521a22bda3a2c7450eb62c223a2c54f0a9a42e45798745179211dc245846f15ba2bf25e4c6111422093c86c87630fca18942bf854b0a9e1cba3a2c5a50e8a292259bc37d0dd12bf62a7855115f918465f68bc917da1bdc2d287070c3a2cdc308854b0aa2462e4b2843312e145160d791d4a25716bc32351218906191a579c54f0aa22bca87fc18f0d962a0a871c24f0401434634f87e28b5315942b685a70b522bd25abd26504012bce5ab912115e52c0e2a78551160644845e54a29849a0802508c54f0aa228a48908a1095ef153c2a88b7322422bda83ec259220141ce2bb85eca0bf021c1474aa58d3e2a9282dc249049e285a552c54b0a9e129c2684a49876a1edc5248aa522722a82804c1b10a9615340f0c4a10a6d07460f081d101f136fe0d9807499e312ac52f4ce3860e0da23adc4930eb5336e24c875a99af0adc3a64cb9802604ca637c6230c8d2a9663783cb15490ed62b783b49957043c0954abd804615fc152824903fd0ed655e83b5192712846094c8f8212) (ReplayFast.packedGroup 6 0x29ca2a9460a8cf4e249fe806728cb0cf48af8262a8c703b481894618e121c1c380832b28b2078a98bd31712b14e9e06790e8a62f17c498b537f8e121c1c089937ea62f4c5c9d38956a6c305d49b0545f83ee517606780f6a8b70c9c12c832aa893023ca24479da7fa182c2cd826287bf1e741ef481b84b2206aa2cc1172051515e26c814906795156819934309ae10942909096a877050c26c4989916226241b889aea71303d438486fd0e0e1c049c485fd0bf641a499cd13926714e2661e940b0b9a1c24a1d90d103ee255c61e870928161734a1d90d103ca17c44ac84472712256a1e3c599078d51168d894452891514e0678424a8a31c544d5544f8196016aa26c3791771512e02a915ea893175c149544783e602bc078544580260c22a21c599077d4cae0e5932aa8833f0c411543f8af20bfc8b553efa7de1362a05c1cb28154fbe38093ef221d50f60f388b0a877182c9fe859b04c9462e21f918aa87313e429e54378dfa1c0431d84650029457e38486fd0e0e1bd48af54318baa0fdaa14c7090e0e509e042808303c545de384870705860b148bb506f8e121c1ca0f93a120dd5086004800b01b54fd602983c2a7d716bc475534d810a4fd2900c5d7051d470e04781e2a2bf43f41164db3832e02ea61ec1c923850b46168913291cf457c88742d1a7d650a4a118c3d2842509ca1c8db30a6617e42fe88ff05a21bf447093dd221e4fdc1f9923111cd36ce2fe9421284e23fc4ca853303e617e49f587090dfa1c1c3809201260213643719069286e36cc07c80ab014a50c4065934ca8735084a118c3d284e136aa00c33d04d130f647f942905a230f44674995887a10b44ca4db3a84203d403485fb0bfa03d493e8701221e49349f79237039603da61ed421284630f4a1284d927d61c2437e87070e0241a42fd85fd0dea50dc1328db3043a500488754378bf217ec2fe870100ce49f4a1a8263283208b2a1ac33d04b224f40a491cb0655500622f93fe987b23fca1482d1187a233a980d3011cb60a647174c3d80ea42e426d942109ae4fac2fe88ff280250cc61e8d9ea80307dc3e4930301ea03240349400a86710b44a754018bfa1c243838701221e40cc9269400a86306bca17d139096150b624f848f2501228621688a0a8570dcc4ae5429a7d62492a13c531248d50962969246a80f072ca0354238bf217b2a10d3eb124a23fc1698852a83f175c146541d8096052a9f7d3ef098d506e1528d58a7ef14a49fb478d86621e32a0cc7011f8641ac0a491df2396131a9cfc6e30cb54c7e63d82471c3910ce2c885be8833031c2198418826b04d498f4fe79fce4e7aa0bc4831f155056233863a922b15d42bb860a922324441f18914a827052426b54118a4e4252a07c327064a0514114540d82ea0a3aa05c1db01f1501e0ed80f690131bf438082fd280e0caa3c6c1ef277e202438a878ca813048c1ce8deaa80f074c1b45405806604aaa01c5cd0bd1500691b81e2a7ff0f0c49e53fd8b2216ea899c5cd0bd541e63028bc88aaf07b483c41578a22048c2ab913302ad4b0e0a492c312794fee2ff86030bd14fe6384870702654fde2319292a58718e41955219a586246a8e5c6390af11fd610b87f48f1b1e3490c91cb263d4fd60cf80baa7e700b403853f19ce20f3473553ef88be136a9f6c43701821062372c6e50cb9197e32f8686a7d717fc30185eaa5e74bcc12887dea7d3002411653e790d20b4c49853e581b6078a0cac1eb0aae1f54050875103294e86045828e8f574e849d482971de5059e0b387ab0d614f8e27c81d3098d1d4e063841883271d4c0c94419827610629f0c42d12bd4f6621688d09b6703d46d993d927bf002400781f301754f7649882d111d14b3e21792cea7b7081413153d981f2032c6d94419875a198c20c53d7891e13e29eac249046231fa9e9c71122f1247621e842d12394f467c78f7f07963dd29e7c10314214f3624884c69fcf3f9c7ef83cf1f894f2e9e58e7d04623af289ad15322694f2e124823d1c394f2612a823b048e388299ccccb26720992208c39d08214f1e026806ca78b10bc43053c38a56452283cc06120f105660ac8684a7830d3414653bf8e2a15729dec0130022036a9ddd3bb277a211c168884ea77b20ec9ddd3bb05ba0b5c47c53bb918a0b4c46453b982920caa9dbc4f7276b13e4247853e915322a40918968912f225c0918902a767085c13153b19b1e1a046c84d31a762343414b8d30a7630a9414d8e24a75f0a6c68853ad9866363c1ec8d7aa7570f2473553a7888e4e9a287c7110a1e15628bdc563039213d220cd17b08314e8e9d186e8a75346d473e539983e6434283cc13d273241e40ad53a783de4e029d2c33d04c54e8e29684d6a74346d414b8ee99dd20f2c772539f9fce3f4a8dad1b51cc94e6609e9398a7374e6c12a824918cd0c4609d8310a73b13dc278817308e14e6e73e824719d14e569ca88e2a7330eb432f84b68f1b07bc3c653978e2e15722aac7170aa94e561ce851b024637ba9c9c52309ed4e461328217067a09aa993d29d264e2462997d31b265e24629c7c3d907a639829c6cc671cca0f6473e538b828e08b29c4c5ab270145de8bb81e2a70f40f40a5538586b2078a9c1c66106621a1a9c0c7170c2615729bfc11703c54df60678085011243449a18424a6db4db41325221a442))) (q (ReplayFast.packedGroup 6 0x36826d4cd9d1b5208dc6f84a859e522a147a153c982ba238a9cec40d081e3c9a797cf2f1b8e12146de4f2f8912121c79751259c7a3cf411b8e90a17b4e74556801308e24492399c1f72179155638b87330aa9388606680f09947166c113497b827a25ea309ce211945156e38b86130ab54c562cd93148487325c78882431d1930e67888f0507b2325a617cc2f079630e27f5c3d9079a3faa8d2ce55080a3962744d125155933be242847919dd38869e493d5234937662c08e8898ff37446ef847f1bb131c61258c7098af388463f8c6b18ae090462e4c7fa92609341198c7ea927524c65d4e21a92e095c11f824b1c41525ea4b8e150486394aa4bc24f046a3a7aa4ac59b0451524e11b8c72a0e341c42c185851e5d3e5ea49848b09023e5aa49cf7d09063dda627d493188e313c23f8c54a927524c245848119dd524e66a8483199d523e3128648a16700cc24d9130994742cc651948f18b542cea4990b31c25524e12782351d295246651824d18b53ca67a1848309163ca213bc00d04ed523e127823718e14f3631186489d473a8c6638c5f046e31d2751cea31cbe090c70b4ea3846a093c7514e679cce36742418e6c9e4710f49ee4c9d993a3c9c7918c9a993b4f3479183c919394f369e68c9e9e470f441eb8f22a91b26ac16c8930a9173b4478f829d1c81522649e84d8a907520ca43cc9f1e7a52161ec8f26a907520c1ea83db1935520e65183d71e59520626384d2a8ff502c61e80f921a24fd2916d22d194632741e58c9aa45b48b41e983d91e4551dea3f948128ee319aa40c23f04963872a3fce9d1c9e08d465b54798c02425ca295477846631eaa39cf75196e0f647c7546d8a5a158aa31cdf107ae314aa1ed43d198e32fc1ea8cc2a87b50f41ed83d91f3d50f67d183d71f6550361619200817b106c05e54018c7251b239ac73503f54f361e68f309e673c1478383cd192d1fce9df87f31e5a0f2479953bf9e4e3cc41e58f3ca67312e426951938e2e1cf2367c43f0d9d22e621f842d117145063d7919292ef0cc44bb506389b64f3426c4f9da7a20f541e78f709c0f07bca1e46178b56185a6f7ce0708fe37ba756c4c709b1370e6a786811aa1360e0808a3c950b418c6e147f3879e0f5479147a78f4e1fca433c39d13b11f4e1e68d828f530f5c76f47078e2e4502367c43d13551b36740940d21ed1abe357840907fe3e72357cfad07fa3e82230c4db08c213620c9c27d02da0de41b341618d5e05840c986ce8d63118c29f4557880a3e1220bc7090e0e175c14994490116078a1f1d47707c651e420b82d10bca17f496c855712ba253c2188925128a4ce44aa453188ce135a20bc41712ad12d627c8534882f12d40f682d128f217941f185fd0dfa17c4222895b0e2a4efc3e987d50f521f9c2ab895d129e24944a284170a261ac435783e112aa1b340b784f70c8214a44a844b5a8f20f8c2fe85fb0bf214c437e8869109e218443681ef278a4efc2bc87d30f52219c8c983e1150a113c23384b510c9155e16894790c320f8c2fd85f90dfa05b41bc83650af20bf4a3943e385a20f8c2f29478886f12f40a543e3913e51e42fe8ead12b651dc4ae861907c6253c04e851d08624ec48678d8c87c751e44ad947707c617f42ab843709920e829dbcd6101be32da21bc94f0aae10dc2648075281225428b3d05112790f8e1f18956a0db011c10a43e3913e51e42fe86fd0a62214c2f8895b12ba1c540f7906d129e459c20b83e107c625540bc93b6a7df128426d506d8e1e41b29f2c52d0dd12176a31885ca673141c0b34eada8fe51e42fe933903ea51142988ead230251540cf93ef28264f929f7c7090e0e4fba2abc94f0aae254a9f7c21d0ff60992756d47f267207d4a3c85fb288a14c438487072302067c75694010ff6519299cc53128f24ce42fe85fb27dd4ce6a3c85fd0bf6511499c542984d60c6413253e58e121c1ca1493e4a8ff14c4a3c85fd288a4a548ef923528fb44e46655473867a51ca92bd257134151ee0f38828a8f34e24a3bc53110a5459e44f91671289140628088ae90cf213c43086b110cd51d6232846909a94fbea32927d00964fbaa39c26b04c601348af544ba6fe0052756c7090e0e512c756822ca8e309aca37c263005a4f1aa36c11b08e532f665e83cd1ef93fa67e98fe9079a33aaa31d46312fd51ae9fa84c6a8d30b6c44e546793660b6c49b43b7808e0edaa32c02d00d9518e16d892aa8c3135ca2ac52f2301511630c93fca86b07242b154198a7a158a9c4c95905b6249298bc86913560b6c498529580124a52647c625191d4c1e0de84a1036d14c698382d1271214c4a0c9247286a1f240649316a86b029c98bc5fd0bf617e403391df262e135ca16910f05ff0bfc81453e38dfa1c049f15419a71214c498380670bfa477c2fc85fb09b24c5e380943528314c1e9c4853100ce1bf438487070e0241a4a3248238806103c6c4479d8b9a179a298c5cd27120b4498b81f70f3a02bc8d785e70a620dfc0de479da62e07dc9c4806905a21bd438094670f3a0964a3088230ac6501c07b86e7260d208e9c4806700d24c5ca3382d10f3a0964a2a891503ee51842e694450c151e762e6879d00d2019c380945f014e208c83c544585665114a039232a60f48dc9838384a8c301a40539462a8ab07dc2e680690dea1814067945f0ac6) (q (ReplayFast.packedGroup 6 0x51925f1c03123192f8683c84230852022457dc0d700292aa62e785d109e1299e2e88578946b12441d043eb89160faa2e4c7b910010fae5338be317c242cc55440818a92151404085c907d5280e2fe84268fd717ac2f685fd0e361adc38587cf8cda2ae231fc5730bd5147e4ff85450a8e0f541e783db14062e64510804f0a3e2b5431f8bab0c4628d423d848317622a7c974802f00da03743e7812d02f606c40d98a5d170e008ca9b82a90eba1d943d8873708b6001405147cf845e00bc311857b0a8a151c07e801308b61eec3b381fd2a6e0a5452e81b1017518fe02789f7252212e42ba838f08da11c40b9800d022a01b426981f721a1147e1ea83cf07b6280c5cc8a21009e27fc23b912b1756123c24a929109722ec454f85a10b322bec4ff85450a862b54013823720fe1d9c3e787eb100654f43128b51023618fc28f840d07fe05ec52e8b9f246a4fcc04490288c7f161c2b9857b0d8e18fc2f3860d0b6154f62b9857b0b4a192432386c70cf2179c84c84d8a25711dc56a8a35946a54c43d887fd0f761d9c311804f13ee15ec2a0912b153e4ba4117806d2a6e297407780ed165e423c589829703f928d6a9887b10ffa1eec3b386230af600bc54f912b15a9280e1d2913924c20e845018007092228d2a9dc4b9181944ae013912aaa7310749fa5537957a2cbaa9ac47b091254d45d555278066549aa9ad273153d126e24d9106841b126c106553382020c3c56e55318a8a151c3118452a25744ac83f4c2181de434260ec02d212e107404484eb03c603bc05a4bef8fde44b454f4bd7836244b25dec08900292a1ea1380ef28c9290e043801493ff27fca988bbc93ff27fc2a083d707aa0f24205840907fa290c6108bd7150e30745f78595263a106c94785d1253212fc274870b20d21b742f35531874244e424e8a87081a3072041c08301121fc2a97c24d232954b623b83a2aa5715142a3810308a954a60888014aa4f06bc89151b78c4e0bda139c58504e512de9cb91b7096d434e95390d2aa4b4a7c3f855238c9a41e2a90c3970cd61c2aa8fc5e10af153b62ff94aea9a744f4a6994ed21824b54a50951d8ba617b2551c093154536b62ff861d0b2a53e487d903b0ba6024c1fc854f0bfe0e646d6863329ea541433686bb0c75545e02c9516aa3716cc2bc55158cd21aa29f8c7230bfa158c0e6842894c300345305015a02a08b2773d139210e06e2644cee31dce0f4c644538faa2a4e3c9f8551980c220e2a8bc5a1078554566358c610796318aa89c35523ed54462ff905329f753ec165550f8ae61702a86c633060949a62c19268aa1749941015509801e03441159052aa0f4104a7f83f6aa0b18d4318870aaa0719b43858635098d4c961589324aa032ab482094ff81a20b3224bc497074153f61528abd04921d843bd82e6a9f7034414854f9a1e216549fa805920a51de63bc82e6a9ef165c11554f58c5618a438554f384b201caa78c25b22211b9634e86e4a9df1ae41b454eda27a0abca6954eb8cce19942bc54e98bc615e2a73c71f224e199432686a8a9cb17f484cc7230c391fe63fc9098a3f307b48fc54e38e2e07c4226855ca9c307cc98486e70371537e5bb8a5708162da2a6ec1b9012e00eaa6dc46b09f11f2e2c087cb0c4a1f0aa69c0cd0f91528ea6988eaa4af495c4314e95a9463a5412682411c2553661df944329af167438554d5a5be16ea7c1d4c70b8532f665e8f82a7134e2442954d391920b6c41d54d181e60b3c3049442a01711e4242900aa99f005488f804d059d5336794911726813a7e11882451d3d265e4cb844b086a21527fccff9201a137c80546178e26185a4c3c9871c05532e7ed847d1fad53267938f3b090e3702a63c261298b165c2dd4f299e523f7aa61c95905c2214aa60c57527e93cbe7978f2b1e8e122c6e254bf8ae617a2a5ec06f0092013c21454a39e22528c71a53ed8be64fb2a5dc3bf00a70f1402987f096672cb45998b46a97317641f954b78b9e17a2a5ac5b3215552ce1a18326a96316d4855475b8eb61edaa57c5b9295b1c7c30e54ab8b2a16faa54c235007e523695281faa5af164496b547b95224c2429f53d1831a06446dd49879bd60f2c6fa48ad915a261c1b8899a91bf2244477837111bd26ce38b871113653b46a4688e89a9f353c14f8ed09f3b4f447ce8f7b07923e02579c58315e5439e08990e6a62b175c98a50b3836242caa36c71d28d951460f6947aa7ef1c4ca2853938d6e4e4a188c33106214b0e33a92c2a2e317dc8b8522b8bae48aa926c66d2499438e00e90e2a7871aec9fb53798d6e4f0a9a3c67526f1492e2d093468287050c92551ff86fa47fa031c44b00c5446e027911aa94f208440254a1805a52828c9d193272d3a5674a82331c814d962cd936490432084194802d280d529630c8432a94708dc74654a1a29a02eaa4fcf8f1d3a08dc727549d881e10246b04f23801a004403847ab9e461eaaa4dc40907fe3c92a4cc5d507e544969e59124a92f013c8ef4da98b22182a6d0cdab1b520f546d08f28a92710fc4ec528b80624a2a9fcc02f27f13ea61e483d51f514f562cc841b24f93d0e02694949b0b100c6c245558a1214544eb44438886155268acd1707fa3452794d00b09023842733d0cb2929368623f848b1b4208dc7044da99b56399c6d48237222e3f7a6d0c47f0916) (ReplayFast.packedGroup 6 0xabc56a8b1301021e7c5f749bfa47e158a4dcd3e30845263e35d86bf0af11fbe2648549131e0fbc26487ef1582148c2208879084e218a43cc5fd0f391fbe26484cd07de0e8428f8549087e11044dc953513a6158c92281cd10f21fae2fe87f087df0fbc4df87eb0992133454087ef158215242a0843f088227644dcc871248e26e24ecd54707da274c2b192450392073c43c89d90b6a427c27a49d38dea1c8c43c85bb019e412a3f7c9ff07de26fc3f584c9074255241ce8bb1153e11ec2068bab13d612e408885d1253200cc5f090a28fd70fbc28f87eb182e274c3f5851f2aaa0fbc28f87eb081a305a3f5c9bf07de27fc2a085430fde102420689eb011244e44fb85d125322ab43f584b9097613bc90690690bd60ac48248b2f019e4c5a3f5c089155a4a642e889f70a822eac23d95310f621ff43f582b1170e27ec56a4a4d8562549a4fdc58308f61b2c9e649eb8a8229744f583a50ba20e84005801707f20fdc23b8491149a1fac53a8583052a54c458b82028fdf26fc1f789ff0a8227ec5909087074a2aec1d0800b08ee12445748c0d0ba22ab4a9883f90f761fac3b382950fdd2c861f789bf13fe2ec42058a7b0ba24a648518b2107de26fca9d83c9179d2c864fd854108fe54c43dd87eb0ece0ac41578b9115d22c8401587dc97c3119c5f04a818a3e305c204840d176e0ea45405535982e274e2048bb6937f553c2a185472aa6274c4df854513b60fb41f7851f13fe1504268954107422734a75839d08362ec44fb86a12a9a54d2aa9c9bf0a8a150c2a3954f13b60fb41f7851f2a82110443e95530af2165460b8409081a2edcaaad1391501554e2ba9095251e30f2aa8d51b0c39553e4df83ef0a8e10fc220954f248a2192aa7c5450a8e1c8c38e89dd07da179aaa6c6bb0e15284e23b8a12937f0fbc439c5470a8615244de843f088226fc9238872aa97151c2a18549137a1c84922844110e52766277846713b1552624584891761551e2e185c10b2a4fc2560c4c9133b15144ce49fd819e10a24e6cc17090a12245db8c6d15810fbe1f785490a8a151c4e6954113fa26ec21f844113ba4c1443d55418a92151c2a189bd087e11044f0930510f927f627584e5139a0fbc4ff85490a82151c29085610a460e844fe9541136a270c21f839d0c8226fc4fb8b99175627041e884830b72288454f87fb21e955061f789cd0a420e844fe89ff09d2157c29183ed2a8217f42f35545887e2752aa0c5410a8e10a40ef80cf0e161a3c5e9844111032204320887e97a7110443b49fd8a3e27a65e983c9176d27361f785490a8e150c4e684e92a8255144de841b13d227f454ac43f13c127f62a084d929d62a524f4c51f0df227f45af928f13d1551627584e907de147c2a085210ac2157c1d09545083a106c4fe9343251e078c4f4c9e913ed27f62a085950b3a27f438555458a820efca6c859513f955062b983ed077d27361f785450a8e110443d85d10a8e15142a489bb083a150c4ed90970f910fbe28f85450a82150c2e883ef139a55041f983f9001602341d28bb713ee272caa28429156a158421f844113ca220c0f990690daa14eaaa2c5450a82150c37a86fd0bfa53542669543887e2792aa0c3ef2a7f1744965550ba7fa16ec825c595085127361f785d120962734965c09107f1412e2a183ef0ac230462a2896c95db1c0420d84c6956b130420e81e2939b0fbc2e8909707f20234205854113d6078c26083c914c50fbe2e8851f0a82139427489cd2a820fbc55a84c90abe13342928c1115d930761eb8a3e9823150460889cb183a00bc4f494d50bfa1c2a4f4c3d713d130764e59033025a131c08785952a7d30461cd8541081600eca8594d4956b30442e889cd2a822ad425085270bce14a41cd84e908160f241eb8c1d260a298c91a8a26983b00ec25f854120d1304655a85292a82147c2e889cd0a822bb64fe840b07920f5c5408bd3147e130460e4ab5aa820fbc4ff851f0ba2273427484e515da122c23f8ab5182227e4825840b14e9412e2a081b1006614fc89185e520952bb6aa089ff0a3e17444e6839b09ca150420592cb2a863044a9887eb0f760a543b3878315d94b2e2a1839513d64b2c1a489ed13e22634493834713e9550e2e884e90a86272c2a09069292555064ff851f0ba2273427484e50a9215042a190a308162a044f58a75139611fc83485e70a4e148c4db553f8c7615e24ecd2df0af1273627484e50ba2147c4ff854113b211dc5af8bb713ee2eac2418a9f139a157c266852529aa32e41fb950b8bfa550265cc00b19712736a9f89cd2a7e147c2728b5f13ee2edc27485d10a820fbc82e904b939640cc26385950836412c2dd505d93ee147c5db89ff0a82005c56a85830bce1fac36e829529aa4b7c33c950b20b927362a48543087e2732a9fc9d908ee13a42e8851f07422edc4fb8541139641a24ecc4e90ba2147c2a0953f13b212745db89f72a86272c834918a9397164c4e5554389d254fc4ec85270ba2179c274953f13b212744fb851f176e174430d85fd0a82550696f89cb0e15276628f85490a82150c4db84db0cd20e845db89f7087e1a8438585fd13b154fe27485d10a3e1504264855f099a0e845db89f729aa4b7c4fb8bb70a8241a44e5c66d0af127264e48641139554f62208882aa6f12e424784e525e215dc236512b809e))))) (q (q (q (ReplayFast.packedGroup 6 0x107e37586ed03aa107c3f786fb097613d2376c6eb07d6070c376862b14cd1bb62a083eb0dd61bb40e18a668ddb18b427a81d303ae2bb4a7a46eb937a1a0e1f58683093e1bac0ac85472a8a1bac0ac85470dda21dc06781f7260a42042ca928f01f11bb62a381590dd603745e946eb8d060fac24f8159133a1334341887907d51a0e0ac92450d06132422088628d074914220854710c9104e2a28547134505662098159142505e60bc86c306c9104e20981591379104e209815907d611dc1d0854109ae1a2c34d81c50d0a4a3c2ba86050cb6123635b85230e16073c2b1444f8b2a4a3a209c1590a8a151c4ef854502b2151c1f5869b210210fc4ee41598a8a056406787810826113c266887a889f15142a1953c88271e040ac84130a8a150c45b441388ee0e8449f8159039a158c27d867901ae033c0ed83eb0c7a1bb437584130b4a1a0c40687bd138a113c1e48a2725c65194914934714c62dc459a80e310a1113e31e848d089e131c43386290ce2299a4e2c3d707a22e62209c1590f024204209493f82b207342b1867903be11dc1f58541084253d458a46858d0a30745db48798a4619723c0c1590f021fbc25d878102b21fbc33486fb03be15041f594f503aa11dc58a84f48fdf077c0ed85410e161fbc1dc898e8fdf131c27784228f031c040ac81db0842131c1f5862d20f11a161ea83db144105660ac81c30d0a1e0421287ef085120be23b84da8f030fac0ac8781097212fc417841b0dc226da417c6b707d6150438586e103ae13d23c0c15903860fac3c083ed0d0a1a6c5dd87ef87da0fac2fe90ba8d0b11dc34284da8f0321e43f84685899a11dc1f5865d08ee05641d084cd0a4621fc2b181c9025e12e4342842882b719741f54159838605640ad8bc90fe11cce83c842882b711dc1d0815a838718141dc842882b7056c34284290772070a342c5fd08364ff40e2c9e907aa0f3c5cc41c3885212fc0e1847702b2056c1f58541038a1c2c2ec8578838b073c58a8562838711dc26d815b8a8a150c0ad41598a8a150c3c0815902b713344b6415987d615040ac815b0d0a53d20adc5450bfa10fc4f341598dd607140e185450dda0fac316863d0a82056c34294f5083624f40ac86e5866224fa342c62d0c5e187c2a28547044a27e44f8810908b64a0c3dd89f30f0e320a0adc3eb0c5e15dc23b84db023e11dc2a2812302b60cb4198906b127d056e1f5863d0dda15140e181c50dd61a14406874b02b647e402e83db07ae1b9441790970e651b960fa85630742425c8108bb716d61b940db4781a0761fc42fe847707d64b5c3c083a10fdd1e061f5862d0c5e187c1ea8af9173e2d443c0840114b91e062a28547240a44e45cf8bab1626042422d87810101270e4c7870b0fe219b41f68578937305cc00a488783aa107427c48858662416243dc441110d104e21f85490a8a271c067844111090fbe93080f487d70fbc1f585490a8a150c20989c510f61fc445bc0cf2a7921ee2a1841307d615142a489c50bfa550a433c423084a1c04416c1db098d19060ea84f8882722dc1f783eb10ce1904209882d2a81104e1f58867082611dc99c46418a8e150c3f88423019e12e4320486790f622dc1f583ef1386272421f83ef0dfa13e40b98177116e17f430083eb10f6270c4dc83bb136e104c23b8543002a0e84433905c9387151c2a189e30d6e13e40ea843f0fe217f44f049c1a0f2108a4dec5470a8625aa4ddc423084a1bf48e849b789e213cc37e91da936b165426348b787d622062a4854312c5147e0bc916e88270fac1f785490a8e150c44088b7082626f44db89cf08ba149c58f4413882622dc1f583ef0a862644265851e9323272445fc5fd2925147e1f788b7139222dc1f5922109b60fbc28f85410dea1bf438485fd09e2535424e87ee916f0fac43e488187d615142a1887b12d921f62a18c1090f70fac2a4854312c60fbc20989c90d8e21e2416c46720f1104e2a3854307d60fbc2a489bd08261fc40678641888221f2209c5470a8615244de85fd15290fae1f785490a8e104c32084cf07d626d421f8bd3140627521f5c87b08260fbc2a4854707d607240e6856109ee1bf43f8899087d71904390856307de104c43d921307d615242a388b7087e110445f8a0310590fae32084cf10f60e844ff872124260fbc091912d07d62a7a43dc41307de21ea43fc71d13a11fbe5f483fd176d190620983ef0a92151c3f7887b0a46148432089b517a621e4213464190fe27fc320888090ff15242a389c110f21104213887e910327fc2a485471386110443c8427110121ee2a385450a9226ec21f844113ba280c43d47ef882615142a387ef087e11044ee924710f51fbe1f787ef23ba2c223f7c87308271fbc26684c90742104c38e89cc93a3148ca1a9392939b0fbc28f89ff07d62edca2289cc87d7102423f840b07fa0faa4e6c3ef0a3e15045db89f7173e0ffc5d886d525be1c2ca6a85198cda449a209c4c907421fbc26683ef0a3e27fc2a484130dea157c39189cd0b761654211843f073a274428c8bb09393108c3f884b9077207543cfc98f09f1104e26483a10fde13341f7851f13fe15242a2839d176e2e7c20083ff14ba2ec4a2284130a7a06c454f8483175612e421189c8882713241d089f70a82484c3cf85ed08261afc54f870b090612ec5d5479f852a) (q (ReplayFast.packedGroup 6 0x255c0ae870d0e3e44344ac850f8fae1e6c500415da4fa4a3c03984cd12ae013c038803100ea227c2d68f23119e254485c866917da0eac25c84c10a2205744ae850f06720e5c861450fa1864664544415d919e079c02e87110a1e05743eb832d065e1e6c49d8a01268e256489b91528a23227c4a889570a22233c41686a7102e0cbc49d83972a424d1c83591f322a6436435c915d06a2257429c88ff06e637922d6c5fd12b2233c2d68609124a05ec0f387f912ae1334264895b0b860d0c85c83331bb91fe62d68717088e1fe2500c447244527fe2d593ea906b0184032883493f319d49dc49f7850220624fac3f913e22a9a4f9c5d909d20fe24f8caa321f60fd24f6c5750b7527ae11587e900a20b324f4c4e508e5279e8b3906a93cb15dc32d44a9837612a40db49e3895e082a4f0c39515dd1d6e3ad94f493bf153c8cb49dd88ee01d479749db829219d4835832b042e0d0a4ecc5831719275600583a493a70974a2282ce93a307cc0dd49cf82062acc2b48bae939b00bca944391872204ec3aa49c9844a282c11d8aca938f328c3f4861c938b15d432d49bd8516022c8e149bb846608d464b49b998e23a3239ec2db0bea1c5ca71844d0e7926de273846c902f3e5c63f4207840e205a4d1c5730aee0c24a07499da57e17024c9d401127926461a18328931b19d426b4985821246da49fc57f03f9248e49190bf1ce5248e200840b1cc522fe2e883f891733e8c7cf83cf1f3522de2db857891571bec1b24881a70e078a43fc40b080a2f6a43ecf151a8a102c78d487b867a21e686f88778aae356c6b083fd1abd155e2ab8f7508023dca2abc40b0aad21ce2c2857f1ef521c62be8dd890cb15cc2de48378ae616ea3b5c66b064d083e8d481b684172cb41cc8837041649645888865053223e2105c837165a0e541cc820f10ca174c157829314b62b4c0118013044a08c414a81fb0eba1d9439b8871169e082c3b5817b10cf004c005812a8ed72b4c0118399072a219494f8b9d00fa028c06e80df230a287a105c399072a219494f8b9d00fa0dac11281cf072e2a7475f818b02021c9c10588aa85e3062c44f420f95a60a5441b83950732219c588929f0ba60abc5ce829314b601f452d802300262cb4112823110e22d3c17881fb0ed61d740018769041d21c61ca839706050bc652d8b2d072a0e6449182250462008c0fd82f12952287c43880dd230921c63b0877b05c9219e1b58395073209b4159809706922d3c1a38922906f2cb41128b85109e2c444328837143e00fc11d8871052a0ac452d8a010aca2b4a41bcb2d170a213c4328b11073221cc41b8ad3052e23e241bc84f044a1c240ef82950562296c569883725a2008c4338047172e1fc498e4873965a2e144278865044a2ed411e8871052a0ac452d8ad3157a1d843bd82e501c62e8a438cb8510e22cb45c2884f10ca0e64588829b11ed21c61ca8a5b160a00ea427c2ad24b120de951809715a64b1401192d1044a077c0e78399165a21941188867008e2e5c4278b69174603dc12f80e3106d219e588822510ca08c413c484fa54621945d18867044a0e5c1cc892b109e0c3c0718349169d219e98e870903be1fc411281df039e0e5c1cc92a301ee219404b892b06920c3c5a74865844a0adc588482d8d361702406d03d25dd1d4e2fb87528fdf4f4467b818f1a891ef603d87268f03153c2a881c48ddb1bb43c0913917651e062a886ed0a9a1e048588be48f030ff45fe46ed94fa15bc5f2840117f91a162c18b57279915ae08184830acf188c22c456580f609e62b585670aca084e10982788ad707fc1bb875d0ad61dbc13c437786ee07fa315d24b01b2545a2a0c16f03ea14940dd448d806646fa20fc64f0af1104e1cc86070e150fae0f980af0379056e887861c82b315142a4815902b6264a0e2c595077d056e20f815b038a132434241c582b6071420f83eb0826453432e441382b6107c0ac83eb0a8218ac38e86b710fe158c92281c909ea18b403a83a10dc642f455685d1097602242bc86ed091a104c2fd88b90a362aec0c58a7a8c57056c0e2841f07d64ae432a87230c5618b48bd468582b221ca0e2c41f02b21334aa5415b883e05641f585210742056c266869b038a0e3c342415b883e148c290815a8ddb05642a4844110e105de0bb89b88dd700b45de441f82b22202209cb91170e121c54d415987d6056434b84130db2195a209c1590dd61c7439083eb083e104c264865c8dd7150c20f854502b21bcc37a83eb0c5a151c4ed81c30aee1be42a08441087e220c4f280cf0e3e1c6c3f88aa307f2024486e8ab503e614ec37584da883f1e040ac86f10dea0fac3168683083e48e494986ed0d2e136a3c0c1590de21bd41f5862d0d06107c91c92930dda1c8438e865c8ddb0fac32886eb0e4649ea375c3eb0ca2150c251838513122e1c2048b90883f0fac24f841e8d07108c44387f0883f05641f586970abe136a0e1c82d085105661f5854302b21a0c375841f03861e0424f899083870fac20f868302b215142a186ed07d6107c24f83eb0386107c34181590a8622fc314862f0a82150ca7a9089072e089495189ed13e226344c28347061e27d417a89f283871bac3de907913920fb42bc86710fde070a3dec41f0d0605643c0c3eb0a8a150c376c49f13ad107e341887d0dd6107c4db84b91375) (ReplayFast.packedGroup 6 0x1d441ef95170b42486c46785c12a3e187c03980dd29a61fe40af89f50de213742338343152e11dc41084530f761df4175482190423a0c1298e50904309241228f948fef446403947ed81e6479c1c7475180e61c7c0668dad29a1041ea558107119d14468f391df059d143e36e875082bb0ab41c5410787be40b4090862b020e43542d080f320d618bc589410787be545c039804f27e6517c288810709b603cc25c8071006200bc90d902d16d64d94315812107322fb425887f113ea27cc29387250e15041e079951700e6013c9f9945f00e200c40178f230b4201741d584cb0a1e041c0f9815c820f03cc25c951728be40b40a48b6b024243ec9b2862b07322fb40f181070fda208434f8a4720d51fb62658a910e321d4636a870a8a1f267c0f7850e8a232fb409083df0c56545c9b2902d16d603cc0a48073009e4fcc038802f006212e43a884cb28be43ec1cc87ed03c6144485a869f0d4a1c2c2ed8b0515222242288c3df2a2e01cc02793f30c561fb4079902d029204841cc8bed03c616849b28b6b00e200bc01884b90ea2132c3fb945f1e4641ac2888a91148e22423f6cbed02420f7c315951726ca40b45b580f3029201cc02793f300e200bc01884b90ea2132c3fb8f2303e623ac8358a470fda094c12288a91b49144638c85112a2923ae09083df2a2e43ec9b2862b00e61fc42ee8bed205a2dac0798149009e4fcc038802f006212e43a884cb0fee07cca2f90b50d3e2c141c2947b11211fde87d839922ba1fdc083c1e316220d7c083876a8fef517c0f987f70ed61a7c352870b21121ae429c889193422086734824929991fde1ad870b0e3217ba3f6c81713411d461ef80f3205a04844ed89b107be40b418a951700e6013c9f9945f00e200c44d5875106661fb41248a7d1c951fb66b2840b1ef51dde5408f7a8ea3545c039804f27e6517c9fb805d075607bc53143df8242013c8f391df059e03340394121824201ca103d50508e5057e879861c827304e40db413b96d60ca209cc16d2591048602780710062486c9f9813b249604841c78343268e20145568876824323ac21e924b02760f7c5b488f90c3a1bcc3f6870d040e486c2f087f907f2137402793f328ba07949d3860d11d6154c574829500e2005c06e805d0aba1f543a8882105da22448bc87f70eee1454090815f0271208692587ed009e4fcc0388031005e005c41083411bae393c6b08f750316136425c8b211f151fb619694a687bf23ac09d8ae911da01741d5843d0e2a07bc4ff83de840f486c901924b02761fb4168804f27e623e4a03861d0e1a1bcc4c88805068234c41034b6b8b3a19d49474ab58dae4afa475c04f27e623e409d805d07562dac5748b71078615d44748b8511da238455a88ea970b1c8c0ad4b71a8be23a255ac5ab15692dae4648ae991f204ec92583430f5d2ad621a87ad8f5a45c253dce0509023ffa531c5af07bd22ee27f85150a1a22ea47cc13b21e520861a18820840f231448d88f9040e243a4e1c9f9067124ce90d8aac91df1674334928e8f5f298c9ae8a7a8cc7486c1fb44b7809e487a09ec13d046224ca09ecd2b0492341a09dcbed009e04ec38f8b690c3a165498e928f019e1fe42e893f3243603dc0e789c307f104eea5587af019e013c87a8bed00e24fcc90d803101ee073c09d869f0d4a1a4c09e84cb078a15cc2cc87f10e160fe44f9815789de12c209ec13b0d3e1ebc02793f328be01c401890f52496134c25c81570f5e013c9f9945f09a60ee4196932f274e3b44038921b24960174448833913f204f4477871115d104f6018932f009e43d4a7482fd25921b9c9ca413b8f5e4cbc9d3804f27e6517c7038ed100e200c49258ab5027a132c09d413da496013c1d583c511ca167409e882111ba198c4758447096d04ee925804f00e200c455a87af27e64cbc9d3945f1c0e3b44269934702752ad69e58a9d14c629ec1ea935a82af4f2c6d08ab48277017446e889111d604ec223815711c51ebe92583ab263a0e3c2668ed1231644940f788eb119223849cb87af22e12da62fe9496818f07bc0634b578b9a173c38547ed8fda4cba5a8c13b0662489a063c0c70bee4b3a3f6c7ed05a228025a7c5ff14cd2cbe5978958966b18b432d4b2f90a60b8c4674b2d8582469c56d4b218902273a58fc38505652c4e87285790ba60b32588c31f27092c26378863a960b16842bc90c90c752be68d481f303c603dc052903095df17342e9913e95d34f244484ad5a3ce50c482082ca95a718b423943f181a60fc2560c64d0af121b647689b105c621b255dd1e72081290e027802d14852ad649682d913412a9e38f815a90c724b416b8862943f174c50f4a9f855a480a54eca9d1c3208f47354a9d849208c47554a9b953609241188eb6953739dc11e8e1a93ef15dc4fb4933847a346a3ffc7ff12660b5c4354a95819e03241fb4a899f1e0ff47c442f98c4a0be2540cf8f0816359253ecd0d0816393a53dca631c2a08f47294a7585a217b4533c71b0c39298e1248e9e94bb17fc1f1413982721c9a07fc17f01fe049252dc6f3144f1c0430e4a1f95b60a3404582ce87e30fc43f84a138ba60abc2f44a0b8dc2179a501d0831df90f1e2fe83c69403033416747f9819e1faa2d6c5d3055e2bf2287c4470a1e4e5a288d523218505764a8928f113e0eac02e88cf099a))) (q (ReplayFast.packedGroup 6 0x96c2b850b1893e196a84fc00923c12f665228bbf079a2f627caca691f2a1bb2837c4a125dd3e5624f8f94981f29a460786eca0db00741258684a0bb00bc09550598b2e16fa825c3fb174141260119268a073152c2a786a709b13e8e2c1948e9f2b1a6c8814f898d4e0d0a5efd42f037129c62bb85ea94d315bc5388f8917be44e42068a688c2300fc02086109f132e842048bde94e3100c20383ff174e44e45384b5380124b4a40ec6230c4a2eb440e8b529f03199c332951e9ee711cc31686b30dd1055e27481569ee3056c2da951e9e6f148c9224f2b801601aa3edc02d0fb53bae89a93df04513b0e13180729d6f00b4a32801501de509a755c1030902115a74fc5130a0e25b274ac3c519953a360eb81cf29b9015e02b91d49d0746a40dc45dd812617741474e77816202a48194e69a49640eca8b4ac7810e2b1a731c5d10b2a0e94004800b07860f141fc841b1396263c834870b0b761c6493d44fd8b06093427e926503f9394e08184589b67165c2ca805b00290d5e1ab838493cf24944a7893b0ea6254a3d3c0851b65185e4f39517268d185638086f50d51104620887a70c2907b62dc8bb281d707b403080eb0c2d39461bf81be9c431664a6b4d399c420a5c69c4e219c5e0a6c68b4e1ba08227c4a4c94fe9c334c0c04a4e138c6a139c23a4dd98c4a49a26d6c341100a0b8a6b2c6fd0c39347e68f82371ac907660eb81d88eb708943ad49bb846226ea514c57f145109ce01582729a7745dc69d4d2f88be34ba5f7c17117dd27d601589f4936f18d44db49c9a31e27224ecc02313b121c62c288709b4315fca974aaf89460e820b9c17329b50aae04382aa87e318041f8415982b22aba59fc159167d2e960ac8ba4946305645184c0182b230025fdc15917f52bfe0ac8afe96bb05645ae4b7982b22de258dc15916352b860ac8ae094df05645374bdd82b22f725f9c15917e5301e0ac8c06978f05645e3416186e205820cac4ff03293506a3c89fc9a77175c8374d338cde5102697c57527fd342e97f91b48e9f0a643a745558a36155262dc9b91c2638d411f8c5a8eeb033c3f847178a560faa170cd2f053a342a15fc5f50e2e0afc3ba82e099af4a948714b8b82b22e2a65acefd068e3b32641d4ef070131fe4fc84d684f3011c13c4c719a760a5c68c4c1d9a1e0a6c7134c17852e0a946994c118d6e1ba2606c0cf072e052433a945b21a2516404280f697fb07d429781b897df0bec1b44be98b2e09748804be5897203ca5f0c36506c2176c82f47bf819e03e232fc65f0f7e48ea5edc68b0d2e1c2a5e9c0410b1e08ec66b4bcf8b0a15f47204bc98cce168a5dec03100dd2eee38f86a70c392ede5db949b1e6e0ff47954bb79e6a3cec2018f26976b1af4360951a8fdf1fbc88e4bb38bfa52b25d8c37112b92ebe6b68fb1031a378a5d5c1e910d11ffe3ff94a2939f062c4e74ba3829219d49b14b9f87a63dc22fbc1f3260d10662fb841885570aaca894b9d996a0f2c65d4b99879a0f647c04b978e3e16e43544b91805649a24dcc9bb13712e3637e86e8970f0f647754b858cd60ca25b8d0231ac52dae37d86e896433f6c6bf84071f9522163898884936335ec5908d8a889b10bc4d842e1889a0b8430a4b2188fe3642588c53309612c160f980af1c410b8e69882e295d30ccc4ad42e39d8a38d414f8d4280c70b8c03148858b5622120f5c1eb087310e42f9855a9523147c29d41d983b21c2a540c58526e11e1e2c08625130a1e1c40192da94fb19ac1924a638a8e151422d4a43804601f48c34565804615924fac58503fd276e2c7906c8f5f1ebc74a49b189fe059a4cfc5ff29a523ae18d822a904305ec29d47f79d86350414f8e328fdb074c0e581ba8efb401c2408e0c88a307c422847518bfa108a1efc0d92071048631a846c820f2fb40908399020e2da41ef899f0ea21c7c385877d0fed1d463a883df118a013c090810716d201cc3f688eb223240b403880312a2e2244a2e81f30ea2057c38d83df23ca20841a1906b069a49446878e5b081639524cfc59d16d649f447cd02d23cd2086090810716d20f7c5f6804f1042479c1e185730b3a544404d85ec9043208409087ed205a041c5b483df0c5623ac90d85a115b60cb483582fd16252086090902d0fda208485a89da9043041c5b48121205a0f7ca8b88910ea223ac3f6906b23ca0d3446282a328351df65b488eb0bb620823a8c121020e2da447583df07322fb402787510ba623bc38f870b1042479c50f877d078520865b4882111d7415431582cc9043168490d920f05211d461ef8121020e2da45f687510ae616742d095110efb026c95f475187be04843f6927d23ce43ec81685d316d6052490d82911042048493e889107be43ec2e9921b05221df4124825311d61d4468648eb8efa094c124812124fa0f7c87d85d324360a4493e889123ce40b4027807300e24c0c018920f06ca0c54727840b1c951df62e0804f11d61df403880311cfa102c73548eb912217043be8d1a9123013c9f9477d824249f48f3902d16d60f7c87d85d30fda486c14881490efa20861a694b28efb091412483df024249f487d85d323ce40b43f6921b052217043a885d3052241ac17d91b3148600c43bb4751a4fa479c85a804f29e64fcc981920f06c90f7e09087ed0966041c5b4860d07320ad45f6804f052a) (q (ReplayFast.packedGroup 6 0x38a47178ac901de03b40168067079238ac98e844f0ff2020c8d59122a0970a54821c63f0b7540f614c82a3027a0a9c68490399c6238bc89c83d51c513c961538299054604f46848e2f227238a41eb83c918b2041c7154e2185320a8c09e82a71a12388494e8f250b7251c280ac72704593c961538299054604f4684829505a23c9471791391c520f247158f9520130f5c62c4f95805a4c7404180b69e4b388414c82a3027a0a9ca388d089dab28cc05b413d852a49642e9828d1d6e04f4021871f0d7253ac2a786ed1d3b17eca73413d852a177474e8eb70ff2174c1469203011e022c15182a7240a0b4409e8e4d04c6346ca8b8d13079e345a09ec29505a21f2415393dd00861c6c04d87fb224e164c339859f0ce204f446e88e5119210644704eb7852a2b9a74ec2951d37174c1469203011e4964710929d1d360b447318e4d0e361ae413187fb0e4e15e274dc5b9230a09aa731c2952a3939362da861b0ff615e2712c015045a05c417d8be09c430a549dd4e0b9c160a8c14c82a71c4a48146864e0b9c920a5c1528ed5240a3562091c8570246209a6f7d033098d37b636b8a049a7338f46a582a91e3533c60eb81cf037133764c784f099b72e1419485930b75336616b892499af393474d82311e0d329614a920305c5324e2c1919484f30adc13c4c659c9e3c2c1188e9c989708e41228e1c987f459404b8d391c7a0a7c7664c138c660c1a607c89f1312145c4ae42f19ed60bc46eb435f86be0a4a5dac395176a153a604c0f72606047491b4bf582ea05c400a4bed8bfa10ca5edc403081212147f94bd99412485a5e5cd471e4e10047924bc38fe6525ca4143efa2720fba5dfd47f19392eb68a09182974f050408e4ba1a5ea0d8a35fc9fd297919061f686bf0c8210aa270d08b22861382598cb31048e09246794b9b80aa01440f14b958c463aaa5bdc021031a41925b9c35903c52db60cb81e2895b12b493f4b5796ae2db470584851bd92db623c847b1be52d5e6f78e0e96a3165c5f4861b241e15e4337854e8e2b1c549c1905716a12d0636b85ec8183023c0f14063818217cc0314b319c863d241278ca4965b43342f34af98b06497c86b88030ece465257ac0ef01da152c0f14ae3a19a52da0e8c7750785015e0e880568fb707443ed4ad783a23ada558c1d11c412aae0e88e62954307445ed4a9783a25432545c1d116592a1e0e88b56840f0744103450f83a2143a534c1d115f122060e8888094bf07448e34a4f83a241324dec1d11379104e0e8841294930744543480d83a22032522c1d12a0528e60e890d8946f0744a6a4a3383a2509a516c1d12a09288e0e894f4943b0744a6c4a1783a24052506c1d12a4104ce0e881329413074466c4a0583a24b7a04dc1d1013526060e88a968c670744319496183a2481a412c1d1242920860e8908e903b0744912481183a247123fdc1d123211f8e0e887fa8f6f0744412478183a22042393c1d121f91c2e0e891048e0707444c0469183a21a4237bc1d121851a260e886888ddb0744834463183a24232308c1d1209d15be0e890428aa3074481e454f83a21c2a0f1c1d103c515361968cdd25e652422a5c1d1032e410a1f4c1d100ae0f0a1d8c5750c620caca2d915283a315442a781d1071e0fa41d883c90a9a0ff42718bc287d328b42a583e91561152e2a58ae320722dec1228b4087d329a43768c13091e2fd40818477076200a42a58ae31f2a302434286c707d1152e1d88a330f6d0fa61d8858514d21bb42a5854d104228421d9c04d04ba45421d8c3b114d2312c37643b194d21bb42a5854f09a61284550848f175a040c23b84d90cf207445f68b9b216a2efc40e854d0aa215bc56b83b1075a0ecc2c1802712c2191c3fe87e10e4e171403b83e9209515be2a78952876b15d42df41d1a16a29a4376854b0a9e30fc53486ed192615bc51183b5148a160c0e88a690dda152c2a78a0909a613645b9848f0cf228dc311864710061d9c5408245142d15be1da81d1065a29a437686f70a96153c381801d049642d46098477093a123c26c86790d521e045ec858315ea207431183cd17950ed650681d102aa2a2c08f83b516da293a0e8c56f0c222b5c0e88a4f076a047c50246118ade28343f18a1c8adf28742b786110fc71f8c35383d90f6d28b65348c930dd918460e88a1d14d21bb43088a2d076a33c45244a2d8d4e42f46078aa08c2315bc00e81d114d21bb42a68551023e138c5028a5f174201f4516849f091e2efc5d68583020628e43db861119ad28e62a8854d09c62e843c08b9b00822cc45214a2d83a2047c5ca4a0594d22aac376456f83a229a43768a2d023e15bc5558a228adf07442b78a04945b07441da8a048adf10142b78a2c83a329a4376854b0a9a31940e88a0d144616140158b6d14122dcc609849f091e291451b8103174e1d943b187430fca28e40924ba783a229a43768c651446283450e8a8120b642fa5b9ca690dda122c2408a4519b628da0e8c1d114d21bb46328a1d20721edc1ec8ba696db29a480486ec83a3152c2a881d110e928e651c93cc943b287453486ed0a96153c269849f14d21bb437b854b0a9e1c0c26c849d0d522db43c083cd16e542d62a5854f216a134a5caca69172a1bb2879c33709b142fe81c87b6a17b29a4376849d0a96153c35384d0a16b29a424f86ec8ae3) (ReplayFast.packedGroup 6 0x17fc89e8c3d0ff616b2587c5ff25aa00b4a6783990b5a2a2c0b8903102262fa41b286f10c390a9e5878287183a04f41cc829501ea0a9c72685ff216a4462153cb0f01ea0a1c72282a71a2e0f549308d10854f0a1c1538e5b161e03d42058c16961f348458782a7050e04f41cc8d171caa34449308c251c9a0f446b78d129cab0a1c58782a71a2e39541eb8c249cab0a1c58782a71a2e348460e813d07320a5472b85ff216a395272bcd671cab479c98e83c91a25393614390569a430a1c58782a71a36345c1ea83cf07b634446898be318492c3e1438b0f027a34848f38c1d0ba60a5472d8e5518be39342f54e55a63a498472b83c91ca92c3e1438e5f1cb62c3c76d4d21850e307409e8399052a0b0c6908d67216a317c726c287027a0e6472d83d707a2395472b8d6f955640eca7c4d678ba641a2690c2871cbe0a1c72d8edb07aa01349468e54982f498472a44158296078a143c13d052a305c2e98eb70bfe0a1c2d6908d0c361054829867f83aa19fa20ac61b0b5a17fc2e983990b2e2d442bc87fb187a05b405c42a38d5e413a143c13d1d6e17fc60b85d3054a0a8c14a8d672a22414c8f38d21050e0754118908d0c3639343fd85790b26165484483f5082a23826b3c13d1d6e17fc60b85d3054a0a8c1cc8295211a186c2cb8579144628b46ba8d6f0bda1b1c86686ed0dd219bc5f48c2b003a091c342847f0906359c2558cfaa16b174c12e8b5124360a42846c13d1d6e2d3c846508f93be449a846c2952a3a305a834d05f0bd128ee53882771475417e1cc82c30b2e3e5282dc3010af1413e7d884031f5540267d28cc3079a3e7a7cac5bb1dbf53ac37b4edd94e20c1a75bceb7182d3b6636c8a22982f0a5c151813d21f6305c89c8ed917123b741fe8ede9c4b2bbc2f54c878f5244cc96a47a9806a02da33fc7fb0af2164c04d85ec827b321c3d4813d0cfe481489c93011e4a389414c900904be041c1e48e2a9c4b1ea433f9139240a3c949808e2507ae317a712c7a90cfe481489c8f25190e4c0409e825f020e413a33fc67f190e1ea414a8c1d24063894770800b001e3e549dd467f990e04f498d825f0f52417c14c905b240a44e462c8f25079a19fc715505f990e04f498d825f0f52317c82d920522723c941e68e570cff165433f505b8f52415e14a8ae7183941365118578a07b1f8c0364c87990e481498087a922723c9481e829907aa38c281ecc87240a4c043d49139209a3c92713c5730aea2a9c53a4c87990e1ea47228e270f520a9c68b83d507de3442713c2950f523074901800b1c4d342626083c0983b307414c82a71a11321e3d48c87240a44e49808f2507aa397c14c8e309e4b395414c8e28990f1ea47228c871db60a9c68b83db18493b6e72d83db18bd391672f82a71a35321e3d48295190e0a641538d6b1a11321e3d48e5b161f0f541e78e5517c6395a3d4cf251c8a0a5c151813d207a481489c8ed9161e097c3d44b0f85463914792903d240a0a5c89c8ed9161e0a5498d930107ae0f2476d8c86a07b0a8c14a8c172406174c712800b001e3e5477085ea9f2b01c407a4f259c8a0a5c151813d052a4eec993825f04b63b8460b8c87227240f476c4ee18c32480c2e98a1f011e3932722ce45052e0a8c9028ee09d371fc443a4e4585460a946b98d6d1c8a0a8c1528d6d07aa0fbc6b34e45852a0a8c60b82a524060f6c8c28c2a95a30c5494d413d95a2481409e4d69922a140a09ecad1052a35a4901800b027a389e68785dd074a46926b4cad1240a35a407a8e269ad32b449028ad1052a480c2e9800b001e023c1468d6900e2391472cc6191c99391614a8ae715a135a6152813d052a2b44901800b001e35cc72282630ba60a346b683cf1ad21684079929b0af240648354e45820e35a41e583a51acd389e14a8e9b15a138962cb92030ba6003c047828d0af2406435e83649c1700b40268e0a9ad7461490144159ad635a420a8d6c9c17417c04385731c4a0a2a568c13d1e4a389c14d8d0f227239545688e0b18bd38861fe8e589c170f5c72d4ad1827a3c9471390570766385c15b829b1a1e3e5472d8e2101de44e472a8ad11c160f2472b931d0b2a113c9a1937d21a23034a2c892b061e391282bcf25027a389c14d8d0f1cb644e472a904d87aa397a7cacf25027a389c14d8d0f227239547ca903d18bd3e56792813d1c4e0a6c687904d2272395414a93270c32396c7ca904f8792395a826cf25027a389c14d8d0f005a388481cd3c704c53c9609e8297182e44e476c8f250f531ea46434f25a07204f414b8c171e4a3884033904d26013b6e76d90218c3603bc016931d089e130425f87f921a22a1c8109122a09b03b4077802d22723b64587829507923b6c98e8595089e13049be8ad7215e09da81cc13d052e305c89c8ed92072321c81ec3d7260140e6792813d052e305c89c8ed9052a4c9c30c93011f2a0f2476d4f25827a0a5c60b8ee19dc244e476c83d52601388609e8e211c4e0a6c6878e5b227239541eb83c918be041c72b4e2fa41e0d9a710c13d052e305c98091391db20f5c1e48c87020e3b6a09ec2a305320a9c09e8d091e4a388471785b91c62098c0f691392a2e342a717cac9052a40e42db85eb0b9a173c3084e219e4a388414c82a3027a0a9c684829505a240f48258e2f227238a482690089c5b0ff4716504da272)))) (q (q (ReplayFast.packedGroup 6 0x498487e4043a3321c7c404806700de04f413190a90dc60a548cc806f1012019c38f826321521a2c09e83830c62010a2f4ca870bd142a689486a90cd608b216ac9ab05aa24c21aac5db06a939c63e887e29a6f1b0c9a44d139a260a5c1528d369a17342c9d493ab1ce11f6e01680b30fb50b4e16992669c634ad42f44e29946602ea713ca230cad24be1cb81d303b6501c53492051c4d2026404806f052a24bc9dd4d35801e42a228ccab10a320f1262cd3e904c9309683580f2978338a414b82a51a690d561aa828c977b28b4238492f977a4664037813d04ca09ac1028225184a1c6c36b892f0e4e2f0462c4c2580de09ac1328bbd027a0a541c192bf184a2c1c9078ad1174134f67188297054a34f2713c369070d2ef68cc806f027a09941358205044a2ef438d86d7125e477439381a9033a285a5dec26504d601bc9029199027a0a541c58383033a44e45de8ad11aca0da2063c94f018e2492404c0f52332202409e8295033a3ea4a058bd923e601bc7138229240f184c46751f3827a20240ce80ab00de481405281f3233209941358205044a2e6c00a8205044a01bc09e82951aca389c50b892f1dd72fbc1c14c2da8461872404c0f500de481409e91f323320a541c583810e36177c61e8e270c3a056c53a8eeb0e02202461651f9a2ce2ad41e14c25827a2c1c612516587160e048b285df22ba026a8f9d1dd01e9478638d838aa3bb0a5490b919900de04f4132826b040a08941c5871b0dae24bc80a4d658de235928edc057078946660379358a0fb07cc0dc4c5980de099494d938f054a1f4a497c13d052a24ba5dec06f271e0a5c9028b86925f1b5c36f8bbc913b1bec1a8832a8d5f1c9c50b4195827a0dac357813d06d60b5444e918b12620654497489d85aa22725dec205044a0c6c19b82d10a9d0b7e24e853c80df41f462c82df233244f42ff82a700de00b45de810721f9430e38d91d90dae1c2a62cc2df2332415487d9517218644e4612cc25054a0a6c7188d1307a631628ecc5ff073247562ef871b0dae21a68ae854e85bb23a416e8868a3a30e6416582cd00a235da617c051045530b686e9252854f003c15347d3985a30bc1ec87d2a38f14fc29d848f0a3d471638c8a0ca3871c2c3d742dfa0fa0b7a8dbc277280946d61cc854f059e45742cf822a85bf233c16f8958a3670e6406681f32232078c5cd822b206202aca034e2b8bfe0e6438f94eb0a9d35de393822a985b35dc6bf83d3185938a69d78e289a27344c14d8e2aa34f121c5ab50bd96ae122c7ee4c25a6ee0a5c718934b1849309e07180e5184a0a5c613507da17a466482a82170436469c83e910b00a244f4a3282e329da437a8d3d0bd2332415410b826b29da0cf28d2c6bd0af1466685e8b4f23310a9e00482a69573277c55c5199827a0a541c182890bd9206e379871f1035465e53984b1097613627e0c3d907a63efc7e2847b1f8126b61aa838292fb25f419889aca32b42342a75191945a12c28c7cac10c2942de1cc8ab1216d461e4c79414a30728b440e8470a2f706b48bcc56103f145de516811ca2e345c424384891ef945c67bc848b1f3145be2428ddaa2cf2ac41e1516587020e2c36f8c1329dd4576339866f0af1450e4c7817709ed450638c868d08262b0288ec5d90a9d25864b084d8a21b118408e51058aee19da881c68d0d32153a87ecc3f21fa0a5c1528d3d07aa34d287ecd0b1c6143666b082a51c9d42f685e94c2a1af173c7cd50c3a1f6545c9c78297170d42fe50f82caa17b0a5471250a98026052a718ce310536346a846c4c309b125861cc82912066415a20ac961034a066420a435386a641a60478adaa0af0d4c0f1504f8dae1b7c2a75009867a3e6e34986a50a9d330690d828e997f40247cd8cc1079232fa7cdc3d107ae3e6a7b3d1d921bd25fe83584d8925725fc16a892a9ecb12e41df4d5d99623d941e68f66985330a46ad83cd1ab93ea60e781df01f13da607c81df28fd3c9604580da9de74d1c26c4ee9a05248dc04a4c9187aa3d9245cc8b91f523ecc1e58fa48f871f0c0924c8ba6c20d9a644cee91de52e1e6448c91170e322a648c3cb079a324276dd0a90bd93ab62308eac9d6f53ac3544e57a762358272ac7f12a2e332a726cf651ed20ff47b54e458b4642aa716ca870a1e17b25f0ce2d1ad90a2e0438be1051502460488aac9c5b038c06f8cc291d7167c47542d390a20cc4169892a9adf0814112863306422a1c2bc49a78a7614fc4c793d68d5f26ac4598195134d0a8e35782a31f3d19fe11591a92062078a153c011299d0a1e26580f2827b0a9c09e8295050e2a2c9a7867e95174464712467f827a0a1c15382951c5a2a2c2ff861b20aa414c2e9867f0b592a2e143813d052a2b9c89982ca853307540e681ba850f0a9c09e8295050e0a642ff92d5261644f40778b0e85330a1c153813d052a44cc96a82992615184637d86f10d510a6696a802d299e0e6414a80ef227e16b45458171022643dc2f74287827a0a9c71685970c22186c60b9139050e0a5405c8d6f01b20b045c4930105323c92308ce2d0b2e04f41cc829522662b8c3084e2d854e44e41438c6ba71a31ac63083db1cd531ae1ea83d718d538860d5819f03c50a661438e21053238b26b7c5ff22162c4c2d6816d0ff5305e0668c171625348604d90890a6930760018124982f) (q (ReplayFast.packedGroup 6 0x4eec2dc8b5f06a615dc09e84d91682277a1a9c13b00860a549dd85b500d6186430d85790ba230fc613843d085a4f9c4df8860852f04ec14a93bb008616e430c861b027a0a5c1a6908b09b6135c8c082aa869b15dc31042ab832a277a14bc0b302760a549dd80430b6a15e42e8806b187e2f041fe83d7081630c2059c13b052a4eec02185b90b6a186430d813d24b20d4c2e9920322fe4e841aa85790016003c0098631144628b44ef866f09ae052c0f1917b074a12c2035c295027a04ec3608399016601ac05986c10086186c09e82970b8244442c982ab08250a5e14a8043016604ec30c86c125aa1ea41cc813d264a186c490834d0d1e53e44e6904b052e460416e40b3827a04ec059932523020bba059c0430b6a16e414a813d0276186436092d5228a1ea41cc93250c36136c84585790166389454340b3808618643608295027a04ec059826125aa45141cc904d241a16d43d48b13058221d414b46c1852a04ec89c813d012e1b04994803a8d83010c09d8295277616d430c813d0d82459450c904d010645128b2c2950276010c30d813d264a4814360856327ce02cc89c843d052d450e4c789dea09b44e42da85b9264a186430d86c10ac6136c26c84bf09722a1c82684b08d8306a417742ab85564152035c02d00d61b0250cc3e9143243c23edc63322ed11260ed9047059d0b7609d82dd08924f123e8c08f26651b063e887da869b0e6436082ca85130cf4144834d2187457419550a98b720cf2845ca23232139c662e83d71c95389626c8675067902ce93080b2832b16d437d94b103292d46495826082770a5409d8b511c4a4c6a5a8ce710276010c09e829521160e6406691190bfe2bbc07a80f716a2430c0f98386a11f023c148508b9ce203d4930813b1ce203d408382952436480c037507b848e08ec70f46b18d6214ea83bc295191d39c6738813b052a010c09e80cd15de5294167913f22220aac7158d66a09716cc5da86f7070d39c614a813d1ce206bc8db4e71808604ec98d86190c3604f414a8097227200ec64785b31ce23b7c2f64e71852a04f4021813b2636186c64786191c4f173c5274ded872a4592689d3511879323ea8785c11bda17b2343c7130d0d2b5e0768551205124d690783689257165c50b42979cde0a5c9b441958c620e2209dc0430276065414a8c8f15ae1a3c350926105361c5654385ea85ab16eca5f86df0dae28da0cac13b052a389404b8043027604f414a8c8f00ba019c034913901de17bc83b86df0dae158c16a87150b6e1a3c849913322861bdc3ba843d007606bc0ca471585aa010c2d28935146e1c541cb892a991f010c09d8295191e1a9c130820515c608948998a4e8f4f00cc3d34c8f82762b5e8258042939b0aac043940d149d24861cc90fb0c121b061558a4e8d7b273401d881c85a31af436088b68277010c09e82950b7216d4168813b227224840f981b5035e491c74684d90c36249c03380ed2359249e0da924709b206740d780a5015607cca05947f17b2291426d8015224e118471384b0924304ec14a80430b720b4409e851709b2135ca12838a8a2f186c90b82770b72300c28b9247124e38b42618ad68a2f485c13b89210c362b5c84685169807485c13b8fa9187a300c500920522c918c61ca854f0c624692601c61b0b6a25f41c490cd211d25f690786ed139619d411682892279202690789de8f0b1e1481b47ab8d7a0da2361cf8b1e963e147c88f8d191e1e1460145178dda2a1c5a0413b827603d2280c4d9268e437a09dc295008616e4168825d1402019c09e9407027607dca2f92611ce243c4037413b8086501c97682950b720b4412e8a0104be04f428b931d089e04ec3fc945d0bba07cc171897d097e1bb436b838912ba1b0c38885008a2f010c9768295027a498403783550ba61bb44e584d880df344c5e083c9187d010e14a806f00864eec021806f26360a5409e8517101200b4021921b20f6491c02188090a2e44e40379205020e1eaa82bd057137939c6901835324b203240f14517808601bc4048107027a486c54f90a88167025c8c280b3228a00ea021c295008620246b58516816700b405991851ce251926b5c02d230a02da69ecf750d023f4a616d09f23e12b2602785198e3614642a745178086202403782951ad6202461f8d3d21520f54027928d17810a6e14a829a80870a5402182d11012019c8cc813d0a2e03bc076861d0df21c8c4d4c71b09b246b41c54517852a010c168919914ce145a14dd2590535255646189af1163147445846e5a32a078a28bc295027a0e2c14a8043101201a48cc851703e651743798723280e03dc2acc4db03e64afc91b927d26c647ba28bd199052a010c168861c8a03381c2ac895d12fa145c2804559827a0dac4ae897d0ab21f543f3908b0dca26a2021d1990e3e20240348067027a010c19b869f185a255407780ed22721b9c2b1861d03da1c245b491ab0e3e18745648aa6a35704f414a930d03c609dc2b7814b09962654894d0b9130d2b2638480a52356512ca1b84d292ab466414a806f101201a438f80430d2630b456485dd0ff204f41aa86e706a6491c27b8954a1fb0ff46c3495592ae26544aa84ff23ad2b2609e86e70dae491c1d2829b0a9e17f4528c995187d0a6e528829705360e32528cac9054a2942616d1990e3e0a5461650a99012) (ReplayFast.packedGroup 6 0x1b9489c82a504b24464902948b067a0e5c5349123125e25841ea8ec9053a38e2450c0ed01de4c143fc928f235a448a152c2e10dca44e407680ef00d2019c0ae8043052a098c102822510a20a9453491230ff2545c3f942a5a27a08141128d65054921465878e0a8dcb0b84076806900ce057402182950b6a097488c92052272186c30c8851072e29a43728517224624bc4b0942b114124be78d8f1507fa3c62428c6190c360b8412e9119240a16d407680ef00d2057414a892f12c226b44d49247269a38b40f18851098644142f649ad80862c2c14e8aca93531b944ca497d808638d414e8ec492c3010c71e829d1d9924be89c892180860a5478d8b2b1e2a1b9498e83c91e2d1b96810930485c3057414a930305420b843728d651242096488c85dd22fe1fe41b282fd1036249e021829507de4afc93e87f2924305743a2829505421b9417085d304c6085c2ee93a10ff21f244ca4745808634e2372c25d22323b82170c33d0dc90a86021874505c20aa41508e2285c3010c17046e582ba1b92428c5df284a272c26b4809a60a1fe422785d113951b0614a92590d811d1602192088dcb437c310c0431e06350c1548e348a2f177c855886885371b5c2e785ec82bb0a6c0ae81ed17121b920aec15d053607b4a578c3f0b9a010c14a83ef0a2e0e2c0f9880901ed145e37392471329057614d871f0b72010c14a9407226e52bc69d85dd03e6057437383ef176d0aae334814a8537145c155829b227a0a54310826b04ca08141128c3d281635945ec87450e361b8c373881b0c3a0d4c923831506d24a041c080a5015651d400a4745840a08945ec92bf045a0c5497d462185560a5431085ed0ba21b9689c8043052a15645db46218c32186c15591390a2e3ea42da8295124e1b9c92382950a2e0aac30c8c0309b1145e034829505564c3414d85170c4203b407780670ab2491c372861d0df226a2372c2950ab2491c07680ef0e12515c0f1462181da03bc034806704c608141128d65227a4c340f186210e364afc116831f125d188610282251aca44f41a98a69063e4cea28bc2ab052a145c9238559836a1d1228bc069052a0aac98686190c3603b407780430a2e17b42e785d10ff21b944ca8b3c8a2f186415591390b6a0a5437184d909b6145c0d78620855703d414d8043055630fc2ac87230f92491c30e928b0b9a202654a82dc8ab30aac14a85590bfa517430e81f323c11566404829b05560cf4a0386c100d2019c14a84d909b619d4697881b07161564534481b8e36056a404c2ab1aca4c0c14d86c100d244f414a826310121c8c3e4924703ee1abc91b86e71dd520261558263052a0a6c89e86c11aca29440348067260a17f4067929b159229a41c546c180862c2c9058a528c431b9c893845f09610d4e1028225045a2ad480a42ab85360a5461f82ab24c229443e480c900862ab416ecbcb08160ff46a442ab8b6a4bb430c861b260a1fe4a2e844f0ba207cc155857885370a6c9029119133e0b741a9825b082b44e41aac04329050d4e14d9205133e0b7413582950536481488c899f0432086c2d6925912fa136216ed205019a021c2e9829500d203bc4b0429b81ea0a5414d85d304be096488c93c1280e0cf440d8a2706550b4e2c18a10853703d414d82d3019a2d3c07b81f302b90b4e033829b04c6174c14a93c106aa4964a03806b054b08b480a871b052a4afa14dc5d3052a49642da861b0c3215e407a825d14020d549d089df0f921362144d429067904ee0778ad6808704ec02194c2827b16d430c857910ea17443f840b38c66546a037c4bf084501ae8ae8326808704f414d80b300d6010c30d8289054a43ec8858c3f29f2073416e806f0956158a152c5d3082a1b5c5834289816601ac021813b0b720a2482a8c3f04b6097410b83528513010c2dc813d0166186414a82a504b6112414490be854b0a54021813b016616d42e9857905a616e414d806b0c3218841308217210e437c86c8c29054a39c2310c2a723e10a6e05980430c32186c09e829505361884885905503b603542cb911129ee35bc1a6c6a70ed50a6e059813b00860d34930806b0b720a6c82a825b042e30fc1a9cd31184e214214dc0430b6a16e41a680b30732186430d82950ba615e41698b5f06a6096c2249053148a073414d4353808604ec059834d0b7249840358261042e437c86c90e110a50d36059806b008604f414a834d06a618862e984150dae26b220ac3990c3638ac50285c0869b02cc0358043069a0d4e87d94f900dd0d3602185b50b7202cc1cc86190c3604f414a85d30af20b4c1a6908b09b6135c2b181cb14890b4e1cc86190c3653e406c91e51012534214dc56309b10a5e7e991471bd5065662783d7189e0f447e28de909063efa059c13b00860a549dd85b500d6186430d813d0166421c14d9373032a30fc5e08409081631c20cac5d3240645fc9d083550af2002c00780130c62277c3378415025502ce09d804300d6186c0598297032a073c1698b5f0ac64f9c21e8c3e85a701ac14d4297816604ec14a93bb008616e4035825d04be461465282d3268e113c930806e832b02cc09d82952776010c2da806b0c32186c09e829716be0d4c2bb8a2d0c4246042b181950392277c27a83a5187e00240058c27085a0f141fc842310c11886021861b0c3204ec0598297052a))) (q (ReplayFast.packedGroup 6 0x1064713c2b118bd106619c90a9083138960349029206620742634419867a317c20c82ad2279106607a8339065a317c58394af16d2501c9818d6514b607b4034805d0e3e154c7b88e25070a0da484184c7083138962a98c5f21d248dc926841898d3023c149423598d2328474982351c7d388e7ee90bd1faa2d5a70bd16d18bd1f6e97693030fb525ee9da853a80b740cc25c805a8e233ed41e98fa68833265420c871127a61dc44bd42a5854a3f2487e4e15887a382e6738fcf07b240026f6d21b131e0fe2409c81302e534ee89b861d1a76457a6f4c217223136b638d91272156277a6c4c5b91afb1c6c74e861c9af343c498e91609a931d843bd82ec8e4f0814112871f138e359452d8aa70e4e1aa4317940e95732ae42a74d3b840a08940268c3d173534562fe8bc29a1f4de448f4517872e1c6c28b4c73a6fe0c0a62ec9b91c6a317411d8e14937717fc65149b9937226ec123824518e5331e5948231159d329672582311d3131961a88304989731946258ca499632e6c1144c7d814a02ac00a4c69a0f631f41188c68991f136426d84951279320e0a391ac98eb3c141e48f0698bf057447f4891a8ba4c1444887be982f34848764ad78bda0e9435b800b117d286650c824b047e385a50ccc5f046631d212bca1904ae397c1258cc684af093412b8c5e94333dbc724824f196126b6641838a93530f44730492f840a089c490c2250e4d22864fc924b1279225655891da90a312449404355883e0e82152cfcf1f9235f20aec15d112a2b5c15285df10a244e445083550c32305c7d489cd240a1654490896086ab2b5c89c885106a9228656b9139054a177c38d889502ba010c59588a10c3227342ca8a05125e4c1435b94b891432b5c89c8851112a010c50c4851854a2b5c4289139114226b44b089a9191e24869828920939b3b7c2e049a992c244e438d861d0bfa24865c489cc91432b5c89c8851112a010c78d89211e2a0f54a4542a595ae010c6879139193a2b5c44a88a11a1e305c90289a91f5230f42ca947f1c5e07cc1524c178c3644642cb8c16935322540218d0f15ae44e44d449cd80862732687c15d1142248442889ad0c320a5495f85ed1c4e1702490cad7227222544904c8f95ae0a5481049278e3e44da450cad722720d544288c8f135a2b5c89c802d00860a5495f89270fe6013c4504c8f95ae214489c88950086522c78d83d51e29214656b80ef112a0a54902885122312b5e56b80f498530bf419c4ad7912a0a842e986c102ba0a54614871b15ae2254614871b0542057414a91372436480a56bc619216a446450f8cc115ad30a644a8e63054125360bb84f292973974662824f1f69224e0e9809520610db627f851511250d761b6889e86170d7408b830a928f252c4a69231128d26961cb9031002a078c08b832a82e7005455681729337343c72d840d1cb9260e0bb92ca9247248c68a8d10926f0ff46c444199336260c4d28419126d26761dc930487ff10341ff84091af122564ce8c29052a22548398aa691eb0ea401d489591ea2254614871f133a0a547d48c3d281618745ec85fd23f20fbc66548f5991e225607a8c290dae177c715871f02ba23d40f98895072e19ac5068f432606501c07b832b29c20324087881091eb30a436b85df1c561c7c0ae8295112a19ac5068f430702501c19582fd221d225661486e3133a057438f8a5b24a51f7e47a8509112915362a687de98530fbc614899d06a9235e5118654889b233446888d9118e113446b4d39881e102c5fc4d31805233d2338c6710b4534564918d149a3f52747c6840b1ac5343668f8d0c9a2717fc7a14d09a896005440e928098e33544721829f1da5313e6a18f0b08163c12614cc8f1852501c2ff815d1e861c0414a921b2402313a614c295133a187438d92bf280e4c0c52d815d243630a44c8915323660e2a614c15d052a36b48809119240526764ce8c711f5230a2660d4eb1769329671e8e9104663c2a638cc71191f03bc89c815d052a344c016809724364fcc05d87e3035e00ea638d2ed133a30a630c82950536293a4cecc2902ba0a544ce4c29985231c40d78295012e186c0ae8ca50c36498401d8c8e994b3ea46474c71852a30a463886191a2609dc6f6838098e3057414a85ad240a0df48ec9119242e53da627c9911b5930c60218d471c720a7c7644c29a5da186c0ae9076826700cc0994c27a8e6309c1ed83d71ef5309e65983d51975300e93586a897472e8c26c4bc1894619725dfc7e327e52dce8188990968343c41df800909960e9a587c3970af24574319940e95af03d4a878cc09593015c68481e2956b1844a8a8a1c94a30d0c7794a27872e05245b9906a94333c7c50c8c98854b0a9444f498b8b2619da20ad06b21bd0a961b9836d1315057614a815d054a10542dc826b04ca0cdc1028225187a502ca5794ed17b2457a4dfd4ed253510564df815d082a0a9250cc3d91e2927364e68e3b07fa38e24e6c043053a3b2c1fe8ec8937f0a940ae91390b6a3ea430d8043052a2efc64e81f709b212fc3768a87296217b24d4cf1b19320f5c78a42a581ea057602182a50b7205740f694af0dcb44e45e1415d82ba0a5415086e504b244642ee874507de010c16e46e5854a16e40338263295e53b4a03861522be1dac170c62f154d0a96034806702ba010c14a82e101da) (q (ReplayFast.packedGroup 6 0xbc68ae8328846b045c8b541ed98be179411a82f108c207b426d84d918be44e405680a7012e16d417985e1055e44f4a8f90331396117c263929b04c2019c07780ed20524c743fc92991306425457b84a10075118607a823505e2097488c80670b6a07b462f86190c36501c97684610ff24c149d383c5097e153c9078467a53e2c7a230c61b0c3216d493e84d9148a3dc2217cd1f08ce10346ad42f198be126489e82af046a03340f682f304fe467c583826b00d2437c93085ff299e44546b2930322aa136c26c8461249a1fe44f884f5094210bc1788d608933317c11a82f303da1264053826304d6081494d80ef01da089452d8e2509b1126607a81ed14b6501c26c855325361264263455385e6098c11a449983da136417990df24c212e4910930509c621da217c4a12612437c21e898919223dba0f6cc5f0bca08d417985b903da09ac2dc871f05e603bc1b3cd3b04c507b607a8c5f046a0bcc7c08b9718be3e040f6871f280e3dc43278498846b317c2f28c5f11ce10bc11a43018aa60d9a11ac235100a0c021fec11703c50c0650c830118be239c15782b10fd208d405782f3181e2e2489c8c8b0696471c59a8f871ef20ff47c64c0f8c36452a50cc3010c361fa411a82f31896452c4ca423598be239c11a842fa27a44542d6423586021fa42d9871f18be239c05782f30bc2186415894eb198210bc7d486ed131e4a6429d87f9089a317411a8c0f143110be179830111ce317c89c85e1056203bc38f8619198253ac3f485b3015e22445c484ed085e0a8a645ce4d085f237c4c4842f1895239e07a8c8b100a0c0462f85e10c32186c64592ed24c22fa488c82f30b66239c6608a4f0ff2263c32d844c99170c0462f92610c3617841798c8b2296198c43b4c8b8602498417988e710ed31a6112823304722b2a60bccc70449106662584190792335a5e1c2a51c75196e32d8c4a91cf16cc9768c5f0bc224cc9828ded11de1bb232dc923048a0b7220ccca51e090c0647383010cb622b462f82af08312cd646187de8833359420c48e79c4e196a456cc5f05e60ac41578d6506c60d9c08b916b009e44e445688051f3922b652d871f0d52436c553465b81ea0c0432d880505e6317c2f0871f1d6e22b44734175802605d467149c78e3e1aa232dd2612436196a473cd652606056c3178364915b2c1c38f82f314b63594981861d0d520da486e88e7060d0c06179881318be0c0405782f305620abc89e924f0f5e237c4749261117210f40838f1a86030c0417988138a9a233a180c301100a317c17988ad070a0acc9308813223240b4982904110ed204e456838518be204c00592c8915b317c4569155249d22b617987af119d090e9ab8242902749841798071009e3e72217c42f1159196e62f85e105e621dc1fb9305020e313a25acf1107aa3c12233cd1f1ef10c0638f82f318be178418080af014e0ac4157913d1d6e1c7c4e3861d02b61ebc2fe94310c9e237c23344998cb62cd4269857524fa131a180c71f05e6317c89b8a5b1aca03d43548301070a486c9644301a6064bb4a0380f518be178450490e921ea2a5483e849f093212d2179cc5f0bca0c04923872303ee0bcc19c8a8d102616d461e8fa9281603e4a3f8a9d8d4e317c05686191ee248dc5228633145a047454dc4a109ad2a3639181f7248e317c05680a7015e42646b28d3b0bfa099403380ed289605ca4dfcd0b224a09241188a9d07923aca19fd12515360ff454e4301951a0c0462f82f3055e0ac46b2833f1916106661e8366867f0bcc62f82b1083202bc4c483ef0602178405680a7117250f402780ef01da2da481494af0c3a136437c903303c62bdc4c1853b05450c0697b8d6518be0bcc15782b1014e02bc20c833f0e3e2a9c30e85fd28620c044c4846709960fbca2188b888cf14fc1d482a2860330a41b142f398be0bcc4cf87c901ea4c0c0648813213235942fd84672a3e0ce415983012591204e12f92f682e73dc4a1681730a79119e17980f50672097c84c8b69045e491c94582f528be057430680dd17863f9c68585831a9207f2179c4670672317c179896b0dfa03d48878c8b26060c02179c0f508ce1064179898906720cf42dc9261295e2da445c42f388ce0ce419e86930e3e03d462f81f328ba09640338069235e0acc88c820f260e0bcc97784d3249a443a233c0f508ce2c1c19c8259070a0cf434981ed102652bc37e8b69280e4c0c8ac48138832446440944678672096488c841903e6517419e84670996204e4b1842d102525ae19c94af0679119e62f833d0d260ce426994af0bf62da4a039303098e119c942907c88cf14d4233951e92830c0c926830489db269c27681d892534d84634481392c62504494875312d51c464c7863a8833317c2f284188aa70a1482d836488330cf462f8813055e02bc20c83390b721a7c60b8265137e4c145c4855289db13b429d45538b7209944df8553187a35941b3897b09ee230c3888bb1913e2ec44a24c1798be02b4053806701de03b4a5787091a11204e409833c8e231c4466242f398be17848d79309037a4c1c60b82f320dd204e19c85b918be10642a981ed295e03d49769303280e45d41f78aa71aca17ec03382b32082204c4d384f711863922180c28306ca0c048144e49887a38ee6c68fef080a3f3a409c1f3037a4c1c40985348833) (ReplayFast.packedGroup 6 0x1c9e6348c168d8b18dc63246418c021902331c71d1e6d09ce02182728cb7081449045f9801e2922233c0430ef1109e021874c8833010c5e943ff88ee22a21d9c027139d0d9e2499288869b366c6d8829f19ed0cfe02188fe86173a9c75284011a450c06a8f910f0b450b7616e82ff97963cd42028d4a85f7036c0f142f3802a08760b8830083db218c47141739eea375c2458f9082bb31d478540c7847236aa038cc5f0bca031c0fb821d21321c242fd83ef00e251fc665407198be031c10e90990bf217ec2fe8d65248e1c8c03880af015a029c0ae8a8d00ce50fc0b9415d818e317c10e8071056202bc84c85fd292e0fbc2fd899f03ee44d40ae82f3115a1ebc3c8415d818e267c0fb821d213217ec89a8c5f0e4601c4158815b0bfa03b405380ad015e525c1f78a5b03da0bf43f989bf0f2101c6063821d03ee1c8c038815d05e60d9a0aec0c70f920324391846705fe056a038c0c7043a42642fc87c9152a01242fe949707de296c0fb872302ba1834733807102b6005c17d82f30f5e2d8c43b42fba80e0374195862f12460cfc3f98fe70b0635240ff421d818e491c62f82fb099e16cc347821d1f5203d437680af131e14f210ecc5f018e0fbc17d868f0b66133c2dc92471e46087404b80af202214f401d898f0dd9087617d85b9018e07dc448921b155a0174353899f0b6644d41f784cd0b4a087447288e111920eb421687ac85f7031c4cf924703ee1c8c62f85e1061603e43df8fa901ea30f4a0580c91af202b417d8a9d23750bee62f80c7061603d415780af03ee1efc6bc85e101f22a540658e17281630f47d483ef133e1c8c2e091510b26281417d836124660bcc4028c5d11be393217dcc5f018e03d405681f701f248dca05811b098e317c06380f5015a07dc07c92370f7e267c92384d70a421b1417d82f3100a317446588c711a223549ec87528617317c06383ef0c32491c0fb815d0c1a0c2c11785b500ce0d3404b80af014e0abc076951f2052187c07e86bd07660894105838d0076161401581ff09421d743b084d70a7a1ec43bd84b309ba116c5a192e116390ece1858c5f0c32031c4cf85b504be0d3405390292a3e45d469985e1248e1c8c1ff86ed157220241d943ff93e6109c92683b3a866279a1a6cc5f22ea031ca2f87c927ea501c97692470e46317ca8f9237148a2a6c3ed430b818e267c1d98c5f0c3207dc2e0859306160d3405680a701da07b417980c70e46057c1f788050832233a1a6c5c1018e267c1d994072466031c1798c5f0bc21c8c8a5866307de201443b430b98be17042c99263018e267c1d983ef03ee0d3404b80ad014e0d2437683ff06162efa1ffc5c10b262dca1a6c5c10b26031c4cf83b3280e26449318f23060d087632d887683db4cfc4d240c78e4e317c2f0834d03da0ffc335821d0e3e031c1f7861d01ea502c2fe90a3065639a46654727869a07b41ff866b043a031c99f93f303da0ffc335871f043a031c30e94071a260caa1a6c1ed018e0d340a2940b27e6501a1a6c3ff03da08741a64553a0620c9a1ffc21d018e07b41a1897e854b0ffc15244b788fa469c7ec4235996e091c727421d83da0e5c62f85e1043a17f425b8234843b08d42a981ed072e317c2f080b3043a0abc89e80a7015a40c48ae80c70e4e0ca22a9c1ed072e317c2f082350aa602ce38f86190165154e62f821d015e08d40f6831517120ac406385e10bca2a9c6b2857505fa50fc3fc8613187a237c4bd85528ff3013c89c8791132a44923c8c8df1171154e89c82a2846b317c10e82af227a07b405380ad206217848ae80c706860ca411a84618c32186c2cb8b0e846b317c0f68397043a029c05690310bc2457406383430652204c07780ed009a08d40f1421d98be17840f68397043a17f423084b78e3e18ccaa84461818e087498280f5096e041c1a188cf15d2313a10ecc5f03da08742a985e108c2457417089c68aa7317c2f0915d072e186430d8633280e547c2cb832889db088c829446188c203d2235c2491f1d1186063921b155a08749308877089b2ba4467421d98be07b42f0915d072e0874226951b0c6e1bb2226c0f5018e486c556926103da087418a911926062a9c6b2863905fa13e4226833fa24a0cfc16e421d8686031e0f68461066e031c27687f90aa6317c05680a72062178494c915d0656516c10f821d187a547c4c7916b08d613d45d387910c75154e62f85e122ba029c0568337072e406c47382650b6a186430d86332a3d13b662f81ed0bc2457406391391712179405380ad015e118419b839709b6154c80d8cab11ce09942da86190c36547c276908a91cf03bc07680671349119ea038a5b28b5031e07a806900ce118412c81ed066e37a462f84d913f2031c15991b125924a7c00987f909320c22063c46101ea09640f6833709b227e462f85e51bd2031c3fc93a7133a119c30bc2fd2a3d031e23080f504be07b419b84d918be179412c89f9154a136c33a926100d2019c6f484992a3e443c0ad86170b461c341d584fb018e255a30bd51f221e168c25c84b1289a32aa2a9c4d913f2087c10e951f0933136469784da88c307b462f85e108c202b40538d332a3e457410f917288c307b407a80691bd2317c230821f2a3e34cc06485e122ba019c2f2940700d643a480c862f08ce2e5c3fc861709b1118662f85e1280e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11046664c49899e1a3c4268c789873113450440d7838a0f1400780d7117e1fc2504cc5d00e220ec2208061196d21361cb820b073a238a41fcd8b090233fa170c3c91891090e41f871f193609a442685e11d6e090c19782e114f9090e64d824304d2233a461c4d322ce131a426c33f193620fc38f8d85072e29f45c2866b268e072c0ed81410d5218bc6cd85e52a3e0c0455884d3094e127c504906706a21fb461c884d12ae230c65083d91e89366e53e871f0cd61aa43178863221e15e446e92be9b0b326c134832f187135e61dc84d28a6b1fc44e080d7078905e60bc8534993720fc64d839714fa2e1433581410c32337e38f87cb1471326e41f85b9065e31742dc88ce98f31bdc64d423f993a08fc128823918f60f2463c4cb38972510a64dca870bd929261e48cde907f140441f484d993605546de483f984e186c30c807118ba09840af883f26d5212e0498a48908b45c46e8916f1bbd1e36426884b0f1a21125cfcf7b173e32ca6b4c08d07f120fe220843d107d224e0ed88929abf02340f14d5b824e065c02b80149a9319442bc4d3b816202a48b94c7794fa0cba464c5ff11910a161428578847f08fc11c825118ed08fe64d823f1d1d34c6122825118cd2d8e2ff91e8865f0cbc5b1405380a6071221dc43b12cd20ae050809f105532c632d8cb09a5f25f47814d23836202e2662d5171989347e90688749a2710a406b915098b738f464f824b1e1526e662d8c5d13724d5267bd0e1276e3c2a671ca050af133169a383bf24ba16741944c8180e202e2607d1890af127ae2cb89ea978700341d246778a9e2ac433b464ba2ba0c92322d40f0fd115a632585690c890cbe197893a9347454400889a294130ff4184442f885e347c7ba49379eae3d441e58f5e8d7f128492242a5854a2f0c35f8a0891cb157c662853c917b2a1c2f345558aaa22f2470c40b126d237636c86d110d11fe62f38725150d1afe2078d84875b074c3fc415d835a06840f140c7818e4fcc0278073005a057438486bf044a0e5c382804b00e226fc39388f1178a2ddc47083ad11ba239418784c7250e2d6a4dfcbcd02bb031c9f9804b00e600b457a80c72272031c03980ed005a32040ae89bf00e20ed467149bf818e4fcc027815d005a32044df88ce82bb33dc03980c70cf24fcc025804f00e200b46408f230fe60ed4353869b170a0c1c0ae8c0f1a1310fc4ac4cfd927a135a67bccf72272031a67bc343018e4fcc03980710b86013c2268f9c99c7234416c4a8b80e22a2c9974cd78c2a44fa669c34907fb044c1fe4cc78e2a17ba662c98f0a9d2d5e2fd85a2896f388c5ab8489096d3296368865b2175324635c8a0496e31c1437c86a886b34b241ac82b2869f0d3c0d0838485b30b644674b1fa0462dc458f84031abd312e5438ca4952b27fc4ad49338baa0fe2063d261018d0b664ac82d91249224638c86a8818f2a5444880c700e633144994a95952a031c03989331922233a54accd3198e2a541968073280e22446254cd3998e38f454a8f3d049a233a54accc71e161eb403980c70ba22a5407b81f3198e352c9ce8f3b1e160ce418683430cf23c9c34f912d1e7e37042458951091e3ce44678787224a0c5477e4cc780e6031c44885d1152a1f243674ad7a1761852456d34115ae22b2662d4a5295627f2652c6530bcd17562ea911c9917322c79749cfa862273a648c10713fa48347a189be991713945424c7589ca11ba634c69f189f4ad42f34bd39fe610146c84a099af6101c7e340c791222f4c0838c4f00e61eb493092ed2606501ca298a0910ee031c625c5bf0b2e336c6258b62818f501c97685c30d361a84a5285bf149e165c66d8959231610d426684cf248a23844db80c711c5319612288ce98bf094c1228e7c989f4984467889117a6041c0398c4f1246092450c4a099e4628240394c4fa8a6259621f842d12c9305e6c084051fc128667e88a191fe1303e7938dc11c7a3cfc77e848b15f12f4e93082dc941343d4504905c97970e3c94786050ee927964f285e6977f104c82287b6976b3e8c77c4ba9a47a0aca5b9c2b70ac92d366ec8efc966b044482e446b88d6393a20bc425084648340e681db082d219643285ea90c70e5c3358a868d331a644314b2d9a963cd42038f3a963f408c6ad498980562622478c43f085a23c258ec99d0bcd2bde58b8b9495d32c945d48b9495af4d04669848720192a7638c8eb695371c643744869872e21a2546cfb11b1a062c7004a4995aa25ea50cc4051b1d279e3c1898903f5273e850854e91f323e4906499f8616349c2028eb484470a0411143dfa1f643ac1ef499d8ae616fa4c8c0251a612626011802719f925fe6e084891e7d23ee47d929e92f72a8c0bc929e92f31bf431d907892433c846dd848b1e2923ee0bc8b4c88c7118c66e48e391c60cbc4bc48e7894a444a29fc4cd0a7d237e0e781b691ab18fc2df48d1a1ca0b3a465c6b9259123268fe91d2915b3f7c2448fda8e2b1b6438a4223844615e2454d15d22e52246038807288cf15fc124846690c71a34543841e90133c246a184051e091fe60e581b68fb7007447d47cb8e3e2ed23d7c0c91c31159614f85648f5b097c7c447918ba22b5a3bcc6191ad11d4e2e78b2c876318e41d8474d89161f2a172c04305c90bb602182ec85d7010c17542e980860ba2173c04305cd) (q (ReplayFast.packedGroup 6 0x43b69c48b3c9197232c37450a98bc642a2765c5e307323b2a7b4c9bf04b246142f184db09b23da433894e90cda117c0a184c7223600540ee802f0a1e35242584f69a30a013c7b494650df2415c50746779db219da870c2ad0dce356c16450c797921bda39dc73b0679351626d84d9029224f44fc90c71a8a0dec82850dd89ae4b0c19e50db819a096403480670fb20cf413f89a4882f1bf43028416a1b315fc559441785660bcc2128417043a2bea82bc5e30dae415a861d4e90cda050c22f916b280e131a81ad03519563d5a85ecaf10dd514dea2f87750cc64a6227cc4f9171a0ac415244f989f205dc29b50b783be1bfc97690e9012e0ac401d912d153542d61528aa3056542a63738a0f1ca94286a32909985ba3ca429188bea0ef50fc16e50679726178c72a8e689fbb041ca4b91e707c53da602784db09b201b425f84b9005e143c2588dab8db236aa765c2cf15aa0a9436a86dd157242da747c4c109b1395636a86dd15722ac49474ceb84ca0d0a286ce550d4e143407a8e5519d63ea4a0588370b7651142f385950b26143ca27916b1d5a39a638e92449cab143407a82af1996206472a8fdb2496481a72ac50d19963ea472a92bd1ed207dc26c84bf0ff1395628680f5055e332c40c85e31caa3ea4a058c3d03ee1c747b490d1248a16747344e559fba0d0a679c819253533ae12d90588a1b14343538ceb208a1432675c50d263214343538ceb0a1a16ec2ca9389193933ae286825b0d4e479c1cc85e30b7651142c982cb0a1e541c15782a493ff33ac76583d507ae33ca286d4830a1a4e22436c33d0bc60e5c8ae88dd1fe114362868ccb10da0354266936c90db3a3c06ad4d101aa03641e0450da9064e24a418b2f20ce09fc43683990d3e332c13282c1058603cc5f289571caa3e6c265888b13e625442868dec90db41dc83382af2906222c9cd93ad26da21b441d80df13fe33a283dcdeb1c060f646265077a712520a833c81919953bae775833ca0b713248f5505790d20cf2826c71d073223442878d5b839a158a607c1a31ab52f865f08c0ea09708ec1188c66a08b20dc2f34c73831e064467f42f3a53e024c1794abb8da21b6451b46a38d3a1a8c2db8e4c952f2aec94f455b92b2156c4ab42c7a55a2a5c1638c729c2f285c132451b8a36385a811d11f059131466288dc4a0431a0c78b853a9c8b20649254d458bc613646a293631c89405667f84051bf1402e82082b29fef3cec6c680df19cd3fc62878e449d27004c45f4c5198a2037c680473b8d3e135c39d8e929fd70abc07a4fdf84360b0c76f4fdd8aaa09921c9c39312b13f6e132833725353f6610282250aea4e2c5224fd79ce2404a33bc8dd0ced3f5618a92ac9f974e247e4cf2f12a115561a1855509b53efe056916b02ee207429b88bb896e25422aac5e3067a136480d915d043e53a46a4845f1ead141645d85050aa93e1e25c8ea09edf4a9c5dc42fb97360c6417d4819a1f6545c40c94c105913d5ea7490ab0c753d1672286d50c7653a483c8bc89e87540415247738ee63922437d46710dd3cde2998e509e533ca489d8f3a9e534e746a384091a953c8e116833704513c6695a90c306793c5e0ea81cd036d3c4610282249e13099419b8a169e0f4e6c71e8f3d049e327a782c8bf05b93bce71f8f45049e3282046c08d15593bae58081312062043c1954ee1872a2ec2765ccd507b63f7a764d083205612c2733ce670a9d2bee0698afa80a301442144ec587d604a48d44eb38836138a752d079077133ae8028fd307b233aa74ec42901a622fa5c6c6f517191f7e00c868486db0db43ef4b6b8de62daa744ce8909c50ee61dc86709d33196ca744e9393f224f4316928929d2178c2cd88dc8e0f255c38389589c7738ec3834e8f899a0d0a738c1a70336078a27cc6d50a1e14dc57684f89cd31b542878ab10c152c060058b009ccf196c3054e6189c639845564e638b26143a730d1c1197119de55c8676812b02548194d7fa57a49ec3cf4c059f9610046bf4bf1980a11fc5f843778b160dda72fca050b79393685586e89c9747b4815863724213926818832a9c8b1ba437e8e449c7717d44924e2783163652712c8710b0615fc7ef4e23945a43e270cd00b1fae11ec7ef4cefa01a3f6c23f9006999f33bc667847b19a9385e4b385151145155645d85548a37143428d88a691833f6c6ca84051fed1416282851b118137b67fd900308fe3f3a4b9ce9f12e537a637d8701157136f6286850512d936c61828915152d36ae32886d1156253a26cdc103156536160128d169a8b1bec38087051571326e558857898f322fc29b82a498c72ab41524c6183463b5262ecf29222e382423f8df098934d147f58fc507a63f7a0f6c39d03d930e60ea81df11292eb60078ada9733255c4ae889f129e2eb449242858ff60a145cc4659894e1962615c05703c60fa4069801497c32f8407180e51855303e6a28f1b01c232625cfc1d50851030604580c097331fec60749a9973226a46304b9987920f5c6314a09a742415a121c10f147108fe11f824304d22824391861d0bfa2e646654b9d899a0f025ccd443198a13344024a09847e309a471cb9f17322e72426c4411a9508fe1308243141230e4267884d048630e403887230c3228242d98c490bc2133c2668a4f0166263c53e80d711c608fc1ce883b00c2) (ReplayFast.packedGroup 6 0x1bf44fe83f526e60a92086c30b021a0be40578f1721d10be608681d111721434185806702262ec49b082f9055e230c1b042f98616143408981d111722ec49b0810d00ce01a412c822f052a0acc141902905f246c41b286fb0ee50be6685887111723f9c0fe875d01f62ec41a280fd05f2501c770833d0d4a1a4c2d4835b0f3a153a2d4c8b9176204741b289370d9e491426784cd136d04360e8850d1a160a54438822f1fce07f43ae80fb061601a40688113021a02bc87491af274e0acc2fb80c9246e46fc93792c901fa23ec1a282f9126e1cb433893e0821b22e40348bb1025601d4655810d068a4d841b280fd067a1bf417c84cf13fa13e68c58936821b0cdc1cb8069025601d465584f90026043433b88ab2591150624a9488861703440e893890fe50a5e0d281990fc503462868259052e0ab43ec82c9009247c40e681d50562479c15a8871045e0744089829501a20de40dc830b066e24540368303002e342c7f381ff0eba1d8c3b487e5172625444cb8475930e122c7de87491d4d0c2e12c891515ea0cf2068c50d04b20a5c15687d90592075416586fd02260e141b480d1066e2454953830681a30a5c2868259055a1f64164804923e2034415891e7056a21c411781d1052a342c7f3898903fe0cf43ae830d15aa1da44cb830b133e28641ce85a904210a5e2868259052e00b415790230fb2245214bc50d04b2479c0e88113052a0acc13e89bf22aa2ccc19b8915060621c4117805d065a342c7f381fd0eba1d8c07d87e517264bbc4a889b30a8213349538475132e0e7414b49b390ea1dc64ab8987126e26cc3b89240972719e423b84cf24be21d449b4b3384b2245419e8af5204a407c167870128b64a9c1844af5974614bc95384d7061227e24dfcbb111712456006936e915b446c26b48719c4a21c4736857b1cd50c2e3b4830b115a1d247dd48c3812e03bc076916b00760ff233bc10b024e19da456c76f0ed21dfc77187491d151e6e18b83510a9d1cee57d842883a3044c3ce81d089f3029c09d41d189f21434027811303a10f763cd83dc8e5b38940fe875d01f60be46a984011e9d19c623f83d51b2610047fa44f98a1a013c036802f137e096408992bd25220f0c1e291e709f21a7c265867089f314340278113257a0f144df82590786479c94892a700da00bc32b84b3052a13e42648671a71214de542895089f308bc9c4888b1e7e37047938e3d1e722bdc4fa4417872a0c0a0bbc1770f3d0d6613f902283a34af493d81d08227143414a86c706b226fc11784f90ce219e434f8d0b1fce389408984cd099e4534331807503fa21b43b1875f0ada187c31187e50e5211b42b48c5d0b6210fc4c3848b1f99044e363850d137e08bc338867909f20d6429b8d0b0d3e389419b8067082e462c7f387090dfa1bd4380829517fe24540fe886d0ec618943f289370ad2420c18384770226230a20bc9bf066e1a7c33c806700d2096411786f50e024e9c0678605084a40d420b82b1014e03bc6a08b8d289613947a244179a1638943638295131207fc3b1875f0fca1ca420b86e706f61cb418191f51d251cb66858e251fce15a443688ad0ada18942d8843f126d105e30484168ce313e41ac850d137e096429b86f5067a35140fb86710fe513e61ac850d137e019c03485370e121c042f18599292e4f5439d929126864e9c396869f099a132c27c472d937e019c2cc873b27aa09647ee833d20ee27e2338c70121b60f8a29bc3590a1a19c4349869f137e096403480670e5a14dc5ce85a3218e453457a92ec8e5b19c428689bf06b201a412c869f0d261cb42d190c703be4bb48748af5812e40d401d472d8ce21a7c1ac90b70a1a26fc12c806700d21a7c34985e31f36395482786f70d721adc39684cb17962a5c507d29905651cb62698d79098242d405780ef01da2bd47df8ac88ce30d6428689bf04b2019c39681f7166639a4a3686e70dc2135c507867125da53a40a1916a96670d6439690670a191cb61ac850d137e019c12c84db09b21cb433890c28e5b0d645c9850d09b2130425c84bf09b626fc03380690bc639548278dab09623b1433bc33d1956516a1acc50d137e08bc33b83590e5a19e434f84cd0e761fcc9c482951a1638947f386c716651cee2cc928e8e5b0d6433b850d137e1cb46f487f307c6490c39d4de98a1a19dc1ac872d0dea26fc12c87f307c6439487089bf0dfa1bd412c93e521b91cb64df8259230a013c7ee90a086b319dc28689bf04b208bc363888b0e5a19e419b869f06b21fcc6858e2527122ffe7f382951667439430f886d8c8607f21acc7090be21c048c2804f0b32525ca32806d25224d0c3048421001a3d5c181837b06b2078c9c481e50e0d1cb6380822f230a1b1c14a84db09b211dc43687f31a160f8c87292430c3e117c0a18fe71c4a446c00a801703fe1cb43b1486d809e4f547ee946505fd19de28689bf04b2178c5ff867729d61a7c26684cf10da431c1cc820b16660e7492b486da30a013c947946500da15d4854800d005e11c445d467797fe1c7428689bf04b2415c33b886c941f1c742f18ff10df637a49d146778e3a46142f1804f28ca42a45078ecb11961b4433b4ecb9ab614425ffc50d137e09642f1888b1ed253ac34f8ecb218e082c5ff83cb17893b2e2f194eb0e32222c8c2804f28ca3b2c85488cb209e))) (q (ReplayFast.packedGroup 6 0x170c54a87769093212448f45558aaa229a677c5ef12db18fc72648a7914e14244b64cd9a2d603c2668c63104851ac6358885282cf24740b34ccfa0620bec1954bcf979e38e42bf8f2c9983353c7204cb58d9a0a82609c21723cd29e6a15889e94db34e453c840914d904c653081309203406c31d4417882e304a0b3c90111ee241c0b388fc9937000c50849138086244a630c0b90066318263fca87193510ee4af843b10ad31ce5388bb898bf41cc32b43c7878e187250ccd95186e093c68c46738ce6104a470c8e11431316e7858d43081a3c3a4b9ca871ccd258e99e8e3c89ff13fc4b9423598b634c411a446b92c6317c23549639e7a38f41268f0a886310c4222896298d31794371830a906720c4289883298bb2b04a758412826300cc098496f8cb608b210ec013043a0a4a27fce9f09fe25ba0f8c1f112ad2226851900a8e2318ec18045079112220c283888e8e07049c38146b199b2233a072c53b0d621c42070cff701ca0382444c51309fe22224dbc13124de26da62cd4eb138d30e670c8cee9823090473e4c058bc63b7a470c8e1180911f6081847d1421302637089e497ff437c58f4bd98ca21b4436c8e98975f01ec03e8eee97273f9467383d320012d362f186dd1d6d0d36021834c93332f645a9497792ee26622a5c1d70a9526a64d48e6e8e2f4a5485e46598d3619620b7c16f0e2d1f6e38e93e48baf160c3ed43b98c0a0ee2162c5d705892736a5289cc882310fc208405b8012016a5a0c0691dd129a61cb8a68966716545a04af58e3e330255acb71156904f6038813c8a9707242a540eb889603aa546ca8d1c712a4624a8f86812b074c0ed8094832326fc0c8818f19f123ee02188fa951b3c541548d46950746a40de416b960205ac9834a398252049c00a436986d22a324dfcdcf1eda06346ac40e581ca038c61b49b78216131a44dd01d1ef9083e0fa820e9127224c19348498a12226a04ec09d10911b362e986cd22fd26ce71f829d1d9d25fe4b08f1a924b3e147ba84051ac123ee7218f210552354208bc307060a045c877435d928a0d7447f45238e3a148c60842c5858a4e82465d53f1abe22fa461d4171f2119be2ba866f281d22be88f90e5059922ae65a8f1a8e070814112870282733afc09c4393924a0e4c4ab48a592ae111442941f183e2214a44ecef1068e3d723fccd3d1fa11dce6678cd08ee330cc0038ce4884b108c21286f51ab516a695b85a911691cbe8438f368e5b077c38487f08d8b073461c467797623ec22aac4ff0a2a229223ac7f1084a18141e2430b86160104362810c86170434185804108ea15543ce85e71116173c39645558ffe0cdc95e9261074a1a9c62c447587320c2c02085e70f3a435a185c041021a0e84267810d0aaa0ac40899261201e1b9c1bd86c7008219e414a888b06164e2433b436d95e63ce2185c88b021a0e94006800b0082178ca7583a124c2155436b86e706f60dfc38c82ad02260a5415a90fb08262ab42bc830b08ea118c353849127363d5c181833706d90be617c848908f637fa396cb3d1f351a8e54883848cef19dc6e08f3f1a963cec71e90510b0606345418f388aab1a8c2aa810c8d47010408691390d461b1626783a08d471b14089810d00821c6437486ff0d7239345c68679052a49841d2888b201e002c00688cb147219dc59786a304360992395c33704ca0b0c8af46c596be043233bce3d1e7e2d34338c97f1e7515562f385d322720aca29cc8270a2a2162286cd7108023eb2020c0410b8604340209261022608bc12d9139074a0e8441b85bb288a403c00584770bce15d42ca85930d8e1274248850d0a72232c38e888b27123cfc71e86851e7114e636f90568a1b5114224904d20c501061a1804124f20432020c50d06b611dc086825922720cf418a821f0aaa14e493d879d254e127424884c90a6a03cc9c48997008114e619e831b062a0d6c29c810c8aab0cf418d8205044a15543fc45a98a0e22ba29cc4911ead146e00d8d828a1b043419e821724f113e627c8021004e345a27ccd9f004633fa23ac8751d9a370479f8e3d0e5e3cd2236c71d21564f921b4cc73175d0d6e1d0810c862f0be47fd84831c010c2e7f78e7b1de2400c3978e0081c332840708d4c85f338147ff847d2005074610c91d28243327c79883d31e79010664f8e3d1e623cec77e8f351a963ce400e80410e55044e843810d8a1a1eb4068c50d018e044c634850d061601a4068887104b208bc0e8811300ba0a54196810d05624bb498182f902420de49d3907d1a1626240ff875d01f60c5c19b86a51b623f9c981907d03e6501c1ad8525099a4a9c60484cf08d90d6e8c58770862f0cf45d18af517fa17dc08d8cfc82430be4185810d05624bb4156850d00d2034412c822f03a2044c1c287f3062e0cdc09086c50f3a3e6a090c679052a21c4685898903fe1d743b48fe7260634dc1b486fd13fa048423b84cf1bb213e2090c6fd13fa1fcca03835b03ee13340908c0886b7146c8c585391de23aec4a882b708e90c5ea03930325da0cf41f1889d17de0da418b92370a9e1f2439242f98616043415894070a1a019c034825903a20be487481b30192405c2d485f70d4a1a4c922835a8bef31fc19e45a9824e40a21add26f29010be6185810d05624c0c156850d00d207440898385025632ac1b480131a6e) (q (ReplayFast.packedGroup 6 0x170a0b7c5e50b86237c36d85e5229a1c642f194eb02de16fc1da888b1952281435b8ce29953082c6548b3c82df0784856837f0bc653ac2f2816f11be0ed4671c37f229a53a428191070b2a143c2699025098d237e1bf872f037e17944ce472f83ae237a36dc72f07411b4e36d86d31446338a397d1390e5d35661cb9283125e08fa669c0712222320e039823e912b12fc44a47d18b5a1f440dc4c79922a4bba63bc263018d2d3664190249427544c162854e932308bc485c0c70a9923de2c18643040103ae4ad890b11ee03ac42149838df21bfc37442bf84de0afa4bcc6e111ad1f0e38d86d10bbe186476c8ce28f3f420c91c91f48d7b182481d8aa305991aee89c8bfc8beb2d3485242ab941a0aaa2f9c25d23cd0b6e31281010f8503ae05f85f505b603aa2ecc28f1359175606380f48a0b031c07c4501821a17ba234cc77089911964c4899083c3031c03483a503c10fb62c1886c83c302144ab81e1010a01c48c5894f03de169403889590be64e020f2c6691bdd0786280869b03ca031c03381e107da1bac39643ed818e01a428081e503c216dc077937d00ce00520f0c1e501de025c0678cd3018e033c03381e501de004c04b86bd0a0201a423289fd089e40cc26588ef0eea01c40f090e92125078628086a1018e019c06780ef0026025c35e8679010a097c23486ff041600ec31d88b707da07842824469818e019c077806903c617544c144658e02512c4bc41e5819e031c28085b7010a019c038930325da079400985d920f211a4265846508ea1bd43808933282235fa234d0790026033c07b81f32606134c0a1846927aa1e7c63c45d9818e140497681e500261dd42ec8577149e1aec1fc4a0b861e28f22ecd2ed0eea22dc2ec8a4e83cb140406385b7010a40a41f880cf01ee079497685a500e21b3c2f585e7180a17c44dac957270225624b0c8370b76272c4da450192c249840388837010a031c12e825f0b7651142f385930b2a27f48c5850116ee3dd4827850f11123e3439ac4031f09163e2e982ad1c9a179a109c0230e6a028a043c58f04250216063825d010e0214a2f8a0b0b6e1c8434792ed0fb201c4543860b1179282e042808700e220dc2f580710566179c10ec6e71cd1021610e80a7014a46dc042869b043a029c4b04085843a021493080a5014e021c5058071067e17bc58990ef12a20d744904a0b935a0e2c589866328021de619f8536843b031c81480ed012e07dc063806700d201c489c86bd043a02bc3bc85e30e3a2c4c7348a0b0daa01d447a83fd140a28dca758f568ef307dc03885e7257a49ec41b81770e42356210ec071294217ba043c0c700e2021c009821d055e5284509421d818e021c97681f72196517c009807124062a7c3bc92c9043a164c6ad92bc843b174c0098a9f2406483c10e4d5b8a1e39a2043c069246e40a404387c8907701c441d4d45884610a40ed88ca915b22b40364ced804607fa648c57919222bf2028d29b00a208b2654c39903d932662f2810c992b013c8f84c399dfe32541278e32986f0ee46d64b6199da001c61b4a79955225523b9c7731f8230e213bcb9b11d5044e07a8277022629e40388b61015e06c42f7863f1a612d860198867062e02ea53cca7901e9247e433891e96131bcc58441ef83de255a089c11301e92c4e0fb946c8f4f16ac411411384ee01c40198b130f4e096c61e940b022646dc4cc85ef014a06c451c8b6b1dd5044e03881128f4f09dc0388317236e1e9c31f81f3014a502c4cc90d114720ea41f48cca962709dc53cc1af056246da3dfca7919523d7c1ec8f5084ef09dc35387bf01e928ee2ca906292c301c4821491780e204323dfc27700e220dc2f580710b3344e408642d38086245a145c1f70f7d09de07a82770b32453405580af03e608bc0388c3d28164c4c07c90d1246e03f4169828b0c7e3c22145c071187a099419e901b23163264145896111fd0b4e8a6817b036a0cfc8c58f3f0ce237041698e3c8b3301c413b80af0bdd09de6ad8d5f066e28ec18b8071242e09dc5898b610c7e16625b0c26516c24a6c6654b61987a0994038821b14e20c1c87b835d23ca3512589c277242e502c61e826500e200d405d8e29246e021c0fb90ef0606351c589929b22be27f45b04b13843629c45894d5f94760c5c6ad8265187a406c19e90f706ba326251dcd5f062e01c451d82649abf357c6ad831707021ae461e94ef010e0994a068f9a9abf0c5c6ad8c3d04ca0e0419e901b29de085c9024d5b80e20c5c2f74c99861a08bc19f8efb193236ec790851b1c6d356626794189a8b01c41e18b61a31635122ccc1f721822d8218bc07107de043205ec59901790be617c831698370f4c79848498a2a2122109c2b7008e084a605c58b042923d604b88f4933b170c4ce94a5163a53ac2874b61987a385a0bcd1ff02f12d36825931e96430754a249524918341a4150478795620f12282c2250dfe075c27a850516fe2d846058c1b061e1e1a411c8c110462c821afc6e11699023e04781d90bb60d7a6a9cdd71eea12047c54993932641aa5a8cb5104d5351e6a388a69a9f016400a4d479d020d726a2cfb319860f4c7d2460b8c161bda6a1c9ad06c134f696e8b829a6342ac54d4cfd8f9e131a653c3cd1be929e653c8cad07aa329a53cc3db07ae3d4a48fca9f1359229e53c88fe8eef) (ReplayFast.packedGroup 6 0x22ce4598f9308fe3de2459d01d08f63dda458c4a1197120a64599469105122b637986fb0e020702437c1b109422bc493f4349812e421c1c68085810a0e5c19e886f0df2073c26780750362158a042c9e110de025c8438349041622b41128205072e00cc4ba87630fca466c45890df08d22dc42678261010a4ac403648b1970634f45b38b7d12a227ec2508b7e90df2f5c04b90870692082c45689c9071a00ac4378b49164e2d142428a2b0ec6100c3f28b391f4629343658b2a90df2784456886f0e221be437f86e9073217bc9c480af171e1be437f86e91dc121be37c88ad0dfe1ba4388839910de22d416989af015e22c245ac3990e221be445686ff0dd221bc02185130a2a22d4057890c90df4c5c289886e939308bc06389c88e2301c44568225040a1bfc382803313c62e04975826523e2013c5a9919b0e212e064f188ad044a081492a908718ee08fa4f1c9e314370894102839710da421c97b823e93c7278c2dc807103ba1c240ef86f9039e1c1401993530fe2348c2b184db09b212542638b5321e1278e2da85b9115a1bfc3828033012e44e4a8f83490c76125489884db21664602456c8ad072e385c19788ad179a35645c08a1b07b2278a70bc8ad018d356645686ff0df20e6443690870d3635642e148ad844a081470b92831c3222b214ec29d243122b670b869b094e4a0c11282050e0a00cc1308133115a136c8a692889c3307841304e17a506385a099c033025a24540f081329c2f4f6c112413381de03b40998f1118ed343e8a68d0e9beb0cdc467497192e201c442c4defa8ca37a60268c7695771f0c55d4b6d922a519426d9011009601240fa8b6c8bd352fc2f485ba9b9f4ff4316910e9b9b03342824afd8e4644da0dbcafd211e06da1b7c95d11fe0dbc4a24035806a4d4a6dec16d1c960d822f4c6a10d1e17a26ddc113068536ce2c086489b63205c4a84dab97ea43ba6c1c4130bcd35fe69a80c09017456c4054d798c4644826afc0f3241a01426adc0d71aaf3a742714d3b99c61ba42f64ce38b9e3b6a657c61b0dda2814a7585c0995326442cb89b8994b00d456c465f8c461f949e686470e1e055432f4bf18b86444411f4b658b0600741258200933b006c127868491bf52dca0191031c610f3e7b0899d1ec60f3c1ed8cae879f267446f83cf18ed26764ce8f6116ca3d541eb840b195e355c0f0912a96cb26745b28f5b1ec244e42008d5696cb2d94555499d9ec23d641e48f5524c20f446574941855e206246fc941195e49847aa899d11be3d8a4a0c99d12823d8a4cec99d1b9a2a2c6578bf104b605547a64bf1951632bc7238f0116ef091c467499d933a32bc545c25d018d26768438f5507ae3d824a0c3db1ec124e6335889091eb1a9c2e048df87aa3d82454c0f320d633ca436c1e100e50f3e4369229079e3d8a436d2611ec207847b183d51ea91dde12c80c6879f3d841e783d51eb22f8c7aa454ba13e0124004854b03461f8a397ca8b27751b6e55c87868da7414449e89408b7b1a6c24f86d30ca907062a78aa1237a070221cc4a725dd0fae69d902506510b1e73b83ac81a30fac21c82c70bca1b6c0b780d128de0fac8a685e508720b1c36d816f01a2178c2de802f1d863cdc20984da8b7b034481c43eba29a179421c82c70db605bc068837f015e46bc1f5930906be4fba21cc0c7058f179436d816f01a2178c16380b101520abc135843911520cbc61344399c8a332a163c16f0bca1b6c068826b058d104e38c8ca515390b1e8a685e5058e222c36d816f01a2178c2098719153a1b4432990bb18ba32a455887ff0241104e2268776858f02bc07a41bba29a136a0b7c16f0bca0dfc8a685e3058e1b8436c86d10872222c36d8c990b7a16eca228a370b26104c46e81d9039e0e541128b7703762fac59e8b5b061e21722dec64d116d10e605781e1203e511a163c2c7015e10ce0f080f4858f1b6c64c82c7016245342f2837f02de10cc7288129087234c42dd44398b6e136a219c16f229a179444585e30a661b5436e84330b2216dc502886921be2dda219c3a10dba1b5444585e3045e169414a86c70b7653a433c861f09a616f42198ab8858f0b1c1bf816f0b6e34c42f194eb0d8e1794117914d11160e9433c88b70c3e16f428785a5052a10ce21c9389086510e627d860903e2253c4ac843912ad16f61cc90ec858f0dfc8a685e511160e942dd859313da511416385bd0a6614ac287820b0e5e126c5f889508b7b17941bf83a5193205bca2289ed0b76164c43693890b2e453444585e3204a0bc42de486d86fe0e648cf850f203d16f664c90df1e150b1e1bf83a5193245342f2888b01520abc8d182c70b7651144f685930b2e0b2c8b98117271222ac77e8e911e160c3c49c42c7855e468c1bf914d0bca222c1d28c990152178c0b7822f052a1b1c33c87190b6e22dca7590ab1a62187c6998533033e06c40d588f508664e242de8219058e1edc00a81151ead16f681e8260886738f479f907110d905be2f28295229a1b1c36d816f015e178c15785c30866222c82c86790e3253ac16587ff1e4e38f459e8783133a153c3b18f3b0d361adc3f28f3f1b7a15a20b7c5e506fe05bc2998f37203e4094094812711be0784762800f1b6616f484e8d3091bf05bc1bf85330db617948a688df0f2e433464c888b00e651dc46748df8bca)))) (q (q (ReplayFast.packedGroup 6 0xc9c09e834783aa07340dc432781c60aee27f807883b301c402986190c3615dc9e183f900be109c89c83a524b6002415d405fa10e0d1c152405381c616e42da86190c3617847b8805f03924f0c1fc805303b200241d28427092a13644e585a32236545c11f833d072e18cc4fc41d9878628e421391390922496c67e84d880a7186430d87510e5a1fc402984b90776288c0ea81cd14722f7a02fc0e30b72136c30d80711ee2186402f913922c611b202fc61b1ee2178430c80e30b7216d4117805f064e11b20b0c1d90f9e136202fc5e10c32186c24883a50012017c37d87050db605842318b9f09e905862f086190bca01c44aa83f900f2108c43a405f874a005c93084910946178430c85e5052a186c038863103b225541fc807916c2038443a903b25920a4c1b5843d1062220c446888f10be2eac0b1805f0e1e207c0b084e1175e1004081948d1ce911b6845803b1a72082a193c6190af2186c84384d9139607641fc82a4857701c42da80e30b72186430d82bb017244e404b80710af2136c1a88a3900750aee07185b905760c9c0df84199472136a193c0e30b72136c15d85b50af24f0c19389cb08be106467e44279d1a422a193c0e30b72136215dc5b50af2038c2dc82bb064e109c22f84d8884f038c2dc84d90b6a15e430c861b139633f40ec8419878617b41f3c619209e0fe43964327857616d407185b90c32186c26889cb0c620e0215dc5b50c3607242f682399a9234ea0e4c0e30b72136a071c5b90b6a186430d8563230207240e581cd039e038c26b8dad04720aec94b91810c36158c0e481cb039a073c2dc80e309ae08e415d80710172038c1d082a4857716d430c861b00e217847b88285157229144c782b90fe243c4a7c800f252a4b2215ccaa3141d08e630c861b0ac6073c07185b90b6a135c6d681c923020aec30c84d71b5a0e2a071c61b0ac6073c8c085b50c3208bc03884770472038c1938a2d14460ae436385e507ce0d4420c80e1108e010c7a08d4d1e8e32843ef8e3e8833498415242b98c32186c2b181cf2302072407183270c6641cc15682b8864f16d430d8f71224e0e2a071c23900f246042da861b00e2038c7b88579224e229c05c85d10a19038e11c80790992186c2b181cf039246042da861900e2288c3fd846d17623c7419391391ae2038c42943278b6a422c7d0909f07920f147d342398b72186c2b181cf04721bec1938419039246042138f71212a16a2213d1810b72186c2b181cf04721bec1938419039217b42e884f70b51106655d87da864f08e437d861b0ac6073c0e491810b7216d430c83270716177c89385170c66402486f84190bb2247c00583a52115106603891810172186c2b181cd0b72274c67b88470086316a1f3c4c90c36158c0e486190ba215e484a8d5a86a344e43c0908a864f186c2b181cf0392460430c85e505773dc4156863305731eac1c242398c36158c0e786190a9e16d44c794b1230216a20ecc98f03b24252109c5b50af2449c53c4151a0d635bc9a3407980e23cec0218213245201e40a8913901c2210a0a8cfcf00f201c479d82130d4e53c475d82392452339c02181511cf62a042c2875d0ec61dbc3f282b920e617b413885d11de24dec7f742b984261a9c5fc86190c361b1c55d91272006187c5168ded0c91054602180710b6a20d203cc0711e76084c35394f11d7608e49148ce717f2186430d860d0bc20c9c65785c102be1aac2c38fe500f20f347e740799d76339c01f8f3b00862fdc5fd908722722abc51a8e0109f236340708e7b20063fec9248427083205440a685830c46040c3ae82b90576290c3f080790b961d5a193c61900e23cec10986a729e23aec11c922900862fe430d860d1ee2288c73d90030b0607f43b0877b064e44e445a432780e23cec10986a729e23aec11c86190c362fe47b88a23200639ec2c1804303fa1d743d886331eba28b47fd85b50bc248a4673803f1f9e37b41f383cd25561f3c7f284dd01ad084e1098f3b008601c419380c7106a339a193cbf9121a1bb42da8ce2842725345fc890d0dda186c5438f8d0c3201c42f289af06a205ec8c086770af2263c31982130c960c9c83590250fda1c0c26942139e76010c15882ad1cf63634778824500f6084c0709261054a46141fc46778b2e16cc4ba435186a219da4d7c619241e2bd42da844c92eb16d45284351870a483c1a885970c9525367c689478c320cbca5790de921b3cec7c6890d22ba178419f490d8d1e437a1f3c7b11f9e00ac5fc86190c362a1c3768579131e28b47fd8ded25764aac03b83e712663fba45ac0e105d908e611c823b1f1a48a467344638aea425404884629167129c9908075229a292a44ec1db064e30ba3c0c3470171168e8198cfc868f12841a3914d230217ba1a3c033016e461404484a116a60d2463081db2622068c0d78197094e129444e8b8d01062b2443a83470c7e168c44084cb0b76332a2d1c4a7094234c42a043478942129c5c68b6b03b61c6c3c086e91a760d1c2a094b5138e0c642d14347a34612842538b8d0e36090c24a84771102132c19e90df068e3daa44ec033016e0224250849516a625341a48c6103b64c440d785ef0fd621d44598dbd1c9613fc4a3889d1f6122ce1a48c610bde4afc9a185410e3e1b0e43185ec868f3b5c36183471e95226e459889b1f31) (q (ReplayFast.packedGroup 6 0x21637c80e280ef01dc029926104ca09ac1d280090e3618740ad8b4f0ca2457c18a885080ef021c29380770bca02142fe833f023b526416e40e580a61872071c7090c39035ea7584d8812b4614132408780ee179419f8f28810b014c53340839a2a187203bc5e500ee1c4403880b90a6644e474640778bca014c03b85fd067e1b9203bc0710bca02e438d853306a2206c029c07100a601dc04180850bca4cb2042c08300ee014c5af80710b7216d430c861b010a17847b882af010e01c494a886f264a186404b8b5f0076186c31980950df61b6c1b18bb128ca32fa04ac071264a4a5424f886f0c32025c5af803b0c3618cc31886ed01ca2ec44c784c928ca035c65f4087812e4c94437803b0c66123c0d5819f0a5e3afc058808728760472043c01500ae168c26c408580a6020c03b809716be01c4437803b264a16e42da86190c3638b405c8ce30bda06ac0cf852f0ba6462444a908d1daa00b404a408380ee025c0298b5f00e221bc01d93250b7216d430c861b010a136c26b85611b5a020c0438e2d017202dc2f684bf0cea067c01685d32312437c19e836f1ab9021e2da8077012e014c5af807110de00ec30c85b909ae36b426d8561010a4c9430d85e11ee2272c31988e5033e0b1c058811d18562912041c00f1466020c261853d1d7e38b2042c077012e014c5af807110de00ec30c861b145a3dc47168a6109762ef2041c00b011205da03bc0530b7201c403b8083072e08941028085067a0982042c91520dd020e0298077094216e430c861b010618cc0878f711c5a263420b40838b72186430d805300ee12845af85b500e2020c7b8857904e2449c7168085010e135c25f8c79012b0dbc65f408783660e22042d03f1a6e41d2041c5b900a601dc25084d70c32186c2dc805300ee12844bc85b51b5a023c29e85b50b72014c03b86190c3628b43368dad27de02142b08631010615dc5af819b20e60acc0438a45127a02542248878812b0acc2bb816b0525021e9a183e9018240ec14940858c3618642da85b900a601dc0418a2d0dce06cc250853d0a3e0e12041c577094225e4581808303662d2c37389350709020e2bb808319c617b455c8d5b0a46134203bc5b50c32186c03b8087012a038c5118633010a0cfc041c2b30572020c047c66d230d021604380850bca0cfa042c05316be16e430d80770c3202540718577010e01c42da8085045e41cc159808f050a0584149800b001e022c3f883c3035a461411f81a1039106b6914833d093206861078bb1197d058649189e70ec21dec3068160811f038c839805316be08bc30d86190b6a01dc04280951246279c3b0877b0aee021c2dc860d011e058615a82e6811f0acc0b0808e81c7186c07140958c360254071cf71067e021a04ac5b900a62d7c2bb80951606038c0b0d15d10f5038e03b809500a61b9c0d083570dd9025602986e70c3201dc30d8633145a16e45a580710b6a2d7c07181610cda02549a1811d03b200e461581ad0ac2269a0ecd3432452516c43c4095945a291449e8095007248a443c41618b6a24d42dc838509ae2ff426c40e3969618cc071408780ee014c5af85b90b6a186430d82dd0ba22c0c2bc8633010e2d2c071c6e7126a038c6ad83850a4a45f209ec4d70a421362071c633144628b433689df230e52e44f981c30016004c0699343185605742b080e4810f186c03b861900e216d40298b5f05ba17442bc86331606021472c80871546450c04140878566210c47e84411155021614a804319c60b742e885790bda2ae431986e70542020e425897b2082085c6af407780a62d7c01d820b0b7208bc03880772452017e11283950732102c43f8adf167a28bc94f803f00bd01de1cb90df29bd017e5b98b1880a7014c009800f0016038c2dc85b50c32186c03883a500be17947b891d30392021443a808301a61cec3f883c524e2024c33682b30c6201dc1cb81cf0dfe0e141818e83225e18ea03bc00f078a01c43198076810b186c30c85b50b72038c029800f00be004c00591d303923dc41d28079010e082c56f8a6d081e021401d40878c66002c1d2807109b201de8c289f9067a08fa02fc05300160e94009800f00ee038c2dc85b50c32186c09e807900be15e413888af07e243c42e885c5045e2edc02181611f7a3b940438ea7039353c4116815109b10586021822f08063bb47f083cd010e338412e8eb480bf04f42da8ce300a6002c1d2800f00ee038c2dc86190c3608bc839805f21e20584112820b24b22b7c59e8bc5163200ac021827882c341cc0388dad145a134474483510549017e009800f0016020c02f873a827b01c42da8ce300a6002c1d28013001e038c30c8875027a020c39d907300bf1464536820a80a7038c2da86190c3601c4029805f19c607240ec857720e608e40b083f9042621d41f387f10ea21f3c36242138aee0fe403880b900f2084c0218b2c8427212444c41618c3616d40ec85770392038c2dc861902c107660e4807100be014c05c85b519c6038c2bc8271224e174409e8079187e255410988990f9a12541c38368827b04f40ef842680bf038c2dc84db00e216d402981d90af2174402f80e30b6a014c67181d9064e3a3437691270b72195c8cb44278dda01c42da85790ba2186c09e887503aa073444a8750864f16d467185790ba2452489380e32272) (ReplayFast.packedGroup 6 0x105c00988bf0f3e1b9c93d80530d551e5e17a803b04160d262058b3c85eb00941a482f514a61d6c105840f080a2d149638b388eb7014c50d42f593920bd402988ce85eb0d241188399271108c60f090ac804b082c012875b081e4dcc60a40258eb6082c1ca8025081e30543738382804b08945a38aeb04621d6c1028395004a307c467826305ea32641c242f5812e0bd46784025844a082c5a38aeb04e61d943a18231157e1d6c012820503ba0e540e783990916233c131838719322c8c1c282b702f630742b2475b94fe1d5e1a4803a8e5b01c4641472b89720712322c5970c891c4688785ff0cde26ea37fd10f15411b9625c8bd48d8b078403646b18d4e1b9403b86c5093a1ac2372c0770d8a1274a1e46c58e32260c677810d0616498408946b180ee132c64c863f251e22e2355cb2f20a61ac233bc03f0f79192e25c864a8147037c051464b891e31d400995368c9312cc3138eaa8c6318c40c7818d1ae518c67138fb48c2f189486243918722203c9c1418b831e062c6cb45f9a90652ac64e45d983162caa193d07b28c641ec1ed832685c30b841eb8ca685c30b846264285850a367c00d8c668b9714cc29594008b8b152c8f8405b801e016a09dc349027516d66e691348a970d242a542778e0a09da2d4c34918c1169e1a485f88b470d244104559866e031a232c39b08c914d61418ac68a5f0ac42ac428380e20a0a292caa51e31147e395826a85f70e5c17d450da0f214d227bc9a30fd11046021841089c300cc607449987323f7a231cfdb04d5057e072815e88934a6c7ec408f8aea023a213cc1306790fc635c853306fa1e5a1f4c07105060aca060c0c1051d0f9e2fe807110e90c4698a82688587044c19c4135826a0c42141cae7058607dc14182af21950f2625f80d486c7293c88442c3850648f41618ae7019a174c157827f21224c0c2ea81e12052467c06b83171122136c26c94110d7a4932141d23d240a0a0c07a42f3a98e09aa141cae7055a0bcc90282c30ba607840639261125201a4033810d06c62dac4488283253e256c3d3895885072dac35c828306ca439c374801523621c7494d8eac871340642bc821f060d06460c889bf1ac6062c6ed42f385e61774902838925160ee619f82dc8713481407a42f3a40a03d41c485d30dba1b5443486e7240a078494580c700d2019c086836306be196c1f182f305b90e2690292ed071248142e983c90a5a127408680d70a1e0ee490293fd01ea0d8c063806722bd035e3e780d68793174c1e487cf29d6135a1e4c3890dba1b5490285d30a1e0e841e4945f01ea36a44b9836287930e241d0810d240a136c1dcc43306bd0e262e9828f00261b9c76e86cc870f174c156884f14110b0e2e985e7070e07842e986d9071215e46a48ac1077208143ad82c3262a4814a2f84da87730e1c2e983891a92444c0f0836315cd0e2636c86d1070e078432d8ae724c20d8a1c3cfeb15cd0d8e0868c7686af1a9c4324351955e04321a7c867202d0c9e62983d5188d0b9e2ba8acc850b00740138c4c84f337841ea8de683b3076473e857d1cc907662bf85851fa1072638e850f0ac506ae7618268833f067c0e441a18bde29c45308a590171067e0cf81d9034244e40d58e05047703d4445420f899e170a0cfc1d9074a002c89c8d05074206ac5618b5f099e383c2dd93fd0b264af48278523117e067a0ecc1d924c231520d5cdc7041e08bc0d58c55047609541288daf1c22377c11cc59711e9083e1078d05227207266f981c91c09084e0298264841f083c0d58c551b8e037c41d420f8356315402981d99c220f6c70241aba4c237cc038839b03b237dc02781ab28ca34120eccdf303420f2c70841c987ae0f5462a81a11c2106b611780c68343369c06392611be638140d0931d079237da0d0d2611be6371c12e8daf04e61d743b4876f008608bc56191e700a606b468292051b6e0adc3a4877f1bee37f49ea85950ba206820d6d2611be606ae2058e0483433e542f3419f880e37f20bbc5fd1301058615088fe81c751142dd8e63257902160b0804301c64984029808508ee01c4250849f010e05dc33c84cf295a17ec2fe833f16d2547c43a8fe71a16187c27c926882ef058419f80e300e2014c52d848f02c2297430e872309b2446c0368017067a09644fc8ba309820c340428087093e1284021926100ee11dc117817720aa0acc8bd834f03c6508420e86a302f621c449188e1190a1d743b4895b0b4e2294491899f0342326c10a417782c2010c07182ad055e1c8c38f86f524c209640298a5b1aca01dc23b822f00e21284247849f09b224548c2833d0966446c0a48015061a516c00b819f02ee21d481087ea82ef06840bb8f9f1f5610146b641a1a02a37aa0cfc2ad0bc2222454b83b90c2d05de43881771a2e36446c58d7b15ee07fa0bbc87102ee39fc7328ae91cf105de0ff8ab30eba000c08187691d72302c7fe416181c6498412c8053010a296c03b847700e2020c3f98bcf0d4a1c8c64a804f091e0cf40369465230a3a3ca2d816102ee0ab442984411a963c6c6e08e3d1b363ce20bbc071056641548bd834f03c6508420e82dc82c349843f992bf24fa479c90188ff10a6110461f40e380a6296c6b280e3093a332c247849f04ca1684079951f09962402071c49d00a60cfca414087a8ca48d4024804b1c41))) (q (ReplayFast.packedGroup 6 0x946a24787804a1e1a305c0250c1521460128b508f3700943cd484f804a31fa425c02519a1212601288d6908f0094667483d804a475241dc025180920d601288ca9063009472f44e1804a1382415c0251c4520860128fd6903f0094738481d804a337a121c025048520460128e20901f0094658480d804a22f2405c02512650ff601283fc82bb00940ae47fb804a273a3f6c02518951f8e0128cc68167009405947e1804a36b23efc025209d1a6601286988fb7009455c47cf804a27323e6c02515911f160128e288f7b009449542d5804a0b5228cc0250a311e9e01291668d5f00943574797804a35da3c5c02517351d6e01289988cff009433f4057804a015a3abc02515611d2e0128aaa8e5f00945504727804a2a1a103c025040d143e012850e8e2b0094440470f804a297a384c02513791c16012880c8df3009461046f7804a28da376c02514651b060128a2c8d570094511469d804a2872348c025142d1a2601290d08cbf00945024633804a18ca309c0251039176601288108b7300943f1456f804a1a422b2c0250ded154601290ae8a9f009434444af804a1bb2256c0250add12a60128550892f00942a741e3804a078a1ccc02523050e5e012871b0d6e28121cac991119d07a6931865480c7234c4b488a310ae257c38981e900c50e460ed946a822f045c740438da9f623421c3c0250e2904fe09f878b0f8a1d2c8b483d3229d0dde0fa899486c32a642d84359804a293a1a4c13b018d0d0612d823883a3002c00981d0847b002c11e42f58afe0dda16fc0251f0216e438f85ff0d52288ca8f821b04c509f60128f9a84f35194159423d80260d620e8c1d123d108de265899281872ec406188a6846308bc0638612844b0c34841420b821e12b20efc5fd241a344a0eec23f0ffd075e0ee8c4524c237840eb8de50812378a0ebc1dd188a49846f081df03ae00940ee8c4503c2021a0efc1dd188a498413c8de283bb077489c8cfb074212746f2840d1bc507766f083d71bc5075e67d840b1bc5030601280c0839f188c2418a5482cb01cca4141358a06185204ec82b013a2262061c27d06c2075440540979e7a3c2c5aa8f3e80c31a040cf405f80c220f201dc7630fca35e2012c02503be073c02f8097007644e407b4097804a1be40e792a0807700ec1cc8709012e1be4072932700be009411282050946030c185826281871c2404b86f901ca0094112820503ba1c1406182610d4e28ec2dd40c3a4c2009204bc3990076025c3ff80c3044a0814397805f004a0e540e781d70bca0e9400592c9093a3b9c1c240c3a272009204bc0c71f51017e1d080248077272401d867901862d240128ad9194a002c02f86e31781017e3608a5301862d2404b8025072a073c0eb839909524b2402f403b80762ca40618b49026a1a744ad4135844a00ec59480c316920094102926b0d3e099447640c39596025c5498027004a08942c180c3168e08dc83f87630fca04d45a19287164e18940b286470912125c5a241658cf2009409a8b4309220894061803b165208141cb83412226099209ac2251596030c5a38237012e2a4c013907f0eca1d0c3ae87b1004a188c24186851ca6419436384dd0a1605ec16f8b4481872b2c04b8a930b06009c01d8b29044a16944e492f9192628543ae87630ed21ec43f280c3164e4a1c5a186230206120c3428d7908ae1c3c32f813513b5030e56580971526272464987630fca1d943a1875d0f6203ec3b4822500762ca497c8a15007e16942c1802713de0404312924104162d0c24186852576394c81b90651af21c3c0b2865f03ce0e4406187488417089401d8b2925f2285401f8acb012e2a4c4e48c930eba00942c18027072a0e6424883a914a61b045218b39253e1ef45854097a10e009201dd2c100762d24012832d210e2a4c33c822515961c9c2c18c930eba1d8c07d87e51af22d0c9439533164d00ee01d92cd168d00ee012803b095e16941968b4916e22d5201dc5a5065a009437c87050076300c04b8b55169100ee01d8a92812f49ac012403b82aa2852012c02504160bd4118402585ea025c01d8283004a00ec112820503ba0e5438481cf07320e1c50f91852591009601282250b4a08141328bcc8077082c01d838d08162b7a01dc03b072e0cf411280250b16082c139875f0e5200ec11e857d0cf216c43068047821a0cfa01dc349004a089411e85a5040a098c01d8b0d14ae2b3c08382b7008d0d261968096808f15940238b6e812f00942d28225040a31dc01dc0250b4a0894102839904d208fc85687fe804b082c1ca8399004a025c01d82f514fe10145f3929f056500ee17a803b041608c61a48a52807700ec17a8097004a082c1ca839905664a7c43f403b85ea08c41cc803b0eb64e2204bc5d9012e1e5c355875704611e5e3ab8a52812f082c04b840b04622cf4355c225040a0e6435545d9872a1c241128205143e0e645a38b2300864b9a17ac0970ead017e44c85d9152500963cb82f5004a089410283990076025c118805f0d571cbc029932680bf00ec04b82310416101411283970732017c35587a710ba0c3c95992c716e91e9e04b823104160894102870903be08fc02981071e5621fc2148aac80bf082c2058225040a043402980c70bea017a355c03b0416102c43f8b5b0076025c1188225040a1c240ef86f9072e) (q (ReplayFast.packedGroup 6 0x338c0afc71f22721784a75815f0d522e5c2d980b30e5a22748e4864482bf44e438f86a7010601c489c94ad176617ec0af808719964d0c1e193f510224a520afc71f02b6187c5d98b89295a17ec15891390cf2010c151815f07ce09cc16990031cf6400401583cb24d23f947b28dec85a72f6c2018ff3172239ca139c0431f9e3f4c7328fd10d9609241f6415fa95a01c42669181288648d466540a38d5615e2040c0a302be0204101c5950419056634f8b148267124c37240a3814624a41018133146202040ac815f17e61a7c24984b909ad057e0af8bc682b3057c5e382d30102013c57093f3116609640ac8b3f15fe0fcc58b827282672de451882d3005a3004101815f01022f1c570804f026605646d0875d0f620fcc5f9849309721b941c7811502321be4036413385a6031c04084a723e204cc052813a84070204101926b1749080e16991391441051e08880332262065c0d18c7d246e051c0f141ed83da140c10141eda57a07b2101c88d0da2153a0f6c5030b7607b42bc415f82be2fcc1018ba50796300404084931481057e169913902be2e92106c82d0d36082e02985ba82bf101423c8481041608343d9879902bd082e0ac82d301022d741058bfa880b02042a28547080a54ac22a845301fa187c1e583cd0866281c32c8a3e8867056421c808082bf0f2c0af82d301021ed4600869b25c6078454784a7115510161e68a3107961ecc3cc815f01022bfc9718c0087e71204a9542d394de028c04082d30dc210145ee927b0ba201c41f98c0107b20f2c5188bc7230a4f5402789f30db61cbc2af932287e71b8424f861b0c321a6c42442d381460e6c16940a381022abc5d240198086006405143b78dc242c216bc2a918310836313810914c5080e557808083db173c2a7415f8a92151c1db415789421b04415849b0976139c24b408182be055c0408a6f17ba10145d2415f8102055c5378bdd080e2d7c5fd415782ae020460385470a861744537815f174a424c94b92610f220e841d2871b146201dc5708009001621e445f8aad1802149c2fe824f0a321f6c9f888f282bf17440af8c01041a103c5fd86dd0dce2e2c0f6847f04062fcc53884e50d8217f41f941ed87962f1c0f6876313b22b82106c40f17f641cc570820307962f1c59f81ed0ec62af2101c48b08fe05641068bf283db1e84a9887a482bf17442f685d1081e2fec36a82d70bd5055e6038157052a0e841d28477002e2b842c182030eba1ec4a98849117e5055e59f82950102301c0f6815f14de2e945bc840517ba1e8c600843317e654c43dd876702ae2b82219c081086617445d282d325e2192c8c28bc70f6b0f3451847a383da02045378ba5180e10145ee815f16f20f2c5e382d30f461e963258bf28f470a5431184fd15c11e0e2f386638d1e1a84393434b8b9e0d6441b415f8102057c169ca6f17f6103c5d2415f821a178459f81ed0102301c5378ba5080a2f740af84e909ca2fcca9887bb0ece0b4c60082d780a621e2169cabd15c1057e03885450a862a8c1f983f921f617f400580130e762eec0af872313ae220c04282d683db0e745d241578b0609146764081967e07b414a81571246150c169913916362b845d287830eba1ed40408bdd0ba22e2494c90fb262e0ac429185e685a707b414a81571246150c58d8ae105a630040f08a31048e00740fd875d0f6a02045ee8b8921f60a2c0568ed085a707b457082b11716248c58d80af052a150c124893f0eba1ed40408bdd25320d2c4ab8663176107b60ab854303da17bc3d19299167e198c16947a3a2722f745d28c070f46121423f848b17f62fcc85981588f47248c58d80810f461e843d28767180e54c45f9840317f614bc8598b8b02b200a43ee8ae083db055c4918b3f0bde07b45c490fb264d07b602180b90a8a150c6874157967e0cfc4748723167e44e45d28923163601c460382b10bc22b845c5802b0fba1d743da808117ba2e2404492990bfa43eca7292d901ca21e48b1815703d923a62a1895685af23a416b89309247248c59f492987b23002491c2af067d247e021824703fd246e0df9025220e33f248cc32f0ed61132487c71921f60a048f3905f1d6d24364ac919312ad02b611781e100e244e405380ad021a09843a9890d00e2165c2dd810d1a66140c1ac490d80e2165c2dd86790ea644e4086828303c20a54679869b06b204d43ce861f0d8e25644d483ed087e3fa2480c8350549015e02b83c091eb297407248eda38a136a46fc0cd042e2804998870111bd2396141913e91bf019c03489a491af1e2c3cb40f18e1e00bc01980f080c7018c4ad438d84360e32468c29f0efd232e64b8e351e2600742c1868504023c343b190830fca2ed2442c91b1232221448742a7854e01b245ec94f12b224ec9f68952846708cca4f436386c63432119c8bd0466093475e48bd982238721b1c3630466093469543639a3609046834025804a0d8a161c02505851bfe01286fe915b009445648b5804a4e620bbc02502ed22be0128d7e915700945b645e9804a17a244ac0251b75072601281c8911b009455d4881804a30da043c025010d038e01280e2852f009414b41c1804a070243fc02514251b6e01286da90f7009446f45bd804a16f23e1c0250f8521e60128cae90df00945a64113804a044a432c0251f29217e0128c9090bb) (ReplayFast.packedGroup 6 0x2ac530871b1d523dcc3bc4273804a01dc1d485e50107014c38d8082811b034419f808c848719c40978f3d1e7e38f46e090830af6009c16d8efc811b1c64349872701a217ac0468693011602ac8a6815f037e1f7c0e3c3f30bfa05ae43a8b2c811b1a4c06880ab229a07c428788ff0be2214c04f808d02be17f42188d4a811b222c383408b804a02ac0459087193202341be81a503321b7c36b81e301d605ac0de828882d7078c0758c99066e05ac13286af067e47943e6922c82d7014c899856e811b421c64c808b004a02340e38719066e05ac393824304ca014c2f54243804a421c0558c9904be325419f87f2838f02ac8438025011a32640de8265192a453448a833d0a824bba0dec053208503ae02591f0811b00940459087011a096c12c80ab1932406c19e93910632087c366881f0b520a845c6851701d50236012908701563264045833702d602320cec88b0e8a23fa0b5cb6b0cd214cc0d3819b25621c52046c7191d52453439385eb04e601dca7692b109a64a6c116915f0aea143c48d408ba10e02ac64c81db004a16a404680530e36187419f85fd011502360ed8c99015616a40e6816b011a20d406c852b264e3ca20b5c0ab03b632642d483b88117023416e4025836a0344012819d02d606f41be81af034a066436f86d70fbe090c04581e30986071c56d8a1f064622ba0e3c2e3059a203c234408b837a0df40b580250dbe090c0d7819d01a2076c045891905c5022e0458ada837b05ac0ce80d1004a02ac0e381bd03b616a40ed82a1203e18842e9808b27421b7456d82c123fe043c20b8b850899071e0cb816d118106f601280d1015606f401981a30f021c3a0dec19d004a05ac31081bd0396069c5b5832f089a2e1444890cd238906f68a681bd0952078c98386d50dba143c26192b1055613520b5c0d1004a02ac2e681c7171a348c0d382a1058a05ac900940d20a617aa0e3c5cd0dfa1bd4380819d01a200941be81af034a06cc13b84a9102a071c171844d1122197c3e741c7808643ac0e34277804a06640d281af0dfa1bd4380819d01a2076c16282bf05c60ca4197419d804a067438086f50dfa0a7c0d2819904ee076c15f81db0e02031c19c832b021e3e24021881529050afe3db880e84ef00940cc81a503c60ce418c80d1057e09dc1ab42bf86860ce41188df4853f067437a804301a200940558b8d1d52348c25582a115460b720cec0d1004a0ce41a1866b0e3247143ef850f0d72090c0ce851702be407c2768cb4833b0d0c01283390cd61f7c055914d033a068c4458744833b0d0c19c866b0a1e1c6439387df01a200940558273243a0a82012c19d004a1b7c36b865f0b7e067401286d70bbe21e213bc6191079067601286df0339081e160867e833b233c0ce8207061a06d4021802506fa03440bd823104ee48ac219834d0dce031c8078ef30912185c2a68315187109de103823104ee0c6c4c842778fbe00920cec0250352067415f88cf04ee1e2c38086fd292a2efc4c84277919e4534055802506fa06a415f819d0dae16b43ef880f04ee43ec43a846a840f009410386fd053e06a40ce88d7057f08c4467429f81a2009437382070dfa06d4021837d0d8e05ec14f82bf0e161e5c915900f002210cc660834d060615ec24482db0fed0afe0da80430d8e08c419c80c7065e232c78984891b710a7e021817b1b8a38fc7a38d4d15e60a7c7a08ecf20a248ac19c84691e1d081e0da802506fa0344055914d040e1b5c3ef833b046242fc46c883911b6233415f88c6867724bc2cf822b175a4742103c6d70fbe177ca75833b119e470c2a641b581a223fa012c0d111fe0344012832d089a0cbc38c866b1272218c0da81bf0daa12bc2f541b5889a0cbc38c886301a206160af85ea8137010c6974025836a13ec5b58b8d05320614021820706863c0c4be85ad240a1ae404d82cf004a0e52103cb6b01a21c640af87270bd506d60c28043036a14cc7878f1d068626cc1f885ac836b03440558a61018e0ea40da8fc9075214ac36e940108e6081c53883ed06db057c1a141b5875214da0c2c0d1037e3c5c15088fb0a661b5436e85d320c206141d1800900162b9c90185ff236906160218a8d030a122c4a8412f9c7a37041b68f3e81ef184454d40ab81564c0ca70812f03e602ac07b80c9019e06d429583f501a20ee20dac1f3015603dc06485d501ea01a498185b9025e501c51c926f205e2402097c1f3015603dc06485d501ea01a498185b9025e41f451c8c6c825f14cc1d140ab836a02ac057812f01da032c21c83a521e212ee19f8c9c88eb18fc2dd8ce306b110e60da80cb025e02bc03884390c7e0f0a21cc1b501da51f20dac1f30a0a03e403380a5015615448d7813b229a06d44e8853309a506d60f9850501f202948148613027606d493086e3096e12c44a8412f83e6033c28280f9097606740da8067019e029405581f3205215443098475025e10e225dc067019e029405581f3027646bc2a889d108ea14ac21cd0971a8215cc9474433808631c2202c91d00863ca21f9c5fd2862003c8ef800b0c320e94665807123090fb62ff866f194608fa169c6f10e364bea0afc2d302be1c7c03891390d3652b40ad862f28e21c4439642d38d3e057e89c815e85470cdc20b42738f0204c20afc2730e3e057c041c33f010509ce30c83590b66))))) (q (q (q (ReplayFast.packedGroup 6 0x12c41041b59e16327c0aa8dc08353182440c9497062103c603a81f301e1069e03880ad0b7d067627b8b0e833701dc8394185892e263c405416b8c1a110421e88f50e4625c20b3c6e3154904be7e98fc507a2335201cc0b1007103a62948683110e07e427581e281a3009c64987650e861d743d886850ad6142c83240c18a0e4a4c41985150a3a223a05bc72301c902ae0cc81a50f16106204dc05324d61eb434d8cd2812b406c675408b8cb608a2009c0130dc61b4436c86e10116034404d81bf204a025419c8343238a218c329914115824ac40b5949517d648ca04ac0130dc61b8404d81bf0da2034425388ad012a193437f8386812b004c371809b0116034404a844d13221884462409b8116004c04d80ab012a0e52055c0d100261b440af91330e5d026e04580130db2034419c834310c6061204ac6d10db21f0c418408b811606d2046c26304d601344b7408b80261b8c36886d90dc20344055808b037e0a842e9808d0c5e409c13888dd0b22166c3398095240102362e980130dc61b4436c80d123fe1b34148808d092e490c580408d8ba61c04314838d04e1022e02180130dc60344055914d01160234019935301822d4c53085a9016e076c0a580e9098a1c04215809a8183004c04680ab01a200cc36886d90b5202dc074831d018103a63f1807716010306335915d0646177c37b8262813721d44bf408d8116010c00986e30dc20344055914d0532023489990931d3625fa046c08b0086004c371815f00ee0ea404685df00a6004c68a88dc811b0cf486f809a8117004c36886d901a248142d685d318ba47fc317827110be086c33993a481030204377404181021cc2012c0810ea9004e068833f011a004c255808d0a6625440468013036206cc295808b015645340748167033a15dc012812f051a0a82012c5770026043c046819b034e022c020802523460bf4060941d10a106762998bb902d7468c580920282cf02ac8a691ff196a04be4848907108623f4482844508a103a604680130336069c0d881b30a66022c020802501d204bc8ff906b10a21c140ed870902c104be8a68bb920561ae48d18a27058a23b2074c0e9011a004c299852b011615dc359866d0c7604bc8d18b01051d04be0d891ed0292207c6b482dc81d30234009819b034e06c40d985330a5613ec0458041004a453424d81110b9611bc2bb91ff20d60a34150885102ce00bc57d870480270234299852b09f6022c055914d025e4c9c53880e902d611cc006801314c20e8c782416b87422a12074c969125a240c42b8967013e03a2097c041004a36240468533037502360458041004a02ac8a6808d025e1c6c6c4805300ee098c135804d02d60d4c41e83e30bfa025c8898f2f087505ae13b81be825f02ac0459327229a04bc8499139033904be04680ab01164c9c0978f2f02d64144588895082d70234055808b264e4534363817b051104be8d1837d240a06fa069d0170aa50236045812f008200940b581a90dbe06640d286d70372098c3578939011a1e2c8a686750646078c0698a3909a906e60d486d70dbe05ac097865f05aa44cc3ef88650cd219942e8850c83532e340b58041004a02ac0dc81a90b2a34c40de41a9835206e62148423203e00cc9a941a984c609ac02c91f082d702ac045812f264e45340d491a3240a17740b541a9811645fc055812f264e0094117914d0d8e29c443a8f3f035211dc5dc8e3d1dfa160c7d188030ece07f44bf81af187d06a68a6812f0156022c99388751e763cfc6368f27090a2542097c0250e3604bc07241a184c64674135412f808200946c4808b229a0f8c5c683f30bfa01dc63681af080a2cb2045c08b00820094068812f0e021bd42ff8603171a06a40d091cd0fea085c3e88c7306490686097804101a20cfc30485ff015645340d090df10ea3c2a0d0c5f103e218542d28875121904be045804101a20684097871b035200946c4914d00ee42fc10d87e109a906a635c8b368343022c0208025239e085c5b5837d217d04be02080d1004a02ac8a6812f06fa068486f91e510ea3c2c02188850f190686097837d00820344045802501564534363817b0fbe42fc334821901e6222c1ef9501034209ac8f8833f048506861be90bf011602ac8a686c702f6359c16681d5039a06a40dc8c87034106a60d79087054904be068863f0116010406880ab229a34c486f833f11163c2a045c02501161c6c2ff80e48117022c81d80d10dce14cc29580ab229a1b1c0bd8875067e3cd44888745261e29840978a7108e5022e295906121f6386a020c08b00820dfc0d480ab229a0cfc3739093033b222c596408d8fbe0dfc899408b80820dfc0d4808d0156453437385df01161f7c19f81c68117457419e404183520234055914d011601040ce408b8352022c0df86dd011a00942f280530c3a206c5a7833d11fe0a8465a82fd283d06a6139808d011602ac8a68041053e06a437a86df05320cfc15582cd03e2222c1c942aba40a16b4167901b23fd0a7e04680ab04e60104045914d0d8e05ec295853314c229c4239888b067e04ba0d4c08d015609cc020896d011a02ac139804101164534363817b0dae06a414f84970556068619f81a085571ea4376831d06790a7e04680ab04e6010489941a183420a264458efd1e7e37043a68f2684ef009403b83a90bca) (q (ReplayFast.packedGroup 6 0x1fc87d8cf315a20c3411483ce80ff174c58382ad00ee17aa012c00505120e9400483a108ee4984142802501a208bc2a6823111d601f69b28e450fbe2c1a012d087004a0a149308d0318460f6c67f403d8ba20e9400583f708360024040402585120e94006800b00120e8423b9087146a009401e85d107f2137491c807d00fd020614d92970dbe1b6a03fc40d1b8101f63118abd081a1d743d88453255612cc6e483c50aea0c2201ed087081a101c6fc4025850a421c2068e02800b0a241d2800b210e498480783a108ee0a1451a8aaf000a009401e807d0b0627ec36590ff10061a143b389d91846093c681407d833e062c08181250e821d8c03e807f07660b5c26e88bf1ff101fe61d824f1b3101f6924907f0552366201ecaaf210e0a149308289146a001401283a108ee075c081803d1aea3ee4664818d0afe093c508403d88ee0a14068822f04ae3a8c07984cb0685009601e8025133500f668e840d1cfd009680780251b4a33d42bd840d00fd009687f857b1a36103473e4005874a002c80783a108ee2d840028d191cba368c7438e85164a040c311857b0e7e1ec42b5845709ba12cc45f80f31cea387c03e83e50eb1001680783ab000a075c4a58fb71f6a040c64986850c46160c3ae87630f621f942b584571af21ab491d867d21361f02002c005033e40346cb810321b1001680783ab0b060014081802515661d046ca876321c50016311900f1a02383415489d9049e412427e87630ec21a1433e867b03361e4c3bd86c7000a34041548375068a00f42e9923d052618346e28c51056a0baa01ec1bf1a020aa41598898800b1a1436486c71a0227643b0877b0eba1ec43b782a9156e160c0c4818306e21db46e5803d000a041407f8db504f609d42e382b501022b4415e8d2881ff48f430687ef18a20bb201ecd010b06188c22c845709ba12cc45f80f31bf634a401f8a42804b188c0819065164a03fc318818714ee28640a690e3133a1d741b987b124d215ac22b84dd247622fc3e38d87007a0092144ca3505122abc93083a516c20a1480383db1ff50a269308285146a0a246c98c3507b6362a144d08724c20e8423b8285146a10347fe8e7919ca37fc2bf824f031a438c5088765000a1cdc00c8f38850b0a241d0407f850a367c87f8e5a807b00f403f948c851b48e494f8b2109e50a262ca83a504920024265926c84ef004c2f742498416170211ec43512ed08de079826084531e144c241b7849215fc1b0419b9bae066c67c8229227237420cdc19b036e310a0cdc19b1bba08a46e883d10802374c3a58dd4845306dc1eb8c42844f1b6424b41b79bae49846e881b707aa3772103c0d7092d07c611e8ad4836f49846eb8dd103c210242058ddb010e33e20d0d1cb00d5066e1ed8dd6825f01043a3411d825e0f5c52440e5834203940cd84d881cb0cb40db8071025251c40d0872329ca515490988f501ca0e8408e419b865a066c0db8071025251c46b28a5b034207c40b6819306f20d94131826b009a40648f8951f058e06fc2d0936283e301c40d08129114a004c0f8832d21be41ac552809683e306dc0d0819b12ae01c409488a5002623d4386822703e20cb4a38855d0faa1f9c1034227833606dc2f0832d00e204a40d0826b230a3d9c1494207928a2574289915706d60aca0cdc129002606840cd820711fe0e0c1b780431e422d5478f42219b86256a103c16d040e06dc19681290026296c6b28fc304c6087c83982711c5e2fbc038885311fe027c021832d04d6089c9308220844f01c442986eb1099088616e935f176d081e0d090de83f7496c831419b834206dc009865d0336195a0d0c013040e15dc2f6832d025206dc13182070aee15d419681290e3e3adc1aa82950cca2ecc0db94ed0c5e1aac0d0815f0cf208bca8b8221061a1dac1d682ad07e6224c00b8d0b03f61d8c3c783348443457c0268cca840f04a455341a1865a04a40db8071034106de226832d025206dc2f0819d065d06de226871f00261b0c197419d8cd6271c6b28aa71c5618bc337412980a6113402980c7065a09dc11f8597040e1a3c1138207065a014c0638277047e04a411487108253014c196868f0e3e031c13b823f0b2e1f2c0ce8277040e08a4029832d040e1a3c3e5871f141a0a2409480c704ee08fc2cb8013113a0b342ed8b07036d081e144812900a6031c1968277047e165c4a38619046e0884146827f0072081a146c71f0cd6165c02982cd1ade227211bc66b00a608dc322428980a6031c1968277047e072c4a3876b0c3208de38f85971add089e11389bb13d654241ac87cb23ed08a602980c7065a08fc11480f3097508a638f8053045218cc17e85fd26ca1b4a114c71f0b2e014c887951b141a263c2ed8e45046d04a609380530899049e093832d00a6031c13b823f0b2e0cbc9588b010cd608a406985ff001a207483580f31352319464e4127865a014c0638277047e0cbc26580f3097619ac029812702521c7c2cb88c90c8a18644254277a10e09dc1448053065a44e45af925b170a0cba144c05305122d64a7b4289a10e09dc19691390b661c7c02994a516be35bc92d891884ef014c196880500a6421ca87911105e24d1c0e984d90d76135a139c56309a5090e0f991a118fa06fc0948a82838f52d41ac41bd8c06181c8c793fa837711ec63741b98092) (ReplayFast.packedGroup 6 0x309c28c83bd251d024e4ca8f0a810f021c1af8137030d021e0de86192266021c0b78075012506f636a8358810f2d7c29985270a5a1b7436a865f0dce1b842658359026a186453881bd03c2021c15c8876837b18640c9888b26d63acc93692951249064e0d380f4830f1b844488a73093a061a09bc6e10a5a0e8409b8891030f3e744778c26826f1b5409b81758c32071a09bd13306b1045e063806700d201c414192610bde004c08b871d026e08746d5924516261b841ae895103ae24840218896826f1afc03a4117850605d40b08117026e031c9308175067a4c0c14187770fb201c42f7801307021b9c36f89ad0f360f8c794411782ea4c0c09b811700e217bc0099261050629c4063806700d2156432981870dce3b244d641878ca6004c6d5835d0d6105d609b811700e217bc00980c700d202ec07787c502ea15642658d3482eb01c42f78013018e01a407787c528ae04de0ba8117018e0784131813700e217bc930828312ae23fc21e8043002630fc4bf91b70a5e1b8c8cb87de82eb01c406381e104c60a0c9308117026e05d438083e30fc6255c21e8096830b219c09d4175818e07840388217227e06a486f8f9c826f01c431f85ef0506031c03381e1026e194c66b822c822f01c431f8283018e019c0f0811704c6136c09b822d037a44fa09bc5ef0cd61f8c49c411789b60a0c0388a7124c217bc0098559022e0c1409b868d0fc504de1c087770fb201d46a3833f11fe3b1c490892d04de252208bc0710bde004c03a9261050629c4063806700d2045c35c81750dc61b9c05d8bf52052350c08d879f096e22fc48982dc821740a407683fc81ef194c07b40e183da27b432692a6812742e40cd405581c2024ca6280550b2e014ca09822a812703840c2810b052a024c02a904703b6072c2cb8679026e01c4029871f00e6454411585ff0292050488593430732474c11180170c3e0e8440b8cbd24d24cda09bc0e112a203840c290470126066c02a8187099a04dc0a5800d022a0e9c7cb4137821601540ed81cb02822a2c82c8cd9061a04dc0c290470126066c11782170415061e07081870292134a0c3c185208e024c0cd81db03962fa40c38f970f2a222c461418780aa045421b413781c2042c82380930336076c0e581d3063e0ff418383030f7a18dc0c990b881c304dc888904700aa024c0858185026e165c1158141063e072c0ed8a8b19b2454423b82950336074c33c80e1165e061a070c5971192442c2ff81c70e3e133c1ac8223131e038424e803f0575038600584cf0b2e00e423680e1134d04de09b820503aa08a410b895b127619841898789100e014c2d289590cc21a1a114c053045e2a2c0c2810b208e024c0cd805503b6072c0e985970d220c340a0831f19b2082e9c48c971df238d428d8f1283ab07540298a8b208e076c0e585972686133c07c888b26d5075608581cb0cf2014c5458477030a0a54823809303b6165c3ca81d5042e01542658bc3029507560cd81cb03a61a4418f9389030f325c77c8e351e26006c6ec410b9516042c029833f00e2411c0328c968217042c34d87e314e2130c191898a82172b8c82380930336165c2df85bb0bd208bc33c83590d8e0cfc09a8e351e26187c2c186431925024e0ed81cb00aa042c8a881872216168c823908703aa09fc049833f1011075602a810b22a2411c0c381db0396442c2d185ff210e06262cb85c101c221da0c3d0590217072c0ed825d01f2061c82380550216014c12e85972686421c10581890296062e10b93888313072c0e98149099a214468f936a830f097482385972686421c79941858b2e08320c1c5970bfe16fa0b8c171176105362b98248823b04747f4410586b203fe32f824881c31a84347818481831a9c029834280cb0194a8c40918f3a0d2a047c10f102902061d0803f810201c40478441007d023e040849d092200142fe93f1085207540478641212a01f40ea84f50df6076c002951b20c5023e04080050ea217f46ab4081810201fc4454081a272124424e800500fe2654a2989fd0dfa1804930809909ea27541fc407f893a001403f92450dea27f44b2407f888210fc435407d9aca13c427a81d5210a024201fc42d10c100f679c8f3f1c7a03446e04025889a24e41974007802211c2002d13916be0e8493083a5001200140038025007a00fc070807110a500f61d28009074249840028007004a00f41429081050a477c30e40258dbe1b5c3c387a7097e13243ef86090bfa03d444593891e75001e1d28009000a0e8451a80070dbe1b5c00987870eae1e9c25f84c90fbe18242fe80bd19ba1552003c3a500120a14003803d078e0e940048007007a00941d08285155e132403e857502b501f61e1951f0bfa18cc04784fe807b4af42f383c5097e1c9a003c3a50012001c93083a1146a00f401fd2bd078a13242658724807b1bc40388723018211044b14025800a0e9400483a1210e28d414d803d0bde4afc27883c5078613244aa83470fd5001e5579087004a067c0028289074a002c0049261201e0e84142807d000e2a7c58382ad0792144436f887e800f2cc4081843300fe001c0c6803f190a1d743b2873701023b4c33b8e9681030064206807b1de900fe7608f491dee00fc5b9407f966230ec6cc8d511a7e34b401f82b705e901f623b80f32a2e12cc25f807d04d6))) (q (ReplayFast.packedGroup 6 0x128479d8f29176e27ec5268f1a823f160c0148c9f003a1d8c3f287650e861d743d88f390c4600f423b84a5093a37045128f3a80db00f423b8029193e3cf478383d91e4e129424e811e807b3ce40148c9f007a3cfc3118e3d003a160c0368dc10206120c0dc875d0eca1d8c3d887430fca394c09293cd09ba05ec28586c70a7a3cea0dcc06d1b8238f401e8f3f0052327c5b28c931e16063e1178f07047217d2036c06d019f3cf40148c9f210e5212036c029193e38f400e803d1e7e3ce48438f2708fe01b477e8109019e3a442fa85d7147a1d7418787b11e1640dc3538bd0819f3ce401e8f3f00da3bf408480ce82ff165c12440cfa10e3c9c0148c9f1c7a00741a08235147a327418680c500a640b2036c48d210e00a479480f505fe32742e8859526862c0ca9c81e3103e45e201ec03d07423c9a01ec39b006300a4a438203193900a602e806d019e06b43d68f3d1c7a15fc018803d00521a7c0bf8f39255e060671e8dc11e764f3c7948bb7031e4bf478d417f80ba01b406787ad006200a4249817e80533cf46e080291e7d05fe01880cf0f5a3cf40368dc100ba1fcc948802905ce3cfa01ec0311e4e033c0368dc108ee122c79f869f09ae033c0368dc10f5a00c479384811e7212e43f94031806254b40189375019e06b40368dc11c7a49ac79f8c930ec61f943ae87b10f5a3cf42bf8f39007a073c24e8f3a819f4984067411f807a3cea067c06d1b823c9c08f80ce80db01b40f0817f094a3c9c067804500d905fe036804500da07840678c6d1e4d01b6017806d256205f425285c51e5105f625081b8819f05fc1cd817d18ee033c3f9417f8736520a0bec46b038e3702067c0f3097e16849a19517009e00bc8f880cf050633cc0698a691162169c794412f825e2f940be9483038e098c9748dc082fb2b1411f8261295504be2358ac50469031664f8595041a3cfc71e85852956092433c86a71e1609845b28be50ec63ce43f2847f18dd011618b81168053327c3bb8f27091600a42d28581046201140978e3d20fe1d8c3f2925f1af20312097c04524e903165018f38808b3a442c585a504623c9c245802916760c3471e907f038e1d743b2832d0ed21d0c10a821100060114062812503ce04bc0be817f0302352c78d852f1e75075608f8c9c8327047c64f8193193a06f62ca824883271a9c0aa8f0a823f1eb408f80c7045e16dc0de411f832607540638f271e72120408f822f00a600f40718f3a83ab026c0704193835a38f479387ad1e162b147988a81037a1d742cb87691d22064c4ed82251df906f67938e3d1e16083479f8a810eba1ec40ea8f3104163ce43b481e11516031c48a8e91037a276c31c8a6484172a043b187e50b0a35e433c824883ab113c56284b3172a3ce20e3c1b5038e07520dac11f0369075671e8f2715021d8c3f281d51e7e047c1058679043a11dca6484811e7218b458a421d8cf23c9c540875d0f6216143f99291251e3ce42598103279e115475585090c3e3cec24f8b14841738f47938a810ec61f9479e81d51e7e1d7c394875d0f6216149df9291251e3ce42598103090211547558a110ada14242d88f3b03db18340ebc49f1811075679e8f0b1e4e38f42c286811af24efc79c9291290d071e9df85a118ed06f677e822f037a3a4412e81c70b424efa0e3ce3d1e4e2a043ae87b1277e4a4407986491e7106f6196820504c23bf41878205065a040411782631c7a009c51e8f3f24d6064e1878f2715021d743b480fb13b626147988ac51e71061e3688226812f021c037801328a2025c36e86d521be36240c985e306be169432f886516be17c4050852d030d064e037809721be1b9c6c48087002602e45738160813f480c0b040978026021c37380970bc6174c05c8160812f021c04f86d50dba21a400994510dc2064c296888b037a2a749d983e3012d06f62f884fb0b4a156a0c9c09f00260e840c3c07512b2254444f843f2811027e0378013010e1b840298d7d0bca02e419f885311fe027c1104137935223dc08e40a192b2255c22389b4810f01bc36e86d50dc2024c0128087067e021c05088e500e2004c09b8e0712ae1b3c71d8958826f07dc37086e70a4614b404380a10a1e1b5436e809316be0a0c038806f030e135c09b84bf0cea217411e8942830f021c05088e50daa1b7404986e11272023209bc4d7097e19d445c8c89053a342a050c6d50dba024c03880130dc213ec2f88615067e23fc4ad8959113e1c4c22180a10822255c2968950810f1b5436e809300e201bc2f1835f010e143c86f93b307c6256c4ac85ab087e3cf2049c0710cbe078408281932265021e8ae90de80df1b7436a808701fe01bc2f186dd0daa1b843638b5f1f3a309c3ab934325224a3c93e94e909661f6c30f8aed0842024c296914d0ac24fe40cd8817026e061c7bd8f7d1eee15ec08184570f7216320c3c3d5151104de40b819b1f223dd47c58db30b922e52049cb5f1f3a1b5436e8757184e01bc94886e10bca021c3638b5f026d01be037852d0742453437086dd0daa3e74613875725224a3c93e8561097e072421093f91b6101be36e86d516be3e74613875724fa024c037413789b611dc367895b1f223e3c7ba8f8b1c9e16bc1cf868480df29c431f91330bd6143c2e8806f0a19024e04386dd0daa177c53a80930bfa1f6c268849d1f3a) (q (ReplayFast.packedGroup 6 0x2c004859729ee03d44c78151117e49b4067801a81e300dc01780bd01262fc400c8009099a49b464e4093817a00bc130807b1f06006401b803300161d4c07887190126006c84c888a81e300bc03d80bd04c21d4c7c1879d06b102f601b802f0032520a03dc05304d5006603d8037067e043406085e1003200bc00488b3017a0cdc10988f52036332c10f8be51612547a05ecd6506861c7ca568e2b1766056ca4a85fb0f4e4b0c74a40998e463594a7287a7199501ee03d8019005e00dc0068009013202f411f832101e245440c1881d17e103c6017807b25e6233a05ec02f006603d403d8b2e813300bc01980f500f62cbc00c906b00f60cfc01780370066002c11f80f301321dac0ed85e10e2206742148189155a049c89682a4813300648358037005e08fc0798ccb006e00bc5f8807b80f600bc130826b0b2e014c33185ba80f70cfc01980090016003400c802f04c209ac2cb80530b7603c41598099006e005c45b861f00f604d4523826b04c2165c02985bb0cf2085c11783850d8e04bc37382a5017a04da09ac019005e0984135859700a616ec004800b001a00cc19f80f1116e01ec30f82b30cf202641178037002e41ac03a80f3070a107c363813680f7085c0068009071201ec3d540f1842e0ab42e992c905a20e241b2807b83a61daa00cc02f01e2006403d826102fe09aa03dc33d003304d40ab807b01e20cfc01b800d0012056408685e129ca133c2668075029607d4a76800b001200641498f251049056609a80f1067e00dc029810c826b01ec078802f04d6014c04c884080f701ec19e813480f704d4353813501e20cfc01b8159021a53b400cc02f04ca33cc19f8033006e043438f85e51f0218341598679045e010c00b800d00160024791915f12de161c151938f0fa62e1c4599373036e01ec4388c49104607fc45f8765211213bc39b83850ee605ec6ec8019195905660788009005e147c09a833f006e52bc0864157867e00dc48b4135805e03c4135813502fe098209ac02f01e209ac0298033047603c4017826b00a6026400482610b2e08b415a822f008600dc019800b026a09b487d881901ea056499e818101be055a0c0cc33199a27d43ae876f11a22ab467041598b4a216442d882710aa14e40f541579af6050e1e68d80826b00bc078826b001209842cb822d006e04d440c9368826b0cfc078802f04d600241308597045a050c029923c81e30ce40048037005e03c411f902d29ee0cbc017803711c503c6597802f006603d204cc33f005e00dc019800b001228e40098159026a0fa4995809901e22c1445a81f303660434428832f12a22c7447183c127ea12e40ab41598302056419f8037021a00bc0c5826082db0acc96485d302da483c1c4836483030564009833f005e00dc01983e926560de4086826b1f063dbc3b54159867e00bc5978b0505b104d609a8b2e82af271444d41358016002451c813500260cfc0198ba8826b0cfc01b810d055a0024017826b04c2165c11690fb067e00cc1598135006e1e746df8f42826b004c09a807482870a0424c4135805e09ac130859704921b1c004802f04d609842cb822d045e0cfc01b80170cf2194c855890f21e204dc1ac861f026904be3358564823f215c4b3873d12d101ce0f0805300e5008e08f802b004635ea090c6670b662d5a08fcd851cc90456807846524c200864c48d1100423672067c88b0ea221d2062c5ff0bfa4ef202fc33f003500f6021801a807700ec649400381f61da4187824115ba000c60540318c5e4e7a014c0590ae1006e00d8a350079006e00d80291e4e521c02980c51939006e01e8a35007a00c423b805f0036033c79f8f27091612146e08f3b022a00cc08f926313d20b7208fcf27006200f423b805f0036033c79f848b1b82121479d86a1294a055a08ac0311e4e00f423b805f0036033c79f848b23363702067c69b041a07a456983970b85006e01e8115097a00c423b805f019e003407e80110222046c0a18dc1003605341d38f272992122c79f8dcf0b79045601e803108ee3a8408f80fd0022045408884d7003700a464f8dc100363bf402f869b0d4e1dac79f8f0b29ee38f411a8a0b1d21047e0188477007a3a8402f802908e218d493183b506b21a9c51a83ec819f165425c9271077e0044238863524c62fb41ac405f8062033c6e0805f023e3cfc24580051e4d047e0148dc108ee00f43168133001a0e940da81592991017e0148120806300c46e080cf00623704843805f007a00a40978c9c80bf00a40188dc1210e00f43538c9d24c649ca018c029193e055478580310d4e06f40148c9f02aa3c2c01886a7007a327424883a9222203d42fa805e806300a464f8f3d1836047c77e803d09723cf40148c9f02aa3c2c71e80310afe1f94a43849109ae19e434f925f1e7d047e01e84b900523a84248948680631d8c01e8029193e38f408f8f3f092618b401890e31e7a1a6c56c85c30caa0034106839715a5047e71e87630052324c036cf070bea08e411a403d805200f40368f3f094e128c793849f08ee3ce471e8585023e3c1c0c0411f807a01b479f84a70946370410181d480db00f40148c9f00da38f45b28f0b023e12946e0818f1925047e0368029290e00a464f8e3d16ca3c2c7938a81068217d2036c7630fca18f401e8f391c7a01b408f81931b82) (ReplayFast.packedGroup 6 0x259433c806700d208bc00a80eb155a03dc0978127028219aca2d80d3023e342c0ec811b0216261c7f3803b11c23f341e58fe2825f178c41d8d831791049e0388ccb022e245c0638067257a08b463b411f830e1a5c3f689e481ef332c08b891700e2259438086f50c2a1e743f6801300ea44a2075c07111ca2bbc3038ad6813b02740388f9d0f92517c0648aad054a23840eb8b551fcd02767ce8ccb0fe60a0c26c84db280e4c0c063808d1d5a131c5a0845d21be4ecc1f18d56811b1bcc37d87010cea23940464047808e02749068ccb018e1ddc0388a5d14b62bf45ab905320aa24548c2818509b613640ed83910ba600b49b1845d07f60a9204ecccb018e1ddc1f1809d14b602dc26c833d25860c0419f409d813a0434993409d821a045c665406389b62f9407484b080b7280415340178026016c38c86d70eae005c1e2800907461c6436b8757002e018c04e4017899a005a04ec7190dae1d5c37386152a2a1aa441d82ef01e60f1494786650022404c2388269096e02740a5405b8e321b5c3ab84cb00b603cc9478127099e018c134888b0466233a031c127251e03cc13085be80b71c6426586d70eae2d641e24017874229cc03a87190dae1b9c00b86a90fbe05dc26985a50c1212e425b811f1259005e00b8719156a2ccc39581c50b2a43c40ba84cb0b7e4ac404b88ba802f3314031805b24fa525c02785750b3a1f7c00b8523229a437c07591f117c6519448a819120b6211445140eb998a525c93e859d0fbe005c0318e6880b706f4a8b8130800f12e41df83c10aea001a00bc1bd00b6545c66286c709b6136423b80f7097221d411990df1f223e2c72788cf0d0a099c00b918c80c701bc04b880480b7051436c86d10f4e00243ab93f524fa1a7437080132a2e12fc101805b074a03ac0c3872704d208fc809918f152a04bc03141458db21b4434e875701ee12fc26d8727158103de043814509b2071407b4145aa2e01c426584c10972258463b813184d2315c46740eb8db21944368884e819b164c12440a5a712006a019c0a5006606c40d180cd0d4a09ca066c0cd075213548a68500819b057c26b40a5835e06c40cb81a3094e4684052878101521c0c2ec830b04260db2052c4a7035e06c40cb80af048602941a4875b028a0b0a019c171116600cc2658781014a0d2444a4033916606bc0d88197034600cc8df813101d6051c052834903c6044c06688a1058504c609881718066466c0c784cd067a00cc26491bf099a02bc0d181971cee078c89c80a9036227e449e862b2a2e096ca728170831f02a40c784cb09c2323c19e418f815e17140d181971cee078c0548033237e136c35381e5031e18ac4e1418f866e099423182c119e505c626d85630de6135c8df833d068626dc2fb821702e210749c48bb683171ffc00d41899116006a0c2c015043247a20c1c6811cfd034623d80d0830317941ad417d80a6077a075c1cb01d5036e05780da8217042c063402188ca00820bcc01d123d031603880c482e3211c2a9416d8b1e2b9a0accb891cc1055e23087e882a3010c66040eb83b621ba017c09f11ce00bc063919b185a004c8f880eb230a013c026817d2562152c14b84a702a2055c2f0813b01ca33f426c91c1117e2c7a0abc0c7013e30b400991f1009a054414b854b1751054613180530bd1027e473877723e2003c024817d0b8a00bc8cd909f052e0544009850120a6027a0a8c10d056617848298293247222fc152414b86c6234a09fcd9f049a380a09dc5e100e6316209bc68111c104d603e8aa90bcd04be0978e0d1be211e4704412fa996121c3be40d78bfa035c0e184d8824f4a3c079823e824b427c005834e81771b8c8694089a46a01460638089030a0142044c0ef00ce03b41fe916b022d014602880a7022d014601680bb055e031c028832d03c200b403380150176098c4548089043e46e45d39139056253a40b888b88113031c028832d03c2098c0448067045a15cc038832d257a104c86f4089818e014419681e1005a02ec13180ef01da01c446f821b055e0b343018ad721bd0146063802d024e022438b80bb052a0c5c028410b81de042a028c0ef00ce03b40f080dd011208bc0168263002a042c09d820501fa184c097913900a23e3c6a98f8b1e96066c43993670eba1ec481b87650e8603ec0138125130a079c09f4051833621cc9b387610ef63e7421f80f30b42545c20d82e920d60ad4028412f803644e425a4127a46a44e409781e1024e2a247bd412f8b4a44e491a80c701de049c0338f9d04c62f2ca8b8775207630348af412780e203c62cc811681b701c413b40ab810e39a201bd27b0549002e06d8093005e00dc019800d00160024086807101e20d0c19e80c104264e4410f816d0332069417d94e5015503c603a84a1003200dc0198f2881b7024c01b810d01b601d426781350032265400d40db812600dc08686a7003200cc00580db29ca2ab416e40db8016002451c802f006600dc049810d0d4e01c400c84d301e2049c0cc81a5025e0ce40a481e301b604d62fe8bba825f118c9164127821a03c426986a70bc253ac38f82b32592049c10983370a3e118c22490891a42246a093cf2902f23484614910e81e31a9c493810c817b309453e4093805e024c05e89b9119d02f607880bd006e00bc0498bf1294a0d6435080190066)))) (q (q (ReplayFast.packedGroup 6 0x14c2fe861d1aca002403e801304264afc1168315011503162e985dd27421faa045c07105a62e84150836f17c2210a004c08b0012011403f821300b20e94041c045010601fa045cb59008a01fc027808380a6012203ec045010601c403e800b0116035c0fc812b095a03145dd40d7810601f400580450bc201fc0298cab10ce04ac19e811122ba392410f951f1aca22cc31d4099932a23d400d408b808a01fc029808300fa002c038908723c6427c04c407d81160114041807100fe035c06d88f50e460244452807c8123011403f80850bca014c930825909b2012474784b90a4a12c203ec0830116011403f85e501ae036c47a80850e46014c6b2807d1c16255491092390412024203ec491000a01f206dc04500fe014c04185e500e252bc5d984cb099e510c43a808500924984248807d972601f44aa40d78116011403f801b01ae52bc26783e681af0114041808b00e2036c8c29235008a006c01f807f00a635942f0807105ba3ca445f8aad25e2148409e85fd01ae130407440db808a022c00d803f00fe014ca4140c9808a01fc93082128177086c8f3408b92a2011403f805301060e842f2808b295e2ecc52580491966510c29f84b68117020c02283a10bca01fc029808b105e1c8c0ad88f513ba2a14298853c8107011403f80bb00ee0e8404140bb817603241c588a7067e21f2064cc81008902ee89c804500e24984a8e88a707162f8415088428117060432e4045808a0e8406484a3008b022c022810d017503260458045061602ee19f8188808b01fc05d81130022011489c85990506036c61e887b0dc643bc1ae943c817703c4022c04501e902e62ba821f1d49022e05c808b019217bc38e86e12489022e06480b9011601fa05cc0c90bde453405c8ae701760582064c0bb00fe16641f4830b002201fc05d8599021a0fa41d09261056609941858bd9247902ee064810d07420fbc1858c6901764af434c40c98bde17ac899871d0dce17447348563039a0cfc3f889970035022e08b811280ff0324075807f21aa0c2a03fc08b01ee453406480b901d60cfc02f80ff0a5a01fc79440ff867e032407588d50742059207bc0f701160d0c26780eb06b503de07585ee811703dc04580eb00360d4419f40f781d6022c064801b06160cfa076c0d11b1503ae7c480888117032444580c1132a032444585fd0115032606480c722da01c42cc83e881a7136400293348193175489c833f018e01c42fc40b58d6a1acc45b86108147028c34a8248813b492c0244091976250f2044c8cf1216022c2ff8088811752b41a14089919e08c41a1924b1aca1c7c0458009074a012201cc2130072353a035c053001901a644580a480b7113c11b401180a60382006c00d226611d2006c00d0022179c3ce80910299004606386c5001e01a4070825f04ba01ac04b871d00221ba45c686b900b64b22008c0690e3a031c12f86c5012e004412e81e1005e038493082ad0dae408c07f84cf1f9500360f080c7005e01a4070825f04ba498400680890e021bd42c893fd0f3a173404b8e4d002e05b41bd8563099a133c0e581cd19b60b24181860b1eae1094237938919162542044c0c704be097403592610122053407180cd037a02242f381cb039a1f7c66d842911122ffa048c0c700d21c842db868f10762032044c069029a03340e485e680d701ac034914d0122179a035c02d0a6a0784044406983c201ac016853500d2022694a80b905de09e2034c069018e006c12e81e10026179c2f789f7271101ae436806b01121e0c12f8096811321b4034801b04ba078493082a5212607c49c4406b80d221b400d825d24c207840718037054a174484981f102de20a40669445037a1f7c6ab82b311120da459a828c80d30784445404b8aee17444e040498fe60cfc023c069052a00546658d0b008e3e7412280490bc2031c0178263004202240358fe7027621c402581ff02d623847e88d8f0eba261c45f840f0f621374800856b25e23ff2035cccb009a031c2f28f9d00d60d9c86782a5026a22fa035c5e10bca359439786ff17660b7c8af864f0c5e18b4556806b054a03940e99438811300548c28cca80973e746658fe702762d52024c015199646140348015199600bc68580471f3a0a540638263009221c47f38915009648349d98aad132e0a944708987012e1a049538307126e2be4080839d1f7a3f1c6bd8a43075e253a025c0152711012666580c700d2075c15280370ba20fdc5ec86d10db2360c90683e30381011e6858069002a332c3bb80470d261a948c2804923e2012a024cccb008e00548c289150d4a1a4c3bb8d0b00d2012482e804b8042043433c82950c1a04845d987fb11c206dc2c585891d6234942008eae8093332c024804b0012011c33c8015230a245435286930eee342c0348295011218340908b63005e04545d987fb054a23840ae81b702720ddc758408980261402034c015199600b48c280b500260224034804702be1402044c01528ca332a034cde91995014607680ef22d6184c02840159996031c03387f3022e0054023809d01da03bc057916b0c26022468540159996045c038801513fa1814300810d15ad00560388ccb022e245c4b28015019243a44338987014e1f2414180eb0f5e17440348a9d0ca642e2034c3e100e225945cc401580e2332c0638117122e) (q (ReplayFast.packedGroup 6 0xc9a021c07d00ba03d40439139008601f402e89a90b2a069a043c04300fa017489c8c6a808701f4021807d00ba233c004805a80fb021c03e808da4c2004203ec0f500fa021e1cd8091010e029c08581e100120a0c63b88a90091021e004839b010e0784024408783c231dc063808727aa03cc1f480710ba202343ef85e6810f0fa41cd82a511c2021c1e58c172a2e2f94a2f93a70d45024607a8c670b0a0e6c06e829500120a0c8b68cb7046a3234661801b03fa1d843bd874f05ca31ec15a80910b2e069a048c26b0139022e0048f8280fb44e4008406d80e226aa033cd790b92159a01fcaaf007d015e34e80570232384a02dc0ad04d50146347880c808f421c0084043848e006a014c02904a2094c6744029996e09547c7401d827e066a00ac22f035a01b2008c01500be004440c827f01aa0144023820309723f3402d88f923ce0eec1868e651fa6006c0088051020e3334023805f00860074123858303fe1d7407d806700523dd403e800b202d019e7e986231ea2042417b405b80220054028804729f252aa028c0670022011c196805b002a017c04590fb04fe0a0481d86090022011c04a8ccd00360cb404c8e6500a205e43ae87b10b2a12cc0518fd30122353c07e809b021e04447a88fcd0c4a116c26e89f0813700540088047012a01f2048c011008e005404a80910035022e0088047002a0cb404580998022011c00a8261012b17cc98e401580360054023801100ce0cb404a805327110256083924b03b9019e0048f74808f019c02f8047011200242f2801100f6098c5b4929b01e652bc8358aa50ff2256a033c05f008e18347e8801100360ad44a08d7b29fa3992023cfd100220eac00d8043008e0ad40338d7b12b200247ba80d504a639940ec81fd0ec21dec17280df056a094c02181fd0ec21dec172860f0b56256c2668957245e0f743eb406780be011c4a08010808f005405240118022019c02f80090092011c2f081570e59011e0088067002a062a008c05f00360044029804680230124006804900a63334117800900223f4c73282611f0600742cb86790d421a3c39385790c3e49dc47b4067812a08bc0338e65241a0ad47de80150036010c00480991bde014412e8ea70e921da43ae81fc81333dd473282b500be006c0218ccd04d602643ae876f055e2e24772877f1f8d0256063800900ce017c02494a5055e2fc4165815f20b1019e0048e6500363dd412280231af60ad47de80430092019c02881ff0eba1d843b4877b0e923a9c12e8ccd01be0b92033c01b1cca3dd41228d7b002a031c66680df107101462c18094802b019c0f0801500a20024033809b03c201c40d488e480a3019c0f0809b0012098c7ba805101de008c00d80431cca08bc7e88c850ec61e3c038929b061a25642d5833480cf002404d805f04d602b407a405180be026c8ba805101ea30f407c90a7014e027c7ba885100ce09aa04fc051281630f43448ccd0136044c01c8fd104ca0f4ca8b8fbc80a3026c732805f00a2078498194070d12020602495170101019e91b830d01fa026c6668e6501f2032c00e805f22ea08bc01c8fd300fa28f480b8f5080a302bc03380508137006c73280c716ee333204ccb65012b00447e94091803201f2045c21921e1021600482628103002463b4079830e179a01fc081007e498489c83a1074a12443b8403f80f2421c00483a1007e393c0aa8d9e80f349840048079074200fc11a4079946a01e41d04083801209aa03cd2610012233c03c826a80ff0084701407980f2233c01f8477210e44e4004805300fe020c0cd80d11f15020e0aa8cff1bfe101c8368df90d8e49ea03fc19f02aa3e4203cc49d007e00247c68ffb2006188c2c1849d007e11dc03f906d16ca1b1c3b187e50c8e19e4800849d007e01e4822407f849e1694930800904d6233a01cc0e1018208342cb803880fb33340aa8dea80ab165c11f40458252015201cc09b155e08fa019c48b05c1008673e90051ffa03448004009801201f400992bf20e609c4019807d0026002483992bf008a00848878ce300fe014ca57815b24c202540454033a2720086010800911fd0086004802100fe01140298033186205441ea801a8067014c0388d6b2905008619f8009808a01f403f805314b6002401091390742421c5af800528aa07ea010c07f008a008401980832a2e084a019c045004201f4004833d00fe096401986f5221e525c04c92c328c100ce0228071013e002403f80b70122136a004c07f008a014c6b28021066e53b413e800922be477c06480488043011403f805329ca17f403e8071004244e415882af02be02c4054803321f63594024808524223a3c10980391faa05a48864085922a136413c83bb0e750086004804500e201fc010908700a617f45dd8d6529ca01f48f8801309b6136425092a909fe38544ab402180fe035c02280530bfa2eeca72802101a60e82010c0c501ae036c0a480450172547c30f807f061a17f45dd805314b6539403e801302f6008426d847708be02142588aa528b60c9c86287be810b0114042807e81b7011403f80d700a6539487940b980fe035c022805329ca02e487940d7808a17f44b540c5808a17f45dd807f084e011403880c5230a00248f885fd177601fc0298d6529ca01f426d84d9255222fc3f58085068d031602280c500fe) (ReplayFast.packedGroup 6 0xbe014802f0067002486f8cc5009209240668597064900be00880091f1a103c0018b890e6900b600484d7082a05cc4a84029802a133c4a88015099e1c84017856303ea01d401f80090396009c266817305f200a4003c007005900be5af80150ac2133c01384cd0e4200bc9588075173a4534024800500a100be5af89510022003402b8049005b007c0194027800a075c00a80270072133434b856303962abc0168029801224640249517071e099a013c015000a009c9578029005b002401c8f8f0ac607d4557801107b210bc01e8cb6804f001401380298e3a313a013c009082a00e40028c4f007e1b4434e8048803300140048043009e022c2668261042e22f400c401d97a604dc43b4015803a001419f8014803b001402e803f003a00b4002802704925114071859701760b2c0e882af18c5009e01f80050d9e0074016800904c60124a8b821b17ca0f240d4881920764d0c2e9826b154601e4017807109d2016a00ec02d000a00242e180c7004e1b3c014801c805b001401d802c806700cc008400b801646fa01dc0410d1e1a8401d8005101901060048263000a1b3c01f804900220a1c572403b800a00242f18015004200ec6c182628077001400a80210bc616dc43281ef0be2169400280a0806b18248af402d80420052013c00500290086002804e803b11341a180c7152a170c0328cba8003000403f806b00da0182000c2f90002007473d8e7f1cf239f42bd8d7902062004033874309ba137c5bd8e732532000a00ec001003a11ac010401d835a15fc00082f901220104013907f0ec61f9401d85690d963ebc00e8003081e023200ec02d22720ac402a801108063fb2000c2f90336067c7008e031bfe367c00e857b0c4606ec27e87fd10060a543d8876720fe4b9400084f90022159c01a84df1bf101c64ad806b00e20184701406b80d639f2038c95b035a01b603f857f00821a047c580d11f1901067ff900308fa0634020800280c301840cd406b8306393a034c43f1341005600a818880cb0054a8c4063802a019202ec01500d1016e00a8062802f005400b402f802a00ba01ac0150069016600a8c2c80ab00549a94053802a048a027c015165d011600a9256808700549c44023802a0bba00cc853002b002400a80190089005600a80230086021c02d4043808607dc04385b51952014a021c043009e014e043828b00e223c4022404f810e0982021c087137101060438dee807b021c91a402b893e00146044023810e03d200cc43f087a01b200ac071015617ba006ca7b08fe122c6ff4003800600246b08333119e003400a8d170b0a0e6c01180030012358419982010ec21dec3ae87b114d600e46c78019003609ac02e804d008624548f885ab009204cc67f82ed08ce00ac0798d8b029e054c05f80e70966040c9e7873908aa058c0204019801a00e4042400d8006002472b8053001a000c0048d611cae005468b85850736008c19982010eba1da41988679186600640bf8d26803347ec2c382488007002401e80030072363c00a80190796360402a804f19fe358468b80150072363c126857d0736008c0ff83cb1b021d743d8801b18ee2f940798d8b0966040c9e78eab08aa15b428481b703da3632027c04f008a47c202ac0150072363c1e58d810057013c00a801b18ee010c5f291f1107d000e00c8003003f01ac43640038012363c00c8d611a2e00546c88581073600ac514824d07961d743b1875f1b021f94394801f17ca4a4425c8d270aea161c00192730b62355467f860d1d42122c24785690d8e00da00cc015073630cc0048d6102aa33fc9d68d171ac200542c280391b222d943b187e512b61a8434780191aaa007c5488142803f364400a839b1b1626c46374019807236445b287630fca092c00a8585003e0e6c312925f11ee11dc4d886c702220064094880c803304b400c801a802b015468b8d91008e33fc6bd83a1002a35ec24e849101da363202acaaf1af50116021801a800b0164002800900aa17942f0803f00f6014c30c861b0072041406386fb047e2fc40be81570b2e02cca8d8995113a1b04267910b055a32fc0618951008a460440f819480ab002401f80770e4601ec0298619020a031c02a8ce280f700fc002804880ef01dc02c8005132a012c2f6407780b200144ca85fd00e2033c6ab804b0e361adc10340738aea087c815405980b2002403d8235119d0166930800500e60122002c07100120164a8b8005047e4c747614059810601dc06380530bfa52b403880591ad6317c0444083810601c403b80c700a617f4a5680f300b2002404a906b154a51c40444095810601dc06380531aca17f4a5694e524c2002494d80d912821af40bb85a126862f9403885fd21be03a421740898012016403b8071009e47c4063808317ca16849a1926100a653942fe8d65295a05dc8c28063096222fc29d80e510ed020e03b80c700a601c400481aa80ef01dc029808280ef17f404480090c3604140de85cf016602f4816803f047d01660048005012a17f403b823f00b2432428c4077812a17f4004804f018e014c03b85191afa432444084d6812b001438d80710012545c11f804f018e47c403b87a7071e1b5436884b91175024670090031cf63fec01dc5830075010e021833e810f045c021c043087e01c44ac40338066047203ec9ff0916))) (q (ReplayFast.packedGroup 4 0x1484c40138e3a00442b181cd000600a401640118dce1b540158011003a001c00c8012805b00241358812800b00140214029800a542a012c00500890086002806880270cb401240078012001c0138719016a00743744007800a005400984cf0042006c063807500c601a40038c40804f1a2c0019523030d00760048096803300144184011801201ba006c00b000a0034021801a801b000c002927b2075002e0028d08800750cc001400787fe112c029400380be001c156800300360024002800b009e49841794003800e0054001800d099e1334750800b12a22d7c84382f8801b059c01884cf0029001e02f800722720abc005c01b002a001402188190092007c00c4007800e007c9308080800f002c0038369037e227a003c003000e18bc1db400796be00440028009000e0054267852112b6038c271801c800f2d7c008800b12a20034003807c8017000c004800b0942009a005c0090016129c001808f008e0054267895b092a0014014801d1d1200da014c00b0006002400a84cf021e0014107824913da0334039830707d60492005c00b0005009e04991be800700fc0148015001200bc01384a11b7e44b40d884d7000610540ac8556804f00fc01780110052009c00a8005001200cc016806f099249ec3ce80e3257a52ec7c783cb1efd) (q (ReplayFast.packedGroup 2 0x600280c7229a016400f871d001200442b181cd039600fc001800118ee01345f284290e6600d490683b0800308bc00f84b1000212dc01040058e3a00240088563039a072c01f8003229a004c01384cf000e01d40118017009610a490686150b2252941308005034212dc01080250035001601f915f001e) (ReplayFast.packedGroup 0 0x2a003438e914d0022001401e805900021b8c44f800b06d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39950 : (runProg 6 (evenMask 217) (s39950,get4 s39950 0) p39950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4377 u26 26) u32 32) u90 90) u96 96)
  have u81 := (R (R (R (R Z4378 u26 26) u32 32) u90 90) u96 96)
  have u33 := (R (R (R (R Z4379 u26 26) u32 32) u90 90) u96 96)
  have u97 := (R (R (R (R Z4380 u26 26) u32 32) u90 90) u96 96)
  have u12 := (R (R (R (R (R Z4968 u26 26) u32 32) u76 76) u90 90) u96 96)
  have u36 := (R (R (R (R (R Z5532 u26 26) u32 32) u90 90) u96 96) u100 100)
  have good : Claims4 f s39950 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R Z7827 u104 104),(R u1 Z5 1)⟩,⟨(R (R Z888 u17 17) u26 26),Z5954,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u38 Z1928 38),(R Z6643 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2846 127),(R Z7154 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4893,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1053,Z6091,Z1053,Z1053⟩,⟨Z2145,(R Z6779 u88 88),Z2145,Z2145⟩,⟨Z3086,(R Z7279 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5332 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z6270,Z1280,Z1280⟩,⟨Z2351,Z6897,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7500 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z678,(R (R Z5606 u32 32) u96 96),Z678,Z678⟩,⟨(R (R Z1547 u90 90) u96 96),Z6482,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),(R Z7002 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,Z7657,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,Z5991,Z960,Z960⟩,⟨Z2022,Z6707,Z2022,Z2022⟩,⟨(R u49 Z2917 49),(R Z7185 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z5107 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1084,Z6132,Z1084,Z1084⟩,⟨(R u108 Z2175 108),(R Z6802 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3114 108),Z7349,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5418 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1382,Z6335,Z1382,Z1382⟩,⟨Z2375,Z6921,Z2375,Z2375⟩,⟨(R u127 Z3296 127),(R Z7521 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z707,(R (R Z5735 u32 32) u96 96),Z707,Z707⟩,⟨(R (R (R (R Z1759 u97 97) u100 100) u102 102) u114 114),Z6540,(R (R (R (R Z1759 u97 97) u100 100) u102 102) u114 114),(R (R (R (R Z1759 u97 97) u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2636 113),(R Z7047 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3665,Z7693,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4781,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z6026,Z979,Z979⟩,⟨(R u38 (R u36 Z2043 36) 38),(R Z6734 u88 88),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨Z2977,(R (R Z7212 u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),Z5183,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,Z6159,Z1167,Z1167⟩,⟨(R u108 Z2224 108),Z6830,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3165 127),Z7396,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5517 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z6376 u88 88) u104 104),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2401,(R Z6946 u88 88),Z2401,Z2401⟩,⟨Z3417,(R Z7553 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z723,Z5826,Z723,Z723⟩,⟨(R (R Z1813 u97 97) u100 100),Z6570,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2697 u100 100) u114 114),(R (R Z7088 u88 88) u104 104),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3718,Z7737,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4851 u32 32) u96 96),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6066,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,(R Z6754 u82 82),Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R Z7248 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R (R Z5260 u32 32) u96 96),Z366,Z366⟩,⟨Z1198,(R (R Z6207 u82 82) u104 104),Z1198,Z1198⟩,⟨Z2318,(R Z6856 u104 104),Z2318,Z2318⟩,⟨(R u118 Z3220 118),Z7441,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5561 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z6434,Z1494,Z1494⟩,⟨(R u108 Z2493 108),(R Z6975 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3491,(R Z7617 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z755 79),Z5857,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,Z6607,Z1871,Z1871⟩,⟨(R u118 Z2783 118),Z7118,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3765,(R Z7769 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7839,(R u65 Z19 65)⟩,⟨Z927,Z5960,Z927,Z927⟩,⟨(R u38 Z1935 38),(R Z6652 u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2852 127),Z7160,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4897,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1064,(R Z6102 u82 82),Z1064,Z1064⟩,⟨Z2155,Z6783,Z2155,Z2155⟩,⟨Z3099,(R Z7291 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5336 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6292,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u38 Z2357 38),(R Z6902 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3261 127),(R Z7504 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z685,(R (R Z5659 u32 32) u96 96),Z685,Z685⟩,⟨(R Z1551 u90 90),Z6498,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2597 49),Z7013,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3572,Z7664,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4757 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u81 81),Z5996,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2028 u104 104),Z6719,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7192 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z281,(R (R Z5112 u26 26) u90 90),Z281,Z281⟩,⟨Z1093,Z6139,Z1093,Z1093⟩,⟨Z2179,(R Z6811 u104 104),Z2179,Z2179⟩,⟨Z3119,Z7356,Z3119,Z3119⟩⟩,⟨⟨Z503,(R (R Z5427 u26 26) u90 90),Z503,Z503⟩,⟨Z1392,(R Z6354 u88 88),Z1392,Z1392⟩,⟨Z2381,Z6928,Z2381,Z2381⟩,⟨Z3320,(R Z7525 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z711,(R (R Z5745 u32 32) u96 96),Z711,Z711⟩,⟨(R (R (R Z1763 u97 97) u102 102) u114 114),Z6546,(R (R (R Z1763 u97 97) u102 102) u114 114),(R (R (R Z1763 u97 97) u102 102) u114 114)⟩,⟨(R u36 Z2657 36),Z7058,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3680,Z7702,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4792,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z983,Z6032,Z983,Z983⟩,⟨(R u36 Z2048 36),Z6739,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2990 u26 26),(R Z7227 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5211 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z6174 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2269 108),Z6838,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3184,(R Z7401 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5525 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z6398 u88 88),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6951 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R Z7565 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),Z5830,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1819 36),(R Z6576 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2719 49),(R Z7100 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,Z7744,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4855 u32 32) u96 96),Z179,Z179⟩,⟨(R Z1021 u88 88),Z6072,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,(R Z6760 u82 82),Z2125,Z2125⟩,⟨(R u127 Z3050 127),(R Z7253 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z377,(R (R Z5264 u32 32) u96 96),Z377,Z377⟩,⟨Z1205,(R Z6219 u82 82),Z1205,Z1205⟩,⟨Z2329,(R Z6866 u104 104),Z2329,Z2329⟩,⟨Z3226,(R Z7454 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5569 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,Z6454,Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6983,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),Z5875,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1891,Z6619,Z1891,Z1891⟩,⟨(R u118 (R Z2801 u114 114) 118),Z7128,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩,⟨Z3794,(R Z7781 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z939 u17 17),Z5968,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6663,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2878,Z7171,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5062 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1074 u81 81),Z6110,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2164 108),Z6790,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,(R (R Z7313 u88 88) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5365 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,Z6310,Z1364,Z1364⟩,⟨Z2361,(R Z6907 u82 82),Z2361,Z2361⟩,⟨(R u63 Z3267 63),(R Z7509 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R (R Z5726 u32 32) u96 96),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6519,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7021 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,(R Z7672 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R Z6003 u104 104),Z971,Z971⟩,⟨(R u38 Z2034 38),Z6723,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2952 113),(R Z7199 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,(R (R Z5144 u32 32) u96 96),Z290,Z290⟩,⟨(R u118 Z1122 118),(R Z6144 u104 104),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2187,Z6818,Z2187,Z2187⟩,⟨(R u63 Z3140 63),(R Z7363 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5460 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u12 Z1404 12),(R Z6364 u88 88),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2390,Z6934,Z2390,Z2390⟩,⟨Z3327,(R (R Z7532 u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z715,(R (R Z5750 u32 32) u96 96),Z715,Z715⟩,⟨(R u36 Z1773 36),Z6555,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2669,(R Z7068 u88 88),Z2669,Z2669⟩,⟨Z3697,(R Z7714 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4813 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z987,Z6042,Z987,Z987⟩,⟨Z2084,Z6744,Z2084,Z2084⟩,⟨Z2997,(R Z7232 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5227 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1183,(R Z6190 u82 82),Z1183,Z1183⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6844,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u118 Z3208 118),(R Z7408 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u12 Z576 12),(R (R (R (R Z5535 u26 26) u32 32) u90 90) u96 96),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1480,Z6411,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R Z7590 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),Z5836,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1825 36),Z6590,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7108,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3756,(R Z7751 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4876,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1037,(R Z6076 u104 104),Z1037,Z1037⟩,⟨(R Z2133 u97 97),(R Z6765 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3061 127),(R Z7262 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z400 u88 88),Z5289,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1247,Z6242,Z1247,Z1247⟩,⟨Z2342,Z6880,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z7470 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5581 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z6459,Z1510,Z1510⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6988,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3519,Z7643,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z767 15),Z5903,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,(R Z6630 u104 104),Z1913,Z1913⟩,⟨Z2806,Z7134,Z2806,Z2806⟩,⟨Z3826,(R Z7800 u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z5978,Z949,Z949⟩,⟨Z2002,Z6692,Z2002,Z2002⟩,⟨(R u118 Z2886 118),(R Z7178 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z255,(R (R Z5077 u32 32) u96 96),Z255,Z255⟩,⟨Z1078,Z6126,Z1078,Z1078⟩,⟨Z2168,(R Z6795 u88 88),Z2168,Z2168⟩,⟨Z3110,Z7333,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5370 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z6322 u104 104),Z1375,Z1375⟩,⟨(R u38 Z2365 38),(R Z6913 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3291 127),(R Z7514 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z703,(R (R Z5730 u32 32) u96 96),Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6535,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z7035,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,Z7684,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4770 u26 26) u90 90),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z975,Z6013,Z975,Z975⟩,⟨Z2038,Z6728,Z2038,Z2038⟩,⟨(R u113 Z2958 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z297 u102 102),Z5169,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1135,Z6154,Z1135,Z1135⟩,⟨(R u108 Z2217 108),Z6825,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),(R Z7377 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5509 u26 26) u90 90),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6370 u88 88),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2397,(R Z6939 u104 104),Z2397,Z2397⟩,⟨Z3392,(R (R Z7546 u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z719,Z5820,Z719,Z719⟩,⟨Z1808,Z6560,Z1808,Z1808⟩,⟨Z2691,(R Z7083 u88 88),Z2691,Z2691⟩,⟨Z3704,Z7731,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4822 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z6058,Z1004,Z1004⟩,⟨(R Z2108 u33 33),(R Z6749 u82 82),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z7240 u82 82),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5231 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1189,(R Z6198 u82 82),Z1189,Z1189⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6849 u104 104),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u118 Z3214 118),Z7434,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R (R (R Z5539 u26 26) u32 32) u90 90) u96 96),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1490,Z6418,Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z6971,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3465,Z7604,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),Z5847,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1834 36),Z6600,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2743 113),Z7112,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3761,Z7758,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4886,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1046 u17 17),Z6086,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2141,Z6770,Z2141,Z2141⟩,⟨Z3071,(R (R Z7272 u82 82) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5316 u32 32) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6254,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z7489 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5601 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1534,(R Z6467 u104 104),Z1534,Z1534⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z6993,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,⟨Z3546,Z7648,Z3546,Z3546⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5931,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6638 u104 104),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2834 127),(R Z7145 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3831,Z7816,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3849,(R Z7829 u104 104),(R u1 Z9 1)⟩,⟨(R (R Z889 u17 17) u26 26),Z5955,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u38 Z1929 38),(R Z6644 u104 104),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2847 127),(R Z7155 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4894,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1057,Z6092,Z1057,Z1057⟩,⟨Z2146,Z6780,Z2146,Z2146⟩,⟨(R Z3092 u44 44),(R Z7280 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5333 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6272,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,Z6898,Z2352,Z2352⟩,⟨(R u127 Z3258 127),(R Z7501 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z679,(R (R Z5607 u32 32) u96 96),Z679,Z679⟩,⟨(R (R Z1548 u90 90) u96 96),Z6490,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),Z7006,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,Z7659,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,Z5992,Z961,Z961⟩,⟨(R Z2024 u104 104),Z6713,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,(R (R Z5108 u26 26) u90 90),Z268,Z268⟩,⟨Z1087,Z6134,Z1087,Z1087⟩,⟨(R u108 Z2176 108),(R Z6803 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3115,Z7350,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5419 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1387,Z6338,Z1387,Z1387⟩,⟨Z2377,Z6922,Z2377,Z2377⟩,⟨(R u127 Z3298 127),(R Z7522 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z708,(R (R Z5738 u32 32) u96 96),Z708,Z708⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6542 u104 104),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2645,(R Z7049 u82 82),Z2645,Z2645⟩,⟨Z3666,Z7694,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4785 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z6027,Z980,Z980⟩,⟨(R u38 Z2044 38),Z6736,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2987 u26 26),(R (R Z7214 u82 82) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),Z5186,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1168,Z6166,Z1168,Z1168⟩,⟨(R u108 Z2225 108),(R Z6832 u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3166 127),(R Z7398 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5518 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6378 u88 88),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6947 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3418,(R Z7556 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z730 15),Z5827,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6572,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2699 u100 100) u114 114),(R Z7089 u88 88),(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩,⟨Z3719,Z7738,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4852 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6067,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2115,(R Z6755 u82 82),Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z7249 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z369,(R (R Z5261 u32 32) u96 96),Z369,Z369⟩,⟨Z1201,(R (R Z6208 u82 82) u104 104),Z1201,Z1201⟩,⟨Z2319,Z6862,Z2319,Z2319⟩,⟨(R u118 Z3221 118),Z7444,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5562 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z6438,Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6978,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3493,Z7631,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z757 79),Z5859,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1873 38),Z6615,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 Z2788 118),(R Z7121 u104 104),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3771,(R Z7776 u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7841,(R u65 Z20 65)⟩,⟨Z934,(R Z5962 u82 82),Z934,Z934⟩,⟨(R u38 Z1937 38),Z6658,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2855,Z7162,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z4898,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1070 u81 81),(R Z6104 u82 82),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2156,Z6784,Z2156,Z2156⟩,⟨(R u108 Z3100 108),Z7297,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5337 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1287 u81 81),(R Z6294 u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2358,(R (R Z6903 u82 82) u88 88),Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R (R Z5662 u32 32) u96 96),Z688,Z688⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6507 u104 104),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7016 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,(R Z7667 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u81 81),Z5998,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,Z6720,Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z7193 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,(R (R Z5116 u32 32) u96 96),Z284,Z284⟩,⟨Z1110,Z6140,Z1110,Z1110⟩,⟨Z2180,Z6814,Z2180,Z2180⟩,⟨Z3124,Z7359,Z3124,Z3124⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5432 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1393,(R Z6358 u88 88),Z1393,Z1393⟩,⟨Z2384,Z6929,Z2384,Z2384⟩,⟨Z3323,(R Z7527 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z712,(R (R Z5747 u32 32) u96 96),Z712,Z712⟩,⟨Z1765,Z6547,Z1765,Z1765⟩,⟨(R u36 Z2664 36),Z7062,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3682,(R Z7705 u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z984,(R Z6034 u82 82),Z984,Z984⟩,⟨(R u36 Z2049 36),Z6740,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2991 u26 26),(R Z7228 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5222 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R Z6178 u82 82) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2271 108),Z6839,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3196,(R Z7403 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5527 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,Z6402,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6952 u88 88) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R Z7571 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),Z5831,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1821 36),Z6580,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2724 u54 54),Z7103,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3739,Z7745,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4856 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z6073 u104 104),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2128,(R Z6761 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3051 127),(R Z7254 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z378,(R (R Z5265 u32 32) u96 96),Z378,Z378⟩,⟨(R Z1206 u32 32),(R Z6222 u82 82),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2330,(R Z6868 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3235 63),Z7458,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5573 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,Z6455,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6984,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3500,(R Z7636 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z762 15),Z5879,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1897 u33 33),Z6620,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R Z7130 u104 104),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,⟨Z3800,Z7795,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u17 17),Z5970,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1977,Z6670,Z1977,Z1977⟩,⟨(R Z2880 u54 54),(R (R Z7174 u82 82) u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),Z5068,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1075 u81 81),(R Z6114 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2165 108),Z6792,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3107 108),(R Z7316 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5366 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,Z6311,Z1366,Z1366⟩,⟨(R u38 Z2362 38),(R Z6908 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3269 63),(R Z7511 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R Z5727 u32 32) u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6522,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z7024,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3602,Z7674,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,(R Z6004 u104 104),Z972,Z972⟩,⟨(R u36 Z2035 36),(R Z6724 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2953 113),(R (R Z7202 u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z294,(R (R Z5145 u32 32) u96 96),Z294,Z294⟩,⟨(R (R Z1123 u82 82) u88 88),Z6146,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z7367,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5461 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u12 Z1414 12),(R Z6366 u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2393,Z6935,Z2393,Z2393⟩,⟨Z3335,(R Z7536 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z716,(R (R Z5751 u32 32) u96 96),Z716,Z716⟩,⟨(R u36 Z1774 36),Z6556,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2678,(R Z7075 u104 104),Z2678,Z2678⟩,⟨Z3699,(R Z7715 u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4815 u26 26) u32 32) u90 90) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z988,(R Z6046 u88 88),Z988,Z988⟩,⟨(R Z2104 u33 33),Z6745,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3003,(R Z7235 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5228 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1185,(R Z6194 u82 82),Z1185,Z1185⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6845,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3209,(R Z7410 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z577 12),(R (R (R (R Z5536 u26 26) u32 32) u90 90) u96 96),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1481,Z6412,Z1481,Z1481⟩,⟨Z2454,Z6961,Z2454,Z2454⟩,⟨Z3458,Z7594,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z5839,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1828 36),Z6591,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7109,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3758,(R Z7753 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4877,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1038,Z6078,Z1038,Z1038⟩,⟨(R Z2134 u97 97),Z6767,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3062 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z401 u104 104),Z5299,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1248,Z6244,Z1248,Z1248⟩,⟨Z2343,Z6882,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z7471 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5583 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,Z6460,Z1520,Z1520⟩,⟨(R u113 Z2530 113),Z6989,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,Z7644,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z786 79),Z5907,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6631 u104 104),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),Z7136,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3827,(R Z7802 u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z5982,Z950,Z950⟩,⟨Z2015,Z6698,Z2015,Z2015⟩,⟨(R u118 Z2896 118),(R Z7180 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u38 Z256 38),Z5084,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1079,Z6127,Z1079,Z1079⟩,⟨Z2169,(R Z6796 u88 88),Z2169,Z2169⟩,⟨(R u108 Z3111 108),Z7334,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5371 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z6323 u104 104),Z1376,Z1376⟩,⟨(R u38 Z2366 38),(R Z6914 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3292 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,(R (R Z5731 u32 32) u96 96),Z704,Z704⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3654,Z7688,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4773 u32 32) u96 96),Z88,Z88⟩,⟨Z976,Z6014,Z976,Z976⟩,⟨Z2039,Z6730,Z2039,Z2039⟩,⟨Z2961,(R (R Z7207 u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z298 u102 102),Z5173,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1136,Z6155,Z1136,Z1136⟩,⟨(R u108 Z2218 108),Z6826,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3162 127),(R Z7379 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R (R (R Z5510 u26 26) u32 32) u90 90) u96 96),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6373 u88 88) u104 104),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6942,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3395,(R (R Z7548 u88 88) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z720,Z5823,Z720,Z720⟩,⟨Z1809,Z6566,Z1809,Z1809⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7084 u88 88),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3706,Z7733,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4823 u26 26) u90 90),Z139,Z139⟩,⟨Z1005,Z6062,Z1005,Z1005⟩,⟨(R Z2109 u33 33),(R (R Z6750 u82 82) u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z3016 u90 90) u114 114),(R (R Z7241 u82 82) u104 104),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z349,(R (R Z5232 u26 26) u90 90),Z349,Z349⟩,⟨Z1192,(R Z6200 u82 82),Z1192,Z1192⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6852,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3215,Z7435,Z3215,Z3215⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R (R (R Z5540 u26 26) u32 32) u90 90) u96 96),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1491,(R Z6422 u104 104),Z1491,Z1491⟩,⟨Z2478,Z6972,Z2478,Z2478⟩,⟨Z3467,Z7611,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),Z5853,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1837 36),(R Z6602 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2744 113),Z7114,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3762,Z7763,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4889,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1048 u17 17),Z6087,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2142,(R Z6772 u104 104),Z2142,Z2142⟩,⟨Z3073,(R (R Z7274 u82 82) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5320,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1273,Z6255,Z1273,Z1273⟩,⟨Z2348,Z6890,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z7490 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R (R Z5602 u32 32) u96 96),Z671,Z671⟩,⟨Z1535,(R Z6468 u104 104),Z1535,Z1535⟩,⟨(R u49 Z2543 49),(R Z6994 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3547,Z7649,Z3547,Z3547⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z5939,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R Z1923 u97 97),(R Z6639 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2837 127),Z7148,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3832,(R Z7819 u104 104),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7831 u104 104),(R u1 Z12 1)⟩,⟨Z917,Z5956,Z917,Z917⟩,⟨(R u38 Z1931 38),(R Z6650 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R Z7157 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4895,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1058,Z6098,Z1058,Z1058⟩,⟨Z2153,Z6781,Z2153,Z2153⟩,⟨(R Z3094 u44 44),(R Z7287 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5334 u26 26) u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6282,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u38 Z2353 38),Z6900,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3259 127),(R Z7502 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,Z5634,Z682,Z682⟩,⟨(R (R Z1549 u90 90) u96 96),Z6494,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R Z7009 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3560,(R Z7660 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u81 81),Z5994,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2025 u104 104),(R Z6714 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7190 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,(R (R Z5110 u26 26) u90 90),Z275,Z275⟩,⟨Z1088,Z6136,Z1088,Z1088⟩,⟨(R u108 Z2177 108),(R Z6805 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3116 108),Z7354,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R (R Z5420 u26 26) u32 32) u90 90) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1389,Z6346,Z1389,Z1389⟩,⟨Z2378,Z6923,Z2378,Z2378⟩,⟨(R Z3316 u96 96),(R Z7523 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z709,(R (R Z5742 u32 32) u96 96),Z709,Z709⟩,⟨(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114),(R Z6543 u104 104),(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u97 97) u100 100) u102 102) u114 114)⟩,⟨Z2647,(R Z7050 u82 82),Z2647,Z2647⟩,⟨Z3670,(R Z7698 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4786,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z981,Z6028,Z981,Z981⟩,⟨(R u38 Z2045 38),Z6737,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2988 u26 26),(R Z7216 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z5197 u32 32) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1171,(R Z6170 u82 82),Z1171,Z1171⟩,⟨Z2235,Z6835,Z2235,Z2235⟩,⟨Z3175,(R Z7399 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5521 u26 26) u32 32) u90 90) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z6386 u88 88),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6948 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,(R Z7561 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),Z5828,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6574 u104 104),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2700,(R Z7091 u88 88),Z2700,Z2700⟩,⟨Z3722,Z7740,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4853 u32 32) u96 96),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6070,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2119,(R Z6756 u82 82),Z2119,Z2119⟩,⟨(R u127 Z3045 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z372,(R (R Z5262 u32 32) u96 96),Z372,Z372⟩,⟨(R Z1203 u32 32),(R Z6210 u82 82),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2326,(R Z6863 u104 104),Z2326,Z2326⟩,⟨Z3222,(R Z7446 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5563 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1496,Z6446,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6979,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3495,Z7633,Z3495,Z3495⟩⟩,⟨⟨Z758,Z5863,Z758,Z758⟩,⟨(R u38 Z1879 38),Z6616,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u118 Z2794 118),Z7124,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3773,(R Z7778 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7850,(R u65 Z21 65)⟩,⟨Z935,(R Z5964 u82 82),Z935,Z935⟩,⟨(R u38 Z1939 38),Z6659,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2859,Z7167,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z4899,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1071 u81 81),Z6106,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2157 u44 44),(R Z6786 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3101,(R Z7308 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5339 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6302,Z1341,Z1341⟩,⟨(R u38 Z2359 38),(R Z6905 u82 82),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3264,(R Z7506 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z689,Z5689,Z689,Z689⟩,⟨Z1553,Z6510,Z1553,Z1553⟩,⟨(R u49 Z2607 49),(R Z7018 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3579,(R Z7669 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),Z6000,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 (R u36 Z2031 36) 38),Z6721,(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨(R u113 Z2946 113),(R Z7194 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z285,(R (R Z5140 u32 32) u96 96),Z285,Z285⟩,⟨(R u118 Z1111 118),(R Z6142 u104 104),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2181,Z6815,Z2181,Z2181⟩,⟨(R u63 Z3127 63),Z7361,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5457 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1394,(R Z6362 u88 88),Z1394,Z1394⟩,⟨Z2386,Z6931,Z2386,Z2386⟩,⟨Z3324,(R Z7528 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z713,(R (R Z5748 u32 32) u96 96),Z713,Z713⟩,⟨(R u36 Z1770 36),Z6548,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2666 36),Z7064,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3683,Z7708,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R Z6035 u82 82),Z985,Z985⟩,⟨Z2050,(R Z6741 u104 104),Z2050,Z2050⟩,⟨Z2992,(R Z7229 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5223 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z6182 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2274 108),(R Z6841 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3198 u54 54),(R (R Z7404 u88 88) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5528 u26 26) u90 90),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1478,Z6406,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6955 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3439,Z7577,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z744 79),Z5832,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1822 36),Z6586,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7106,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3741,(R Z7748 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4857 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,(R Z6074 u104 104),Z1023,Z1023⟩,⟨(R Z2130 u97 97),(R Z6763 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3056 127),(R Z7256 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z380,(R (R Z5266 u32 32) u96 96),Z380,Z380⟩,⟨(R Z1208 u32 32),(R Z6223 u82 82),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2331,Z6870,Z2331,Z2331⟩,⟨(R u63 Z3242 63),(R Z7461 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5577 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,Z6456,Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R Z6985 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3501,Z7639,Z3501,Z3501⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5895,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1911,Z6626,Z1911,Z1911⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z7131,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩,⟨Z3806,(R Z7797 u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3873,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z941 u17 17),(R Z5974 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1978,Z6690,Z1978,Z1978⟩,⟨(R Z2883 u54 54),(R Z7176 u82 82),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z244,Z5069,Z244,Z244⟩,⟨Z1076,Z6118,Z1076,Z1076⟩,⟨(R u108 Z2166 108),(R Z6793 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3108,(R Z7317 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5368 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6314,Z1369,Z1369⟩,⟨(R u38 Z2363 38),(R Z6909 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3270 63),(R Z7512 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R (R Z5728 u32 32) u96 96),Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6530,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z7031,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,Z7675,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4768,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z973,Z6007,Z973,Z973⟩,⟨(R u36 Z2036 36),Z6725,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2955 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5147 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,Z6147,Z1129,Z1129⟩,⟨(R Z2212 u44 44),Z6820,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z7370 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5462 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z6367 u88 88),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R Z2395 u102 102),Z6936,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3375,(R (R Z7539 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z717,Z5817,Z717,Z717⟩,⟨Z1785,Z6558,Z1785,Z1785⟩,⟨Z2680,Z7078,Z2680,Z2680⟩,⟨Z3701,Z7727,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4818 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z6050,Z989,Z989⟩,⟨(R Z2105 u33 33),Z6747,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3012 u114 114),(R Z7238 u82 82),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5229 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1186,(R Z6195 u82 82),Z1186,Z1186⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6847,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u118 Z3211 118),Z7423,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R (R Z5537 u26 26) u32 32) u90 90) u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1482,Z6414,Z1482,Z1482⟩,⟨(R Z2475 u44 44),(R Z6964 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3460,Z7596,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z5840,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1830 36),Z6598,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2738 113),Z7110,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3759,Z7755,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4879,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1044 u17 17),Z6079,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2135 u97 97),Z6768,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3063 127),(R Z7268 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5303,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1256 u17 17) u26 26),Z6246,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2344,(R Z6884 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z7473 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5587 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1521 u26 26) u32 32),Z6462,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 Z2531 113),Z6991,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,(R Z7645 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z788 79),Z5911,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6632 u104 104),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2815 63),(R Z7138 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3829,Z7805,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z951,Z5984,Z951,Z951⟩,⟨Z2016,Z6699,Z2016,Z2016⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7181 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5091 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1081,Z6130,Z1081,Z1081⟩,⟨(R u108 Z2173 108),(R Z6797 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3112,(R Z7336 u104 104),Z3112,Z3112⟩⟩,⟨⟨Z455,Z5393,Z455,Z455⟩,⟨Z1377,Z6326,Z1377,Z1377⟩,⟨(R u38 Z2368 38),(R Z6916 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3293 127),(R Z7518 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z705,(R (R Z5733 u32 32) u96 96),Z705,Z705⟩,⟨(R u38 (R u36 Z1723 36) 38),Z6538,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2634 113),(R Z7043 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3656,Z7689,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4777,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z977,Z6018,Z977,Z977⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z6731 u82 82),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,⟨Z2965,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z299 u102 102),Z5174,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1141,Z6156,Z1141,Z1141⟩,⟨(R u108 Z2219 108),Z6828,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3163 127),(R Z7380 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5514 u26 26) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z6374 u88 88) u104 104),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),Z6943,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3399,(R (R Z7549 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z721,Z5824,Z721,Z721⟩,⟨Z1810,Z6567,Z1810,Z1810⟩,⟨(R Z2695 u114 114),(R Z7085 u88 88),(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3713,(R Z7734 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4827 u32 32) u96 96),Z141,Z141⟩,⟨Z1006,Z6063,Z1006,Z1006⟩,⟨Z2110,(R Z6752 u82 82),Z2110,Z2110⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z7244 u82 82),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z353,(R (R Z5236 u32 32) u96 96),Z353,Z353⟩,⟨Z1194,(R Z6202 u82 82),Z1194,Z1194⟩,⟨Z2295,Z6853,Z2295,Z2295⟩,⟨(R u118 Z3217 118),Z7436,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R (R (R Z5541 u26 26) u32 32) u90 90) u96 96),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1492,(R Z6423 u104 104),Z1492,Z1492⟩,⟨(R Z2479 u44 44),Z6973,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3488,(R Z7614 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),Z5854,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z6603 u104 104),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2745 113),Z7115,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3763,Z7765,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4890,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1051,Z6088,Z1051,Z1051⟩,⟨Z2143,Z6775,Z2143,Z2143⟩,⟨Z3082,(R (R Z7275 u82 82) u104 104),Z3082,Z3082⟩⟩,⟨⟨Z406,(R (R Z5328 u26 26) u90 90),Z406,Z406⟩,⟨Z1274,Z6256,Z1274,Z1274⟩,⟨Z2349,Z6891,Z2349,Z2349⟩,⟨(R u127 Z3254 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R (R Z5604 u32 32) u96 96),Z676,Z676⟩,⟨Z1536,Z6470,Z1536,Z1536⟩,⟨(R u49 Z2544 49),Z6997,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3551,Z7651,Z3551,Z3551⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5943,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R u38 Z1925 38),(R Z6640 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2840 127),Z7151,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3842,(R Z7820 u104 104),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3858,Z7837,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z922,Z5959,Z922,Z922⟩,⟨(R u38 Z1933 38),(R Z6651 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),Z7159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4896,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,Z6099,Z1063,Z1063⟩,⟨Z2154,Z6782,Z2154,Z2154⟩,⟨(R Z3096 u44 44),(R Z7289 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5335 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6290,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u38 Z2356 38),(R Z6901 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3260 127),(R Z7503 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z683,(R (R Z5655 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1550 u96 96),Z6495,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2594,Z7012,Z2594,Z2594⟩,⟨Z3561,Z7663,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z965 u81 81),Z5995,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2027 u104 104),Z6716,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7191 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z276,(R (R Z5111 u26 26) u90 90),Z276,Z276⟩,⟨Z1090,Z6138,Z1090,Z1090⟩,⟨(R u108 Z2178 108),Z6808,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3117 108),(R Z7355 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z492,(R (R Z5424 u26 26) u90 90),Z492,Z492⟩,⟨Z1390,(R Z6350 u88 88),Z1390,Z1390⟩,⟨Z2380,(R Z6925 u104 104),Z2380,Z2380⟩,⟨Z3317,(R (R Z7524 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z710,(R (R Z5744 u32 32) u96 96),Z710,Z710⟩,⟨(R (R (R Z1762 u97 97) u100 100) u114 114),(R Z6544 u104 104),(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R (R Z1762 u97 97) u100 100) u114 114)⟩,⟨(R u36 Z2655 36),(R Z7052 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3672,Z7701,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4788 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,Z6030,Z982,Z982⟩,⟨(R u36 Z2047 36),Z6738,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2989 u26 26),(R Z7226 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5208 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,(R Z6172 u82 82),Z1174,Z1174⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,⟨Z3177,(R Z7400 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5524 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R Z6390 u88 88),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6949 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3432,(R Z7563 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),Z5829,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1817 u97 97),(R Z6575 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2713 49),(R Z7094 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3724,(R Z7741 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4854 u32 32) u96 96),Z173,Z173⟩,⟨(R Z1020 u82 82),Z6071,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2121,(R (R Z6757 u82 82) u104 104),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z7251 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z375,(R (R Z5263 u32 32) u96 96),Z375,Z375⟩,⟨(R Z1204 u32 32),(R Z6218 u82 82),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2327,(R Z6865 u104 104),Z2327,Z2327⟩,⟨(R u118 Z3223 118),Z7450,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5568 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,Z6450,Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6982,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,Z7634,Z3496,Z3496⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5866,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1880 38),Z6618,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z7125,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,⟨Z3774,(R Z7779 u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u17 17),Z5966,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u38 Z1942 38),Z6662,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2877,Z7169,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),Z4900,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1072 u81 81),Z6107,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2163 108),Z6789,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3105 108),(R Z7310 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5341 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6306,Z1343,Z1343⟩,⟨Z2360,(R Z6906 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3265 63),(R Z7508 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R (R Z5725 u32 32) u96 96),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6518,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7019 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,(R Z7670 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z6002 u104 104),Z970,Z970⟩,⟨(R u38 Z2032 38),Z6722,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2947 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z287,(R (R Z5143 u32 32) u96 96),Z287,Z287⟩,⟨(R u118 Z1112 118),(R Z6143 u104 104),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2182,Z6817,Z2182,Z2182⟩,⟨(R u63 Z3128 63),Z7362,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5459 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u12 Z1402 12),(R Z6363 u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2387,(R Z6932 u88 88),Z2387,Z2387⟩,⟨Z3325,(R Z7530 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z714,(R (R Z5749 u32 32) u96 96),Z714,Z714⟩,⟨(R u36 Z1772 36),Z6554,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2667 36),Z7067,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3684,(R Z7712 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4802 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R Z6036 u82 82),Z986,Z986⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨Z2994,(R (R Z7231 u82 82) u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5224 u26 26) u32 32) u90 90) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z6186 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2280 108),Z6842,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3201 u54 54),(R Z7407 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R (R Z5534 u26 26) u32 32) u90 90) u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1479,Z6410,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6956 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,Z7589,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),Z5834,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1824 36),Z6587,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7107,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3749,(R Z7750 u104 104),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4858 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1025,(R Z6075 u104 104),Z1025,Z1025⟩,⟨(R Z2131 u97 97),Z6764,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3057 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,(R (R Z5267 u32 32) u96 96),Z390,Z390⟩,⟨Z1235,(R Z6230 u82 82),Z1235,Z1235⟩,⟨Z2338,Z6873,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7464,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5580 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1509,Z6458,Z1509,Z1509⟩,⟨(R u49 Z2518 49),Z6986,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,Z7640,Z3517,Z3517⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z5899 u88 88),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1912,Z6627,Z1912,Z1912⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z7133,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩,⟨Z3823,(R Z7799 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z948,(R Z5976 u88 88),Z948,Z948⟩,⟨Z2001,Z6691,Z2001,Z2001⟩,⟨Z2884,(R Z7177 u82 82),Z2884,Z2884⟩⟩,⟨⟨Z247,(R (R Z5074 u26 26) u90 90),Z247,Z247⟩,⟨Z1077,Z6122,Z1077,Z1077⟩,⟨Z2167,(R Z6794 u88 88),Z2167,Z2167⟩,⟨(R u108 Z3109 108),(R Z7319 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5369 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z6318,Z1371,Z1371⟩,⟨Z2364,(R (R Z6910 u82 82) u104 104),Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z7513 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,(R (R Z5729 u32 32) u96 96),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6534,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z7033,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3620,Z7677,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z974,Z6008,Z974,Z974⟩,⟨(R u36 Z2037 36),Z6727,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2956 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u102 102),Z5166,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1130,Z6153,Z1130,Z1130⟩,⟨(R Z2214 u44 44),(R Z6822 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),Z7374,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R (R Z5463 u32 32) u96 96),Z512,Z512⟩,⟨Z1429,(R Z6368 u88 88),Z1429,Z1429⟩,⟨(R Z2396 u102 102),Z6937,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3378,(R Z7542 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z718,Z5819,Z718,Z718⟩,⟨(R Z1791 u33 33),Z6559,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2682,Z7081,Z2682,Z2682⟩,⟨Z3703,Z7729,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4819 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z990,Z6054,Z990,Z990⟩,⟨(R Z2107 u33 33),(R Z6748 u82 82),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z7239 u82 82),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5230 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1188,(R Z6196 u82 82),Z1188,Z1188⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6848,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u118 Z3212 118),(R Z7427 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R (R (R (R Z5538 u26 26) u32 32) u90 90) u96 96),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1483,Z6416,Z1483,Z1483⟩,⟨(R Z2476 u44 44),Z6970,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3464,(R Z7598 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z749 79),Z5843,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1831 36),Z6599,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2739 113),(R Z7111 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3760,Z7756,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,Z4883,Z194,Z194⟩,⟨(R Z1045 u17 17),Z6085,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2136,Z6769,Z2136,Z2136⟩,⟨Z3068,(R Z7269 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5313 u26 26) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6248,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2345,(R Z6887 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7487,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5600 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z6466 u104 104),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2534 113),Z6992,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3545,Z7646,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z793 79),Z5915,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6637 u104 104),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2826 63),Z7144,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3830,Z7812,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z5990,Z952,Z952⟩,⟨Z2019,Z6706,Z2019,Z2019⟩,⟨Z2912,(R Z7184 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),(R (R (R (R Z5104 u26 26) u32 32) u90 90) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1082,Z6131,Z1082,Z1082⟩,⟨(R u108 Z2174 108),(R (R Z6799 u88 88) u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u108 Z3113 108),Z7340,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z459,Z5408,Z459,Z459⟩,⟨Z1381,Z6334,Z1381,Z1381⟩,⟨Z2371,Z6920,Z2371,Z2371⟩,⟨(R u127 Z3295 127),(R Z7519 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z706,(R (R Z5734 u32 32) u96 96),Z706,Z706⟩,⟨(R u38 (R u36 Z1725 36) 38),Z6539,(R u38 (R u36 Z1725 36) 38),(R u38 (R u36 Z1725 36) 38)⟩,⟨(R u113 Z2635 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,(R Z7690 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4780,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,Z6019,Z978,Z978⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6733,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨Z2966,(R (R Z7211 u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z5180,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1153,Z6158,Z1153,Z1153⟩,⟨(R u108 Z2223 108),Z6829,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3164 127),Z7387,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5516 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6375 u88 88) u104 104),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2400 u102 102),Z6945,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3412,(R (R Z7551 u88 88) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z722,Z5825,Z722,Z722⟩,⟨(R (R Z1812 u97 97) u100 100),Z6568,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2696 u100 100) u114 114),(R Z7087 u88 88),(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3716,Z7735,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4845,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z1016,Z6064,Z1016,Z1016⟩,⟨Z2112,(R Z6753 u82 82),Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z7245 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z365,(R (R Z5247 u32 32) u96 96),Z365,Z365⟩,⟨Z1195,(R (R Z6206 u82 82) u104 104),Z1195,Z1195⟩,⟨Z2300,Z6855,Z2300,Z2300⟩,⟨(R u118 Z3218 118),(R Z7437 u104 104),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5559 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1493,Z6426,Z1493,Z1493⟩,⟨(R u108 Z2492 108),Z6974,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3489,(R Z7615 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),Z5855,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6604 u104 104),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u118 Z2781 118),Z7117,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3764,Z7767,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4892,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1052,Z6090,Z1052,Z1052⟩,⟨Z2144,Z6776,Z2144,Z2144⟩,⟨Z3084,(R (R Z7277 u82 82) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z5329 u26 26) u32 32) u90 90) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1277,(R Z6267 u104 104),Z1277,Z1277⟩,⟨(R u38 Z2350 38),(R Z6894 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),(R Z7498 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z677,(R (R Z5605 u32 32) u96 96),Z677,Z677⟩,⟨Z1546,Z6478,Z1546,Z1546⟩,⟨(R u49 Z2545 49),Z6998,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3553,(R Z7653 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R Z887 u17 17),Z5951,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u38 Z1926 38),(R Z6642 u104 104),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2841 127),(R Z7152 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3847,(R Z7822 u104 104),Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39950 ok39950)
