import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 8560199080687033729084) (lf 57349)) (node (lf 1008911880453062800) (lf 1116971880478769168) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 100949364644900102929432590) (lf 1117005965339246668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 7748299118475156291592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622097) (lf 123151745384472) (lf 35737416622097) (lf 35737416622097)) (node (lf 6241820693) (lf 860288693024784392) (lf 6241820693) (lf 6241820693)) (node (lf 13724936101522781798484) (lf 7453151215494289850380) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 1008913529384468508) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109995) (lf 9150593952646429409308) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 105014500917286) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 8560136008302017871892) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 138551552344140) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953868503918561476612) (lf 12885524544) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13060808272824844976194) (lf 990900776048754758) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178773) (lf 891813885987192880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3342675) (lf 8560280149878373056580) (lf 1597579)) (node (lf 319497) (lf 927827290380009496) (lf 319497) (lf 319497)) (node (lf 62128917192783) (lf 1117015860944044108) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 846751500763267080) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416606357) (lf 1080987063388209176) (lf 12416606357) (lf 12416606357)) (node (lf 990909030104334484) (lf 1044909887320481800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 76973598965772) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 954870335600754742) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548475) (lf 117659421818926) (lf 1548475) (lf 1548475)) (node (lf 53332555702301) (lf 945849386612178986) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 945837293393559572) (lf 2023647) (lf 2023647))) (node (node (lf 121508719763613) (lf 1008923977362178134) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393151111) (lf 7896161332227578953792) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 111058459811914) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 990899676335603760) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3342685) (lf 1044946171472969802) (lf 13221568645)) (node (lf 1400875) (lf 1116992771199516696) (lf 1400875) (lf 1400875)) (node (lf 131955422773392) (lf 9150593980134220103758) (lf 131955422773392) (lf 131955422773392)) (node (lf 111225898279995991999184944) (lf 828737106011947016) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 864776895462899740) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 891789698409218060) (lf 5839167513) (lf 5839167513)) (node (lf 2056315) (lf 7453376395475658784780) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 9150449851752004452406) (lf 516155) (lf 516155)) (node (lf 123709890928797) (lf 7248535600) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050873) (lf 7674674288259443916838) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 864770297587499024) (lf 188431) (lf 188431)) (node (lf 129207314768011) (lf 16912449612) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040927463) (lf 122609640308818) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 114356994572336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3260777) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349415) (lf 1080969471201902616) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929206034056162730178) (lf 9298276023513268551766) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429036952849072140) (lf 116553870237720) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524816023577) (lf 963856087936237596) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 105013292957716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 1044912087149379596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 15033720928) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151800) (lf 12482871354) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 945863680263340100) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 1044928579018031146) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 105562780467216) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140421) (lf 131955757547606) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117024664621465828) (lf 6789032397843495747592) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195205) (lf 882803391284674610) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 9518817189505810874372) (lf 3539279) (lf 7674755369545411149892) (lf 9518817189505810874372)) (node (lf 19596607492) (lf 9298113855443775946768) (lf 19596607492) (lf 19596607492)) (node (lf 131405666967751) (lf 1080980466318344268) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 666607519426314248) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 954876376337989656) (lf 7583834161) (lf 7583834161)) (node (lf 64327672045637) (lf 891817738707189768) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 6789149493632830849036) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 878307492130979886) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 7084369475098456277038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 882810541465698342) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 8117450179329202356244) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 1008919579315667022) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125908377182341) (lf 119859653066816) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 108859436556358) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 990893079265738800) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3277145) (lf 107759925035076) (lf 1089541)) (node (lf 3825524745) (lf 1116978477548142616) (lf 3825524745) (lf 3825524745)) (node (lf 53331750395921) (lf 1135043453861691468) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 945830694041813000) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940485) (lf 878301992559493136) (lf 9731940485) (lf 9731940485)) (node (lf 12349489300) (lf 1135039055815114776) (lf 12349489300) (lf 12349489300)) (node (lf 5839151127) (lf 105012488142856) (lf 5839151127) (lf 5839151127)) (node (lf 8121131113) (lf 7231952416195958210572) (lf 8121131113) (lf 8121131113))) (node (node (lf 10182981046451145187332) (lf 1116999922186387510) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16980091067) (lf 136351119769646) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556701) (lf 107764957872176) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 81371645968404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 1008926176385433690) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575395639430) (lf 8265105220901695832128) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 860261) (lf 990906273606893648) (lf 860261) (lf 860261)) (node (lf 3424553) (lf 1044943972181000240) (lf 3424553) (lf 3424553)))) (node (node (node (lf 882786900221427845) (lf 3440993) (lf 945870278205522000) (lf 882786900221427845)) (node (lf 11745452171) (lf 102259682131992) (lf 11745452171) (lf 11745452171)) (node (lf 50033618231379) (lf 8265123246295321624660) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279994892218925104) (lf 846751504521461768) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13892706443) (lf 1135014318145765392) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925142) (lf 9150449837458353291292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 1004417075508805644) (lf 8120967253) (lf 8120967253)) (node (lf 8255135803) (lf 8117477196528920117260) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 117659958689846) (lf 1564859) (lf 1564859)) (node (lf 1008927827197329564) (lf 882810542271004722) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018097) (lf 8560172046994641551398) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 981863889643962384) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 123159127523406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 122610311331932) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 120953527566384) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 13825064984) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 9298240000213807661152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 8117504215927661133832) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697059469) (lf 119859854393368) (lf 114908697059469) (lf 114908697059469)) (node (lf 136902151184567) (lf 1116978477548535836) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 882786897200971796) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 828743699055116308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 16644333688) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 131953878499386) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095471648) (lf 1044942878508122180) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 7453313361573549899818) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 9664299024) (lf 2214797329) (lf 2214797329)) (node (lf 51132727140365) (lf 131956025983066) (lf 51132727140365) (lf 51132727140365)) (node (lf 136355549880550) (lf 8117197971152999383048) (lf 136355549880550) (lf 136355549880550)) (node (lf 3342661) (lf 7231970454783723536440) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 909834884116725828) (lf 1335429)) (node (lf 127005875364007) (lf 9150548910053085855760) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 1008923970718318668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314358860) (lf 7674593206973476683784) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 1378164161762451474) (lf 1008922871206674456) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 121510330785989) (lf 909801897895477256) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 828739301008605196) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311931) (lf 864786791067549742) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 945860936248999974) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 7674755343157132083220) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 1135020368882270286) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026937276495052932) (lf 138551351017536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 945866978798223434) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 882808885621522480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 7748569370736682729546) (lf 1409392645)) (node (lf 401417) (lf 95662612267032) (lf 401417) (lf 401417)) (node (lf 12396644407632502292496) (lf 9298113889528636407886) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1974385) (lf 74774575710216) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 107212048007184) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 7822203199355556839452) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 105012488208392) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 828739304498331660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 927848738104918074) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 9298113871936450363438) (lf 12953559197) (lf 12953559197)) (node (lf 105181121531399715726983196) (lf 111057050353712) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067553) (lf 891803990382477350) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 1080987068958376032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385855918146) (lf 9298276011418640646208) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852564549) (lf 114356457824336) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 990902974870536240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 990907373990936658) (lf 4764852231)) (node (lf 12684976269) (lf 1135009369000722456) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 8265123247394833252438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 8560172030501967134728) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 107214866432024) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4362543159) (lf 116558702215196) (lf 4362543159) (lf 4362543159)) (node (lf 1549304248956272724) (lf 1044912086343737356) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980598971) (lf 8117504218126684389388) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910025) (lf 1597516) (lf 1677910025) (lf 1677910025)) (node (lf 96716463925156082222497824) (lf 1008906378532192310) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135030266232471708) (lf 101162318291000) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17248952513) (lf 909818391442309158) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 7895909104260166680592) (lf 1269903) (lf 1269903)) (node (lf 59928820162635) (lf 117661971955796) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 127558314983528) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 7785513008) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 15033171992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 666607518017028104) (lf 7852433491) (lf 7852433491)) (node (lf 16846315699) (lf 8560235080896750436360) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817677) (lf 138551552344088) (lf 114909770817677) (lf 114909770817677)) (node (lf 33539064487979) (lf 8265096193911231774748) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 945837291984273428) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 936830091722620948) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111123) (lf 116559171977292) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1116994970222952506) (lf 680003) (lf 680003)) (node (lf 1013431976714698912) (lf 107759388057668) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293453) (lf 882803388063301680) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 119856431841296) (lf 6509830161) (lf 6509830161)) (node (lf 59928551661581) (lf 136354475212896) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 666607514862911496) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 7674728341350577111096) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 936856481880997956) (lf 1335431)) (node (lf 1035927981061849222) (lf 837755296490422296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 1008926169741606988) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 8560054936911655288840) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3359103) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308953267) (lf 1080981565829988376) (lf 16308953267) (lf 16308953267)) (node (lf 120960574963908) (lf 1004418174752014344) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577880279) (lf 945832893065068556) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 878307492667850806) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656064114716) (lf 9150449847353957941294) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 53332555767885) (lf 105014501474342) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056431) (lf 8560226080294565445652) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 1080980471888609364) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 1080969471202000960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925283) (lf 1044946171204460618) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 1044938474622779440) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 8560235117180634153034) (lf 4630683653)) (node (lf 860169) (lf 864791188308672536) (lf 860169) (lf 860169)) (node (lf 132505178595473) (lf 9298122896727891165262) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 7231952413996934955016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3154239495) (lf 954870333050617872) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957927) (lf 102265050841116) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 860278797688422412) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477880) (lf 8117450174931155845132) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 1080971125435793466) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 105565330604086) (lf 2072765) (lf 2072765)) (node (lf 139103053766869) (lf 120952655151152) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 1044926379994775590) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 99740291233317385788735498) (lf 14630469708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15571132612) (lf 1044950575089516626) (lf 15571132612) (lf 15571132612)) (node (lf 3309875) (lf 945870276460675120) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 1044956067077619804) (lf 11208302727)) (node (lf 12617859212) (lf 954868679756480536) (lf 12617859212) (lf 12617859212)) (node (lf 118211795902611) (lf 9150593984532266614870) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663492304) (lf 891787500258377736) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 44533509398541) (lf 1597464) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639543) (lf 131951865233436) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 122604942622732) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 945832895347048460) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410069) (lf 14362632278) (lf 3825410069) (lf 3825410069)) (node (lf 96718788228421268019740704) (lf 864793388137316410) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778327) (lf 1004411581708681284) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 1044926380263669798) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 7822203192758487072784) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 136353669906516) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 14966227052) (lf 8121098345) (lf 8121098345)) (node (lf 3506497) (lf 7748461271151486107698) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9664798854) (lf 3178869) (lf 9664798854) (lf 9664798854)) (node (lf 8781505959233624260750) (lf 113254932774936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 860280996443275272) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 1044909888126124040) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936828446616682632) (lf 107212853313564) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916399648923) (lf 9150548916650155622428) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 1044957719029415956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 81371645476884) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 123158389325900) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8855446063959214129210) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 909835982755938374) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 1044932977064558640) (lf 3440913) (lf 3440913))) (node (node (lf 15100813469) (lf 138548129792016) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 138555109113976) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 7231790284410349322248) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 909828287046959160) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 8117504244514963456060) (lf 155653)) (node (lf 1368227) (lf 7896161305839299887120) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 963886874261880908) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722712141) (lf 8117233999950018412552) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885902347) (lf 3342709) (lf 2885902347) (lf 2885902347)) (node (lf 62126769446959) (lf 131948912148504) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 882810539452432392) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250566740) (lf 8559955859918876213260) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1812111379) (lf 1080971123422527516) (lf 1812111379) (lf 1812111379)) (node (lf 138001260044443) (lf 9150666010240467468316) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 860285396503117862) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7453367392674450538516) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 954876383787122766) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512599404548) (lf 113262583201856) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892581) (lf 1044943972181000255) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 909828284765110320) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3178841) (lf 990899677409542212) (lf 1335443)) (node (lf 860199) (lf 954848888546885656) (lf 860199) (lf 860199)) (node (lf 53331750412305) (lf 1135030259721961548) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 882780298319101960) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940491) (lf 107212047581200) (lf 9731940491) (lf 9731940491)) (node (lf 12685041813) (lf 1117015860944044056) (lf 12685041813) (lf 12685041813)) (node (lf 120960574849172) (lf 1044940126038065160) (lf 120960574849172) (lf 120960574849172)) (node (lf 9150697582724241866934) (lf 6789203536828359393292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046451145187346) (lf 1008913531129298998) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685107357) (lf 119858445107246) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057693) (lf 105015306240048) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 990873289667346452) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 1080981571400237142) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575865442498) (lf 8265096213702441074752) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 122609103437898) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1044942872669356080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 1044946172009840714) (lf 10000375941)) (node (lf 1342130966160039946) (lf 1135007169977434136) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1080987069898670224) (lf 9150666037728258162766) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225344864161882050265136) (lf 7674692286165279014920) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11745239183) (lf 1080953530431176720) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967255) (lf 909804096918732812) (lf 8120967255) (lf 8120967255)) (node (lf 8389615731) (lf 8560181039900245147660) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 954868685058244672) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 9298023804341949300790) (lf 516151) (lf 516151)) (node (lf 139103322218653) (lf 12818743344) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050865) (lf 8560118003799113007142) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 9663873040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 116562057658446) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577798375) (lf 1044956066809110620) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 1044950569250865200) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349391) (lf 1116998268757737496) (lf 26941189349391) (lf 26941189349391)) (node (lf 8043744303020015894674) (lf 8855446081551400173658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 909801898767892488) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072136) (lf 116561319460888) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 981870486714155036) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357895706) (lf 81370236190740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 76973599457292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 15033983072) (lf 6107144219) (lf 6107144219)) (node (lf 9445602264933595545760) (lf 116560715481146) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1827023) (lf 1004418178778546244) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 93465736511530) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 864770298393133072) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162629) (lf 136353804124246) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465828) (lf 7231754255613330292744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227973) (lf 891810590539431986) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7748542345840383574084) (lf 1106053)) (node (lf 1368103) (lf 8043744265628499492880) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 1117009263874179148) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144652) (lf 747672308155727880) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 981897974504865816) (lf 7583703057) (lf 7583703057)) (node (lf 51132995510293) (lf 891787499385962504) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896983) (lf 7231871351402665394188) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 7084387489496965791790) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555816989) (lf 882796792805621798) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 882786898073387028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358554259650) (lf 123158187999296) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876131) (lf 122608835002438) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 1044936275599491120) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3293529) (lf 8560199086184591867974) (lf 1409359877)) (node (lf 7046897703) (lf 1134992876326060056) (lf 7046897703) (lf 7046897703)) (node (lf 62127843418129) (lf 7896161339924160348238) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 990866690986606600) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 878304191582781456) (lf 10537279629) (lf 10537279629)) (node (lf 12617924756) (lf 1135043453861691416) (lf 12617924756) (lf 12617924756)) (node (lf 135804116164807) (lf 74774039224328) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 7453313345080875483148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 10537312403) (lf 10537312403)) (node (lf 1581245) (lf 138550143057966) (lf 1581245) (lf 1581245)) (node (lf 68725718491165) (lf 107758515421232) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 828753594659766310) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 1117012567442522202) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 8855401031261475225664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 1004423677142073424) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 108858899480624) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3473761) (lf 990906274479308880) (lf 1105927)) (node (lf 15772016811) (lf 954865381221548056) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222141603906) (lf 8855446078252865290324) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192074449) (lf 7453367386077380771848) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222791) (lf 107212852920344) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 9298023790048298139676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 945832893937762316) (lf 6510256153) (lf 6510256153)) (node (lf 16980599027) (lf 8560199054298754662412) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1116999922857476160) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 123157516910646) (lf 1564855) (lf 1564855)) (node (lf 9298167940976811344028) (lf 882803389875388466) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249018081) (lf 882796793678037030) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 1008885487810838544) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 131955220676686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 120954064461916) (lf 16040911015) (lf 16040911015)) (node (lf 3178813) (lf 120954064437296) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1677795333) (lf 3342701) (lf 1677795333) (lf 1677795333)) (node (lf 91277957943849737030778894) (lf 14227767320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 9298276029010826690656) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 8560226073697495678984) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059465) (lf 123158389325848) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 1134992876326453276) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 891794096455729172) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 846758097833033748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 16644595832) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 136351925076026) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1044942872669577284) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293449) (lf 7674674290458467172394) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 59928820162573) (lf 136354072559706) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355549880548) (lf 8559919828922833928200) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162439) (lf 7453331383668640809016) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 909834884653596740) (lf 1597573)) (node (lf 819750800901554310) (lf 9298122862643030704144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092566125297806) (lf 1080981565829988428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8117315064743311228936) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 1378164162030886930) (lf 1080980466318344216) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 121510330785941) (lf 936823495659749384) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 882782497342357516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 1080971124630487086) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 7822284274044454305838) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 945847187588923430) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105567) (lf 7748542319452104507412) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 963886881576763476) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 963875879145537600) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 990902975072010314) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 909830483788398640) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3473755) (lf 8117504252211544850506) (lf 106501)) (node (lf 860209) (lf 1080959575597105176) (lf 860209) (lf 860209)) (node (lf 12396716473473078771728) (lf 8043744299713359953998) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 7674647250169005228040) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 3154255887) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 8855220867485170778140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 74774576095240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956185273) (lf 7453367388276404027404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295474325) (lf 954870335869190202) (lf 14295474325) (lf 14295474325)) (node (lf 16980123837) (lf 8855401021365870575662) (lf 16980123837) (lf 16980123837)) (node (lf 123709890978005) (lf 115461539381296) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067521) (lf 936839987327270950) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 1117015865977405536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99739700883462732043010058) (lf 13825065036) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 122609506025552) (lf 958565) (lf 958565)) (node (lf 3326251) (lf 1044946171204288560) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 1044950569519480914) (lf 4765048839)) (node (lf 12617859212) (lf 12885426200) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222074355730) (lf 8855419057754612645974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507124957392) (lf 882780301003620360) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187857) (lf 105564055535640) (lf 1187857) (lf 1187857)) (node (lf 35737953558553) (lf 117658213859356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145634328) (lf 1044912086343999500) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846315739) (lf 8560226075896518934540) (lf 16846315739) (lf 16846315739))) (node (node (lf 2214797333) (lf 13826023502) (lf 2214797333) (lf 2214797333)) (node (lf 96718788228421268288241712) (lf 8855446061760190873654) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826911) (lf 882808887433527356) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 8560226090190170095654) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 8855139796094808195088) (lf 1564827) (lf 1564827)) (node (lf 44535388921869) (lf 119860995244116) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 127556167565416) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 7231952437086679138354) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 16107044888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 1004384089891045384) (lf 5704933397) (lf 5704933397)) (node (lf 16309182643) (lf 945830696323792904) (lf 16309182643) (lf 16309182643))) (node (node (lf 114909770817673) (lf 878301993364799516) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439015923739) (lf 9298113862040845713436) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 990873288258060308) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946140) (lf 990873288056373268) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111115) (lf 116561319460940) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 8265096210403906191418) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 122608700719172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 936846584397054000) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 123154966773776) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468941) (lf 138553498501216) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 6567707497755597504520) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 882806689282687032) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 936856482417868868) (lf 1597575)) (node (lf 8486322024707295297670) (lf 864776894657298456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412365) (lf 1080983764853276748) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449731119) (lf 765686711228645384) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308986035) (lf 1117010363385823256) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 990896930509520904) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880247) (lf 990868890009862156) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 13087719478) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 9298023799943902789678) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057749) (lf 91267250511910) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 936830093601931284) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 1117009268907638868) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 1116998268757835840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 1044957722653294666) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 103361341259824) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3244381) (lf 945866979670638666) (lf 565253)) (node (lf 7046832137) (lf 12214255640) (lf 7046832137) (lf 7046832137)) (node (lf 132506252353681) (lf 8855419053356566134862) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186161) (lf 7674674271766769500168) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301723143) (lf 963877532305375248) (lf 5301723143) (lf 5301723143)) (node (lf 101717107957911) (lf 7822257242551085383708) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 882810539720867852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708339384) (lf 8560172032700990390284) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1677910023) (lf 1116999922454822970) (lf 1677910023) (lf 1677910023)) (node (lf 16980091037) (lf 864791189114060854) (lf 16980091037) (lf 16980091037)) (node (lf 121510733455517) (lf 122610311200816) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 91266713255974) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 15033172044) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892455) (lf 1044950569250971730) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 990906273405468720) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 1044956067614490716) (lf 13355786375)) (node (lf 12617859212) (lf 963875879145439256) (lf 12617859212) (lf 12617859212)) (node (lf 120410819158163) (lf 9298167937122211463254) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 891787500795248648) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 10939367448) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136281) (lf 136349911810076) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072694859) (lf 76973599350796) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 8560280119092047478796) (lf 16846119099) (lf 16846119099))) (node (node (lf 3825410057) (lf 14362894422) (lf 3825410057) (lf 3825410057)) (node (lf 106115557171361) (lf 7822284280641524072506) (lf 106115557171361) (lf 106115557171361)) (node (lf 778319) (lf 909834883244310596) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 1044926380800540710) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 7895990169053459496976) (lf 1564815) (lf 1564815)) (node (lf 59929625469003) (lf 138552693194836) (lf 59929625469003) (lf 59929625469003)) (node (lf 13282196226605860044900) (lf 5460866824533992112136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 828760195756130354) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9664798852) (lf 3195253) (lf 9664798852) (lf 9664798852)) (node (lf 4362477615) (lf 116553870311448) (lf 4362477615) (lf 4362477615)) (node (lf 64327135158293) (lf 105012487651336) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 74774576201736) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 936836693155233932) (lf 927848736091652124) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001394393259) (lf 8265123215508996046876) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 81371108990996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104999932092) (lf 8560090972305744085012) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 15944730714125) (lf 131954482479180) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 936857580520210502) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 97864319909936) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 963849490866470928) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139599) (lf 954876376337989708) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250155) (lf 7305577260705321746440) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 8560226100085774745656) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 1044938474891575356) (lf 155655)) (node (lf 1400995) (lf 8265096187314162008080) (lf 1400995) (lf 1400995)) (node (lf 131405666967755) (lf 981901273039798348) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 8559955857719852957704) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3252619) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 136347495530520) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 882780300131205128) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 666609717912698892) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 9298239962830412316700) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817045) (lf 860288695038050342) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 7674728321559367811092) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 116561118134336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925349) (lf 1044943972181205062) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 936849882931986480) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3211609) (lf 990899677946413124) (lf 1597587)) (node (lf 3288653833) (lf 1008892084880637976) (lf 3288653833) (lf 3288653833)) (node (lf 62127843434513) (lf 1117024657037197388) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 909801896485978120) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 878287698908119056) (lf 10537246859) (lf 10537246859)) (node (lf 12685090965) (lf 1135030259721961496) (lf 12685090965) (lf 12685090965)) (node (lf 1761367) (lf 1044909887320743944) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7231925394598193938444) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1080963977066709046) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 123156980039726) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 122607492284464) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958111) (lf 1044916484659019796) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 963883583311200390) (lf 8855392024062220468288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315726437) (lf 945870277333106768) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 107759387836464) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 111058459918410) (lf 13221601413)) (node (lf 1342130966965346314) (lf 864793387331960856) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131956429430928) (lf 8855401042256591503444) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991998988336) (lf 8560136001704948105224) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 13892722831) (lf 13892722831)) (node (lf 7010591510958326464662) (lf 8265006121918684200988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272537) (lf 1004413776973873164) (lf 6510272537) (lf 6510272537)) (node (lf 8389615707) (lf 7674755338759085572108) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 954870336271843392) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 12214435894) (lf 516143) (lf 516143)) (node (lf 139103053717661) (lf 7785406512) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050849) (lf 828753598149492774) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 79169937670160) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 117661569302606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257863) (lf 1044957723861254236) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 115455969345584) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 1135012667535654936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929188018558074372242) (lf 9150593986731289870426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 909801899304763400) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849055752) (lf 117658683621400) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12953526455) (lf 1008892084881031196) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 828743701672427540) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 747678905225494548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 16107462768) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231151776) (lf 119859250413626) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 990899676537126980) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 93466273382442) (lf 3482023) (lf 3482023))) (node (node (lf 4362346525) (lf 7822284257551779889168) (lf 4362346525) (lf 4362346525)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582820) (lf 7305541231908302716936) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260741) (lf 8560199075189475590194) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8117477227315245695044) (lf 1138821)) (node (lf 3691372583) (lf 8265105194513416765456) (lf 3691372583) (lf 3691372583)) (node (lf 113813078204559) (lf 1135023662652096588) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408012) (lf 6789149491433807593480) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 1008919572671741976) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045589) (lf 1004411577682149384) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 8560036924712169029644) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 13087653934) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 102266258800686) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 1004410480183771174) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105595) (lf 882786898610257940) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561454579844) (lf 131954281152576) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925351) (lf 936859779543466058) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 101162317971504) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73733) (lf 3359067) (lf 909835983628353606) (lf 73733)) (node (lf 7046750217) (lf 864786790262095896) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192721) (lf 8043735292514105196622) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 1044909887320358920) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 10537246853) (lf 10537246853)) (node (lf 12617973908) (lf 7084333436405832597532) (lf 12617973908) (lf 12617973908)) (node (lf 118211661586583) (lf 122604674187272) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 7674674273965792755724) (lf 8121131065) (lf 8121131065))) (node (node (lf 117108525670547) (lf 13087752250) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 1008901980485681198) (lf 12953559197) (lf 12953559197)) (node (lf 105181121531399715726983244) (lf 122608700391472) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067577) (lf 846767993437683750) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 1135026965952036954) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 1044949469739343952) (lf 7315693637) (lf 7315693637)) (node (lf 3506473) (lf 108859436351536) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 1044949470544724048) (lf 2617319431)) (node (lf 15772115115) (lf 1080966172666970136) (lf 15772115115) (lf 15772115115)) (node (lf 102157552558725185994768402) (lf 9298167936022699835476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419314385) (lf 7674728314962298044424) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706439) (lf 107214061027352) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 10469605404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868889) (lf 990868890211549196) (lf 8120868889) (lf 8120868889)) (node (lf 16980599019) (lf 909804097791148044) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 1335372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564847) (lf 131953610063926) (lf 1564847) (lf 1564847)) (node (lf 1135030266232520860) (lf 1044940128856637490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018049) (lf 7748542329347709157414) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 7084252365015470014480) (lf 1826977) (lf 1826977)) (node (lf 44535388921925) (lf 136353267253326) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 122610311397468) (lf 16577781959) (lf 16577781959)) (node (lf 3277117) (lf 127550597431344) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 1677860873) (lf 1677860873)) (node (lf 96218744414351) (lf 14362001432) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 630578720997998600) (lf 6241820755) (lf 6241820755)) (node (lf 16577880243) (lf 936823496532164616) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417976457) (lf 131954482479128) (lf 88520417976457) (lf 88520417976457)) (node (lf 136352328261814) (lf 8043708243428550230044) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 909808494965243924) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 882786895388868628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550643867) (lf 16913031292) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 138550948364346) (lf 581699) (lf 581699)) (node (lf 123709890896033) (lf 1044957722250641476) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 8560181056392919564330) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 116557896908816) (lf 6509830169) (lf 6509830169)) (node (lf 59929625468997) (lf 138553095848026) (lf 59929625468997) (lf 59929625468997)) (node (lf 1925227) (lf 630578721870413832) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 846777892263657528) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 8117504248913009967172) (lf 1138823)) (node (lf 1035927981531652258) (lf 783712100156669976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092566125265038) (lf 1117010363385823308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 8560036922513145774088) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3506557) (lf 13624500363) (lf 13624500363)) (node (lf 12550856883) (lf 1117009263874179096) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 945860934235734024) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 909804095509233676) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 1116999921649516590) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398229021) (lf 1044940128051331110) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105535) (lf 8560199058696801173524) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 981901280086278228) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 981890277923455040) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990891) (lf 1004423676739420234) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 936852081955274800) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8560226109981379395658) (lf 4630618117)) (node (lf 466953) (lf 1116988373152940056) (lf 466953) (lf 466953)) (node (lf 132506252353743) (lf 8855401038958056620110) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946225) (lf 8560090965708674318344) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 100066027552796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 122604674252808) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477928) (lf 7674728317161321299980) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14295408773) (lf 981891933633462330) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472861) (lf 7084387493895012302902) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218715) (lf 122609640030256) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034801) (lf 945847186716229670) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615890572) (lf 1135030264486920288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291179273090748661770) (lf 14227767372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827461) (lf 122609506091088) (lf 827461) (lf 827461)) (node (lf 3359023) (lf 111057922768944) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 1044950570056351826) (lf 9597689991)) (node (lf 1540266) (lf 105558217064472) (lf 1540266) (lf 1540266)) (node (lf 120410953392339) (lf 9298140915524447191126) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 882780301540491272) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 26939175837705) (lf 107215269134360) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023607) (lf 119857237147676) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956272664) (lf 1044957718492545036) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16846315707) (lf 936825695555420172) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 14228414548) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 9298276005921082507318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 794719) (lf 1044938474623066172) (lf 794719) (lf 794719)) (node (lf 9482761497348356702400) (lf 936839989206581286) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826971) (lf 95667175669776) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 123159530176596) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584161895) (lf 127551134302303) (lf 7584161895) (lf 7584161895)) (node (lf 3440961) (lf 7305739413381651562546) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 16643981336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 860278797419986952) (lf 64327672045651) (lf 64327672045651)) (node (lf 1126035163082014898) (lf 8560280116893024223240) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 720655664502898824) (lf 10940022812) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550665754) (lf 8043744272225569259548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 1044940126843371540) (lf 138003407855771) (lf 138003407855771)) (node (lf 140754468946108) (lf 1044916484390125588) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698373275) (lf 117660831105100) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 9298113878533520130106) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 107764958265412) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375377) (lf 945853783786012720) (lf 3375377) (lf 3375377))) (node (node (lf 10805813393) (lf 131951059927056) (lf 10805813393) (lf 10805813393)) (node (lf 100344827939109294114947084) (lf 136355548954736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 6789068426640514777096) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 7674755362948341383224) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 945863681135755332) (lf 1204363)) (node (lf 401447) (lf 10469212184) (lf 401447) (lf 401447)) (node (lf 62127843434573) (lf 1135026961187029068) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 801715503818473480) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 1008926169741606936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120960574963860) (lf 990866691188293640) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781975) (lf 1044912086343614476) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 107214598144054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 11677564974) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767837) (lf 882810541734133802) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 8117513229723985657876) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 1135023667417153620) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 1135012667535753280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 111057922941002) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 909834881834975280) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 8560280153176907939914) (lf 9463472261)) (node (lf 7046897673) (lf 954863182198259736) (lf 7046897673) (lf 7046897673)) (node (lf 131956429430990) (lf 9150566958536455831630) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722499121) (lf 8560117987306438590472) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 8855274910680699322396) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272597) (lf 882782499154460684) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315186360) (lf 882782500026875916) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691192343) (lf 1135014320964337722) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 7822284278442500816950) (lf 16980091037) (lf 16980091037)) (node (lf 139103053766813) (lf 127556167467056) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 91267250126886) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 702640708586242064) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 16107044940) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274567) (lf 115455969452114) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 1044949469739221040) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 127551134335080) (lf 11208351879)) (node (lf 1540236) (lf 981890277923356696) (lf 1540236) (lf 1540236)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 7674755336560062316552) (lf 7986913395) (lf 7986913395))) (node (node (lf 82208726765350394861289480) (lf 13086851096) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4362543129) (lf 138548935098396) (lf 4362543129) (lf 4362543129)) (node (lf 50033349713947) (lf 860278798225293332) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 990868891083964428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 14631067738) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 141300197728441) (lf 8855301948771138011194) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843423) (lf 1004413780731969604) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 909820588183650346) (lf 3260675) (lf 3260675))) (node (node (lf 1826959) (lf 102264245534736) (lf 1826959) (lf 1826959)) (node (lf 51132458688525) (lf 119861129461846) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803303) (lf 6124949611188743929864) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 7305793456577180106802) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3228021) (lf 1138699) (lf 1138699)) (node (lf 3288719377) (lf 117653516156952) (lf 3288719377) (lf 3288719377)) (node (lf 6241820741) (lf 74773166424072) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172250681428) (lf 666609713886167052) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 936836693155233928) (lf 954870333855924252) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001394393243) (lf 9298140883638609985564) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 105013293514772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468700348) (lf 7674674278363839266836) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 33537051025429) (lf 136347495530563) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412128261) (lf 9150666026733141884986) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 1004417079401119814) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 846777889042399280) (lf 3490065) (lf 3490065))) (node (node (lf 15100813457) (lf 1008885487811264528) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 981897974504865868) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 7453151213295266594824) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 936849884811231288) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155659) (lf 3490127) (lf 7453376426261984362564) (lf 155659)) (node (lf 1466531) (lf 8855391997673941401616) (lf 1466531) (lf 1466531)) (node (lf 114912858300559) (lf 1008922871206674508) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 666607518889443336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 138546787221528) (lf 4362477585) (lf 4362477585)) (node (lf 7852433429) (lf 1004410478170505224) (lf 7852433429) (lf 7852433429)) (node (lf 8121147479) (lf 747674507178983436) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 9298275991627431346204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817037) (lf 860290894061338662) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007711) (lf 7748515297854340235284) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943859833552900) (lf 117660629778496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 108858899685446) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 945857082320945200) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 1044942872938086468) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 1080949679992307736) (lf 7046832167) (lf 7046832167)) (node (lf 62128917192781) (lf 1135039055815114828) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 936823494652854280) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 86321394720901) (lf 86321394720901)) (node (lf 12617973938) (lf 1117024657037197336) (lf 12617973938) (lf 12617973938)) (node (lf 5839151175) (lf 1044957718224109576) (lf 5839151175) (lf 5839151175)) (node (lf 8658034805) (lf 8560090967907697573900) (lf 8658034805) (lf 8658034805))) (node (node (lf 10182981046450943836164) (lf 1080971125167358006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 131953073193006) (lf 12685107357) (lf 12685107357)) (node (lf 51132995575837) (lf 105015708942384) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958079) (lf 1044916485195890708) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 1135024766928781398) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035941177349128326) (lf 9298113881832055013440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852597349) (lf 1004418179583852624) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 107759924707376) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 8560235120479169036368) (lf 13221666949)) (node (lf 12550791339) (lf 12482723864) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 9150548947436481200212) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 846751503984590856) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11745222795) (lf 1116999919636250640) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 8855301932278463594524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120885273) (lf 936825694683004940) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 7748542315054057996300) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 116560447045686) (lf 1581247) (lf 1581247)) (node (lf 1135030266232520916) (lf 14966226992) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249050817) (lf 7453367402570055188518) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 927820693310210064) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 119860592590926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257831) (lf 120953527591004) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 1044956066809086000) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 622616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 9150666047623862812768) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332435) (lf 7748569334452799012872) (lf 8255332435) (lf 8255332435))) (node (node (lf 79724190736521) (lf 117660831105048) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 1080949679992700956) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 882810540257738772) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329235005) (lf 7231871355800711905300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 16107724912) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231119008) (lf 123157785346106) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321745) (lf 1004423676336767044) (lf 6510321745) (lf 6510321745)) (node (lf 3383707) (lf 7231952432688632627242) (lf 3383707) (lf 3383707))) (node (node (lf 6509830173) (lf 7896071233846752313360) (lf 6509830173) (lf 6509830173)) (node (lf 59929625501773) (lf 123159932829786) (lf 59929625501773) (lf 59929625501773)) (node (lf 136355080093924) (lf 7453115184498247565320) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293509) (lf 945853786067976242) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 8560199085085080240196) (lf 1204357)) (node (lf 100617059360903) (lf 8855401004873196158992) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 981902372551442508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 7231871349203642138632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1080977167783411736) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 909832137216704520) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 8560054939110678544396) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 954870335063883822) (lf 12013707411) (lf 12013707411)) (node (lf 35738222026781) (lf 105564793733166) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 909832139229970470) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 8560181044298291658772) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 1117005970372755534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125357547602052) (lf 136352327729216) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990887) (lf 1004417079669555274) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 101162854842416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1044943972986585158) (lf 4630585349)) (node (lf 466993) (lf 11677319192) (lf 466993) (lf 466993)) (node (lf 12396716473473078771788) (lf 8265096221399022469198) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8855513644349823500462) (lf 74774038839304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 702640716170477700) (lf 13087408144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 74774575833096) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943288) (lf 8560117989505461846028) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14295408787) (lf 107214866579514) (lf 14295408787) (lf 14295408787)) (node (lf 16980123837) (lf 1116988373153185838) (lf 16980123837) (lf 16980123837)) (node (lf 105180088500219139439820828) (lf 122608834625584) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067569) (lf 882796790993518630) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 1080987066810892384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 50033081294923) (lf 9298239982621621616704) (lf 50033081294923) (lf 50033081294923)) (node (lf 893029) (lf 1044957723055947856) (lf 893029) (lf 893029)) (node (lf 3162411) (lf 936859778536783920) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 114356994801744) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 1116994970222805016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 9298239993616737894484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804368) (lf 7748515291257270468616) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892968591) (lf 107214597963800) (lf 13892968591) (lf 13892968591)) (node (lf 1515577) (lf 113260167282716) (lf 1515577) (lf 1515577)) (node (lf 8120967193) (lf 1004423672578670604) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 909804098328018956) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910037) (lf 622659) (lf 1677910037) (lf 1677910037)) (node (lf 1581121) (lf 138550679928886) (lf 1581121) (lf 1581121)) (node (lf 1135028616763703452) (lf 882806688410271800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17248952545) (lf 8560199068592405823526) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 51132727140427) (lf 138552290541646) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781927) (lf 127550597431391) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 127551134302256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 14630469656) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 1004379691844468744) (lf 5704933445) (lf 5704933445)) (node (lf 16846315731) (lf 936823497069035528) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 136352529055768) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 7896161312436369653788) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 936830092729516052) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067049149) (lf 909808493555744788) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698127515) (lf 113262784528460) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 1008908577555447866) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 107764958199876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 8117504234619358806058) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 117657408552976) (lf 4362346513) (lf 4362346513)) (node (lf 51132458639373) (lf 131956428636256) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742795) (lf 630578722407284744) (lf 7315742795) (lf 7315742795)) (node (lf 3227975) (lf 7453367412465659838520) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 8560226106682844512324) (lf 1204359)) (node (lf 1035923583015338118) (lf 819740897712504856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 1135024762163740748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 747672312182259720) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1008923970718318616) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 945830694914506760) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 936825693676109836) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656265465914) (lf 8043645202929371578414) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725718605853) (lf 105014501408806) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 909808495837659156) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 1008922877850550356) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1008911876090331200) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925315) (lf 1044946177043005514) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 990895278289027120) (lf 3473695) (lf 3473695)))) (node (node (node (lf 172037) (lf 3539291) (lf 936859780415881290) (lf 172037)) (node (lf 860217) (lf 1135002771930857496) (lf 860217) (lf 860217)) (node (lf 123709085573265) (lf 9150548944137946316878) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 801715508247674888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723147) (lf 954852740864573456) (lf 5301723147) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 9150404801462079504412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 666609717040283660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 7748515293456293724172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 1008913531397734458) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548445) (lf 9150422830154240180278) (lf 1548445) (lf 1548445)) (node (lf 123709890977949) (lf 120959097602096) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034785) (lf 990883183661023270) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 14362001484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638241477) (lf 990907373118521426) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 111058459639856) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 115456506429522) (lf 10134560903)) (node (lf 1392780) (lf 927847081589604376) (lf 1392780) (lf 1392780)) (node (lf 133605092925651) (lf 8855446079352376918102) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731804368) (lf 8560181037701221892104) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44531361882121) (lf 1335320) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 123155772080156) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 76973062479884) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 8560235083095773691916) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677893641) (lf 14228676692) (lf 1677893641) (lf 1677893641)) (node (lf 96718788228421268288176160) (lf 105565599039546) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 778331) (lf 891820484734795844) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 8560235097389424853030) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 783705505100316688) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 131955623329876) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584161893) (lf 7785513055) (lf 7584161893) (lf 7584161893)) (node (lf 3473729) (lf 7453313365971596410930) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9195012228) (lf 3539313) (lf 9195012228) (lf 9195012228)) (node (lf 1071961176664227982) (lf 16912449560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 1004393985495842824) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 1044909887589253128) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674566190327676371080) (lf 13087506460) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 94905178124558541550600218) (lf 8265105201110486532124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 1044916484390510612) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 81371108605972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 119859854393420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 9150548933142830039098) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 107759924928580) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408145) (lf 990889780730806320) (lf 3408145) (lf 3408145))) (node (node (lf 12953329821) (lf 136349106503696) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 6936642379230459625480) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 8560199078488010473528) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 945863681672626244) (lf 1335435)) (node (lf 466983) (lf 85767007469592) (lf 466983) (lf 466983)) (node (lf 44535523155985) (lf 1080987063388209228) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 828737101985349640) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474035109892) (lf 3473791) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685090995) (lf 1135026961187029016) (lf 12685090995) (lf 12685090995)) (node (lf 117112082825364) (lf 1004423672310235144) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781943) (lf 76973062094860) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 116559910174766) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057741) (lf 882798991828877354) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 945837292856688660) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 981902379597906006) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 8043708263219759530048) (lf 127008023109831) (lf 127008023109831)) (node (lf 1597603) (lf 122609103372362) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 936856480001851440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3293533) (lf 990902975944425546) (lf 10000343173)) (node (lf 10920940896786848202760) (lf 1080963973643681816) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 123159329751184) (lf 9298140911126400680014) (lf 123159329751184) (lf 123159329751184)) (node (lf 111225898279995991999184976) (lf 828737105475076104) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885333) (lf 1004410478438940684) (lf 8120885333) (lf 8120885333)) (node (lf 140754200363192) (lf 882782500563746828) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5838675991) (lf 12886237248) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 8855301946572114755638) (lf 532543) (lf 532543)) (node (lf 139103322218709) (lf 127550328922160) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657838145) (lf 7231952430489609371686) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 837748699420622864) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 16643981388) (lf 129206509461643) (lf 129206509461643)) (node (lf 6912794663) (lf 115456506323026) (lf 6912794663) (lf 6912794663)) (node (lf 3506487) (lf 114356457701424) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 1008911876090232856) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 9298239994716249522262) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255348851) (lf 7748542312855034740744) (lf 8255348851) (lf 8255348851))) (node (node (lf 82209907429028706310520840) (lf 113262784528408) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8120705081) (lf 954848888547278876) (lf 8120705081) (lf 8120705081)) (node (lf 104575551798932480008470554) (lf 747678908379611156) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 1044912086612508684) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 14631329882) (lf 1269787) (lf 1269787)) (node (lf 869299194305118368) (lf 9150449853951027707962) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827035) (lf 936856481008582724) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 990885382684278826) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 7822257235954015617040) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 123159664394326) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 630578717843881992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 7748515314347014651954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 7583703087) (lf 119852807847960) (lf 7583703087) (lf 7583703087)) (node (lf 7852499029) (lf 860285394489851912) (lf 7852499029) (lf 7852499029)) (node (lf 13724918087124272316500) (lf 7231790286609372577804) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936836693155217544) (lf 963877533110681628) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 102816351084699) (lf 8855446047466539712540) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 81371645861908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 8560117993903508357140) (lf 1056887) (lf 1056887))) (node (node (lf 18143888187405) (lf 136352529055820) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565911115702338) (lf 9298239979323086733370) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942187) (lf 945864779774967878) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 882806686598234160) (lf 3522833) (lf 3522833))) (node (node (lf 15101075617) (lf 1080943082922934288) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929465358) (lf 1080977167783411788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 7674512142180183867400) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3342667) (lf 1044936275868319800) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p28585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8a1afc34706bd15ce2ae85728a03157c28044fd8abe13f227dc55f09f513fe2af84fea0e30ddc83845718aba15c22b7c55d0add15d62ae857487570dd41d5459f8b3e454a19ac1f70669427e2b0909ea1570d2c855517f808a420a308c2030c211e0608282910f02049a443c0fd00ba085a3c4c8870f1101c613880cb018601c23d4c8870f511ef644387bca2fb188c328517b848e0c128bcc67f070a1f9c4405177820a2d028bac1f706c945ce3c28880a2e3173c2e386b6875701942e883aaa2df081c36886cb053945b606580c7004d0e161b58384a2d714fc2b9516988e2121c2418f06a28745a416e9142a2d3294c16b8b3888cb0de42324ee7890e120c7735167869a030c84a516582c2062a3c9c7dd0f25458e2e385e6a2c3133426484bf152d457e30f861d0b4128e617182d905be28e28aec5c70bc53b3e1eb83f11d9d407e7868473203d456e38787170de52d061b58039024a447c1c244658ce61192520cb41148145661bc8373093d455e3a186f488cb046c232515594ea01b44fb51538b22006c10c430986920c223d9c7cf0f652d0616e82d71681290652082d114c545460888466a29f004c00d8070a29b016410c514b8b9e172c3944307848e0c1a8a4c379022211928a3c6d10611430e3a190c2a28b0de4232514394760b44529476b90861daa8a0c2030b8e085289fc0b304d10c2e1a4830aa27b0d24368830aa27707d405580fa84ef0d3413b5139868e07dc1af513784e6189e31586270b4144d603f8244a267131c2628bf086cf1d4c1b34ec99d9244cc75c83d71db944ce764913307aa3af2899c3db1d933b3476483ed1d6544c677481571c3d44be38b870d0d7944b639786e88ec30dbc2f98761225144ae1ee83d9204544a604282448fcf210c3f35127820e00dc23d90a1224b426c092478590861e12891c5b3102e222c43c912185c619fa88fc7e90f0f1f3c3c3511d8b1a163c36e511b8b0a161c36e50098ba24022209c55d086e03142095119868e1d4c0ff8362a22f1d4c0ff8364866b0cd488ac74706c9444e3998354a223155439d842d0ad1443e0fd83648dfb02ac05286fd00ba009a886c36b07c616b41c1510b8b5600b410451098b5e17c403f90b50486441e3d7879c8f0303fc3c05105a1ce1d0439450e383fa438a2bbc7530aed440e35886b30e5144060ab8487024943fe04282428f6f092412583c881ff222c3db40f981fe072407c50fd82ae3bb22bbc55d03fe15da827c0c501ed406e1108f2ea033406c80c85b1209d406e2d585ad203543ee08d8468a1f312f42628a7aa1970cfc86550f7805e0e0a87ac2b9201143ce04683c4a1e3158483f802702d2077a877c7d10f6b226c3da50ed82ae3b961108ee4a1d715542b4818921d3211c3c6c8930f19217e323885f1005439e36686cb0b4143960fd90e3818603f283ccf330442389a10bc203042d40de04683c6a013080c83c4ed59f7e0f5c7d74ec5868e1d3417483669d6b3b1480c8eb520113b1676283d907ae3b52762d03707e23b12870c5f9078e0f0c00f86d30b4139767268e6d07ae397286fc34706cd43760de80e0a1b7058c2714eb587be0f5c75a50d98c2e09fc323508b8ac6033c84550d7811a0f2286ac53d21a70cf437d50d1a1a240641f78ed4a1a30fb41f98eb49da33b4482583f12029433e2aa81f3219615a4866c7d9109b213c42650cb83e60d62864c343041a185c13481c1056d431e021908f004d43161a486d921871874394438f8aba15042b941b5808e0e3a0d9c1b3038a06d2860c48f020a049a3cfc5bf00a60e6a3b4c79f111a1da285fc6230ca942f607780ae8d7f05e42a746bb8d7e1c3c35d50bb90ce1e8285cc6e307e6183a85bc6e3091a1a0285ac033041142ce2f8860aa1630e0c30790af8fc6219e4428866a15b1b9434050ab8d42052c16447f78fee222c3ef50a98c621102853c021001a0e3a852c5b10072123c1c350a388f6041c09350a18b66082284fc6a1029612da84ec12721371e8c3c1c86d0f054266022838ea12f188432a50958c4609da03dc6cf09f901e603d800b00f142462ae85768cb30ddc84846118b8e0afc03082188c1b18442bc860c8ca7194c3888658a12717bc1ed860ea12317f404a83c6a11f043408581dea11b1edc4458878a11718b42094275869a09d2832c5630c5a105a37ec193033602940ef810b20c91bee37d870d0df9419610180af004e064c0cd9064a113158c20947f390861fca843c70b0c8e226442fc89b10dd1fae44587f68eb31d643f547af91161eba40ec3db1f411d7e3af881c8fdb16f41cc475b8eb6217a3d8c75b0fd91d861da87610f6142163fb888b10c5420e1b985b7071d09c61a682708ffb0dcc1c747618ec21ff2840c84b0ef721cc3bd507f828a0524013507d828e050c0134365868e0d9283dc0b30502038a83cc06504311d9e3e0889b111d0d5e19f83568ecb185c213873b0aae02cc0f88569108a212c3b38765105a1dec43884e301c20f7c3224a9b8996132425e8a9aa0ef0fb47345075838e073c0d85073950a30842628c14a0e305ac0b783c8a0df41bc7fc83f11fdd41be1ef83d91fe541b65dd842d13d141ae5f7842913e941a6213841d1791419e02e906580c2077a831c04507213c76237847d1e390e061b584850701418601680370066376a82fc1f306a9) (ReplayFast.packedGroup 6 0x474290bc6c9110948563a8910ea35f1d148d750f1814e43c28f5c16123d505ae0b4816b004d47ae18991eaa22b07ec88a47978ef61e5a37cc70f0e2e1be2909c3d91f49484634c8728a41f0ebc906c61b07fd19b63368728a41707dc904c75106c9481e30d8266a40b41c420b5203806a027a900c05b00e547fe2fd824ea3fb1b3c29a86f8a3f71d5c3ce8208a22702cc30b9112a3f30584187818ca3ef0c5439983568c33078c8f983130c3147d6059828101c147ce29187310ad147c6123870d0e220c2c0e891d0a3df474438c830aa3db05848f5c6c705ed47a63a78574a3cf1ccc8f2c35723c71bac8f0c87f0fa5477e022838ca3bb1e9c3f451db8a6a15ca8ecc6c9075e138a867d07d0595214e05480a3004d1a3628084ff08aa154230cc6c702c20d04291873103ce155442288470f821e3443f82f705ea062c0c686eb0dd2433c03f85f10cc6041404d860b10c61ebc07f885304860a44346861910ad475e02180aea3ab0d5c8d980e0a39f185c14191cea3a7030c8e8c24704e9473e8db88770c892256303872f0a56058c36283af0dd6225427148978dd61e4e3c98896a39b093c12b51cb818644ea8e4c059042d42068408568a1bb43740c651c78b8e085a2a1c1f90a8615d28e2c1f92121470e0b784fe89f3115427c51c18c2a0ffa8dfc5d1075146f60e880f6a377058c28b91b98d8a138a44ac7cf11291926090818a8c8719243808642a36f07948dac73d06ad46ce3be87d8a363030c13a51af8a86467a8d6c0c3232146ae39f8357219b43342b451a990e2191a8cdc73f2335469e1f18e9290ef1f6c43b51a583fa15ca8d1c4831efd46860fe9090a33f07e42b9519da26e01d28cdc2dd0fb946662b49197909a21d28cac8030ee9464e06182472323188c13a518f8c5a09d28c6c61b04d1462e2e3914ca31317142f351878482025c12b51859c46120c71851838b6e0e2a8bdc0e30efe191a8bcc75f0fc945ae36284e0a1031bac43f88468f6742040714367868e0d9a3cdc7b30f3544fe0fb90dea26f015402b81dea257070c42c511381c219143bfc77f10ed44063108414a1ff16c48bc50f78d8a2212875c0b501c543863118272a1b71f2442850d1812e03e2867c6e90b561baa37ec0430df942c61b590b08ecb141c3b250c9869a44da861c1e721d5430613f90c8a03f45a480f501b8462406a85cc02b220142de2d590b6a0f716cc856505f8b5642e2768c33f219d29068688ed094730d248bd48a18aba45aa44fc3df2255227636690c28ec302143b0489b868a44fa183c34d060d226651c8a4091270cfc889489186d643da446c5f321fd222e3a886548f6f0ddc3db48858aae436a3f6c36d0fd921ce01b90a0909f0ddc8704843807243021acc33f06b1099e1a2826687730dbc1dc483583de41ea2b4c5550ad10e561b6839487370db41cd42b786860ada134c34504d10ed61b783b4856b0d0c15a42b386860aca135c34504d509961a282648fbb0cfc82f4355867e0d521a9c33f06a50d4619f835087070dac1c1438180720e021bfc36b06fd0e1e1b58386889f0dc4227439786da0e5a1ccc36d07310e761b6839c88970dc4225445386e2114a226c3710899137e2ab84de89c7155c27143ff8ab60ffa3cac7dd0f291f6e3ee87da8f931f743e4477f8fba1dfa0e1c84f03851e464278790900f213c40347cf909e20d23bec84f0ef900263e780088f4f1f3c3d347738f9e1dca41fc843107d20ae421882a9027210c409477190861dc240fc843103d21c64398870900b21cc40247ab90e61eaa43fc893112120be449882e9003224c40047c391261f0a42bc89b10ad1d8e44d8762905b226c41648039136200a3e0c89b0f811eee44d87ba90db21b443f483d90da20f2414c86d10511f3643687cc9077221441d480f910a203a3fdc8850ff51dbe442876e904b2234412480d911a2032429c88b10a51d5e4458756902f222c40b470b913e1c2a42dc89d0e152166450870a90af2264385458190ae160242ac8550b01214e42985808f37216c2c0479990b216020e1c79903851e5e3cb81c28f2b1e6c0e147638f2a070a004c76300111d763ae80088eaf1d5c00451818b5608228a9c047092e0e4217ac34105e90bde1a082f689c3155c27044018ab610021d9c36f07650ede1b783b687630dbc1d8445186e2114278ec4851e3901ee2af807a86cf07fc1b3514d84064532831c37320c5451e1a49146a2a30de48a850f58ba243d2888c1f12221432e39f90caa25317cc89450f386ee43ca87dc67321f5435e1bb90d6a14b0dac85250b58b5e42d21c7c1f9071d40de1bb90368f3f0db43cf41b586e606d284cc373213142561a6909484e70d341394279869a09e220bc563082d13e62af84f8871b0dcc1c6439186e60e421c5c37307150f2e1bb83ca878b0ddc1e243c386ee0f0a208c5630821103e2b1840e882b158c20a42c786960b1a165c34b05950b361a582cc88c30de4230430586920c1210cc2030431085610182148437080c10d446986f211a2231c37908c5084e101821287530dd41d444bb8ac212ea25cc561097112de2b084b6858b0d2c16242c986960b2214ec2070539093e102824e874f0dd41d343a386ea0e8a1d2c37507490f1e1bb83c687930ddc1e4446786f2119a259c561096512d62b084b486c30d1c1b04363868e)) (q (ReplayFast.packedGroup 6 0x487630b925ca41b10d490e5101887244028eac7bb0fa144f639e81ef051a4752338c205040609ca336c6710cd91bae36386eaa1cb009c8b692408ecb0a143b250c38136078c0c6505383fa10ec90e5005839e1402723c0bd24193196387871f0ca12df642687cf0ad206dc2714b7b8e821ae25bbc74b0d712dbe05f80c1004d2d4e2a08b518e96467a580d1b306b12ade0b086c705e92a9e194913c954b1a7c1664a218e6214242b44a1f8a0e0ebc20d9032942f110484847c586620d923dbc68f02820ada0c2c1fb0186061494b82748e17148c0c6418583f62be4945927501860814120808b2532082c90a870b030a02ac054825123de445c1b2835f0e1e0b942cf90090f6e319c6348aff16f22a843e28b528f6f1edc635860718411ede50b8aa50f6e41fc9494a178c0e2b945b78b5115021f1618991ed25221ef43e247b7956e2a920c2c1850e1648549459275012e07ec055825123de445c1b28aff18d22de45508c1f0e56285a0c2c70b03f62be490a80c325164a641029275068e02ac12891ef222e0d941af870d0e260b942cf9009154e03bc02c914d143e49b442990c70b8e1edc5bd81150bb2414c8028a211e4a410426c818515f52a9e93a928b0e1602ac8f78251222e07ec1b2835f01864a6417290090b3e1c4c3878af9040a0d1c5248b67154e018442990c702260aaa553caa706262a946358ab789724a4a553ca251602131c25c8af69493391c1188f9a942f078444bc52b112d1c2e50b8aa70e761c2c0f38179166e0b9416781fb15f22adc061928b2532082c120809724ea09448f7928314922aac5218a51150e1a240b084270ad2430c424811f0f7a0ad414782aa9493181c5bb8a48954f1c2c0f381fb15f22adc90a82412516025c93a8aa90a4647bc5bb8a4c942f1c2c0f381fb15f22adc90a80c325164a64137809724ea285c5538aa90e6e148c44b91d11499285e38581e702f207ec061928b25322cdc17290090b3e2be455b8565242a025c93a83470e760cac1b2870d0e2647bc9418a170bb228848ae86110b8e161c0ef8219229a057c00b90e5053a1064155811f2185288682c854d16aa287e10280c301de016493688530cb204540b88500942f2aac44b8a4e8e172cdc17281fb15f22adc90a80c325164a6493a92790e1602ac515470b8e5640240558a29142e0d0c3448a2716fa28a42ec855523de287c50c84270d8e1c2c30a8a2124da03bc2f48b548e1718fc438870a96fb181c50f4b559f9a08c473b4b3783f63192581c5b507092be6175874d21bd2ade95084cf16aa1cc40f681fb01864a2c0459299041609041028097242a02ac054825123de495c1b2835f0e1e0b942cf9009166e2c0c5748ab7084e04f42b488490f7a0adc347929515f12cde92b81ed16fa2cdc3038b7116ef0584189921e966f1cc40f6889716e22cdc92f813d10921ef415b868f252a2dda44bc313112d2df65be8313253d487e90f91eca54307ec1678c64a53f2c0c5be852323da058490f529da53a08e41188f8aa53b387c1198e3ca42b0cac90a4b55a5164a740558b54a53b07ec395927896ab07ec061929904162d541728c64a53741f4013829705914a6613b92978e2249e25aad28b018607ec19583650e2209dc5aa90e5068e1c4c01e859f040a022c02c8027022a40243a6870f24ea133c26284b318c12d5606181fb06560d9438882772012167c1af82cf0e9a1c3c0f6928b0116081493a84190152133c5838b55185204f4290856910921ef415b868f18c24a5683f84b8a18f022c10290c6a527131c62d529185b604f434482b698cb0cac1af4b7b96f631ac580831318c944ce538913317bd49ee93d8a74a51f052c25d528da51a2f8c2678a6ca51b130c2628a74a5170cac12e500d9d92227c80683f1207d045608c811503bd4a2622d854c95fb147c290850715f94a1e0208076a50b11542595283a506147c2918a1ea5072a1c2908a2aa503115424f527f826606aa93ec4cb17b149ee2648a6a8a33147c290851915e549e61958364a4ef003400a807698cb31046338c6b18ca2c0444a8c20a4eb0cbc88a527382da0c8c0d5527183f215042b8526f8e1a1952621cc4318cd49b631680cf08291f0e3e187d2a4d7106c21489eaa4d349a4621cc250836310a934c427177d487e922818c8bd7078c397809b243d17a62f485830bd543760f1877d0f224372933c0cb041e09da3cbc79701c1499622a84b6a49318b4924526384e249860eb82cc8ea71d4c2b9525f83ce109c8f9525d850a191292dd2450315496692b8b010a56308292bc5230a3e2ba292ac7170d361a848a484fca4a700fc0395251900a212a927c14b097142063989080a49b45b413b524b86f20ddc27d5249819e09da923c16d035d20263ca8808a48b1e443e3489782c21b1c44b818ca4870a2c03687b2a483092413a523f86821f043b182f502720a3c164523d8f9e1f1a91dc45509f948e622a909ea3df0c748f75237848e463e067918ea46b1dcc3f451e983f247a2919c1d101f948c6020838c89531f3c0b186c5038612a427051ab83e646aa917c17506113b5676a8f9ea45b07f43a29090a45720bc423522986ae489e0c692258f221f62911c0b501c148868ee8384a43f181c88945438e8a150a90ec74f2121486e3a190bea3df47c41238365038a07248f752198e32) (ReplayFast.packedGroup 6 0xfdc72d85bd094e0e54954844c9dff0f7c1da4efba3da1ccc3e183549adf181c5eb44538b0a168c2c18029001a002c2298f251e4e3a0c6b784a50752129c7874d6f8cc242d43ce87a3102e21b4227867f20f604243568f011df60a7c77f445388a60ea425291251ade39dc817905ca24b3b846f5902f82ae40ba6b7c107224a055c6b75125820e424e89290b4a05f041c330844f1aeb20843c3812488a7114c8178e5702ae449a6b7ce790cc2113c6b4d09310e5114e2538447176a2f4453581571cee39e46f583df08a61e944394453894e12cc25a871f03ae114c1e38a6b1e2a055c73047f388e611c47934453903e1fcc1fb8417072e0e541e480050afa135c2294d498e2e1c3c37a4d1d8d424a3a67ec5850b06100c1d38015078d339e2729150960700ec5814cbb8e7e15a2158cd2905622cc62358c8285634ad467e82b095630a4407f879c856332ec1288d1d19c235246738105061a05541a6834724524afc6b48b131aea0cdc19c88731ade2ac4598879d03ca1b8c07f82b09ad3094468e8d6902a94afe67384871ae948a63318d7499fb320c242848319f90bce0f2922885630a4414982b105e606349128892a57b03bc92052b982124ae295dc5b50076082295cc66908a14ad667082aa990716d464148898fb622223e5c0ff0f954a8e39c83588cf719ec0924ce199c216d42d98d74a53f0cdc15652578b1e161c2f35241807a4a8a82fc00f003a02ba670cd2920be055410e8ce102aa08746a18155043a00ec94f82091a66198423d810722ef1e743d287a3102e1e14436844f024a131c33f512988f642b633090ac9a53055410e8d28a0bf0a840aa821d043e349a6b4c2611a5132262f8905e86d7041c092415582aa32241b54d4d834a0972682c595049d326e0d280ae99130d2c1a691408f3717cc3cd912886d7495c1b585a90b6a35a21b5d25706d60552641c03b1a0931fe087829c98f3139423047ed891e45da1b5c36b1ad2490411c8c8286d71fb463f8c9b06d608e4644436b9936198c1a4834b069a08e4109821524820dac00a858d0be2093c63c4c7f98fe4ad46a64c7f98fe4ad61a4834b069a4ae410947ed86920d2c1a687ed1ba631fc95a92b9802e0a742c78214a56b0d2c1a6821298ff0d2c1a6821300b208e463f4d03849e09523f6c7ed1937490464d8ca29953022c1274c9b846234f264ac1a904a9323e03f809c8fdb08e43f6924119051fb63f68c89a48232a23f6d2b919124ad43f685f1248231e23f6d2b919120dac33487ec9913490464747ed80760d2c1a68213042a49043f680150b1a32543ac83c90fbe13941c183ed19350dae95c836b257621543d887ed9a060d2c1a68213042a490402580150b1a322464783c707ee1fb295dcd0306960d342dd85bd0436016464452b987ae00ec95bc2090f4a1f9c1c152b586920d34959c5fd012a093a92bc15524ae0d341a5858304294abe9578a7d2563133c60852af894a41cc26184c715014ab62c683c6a4af055492b87fca177169c85d52ab873615f422752a98ebe1fc23b2c1670d921d92953c73f0a0e3b42935c55b017a070a92bc34b069a002c10950a987ee034c85450bb8cc62cea849c81f0f4934569358bc9083e27ca684c29d0551340e1a5834d0ba2019410d4cdd8b5e082485d909282ab340c684815519ba495c68a92a58b6e06d2951c073254300540575221807616d41c387e91a331e9c1044d178f3a1e943d087eb0ee2219c1da809d084a182a681c03b0b6a340a688c5b722a5341e02384970719341691082089a0708243d287e7070a120c68c4d018b7a0e5265cc0470719055665c815498eb139486b471d80b60ea22f6c0850be60eda0aacd01006e17b43ce87a50f4603fc3c2886d024e049463a8d1902aa079438e86810cfe0c5439982e11a0e0d5468287d5053e1ef46819291052131d601b8d010bda1e943c281250b4616d4684925d18e917b601b85ed041132e62438d1896771aa4243867e82ab055492b8d1482ab05542f6c5af1a2d055668c871d0bda00dc10487a310da1e943c28155090e2cea38ec6630e3a340a59dc5ed1a020d2c1a38cb91675340608381051a224a7c6814cb98cfe00dc0928d0105b634120aac5ed006e08243d1886d02aa32e46818663090e34061a583470cfe1a941764c7582ae31d265cc5ed006e08243d1886d0f3a205c38e929f1a2211ec89381070cfe19ee263844e82ab17b408f8d0505524a7c688912702aa31d4680867b19714a7e1a4834b2243046c339829c9a03345c1f88d0910fb16dc92e467b8bda00dc43e82091a0a1e8c436811f05521c7433d487d88d6123c68487238b6e418a38ec3490696196c330829d023634422f6ccdd0bda0a94682822f1a0119ee356867e8bdb17b468182a10e4517b668b85af1a0e1c7438a834b069a0d1c68091211a321bd417686630dca1a9458d867b04aa09fc43e85ed10ce1822890c28f054d1dbe3b7809c8f73198c082929f05221ee407f878510f24484092529f85ae0b64687c12522e619fa391cd071a0a346438e871506961c8c1a38d170dea1b945a182d90d722ec22f6c349069a17b42f7824f012a343a89ac5f122691dbe3b787a0a53316f4027839aa52f17141d452938cd204242275279841219fc92fc86d0f45497602087fca4af08cc680524186960d3490fc0590425))) (q (q (ReplayFast.packedGroup 6 0x5c14e46fd84061bf2817c033205d424e01990928f370dbc3cd50e58ce24392889c71924dd42c614291128b5b16b48584e378b5638da385c1e70e1517ae21585eaa39f1cf48e7527d89064b4a892c035224949ae1a2926aa41f133c93e51f7817a483a8ecc16723b147d60f791f4870716d41c14d6d8a4e35b255bc313156d47ce0f291f6a183079c8f948a18e8a228216cc2d90d1243023eec73f0fb944060629100870700ec1c152d7838a074407d4cd588f6335296ac22f25394b4e2d88384a5a313941e4524f8d42493a967c5c10b861ca23e2c1f70f894b1e29d92c6a59b091c35f52cb8a6e47a2928c08b010e09d2200c56924a21002963c455258d4b2600e800f01e2067c05752c782de13f2962c1f90ae14b0e38f87190cea457a960c5910b12178295fc06307494ad60e781c703594ac62e483a6a55f017c0ef52a9885210b45de528f9786132c534523597e648a65ed84cb14ed31ee173821498b30554110821d18f5239e2b180c503bd239647288e70b4126f60f281ef03d626f2551c6a5255d2a6e54d8aa31536130462c52178c4a1682768c73f1da11d4e0ff8752a40f024c27683c8a3f31d0435a51ed83ca47e25ffc3d107f22ffa66ac03719a90a463318290a3cb142454351bf902e113a8dec28b01c546a68798d5ca20f21cc883888c954f091c553454b83561bd42a5519788f619fa8b9c037024931de2b08563191a0eac63b509d844608e463b4c4788e2311a839c6a90cf1180630085da9c6f1b8c33c4dd18cc211dc3404cf987f233e240fc493103d371691a8382901320241ff4daf807e366e02c80769adb15742af85110a3a306267cc0530b7e0e62653d073194e35b471b8dd099ab198472c90a2994f41cc2ae855f0ac645cc6d7909d19aa43cc6cd8dd107b6371489a8cf9194e45de077843ea13b42746cd83df1ba142762af8563213a0f0c6e8858507e649746e28cf9194d45ce839917319aa0fac6e85173a0e6157c2b190f31b360f446e84e5b8b0a49723aec75f0eb933e672d849702ae33e28a3c0f5087d43ee0bc90faa0e741cc72d855d0ac2451a839c7130aba158439086b520e5451e26392b0a26b1c6c389855d0abe151c2a481a90de9449e2b085630ee144961ec8386a21315842af8563078a0f0c00e859508d10f2e04a85fd079543ee36f854c9cb715742b18e5b1b5e42a6720843ca13b157c2b183c5078600342c283909c6f38dc1eb8d9a9cb71c94389855d0832193c72d8e7b150210745504e7b883610845414e5b8aba158c5468a8f94f2109c5474e07851a381a72cd1730d01386e09981ae9be702f49034d179a2e37cc70d46478c8e15a2724c8250fc1390639287130ca138de2af856321e633541f88dd09c3715845f04e078e7a18540f784251bf72cec1ac4df58e7610b48888647a32e191a6f9c5610ac610845e24d178aba15845ef4caf8e7a0d4a59dd1a90fad223e8f086e890d7002c2c187fc903f15842af811108c51e661bc90fa8ee3016c1d246bf8db605d4185467b862a0c4c52246698e661b148f2466780ca46fa332c325228d182e3a486bc86e307148de40b98b4e2cea04fc0290172027c2d98f2508d60dc4330917710e5136e3c2881f0cf50dc605c809f0b661984792846b0082011c014800b04121e743d1881710da113c33f84a5094e1aa46fd92971c090bd62f285e70c42440a0bfc5c71e1d02e604f8f25008e010408385b30cc211ac01482090f4621b434080b90dca381a05cc46b0cc216cc01480470082041c10487a310da19fc05c86ad1be902e60238041020e04246f9829f1bed027e0208e7b013e1e7485a409f902e1ebc0208029008e38240838f2508d639ec2d78e591c92027c7328caf196600341b8902f212605fc0bd8183029e056472084db079217f470d807f226a44243ab80b903861e543e3883705ea485c22844db88d6135c95c829f1c6d027e020809f1cf50bd6333866905e9027e02080471c12041c792846b013e00a42d78e5909b642d41ef879d0f42345c3f588670d7e39ba26dc3df0bde16bc0408caf19660dc43b687730ee21fac43587a50d560edc305860f1cb6136426d86310e5e18548968e790bca223c2dd88570cca1e6268bc0810bde345a82ec5c5074d40be84e90b49e4b027c1c54eff8d52134272dc5a9041139660c0909d0411380e33c86070bb537f62c682169bd317f41e444538f4e42d204fc0450082011c1c485b7013e11cc2294de5867a09726edc57f07711afe2f783df0d561afc854860a8fe7095c12e8321049d1afe04083df0139114e22987f28b0308c477a4453847211c4704409f8052003422985810472027a355c0810bde3bfa04fc5850b46381c7048ddb0cc242d43ce87a50f46205c3b8886d0d0219fc83d86df0dc61aac6fb8e031bea0a7c6f992b909ae0f242a78dfd02f202041ef809e8b0316142d18583005200340058e5b1e4a198408383711cb237b46b4844f08a2129426b83a9079237946f385bd0bde13642c08de910da1e0c34090a30dbe1afa72ccd69205e1984083844f094a0ea42538e58a05f198485a87a310da2cea792c5a31e493c9e02783989e4b1984792888116753c96083878521713c3e15c82189e031b4437a4e5b9cb608e46f74e5b9cb608e473d4e5b801a08e40838585176a0f7c1f58e651cde0f241e38cfd09ae) (ReplayFast.packedGroup 6 0x4ea29facbdf098229c29c7c30f271d4f769ee8bbaa7e725344b0842712c9191e39d8646a7e32e0416e8a66a7df0bb414f932ca73b189486b939ca7534a344b4c9692752235a9f6c41b17954fae29f8574a7d317bc7ae505788de120c7394f319e6240a4238901c9e6311bc2419056809b013c0268f30a6e319cc9b853e7806e37e29f2cbb514ce13345df5323a6462fd2562c3d107c63e72193c32715894f8e5c68b81236f109c5c54b3b8e7a2cec8db53e18a1630129c7c16105e54e3620e91f696cb058c0b08b64958b4e4c5624be3a71a4e3c5ec84c117c54f7e38f85c9269a4e129eed06917dd49ee56b91ed16cd252e0f581e51439235646a894aa41f49ec9078a70a7b7248c4c4890112f224dc4d486890a2a20ba9ecc73d06b14ede2108bb291ab4edc17088d4a6474c8c53953d78e7a19129eac96b099e258a9e9c10f026d190639e8640a7a3071c0eb80f6a79f09240518256864f4e4c0f581e514490c2e123816d064e0c2a9e6c247065209529e5c2470642095286dd0c121b647aa9e4d2650a99252e4a588ee96672ccc156500d8a3e15a2202c5f5080a0f0a764c5390de5227e764900d113e0fcc1f79010a78f14dc8cf48b1916a106c45853c5a566095a91fc32104b9470e91f88448c9314a432447678ece47aa7f6c53723853fae7f48fed07ae3faa9e1c03d015d27360f581e113994f06190830aa77b133c45153718236119a684cd1513d12eae9de825496670c846844b158e321c7c19085bf852a4dc4184405380a616fa039c03d00e51006398840093cf1c6438883390de9019e1d0806693b72c544f389da962b2c54142828117552c5658a828d1665279e4f38283141d483e93d920f099a2f529dfc25506ca022c0e29396a77b022c05753bb8222126200fc011003e02ba950c00b25414ee605593b083570cdc09581aaa6834d0453853b791aa0b5446753b5867209724a5c94b05a624a2586c30f16194ece1208252a7630cdc12e53af8a6646929d6c1fd018a10dc07d53ab8e7a0d529d4c4cf12c14e9e9909132a74b1ce41aa53a3822204da9d0c13d05652ae61888ab8a6fb4df45c0539f87b23c2a9cec0c508214e6e39b873917594e660608066a72f1c64128830927154e565c68bf505c229ca9c9c1f303ce07b450d5391897244ca9c7c4cd098e2f429c6ca6b14da12fc53a538b8bee093a9c4d24f22654e1e0fa80ab01e94e162e483a2a5db071c9764f1b8182051c033462f8b0618ba788cbaf158e0c4c5ae4f059e223c6c1eb8f04a51b4a54899d28d22654e0e09f813d16914a569a59294a6b7071c9ad4ac594be07845625381840a095a9bfcbd705062c7a9becbbd05062c72987c1e7261d18be2c2862ea6f714ac28b8c18a6f317d41e346ed83ca1bb29bbc0c508790226044808703bd4dd602f83a6a46707149195373852a19949b8c1cf0591483e9078bf0a67f2e2c99f8b80a6df007409b5359838e4d623b3c7670dd54db60b181c2a6d70cbc88b52f785ca0d9a48cc62325ed235646a82db12314da645482db1145498e1028203040e498a9b3c207059938461188e10a6cb17042f2536380320e9a9b0c58f0b2a18ba9afc32d222d20be2ad91d90d9220ba3e5c1c7096d0c663e58318a45f0a6c917535d85920b1c0a38216a6b7075c07e535983ae03ea9abc1c506c901ee0e7807aa6ab0a54184485b8406081c163482f905e216a92dcab70626058492d53538b82178290bc629242d4d4614d83089e3f3c7c2378f0aa3c30c8c18446ed8a4e1cd433b8607062a1bb48f08354a69f010c09b445788ae4d3625b84b302920e9a9a5c37906ea12ca9a4c03d00ed4d1e388871f05ce1ae2270c6c902ce13829a2c20504064b8a374c6770dd14c8625c932109654d0e5f98bc108362f3a3c9c6c502c61ba43c9818aa683299c20d8a68a67f106c5c1533d8836100299dc4cf165d4ce6119821d1c293d4e119821d1ea5221e8e48886a66f133c58c53358242063a999c9fd099e2712998c43f0ca54cbe14a90aaa65b052c166532b865a482a994c29505554c9e0e284fca64b2fd4991c4cd17ad239e0fa88e6a6430514233531f852a1992728c2311ca1433614a90cd0cc939ae1198e6aa19b073c1664e6b846239aa3eec73f219a1f7298ecb8f1716133c529531b898a311298cc4cf171d41be21b91a09d5741bc7588ea907ae3aaa370c6e110ad16fe2df839ca62f052c1655315a0823b7c1ec9026a627079418a8892a5eb03d497a80f8836f20bc3e94191822a119a0c7c18f036e0642988c7190e221bd2987c523218243a40c8530d874e032c138530ba5fe019431692b0a613299c5c082e1177d4c1e0308218844f4c1c71e82271c194c1e11d82251e854c162998752a5f74bec539530397c22fbc2628a72a60313145f052ff80ca085a978c06125e14bf65398bf525f7133c5f751d58e7207ac8ea527ba41e49ea97cc45509314bde316843ca5eb07f421e52f38c22077a978c2bf04314bbe1ef83fea3ab4a448ea8354a5db075c07a50df83f6437a975c11508d14ba6388871f0d694b9e2028658a5cb016c82e52e3818609c231fc84b10e218fa970c26f0c5d4b7e0fa80fca08b07140e880f49dc740a482283d91dc54b760fa81aaa5b7101481b52d980b60e9a149c663020a0a4a937c1f501e90a4608282909e1f161c2c182b91e1e)) (q (ReplayFast.packedGroup 6 0x375406d85550b0a375c1f583e707a218dc66d8dcb1b42023486b92310a7614cc057943517dd0ec641487f0872b156c2ab85ef07610e060ab84d281b7036c6ea87e1047232ca06dc7e11966156c2aa83810fde203c06d843087030e046bb85b70fc232cca3e8cff0ab615642aa83950c6210bc408882909aa458c2f38d1b0b8a1e7c6c444d58ab21554352815709a90e561ca85e50b8a36223f0c7e110161d64a498381250e35da680c55b0ab234023f0c55b0aaa10c406980788b7720a42694381a8fa33fc2ad85590aaa12141c087e50fc220a440684d30862055c069807919650e562ad8559072a16ec2f243b381020eca297c46b0719060e0c1852e889b155c2ac81070899526e3f58838a92b0444013547da8fa35dc6eb9495008e156c2aa84190ffa16dc6ea863728c32ef45d99461177552660278396a92b5254a3e8d071aed525e1f58dd6a92b372c1f38dd6a927156c2ac804b00b60e5c6c4547d9a8a156c2aa8245070605943f0880d051610c2122c3e31bad05962ad855528f9036e06d8d4481071ebc041824502ca1d5aa48c74706c10ede2f783b6a91f1cec2b44d158dca16ac30447dd83e61f72684cd091a2a2eec2118bb2a91b0d2c34b8728a9171a1438f82b7041609da6f4c0951bd1522621c80c3212a52160329484a90f177c2ee85a08aeb1d3c310857503921052833d067043552162e883a6a47b1a7425c42f78b1a16142f341678d92059c8ec923d05ed49160b091eb248a430a93cc5b324f1520e0368a1ca5e74bcc84a40c7802a031ca40c219212951fe32c947f078d19ae337866b0e5151fe0638274a8fb0e0c3f1842ea8f741742e2937500ca4252a3cc5c7043151de533806d13d11f8e40787e2a31b04ac098916c8f1f1d2485f46ff817a463221dc74f087642fa112c13d03161e3c3c687890f7a1f4c0ae835506a2089437f82b6a8eb1a4c34885a0a8e71d34175913ea8e318542128644a8cf07bca33546f8a7e15baa36c6950d6951ae0eb8414a8d307bc036828728cf2c040715465851a4f62a31c43528c318843a78656a8bf1d3486f46f38e821bcaa1cc69509713ce6a1c82371e7151762e68728a8b7199c13b862d270951663a58572a0b719c4013916d00b209da7a1c21d045e3d0a82ac20304f11366821905b09b24152a2bcb0101c1515638f82caa6c7164c9b154538b1e4dd2244c4891f423f2c2478ef2a8a301d402a805b082944f6212913ca87350e47c541ab8392074405592dd035604c45b7544f8bf20f0aa26c5450df5512e71583db1c49512638c870d0ca1511e6548254a88b1c3438b86b4a8870ce437d54418bbe177487341298e964242091c1290006048aa1fc5c50bc950f61959116960b0c44582542f8e761cc45d74c6398c631a428b8afea7ff123c641512997e62e2c18a8ad699ab16cc66a45eb8b5644a2142c2850bd54b862fb92e0a7d706949ff539b8e8a4faa4e6c1e913994c5e39a939aa45f1b6c917527d805e49f2985c6a1262d4bfe2e892fea5b717d496d44a98aae12a2404c55b1011136e08384da85eb158c17a5161807a01dc02d805727212a6ea17916115353ce610f8f388b97172c985440988124ac2a1dcbef17d2142c56c543984463caa8eecf8d1efe0fc47484ecda86e309275acf8d1efe3a441c18eb1a3ba42d2756ceb51d9a0f8c1f583d11d653aa67588ead07c60fac7544ead9d5a0fc47f84eb19ffa3fcc1f28eb09fdf0f447f75437983e133c541543581de194aa19c00f002e01da8b0d161285d50c62e085b70bc950be5ea8bd909862f42a00c4e902ed4046a008483090a3be2766cecd07a60f948084ecd9d7a0f34766447988f2320aa13d1af241d3d4e7a99426a85b4e2417651698022006403b501f80b64ac2790d01f22d212142378f2095272a4c625542ba8562c9c13d8b8ca85709fc1448b0ea8530164a044c49839e13f2246c5150a423122245c09309e605da244c48b1df21224776448b891a122c7d354279f7a088c79948658c9603e2306c80d10ca1832a12cacf15b21074566542383fa10dc8275421818603d298dc5cb0429190632093d895274c6c5498a99897a2a6298dc4cb26354fe659f82d714c1466639d91990c894ce699c93f8a7af4f5c9ec463f8e7618fc2b452e18b964b82a0fce1f1f1608b47954ddd9bd608ac6ee541d9eb22d522d6c3f10b593d6611c8e2e9cef04148494c41883a310270bce171eb2088473b4e178472088c70b464190ee1902a0dc0c301ed46d69eb91b4a76f4edc5de53d790ee4f5aa0cd1dd2575505e1108e8ca82b122487f54139bba088c6f54bfb9812301c2108bfaa67308c499c540da81a0bb261ac4c51869382e11a8e0a9683041c23c8b40a8234aec8ee8382a7a70ab49e982a6a81f0ab4a06c2b905551da6016806f0ed20822a03c5b31fa13856a069407046e087c70a5407a80e38f2a06c235047208847a1540b9cba0f341f18e629ea30f347a854098b96085aa03c2231c1950162d985b51f4d39ce33090fe9c0339cc6fc8e0108ee3822739d405091e11e473954059caa11ec72754038cc61a02a00cfa7090e3bb29ffc04309264e8a9fcd3ff27f238b29ffc23904423ce29fec2371c594fee0ab8ef2a7f308e41118e0a92931984340493f92ca0a2449f491384fe28b2484c913129209fc4844913851209ec48953f78e3e) (ReplayFast.packedGroup 6 0x372a4aec6071aa112b65f38da106d6012c2ad85570ab2106425687110e961d3c3a28bdd178e2fa45f68bb9082a181c1cf85e11b9d12b62568be71b4210642bb85570ade46848e2946f0a0636fc2ad8557037e1c0c5e38b8917da2ee456a89f10c420c5404d908905e637a4140918f164512b65f380db0aae10646ea91c5095a20562a7856e895b155c20c80db17ce36842568dbf1baa42440e583790ab6154c2ac8bdd178e25746eb8695102a1884a2087289baf155c5e98beb099a29ba6dfcbe91b7e2ee2256c553234207f438887150e961d142b881151b96153c2318467082610542ca84ad20e2077a6eac74b0e8a203a6d0c419039242443a78da09b97156c2ab842f185936862ad85571b422f1c5dc80c51b7f10ac4f84da18aae2fa25f3c5570aaa2f9a6c4c4831ad50ece23583b2988b07442804c2b8ab615646154a03940610ac6224d77982a305c33b8c02885f156c2ab842e9aab0f446b84d3987c211dc1f283cd091e364c6618ced27d63642373cbcd0cee2f3a369c6d30dae168223ac5b308ea1b9c4a44ce7818a105266dc047072130ae6158c370cee30e243dc5b11b4121862ac855517bd209650986771421203e5e98bed0cee2faa3f1c011004604da2edc00d26dd13562e186990b4110be61e8677187d0ece6dd838b08ee35aa1b5c0db0766339c31b855b0ab215541b587e30bb613541f386a908fe10bc40784d08fc715642aa8d610d5211c43f184d08bb70dac2ed47ef808a023405745db8096036c2ed860d890e11c48a98cf08bb7036c35483b30c6e169c3068829104a218443d85db0afa19fa26acdb708e21fba1b5c3b30c6e0dac2e9841909a90dae1d9863706d6036c67383e707d634e46ad8d65197a139463a859519c6336c6744d3987660fac1f3804b1a7233346a7c491071534e6025909899cf169c6734cff88fe3592448c74b0add203e40788268fdf34c46db47e38fde346a3f0c48718e1168e2438cf287670ecc025823924ba32aa1d9c0db0b4e33fc4488cff01b6335c1d984771a36206441287e08767169c1d987e31b390ece2d385a3075a36f42d38dc71aee13942ca8ce319f600e41d94d319a362064412860c8be7156c2ab80850be60ee267fccff0472321267fc0db19b633a46d782231a15336e243860d104620943ac887b1a0208dc85d8d571a9e088c66d4c1b9a960a846a7480d8e8a15ba1cac395293609121b5c55b0aaa0f441ca842f101a1fe2025c04b0b6e1064329836a902b1d24a3644318e9651b21b5c36b0096204c31b85b70832135406d858500960dac2188813046618dc1f383d11a6234e486b88150a66477a40ac55517dd204e1198d409017005c09b47e18c1a11fc23884871b8e36f49f58cfa8c1b15642aa8efe89ab156c2aa9460886310c426a838d008214b611c8c6c89ab335c2ab855908d6135440b8d1b1996124466683e7176e11545dc44d588d615642aa88231dfd10c61198d410ab6155431b83eb1b1210ba1b5c04b0b6e036c1b58cd30b6e10c46e18dcf07d61b8c2ab8555216a1e9441f847f0a5910c62db8dcf216a16dc6e783eb0ab6155c2aa87a5102610c406b8ca500822eec5dc853307190dae02585b71b9e161406d836b09aa373c2ab8555083234fc329863d1836307c2f5c537258913560bc83e707a2370c6cc8c75034a06a46dd8cf71aaa10ce3728cd486d7012c02285b71b9e036c2ad8555083234fc329863d06d602bc0698433102a1e9c4398cf709aa0f9c6e1849723bd135669f863d17790dae0468d9907a22ef2025c58501b6156c2aa804b0c1a17ac6b883eb07a232f46ad8c751ac21f844108819102e1e1c406887906d6135421945eb8c1a012c06d855b0aaa35c467f8dbf10161354217436b81a616140468c751ac217ac057803d06d601b46424dbf8b0a1fac40b83951ab631d43f08d6099ff012c65e804b1ae2156c2aa8cff08623626229881499ff012c67f460d8096036c6b88d6507ce1b8c695855b0aaa18f4306842e8b470f842d14ce787c6168a1d9c5590aaa120c35483b3070922461f285a28fc70f342d1c5590aaa120c354837f0767392426841658ab6155c1d9404b81b6012ca0c85a302ca00bc4488da1221a36220b2ccab00764432025c0db1b7e0f8c2c385a30ab615643f1804b00b6120c1bf87df0fca1d643f58817107a0e5c1ca8d1b048a35fc6bc8d8107060592671c49322a11f8e3f1925302c90e0e2498ce6848b155c2aa824482cb36fc1f181650c7a0e0c3f487a710e6338a6dfc7e30b4600ec6d08d8907061f7c3f487a70eb236fc929887319f536fe2ad85590096016c6df4d8987c236226d0c4771b4136fe1cb8d868fc7120c3f14d8987ca0f346c447e381a6168c3f183e507c20f8c1e6803b1b1236861c291791a3536262c28d779b8e335c6ce8c751b79346e2ab85590cc2112a3f1c55b0aaa10c43f1837e8bd706940d48ce90bd6354a1b5c029008633a423d836a8fc319842ab85590fc133fe06c8d2a99b7352c87a8d0a9023023401347e188e2112a3cfc08b004d135631e8d2a848b1b8c29640db81b613541228d7689ab13548bf879e89ab51f467f84d5196611346df87e121321e7e3cf8cda8fc31f8406d444d8ab215540ab847309a611343f7c81710451f862c28dd707d60f9c1e88cdb1b9631d46d0479fa92e036a26ad25d0082)))) (q (q (q (ReplayFast.packedGroup 6 0x2a161999490942707ec57c42b58ea2437a159c2e506bd09ae10682b3056a0704384826a8c57030c971827503be18ac9834191819e19ac0c84a11843e088470f49779c163caa46ec6970d79236e46e88db004d0fa61f483e71d79218e13d886289b325fc4b9897b130225dc2ec867709b122de1f188b6897f11bc2418ed886d728441b58c1509822a121b5c4bf06d5284653d8c03098e302a2f1c58d0b0a178a507c5930b16178a501c5830751276e102905493a3493c97f930a93970d343a786230e5125c634b82c892bb16dc8c4494da2be194245bc37b14820f941f08edc913b3c7c2428473203922260f581ef1395218e168820d1e5520962f8860e8eaf2b7c6068523180d01fe03f87569023209440848618ac2158c2174825904a359c8bf8860904b218c4128c9e90c721842ae856322ee158c430855f10c643cc6ca48639b5616d401d83cd256d218666788631ace21846e483f12441218e4128c9f10fa2042430c4831b9920961188d3a902b129c94c4811994e08cc69d480f884e523a3e5c10708f6114633084508e0f50f421f4703808a02ba373c7510ca11abe97f80cf29091a660b781f90a6e06ba314c0b30f2d183634a84b28aa70d34315872889ff07d405581b0896306ac89d442f8b8a0e8a0b9c7450a6a15ba0b8c17302e1102e01e8810876707f42b8439f8da616841dd84fe870b0b9488c436b899a29f2170c1750db60c220dfc8890d5d06ee43190b281b718a41cf84148097106406d804b05c20e140dd836b0ade424429981c70392102c1d9842f07164224208871f0c5218941ba84b7037e11744a685a08767102c1c2841906d642440e581c9038e0b842b78533234206ec02585530c1a12c44b989710765183645c88b707670ecc306871f242e117425b460d8da61ca4844869907761682258c40b070a10641b582e10ade14cc215909717ad102e1c282e108320dac2b785330ab62f0c1c2841906d60b842b785330096156c1c58bb3037f036c02582e1070a10641b5856f037e1394306840a86d71064170838503761c3c258836b0e8a1d2c06d855b0dce2f0a258c53324ca071c2b8436b83760e14170804b06d606d41c5853308aa12721b5c1bb070a0b841b5853325f10dae20c804b05c206ec387934b07660e143a7874b0bc20daa1d9c58f0b260e7c1d9436b80960e143a782e10e8a106406d836b03761c443a584b11b9e168e5ed8d6f176912c6235842f081e0e7c1c585e11b1106ee1c282e101b6156c2ac8419096206ec388874b0e9e1d1461b8c6118ba30542158607142207f4209857109ca14cc6238dbc8377156c2ac8bc5070a0b8420c856f0a6615645e88385083242440e482e10ade14cc8e291a10aee012c06d85590b460e2c205908b211218844ed81bb037f34e46aa8d5a837706fc0dd855917262b8453e831523e6489432445a3870a1064170856f0a6a15645f244b1870a0b8402580db0ab6156420c85a30e0619dc258856f212214d40e48c39085e4222258c0db0e0619dc2d1838505c2012c2ad85590e9e1d1461c8c170962104c217c42f08151c0e1c282e10ab2106438185331aa215bc96285710e9e07f45db85590e0e10ac5f047078ab2284c50789d10c0e14ac6e347038ab22f422d1c6a5070a0b8406d855908321c442b791a10a6a14cc6bb8c2b0c42280c258c6a50cee20942158c5e895b121c67b442f88d60e44023847f0b461394243847119e105c60b88026881b11fc2d1440b890611fc2388d6509ca35821c2c55b0aaa0e145e443bf88ba1a649a6438585c2012c06d85530aaa10641c2837910c2115422e896117aa485c1d984ab073e1b4c2d083bb2112076c062872913e60efc5f7842b17750efe2a98555113a1d245f9867717e10ece90b840f082a0eec0eb923d0b410e162ac855517be0b8420c83bf070a1c7c38c840b200a12da1c2c419077e0e7c1ba82e1009615541c289610da50e161708419081a075c84483bd028a0efc1d0837506d6012c06d842f1b760ecc68d875f0fca12b41b580db0aaa35ac4b085b1070a00a4013442f88320efc20684b10aa6076439482e103ae42241de814507420e7c1ba909f0096036c2aa842f004e29c45a58bbb095a1c0c2f08bef220a1acc3a691b717e60b4c4ae47038e921d0c5f88bf30cee2f5409a849e895b15545dd8a71071606d484c925d258e4f4456b89f3013632dc0ab8c6c885f15544b0440d88320efc1cf837505c2012c2aa84b70e2e1a642069089077625842d0440d83a2103428043bf896a12cc0eb871f08290b865f38bdd1b4212b41b5804b01b61064170846b16460d54217839f07661784906874f03f220521aac1290d2a1f2a170cda1083215dc25680db0e0e156c2ab81bb0e06372c25b81c70ae204a484885030e9e203c2a083bf173e2bb45458c3d187e30ec5fe82e1062a181c8f18354877f372c20c84ad096e071c848874f0e2204a40eb934b09660dac02580db0aae0e7c8448dbf0bc236ec68d875f0fca373c6ea8599077e41fc0148dd721324974a114dd786d644346b54dd5a1ae4eb2407c557101d372e20c870f23421c7c2ab86551b7d368620c84ad1aa21d1484881c717ba12dc34a8dd697bb155c2ac8bdc9aa31d14a374b238ab6155c59181c7039212e4a1c871f082a30b461e84cd15152c8e09490910e1e1c443a284b928d6) (ReplayFast.packedGroup 6 0x106418e892111c513fe27f837506ee150c8f48411133a26644c1831122790c760af81ef02da24cc1a081d109fe05bc4ca8557012e1e5c146831d133113fe1ba8377016602d45d644dd9d8a265c26e9117128913764b9924b132a318476289971df6267439988e303d60cfc49080970aae0ddc1bc851309fe22e418e89990c0e10ac14690b120a240fc48784dd075e1e5c4c1862d1e3d3bee76291af132d266e26784c51df6266c34a899292430dd41bc813d027e248278fc37506ee02c420b8983075e25ca77dc4c52696264a762c8e32496166c1ba8ec5133613144c9869526413b1626788e29aef033c8324c61a0ea06c40fc88e318c2265a634c29512e131861ba8379098a12d44c94921924234744c94bad93062de6832890e940b0ba41b049e385d21a5c16481c71d891e7e2c1858f0bba2532357c169025606ba2e6c4270c0e466227ec32b05ca2c8a21dd009249103665d182871409027606c809d175a10ec04e80d916f21abc80f9485211201e480f89e30f3e19543a7870d2322092c93b805b26924b5c1e484fd08aa483a21dc09d01b22de435790090b9a278c0a58079291210ec89d921b13ad2eb6a44807896f3036404e924922ce4b948be874f26612bfe3e1931293c7199c92487708f3f01e43a49489217d13d627a8177067a446a2e8c2e7265d036603c80d9013a4b948c792492316171438e85e905ce42ac14b879f04ba0cac18693b527624cbc1208d7713c60a245c58b91157e17445ab49e393c62b645fb8a7316d22e348f587c32335278e1938aa1175a31a45bc8aff05ba3bea2e8c7670b9718f486d445d801e00340cc8176873f4924958827681b3036402d93492769036606c86672012052c2e6948500f2016c9a48077008250cc93b809d0b9617443578375073e199c0a585cd096e52148c785d104060d34893837501e6077c9d88247049605dc22e85b90b410e7e07d84b7275a080c0e280f303ea422469c89d708ba16e41cf49d7a792154206cc09d069a449c02d9249256209dc0e881c90186467401e804121ea39ec22080d8813b027403c477384fe275206cc0d91ea515e64eb8b1104fa278a06cc0d907ca27a21dac66b08cd0c763a7919e813b4bfc02d80d3216601dc9a48029008242ec0fd831d07ee031407d840321ea39ec724808107b202743b687731e3e1fac3f491250af20ed218ed0bb00b601dc9a483a70b1a097418e8c60a2e70a5416651518872194a2e6c5cd0d421c7285dc05b269242cc85d92ff1baa45443b89153a75a44ca8a8c2ed0d424fbc12e50b3a176016c17b9349216601da86fc52303ce420235ec74b0d793ace019803b1d650bee2fd82fb049d42ee86f90bb01e62be4a15513980b64a1a886ce7b1c920f6487ac21d04663a3286fc05b2176102421c874925ca194285dd0bb142650aa85dc7490caa407e310901ea16748fc630508583fa04a25eec32b17b941c605e861b26794156701836493cb0a244f24f11866e06ca5bfc7410d791d9e39885230ecd2c16152825c957b3c445828abd062a2dfa582c30f160940760d292c49eb749249bc8f5a93ff0a2414389fe9c17382c4f1500582560cdc1554ff583921c4413a4fdd87ae3fd27adc65904e53d263a591c49b43132c62b4ba588b205146d04a07974a281a7a1d2490cb12e961438ba49e031d1c7804f0d9e1a11fc7844f29890a120c794479f840a016c1ba803d0f3d3c961f183d1201d3c7e73d8483046608747ad4b13a6fe2c4c13f8ba493b3276413e827b13c92766589828713b13b762a8854d1db3139424f4ebda512154273dc233043a3d22724c233043a3d3a3f6c5b10fd935ae2ca8d6a915b251c14588ac9c170a2c5cc49d7850e09ec4eb4e03839209da6fec32d2271375e06280bf078d37561198f428bb702942ed4dcd84ba022c12a417d82fa040c0934a59973e2962080c14f020245ca26dc47309b5372e3a586950d79372606182769b7f3c941c64dab818a188421c90889b431a5425b4d9583ce142c2b44d89886a425a6bbc74b20dd35d6215921c9adf1a849964d6b8496432269cc3c91a7237f26b3c971228535562fc84eb079134ee2ef94749a7337a48c783c48b7716ec3f8408f811e101c1e2485d8cb2095a42ac4a71fb91d6e275944e8cf311c47f046018432450402e82748b7b0fdc26b83c286db129c2de836d0d5211c4330875b000a0e6c3f887590f6221b442e88550c0219e267eccfd08061ff4005800d255a0e9a40cc66124f11d6e33085bd0b56129c354844f1032205c3ad88791c05343e20183a688a335d422845a5801e0e321dbc4e508cd026605a81e5067e156ca328e070fb24db43eb88710fb2201c3be828d0e7a07bca388615016a16941ff80e10bde02643079085076d333e8d980de993f0584189818c98c3003401e91cc98bb15849084c47a3d6058486d87c708321e4407d80970e1530fe21c8658987b19b414e4c3b89464b4424f4c398cc2041c68742f985f20a720dcc3212599039601f949481bf037c0dc80e4986f0d0c09e8794951b2a3c5508a81083a2a32547ce7b151d30ae0e78308982f1ccc0b1851705e5138e28383af09c5302e34d82990599138e2b4922b09c520761eb881c97fb0bac5914b9f86562e7c54a874d17bb0bac1b04b9f86561a9488b920e96471d441b04aed88464302570c6d526a1)) (q (ReplayFast.packedGroup 6 0x198433f90ff10f2000c8df488d86e60de47ed8fd31d463f6401a8e728f270784281837306ee133c4d085330a7e25d44cf89a70e5a1e4c3568eaa90ab1f1c33c81a70a060a94151811f06e60dd41bb83791a3a13fc42a8905119623cc16d8fd31d463f5c1ec88f890ab320c27f837506f234741b98fd31fc22354356831b065e23bc4dd893b03c2496a3e4c2a3054a1f241ba87b3094e3f547f1803b0d5a39ca3d9c3790f6521460128013026d1f261b9837506f221547ef47c38f862ada3e3d1590cf2255a3d9cfd9045e3dd233cc679090611bc1b983791e420a8c7f3467986e60de479082a306e60de433c8fde8d930754394468f8d2e0b1a0ddc88d07ae1ebc0dd459f835242f21b1c36311a91376010801319350b1614a82c7058a1c5c61544d98e2e1c3435c44c386562c8a196c7170de90c766ea8f3885670dd41bb8621086a103a0ffc313188d07de0fb8185128107de4a0831d09b20acc0fb932b11ed07de15781f70986140c48784dd03d20cb447d890712061cbc03681ff0d1e0bac482432d8986140c196947303d20abc487801b0b22445c8ba849b0e22086413b80b112c626542b4884b0ef6167c26789b68b3f07a403691bc89bb130c281890f119651cc19688df11da23bc30a911711d60a2c2cf41f789ba0cd40fb88ca89bb0cbc3a3801b0b220d940e4948083ef130c281890f065e1d1c0fb8364856713644a0831d0986140c15986c90e8e0cbc26e890f05ca13f40fb83628d930dd41bc87b31a3a0b9427e86c91206268ca3984c7136d1b2648786c911f62614a3984c7131d1b2636481ff884a02d40f4806d0516038c0ff877b109615a2364c72b0e5e44fc48341ff8d1e23dca39832d223226ca0fbc1e903ee07fc47d8901120602d403689950e761b242b447b383d2243c479891f125607dca39832d12521cb4036868f2412249a347c0b5084a185414585d922f50ace15988ce8b3f17646fa42b389b2232c159894089bb0cd447944d992820c74261850309b2167c347837506f250f426e892b136a347426289a689bb0cac48787b30626137448f84fd229e2634036828b1c4113763d98161068250f419581e30ab602d43e3892309ba13f43b189b10eea01b421291bc8f8f078c21190c121b6211c120878d04b2025c64f47b3a87a47bc0f1890f1262245c49b80b509fa108c49c924321811b2614587b28d1f167c8f784c303c6140c487801b0b220ddc1bc82af068604f4195943d0d1e1b2449889370ab602d421190c1108a1d8c0af8163126a1404386871906ca086470146c98a06243c4a98161027a0d0c0f1855b016a1d8c0e1878b0f8e327c8f5809727651a3e19581e3132224f44da855b016a058461b88512222133c4dc8bfd1375167e261890f0b3e02d446f459f921e1a248f784c303c6140c2cf88f1119e2344363831302c20caca1e84fd05ca0d8447588ed0e1e470c888459f921e1a248f7859f02c22342344c55b11bd167e487859f10a2237c478943d15da23aa2cfc343055e47bc0f1859b003616242cb859106ea0de43e487950272050410c88f111a223948f584bb04821c7c13944e38472505a26cc9410e8e0ccc54283650392136484a82e50b3d13660bc8021002602bc4a084d9063913761ba8379027a04fc4918d1d134113668f7936b0986140c487837306ee110c75681e3004a006c010801306ea0de44bd896f12f224bc46d855b016a44440b084c510a225d461b8d1d1239130e261943d1181130e00d859106ea0de426c88a509ba231427188c9150a0ccc90481c9212a086468e82e91176130c46344e389c647bc45590db0482464419581c92411138e48788b089bb136445281e7121e22d428186150e7610842b4884d09c6231c3a6890f116a156c1ba837923de22ac1a084dd10b21a141958a0506ca22a40e3868f097622ea271c73b0a06136445281e7121e22d42108569109a18542ad837506f247bc455834109ba216434486871152347445d44dd86ee0de436086c70d92232445e874706664d5c28044d9a8e64ef446342b383ee0cb4159431d92820c743a988c11146132c4cc88b8863b250418e89448937126c4d9873b136d126e39a873713610c7618e833186e60de4099849a863b1f143a6833502f20cc418e91172656138c487837306ee0de496084d90886260426e89ada09640541eb9032928b25040108013015e25124cec74d17b926661b9837909312656211842d13191d9e189876693070bac88c49818852107c4c44945921e0dcc1bb889f12de23e44c1897b084a47bc4b9892f130225143a98978928b1594291894493070dcc1bb889f06d218c4a1e8751217e25e420c91ef125e25cc30c898092e70ccc12e49458626110c19590029267026c64f49218a6e138a375c3130dd5243e316837506ee033c20b47658d2e182a2a1c1cf038e06ba27fc6952695138e0b7924a89bb149428689ac863b23f418e837306ee227c4b9431d89ba05bc4ca816d126607440af831d132e13fc4a284e3015622e2271c73f03e61b242a189830846138c4b9454386ea0ddc20b862d0c42243c4cc876512e513fe90584dd03a20c744cb816f132a0dd41bb84ff0822260c50f897289ff266426e81d1015622e418e899702da24cc0b7899506ea0ddc4b984430eca2de218ec0ab09ba025c0b6893303a222e488b894509fe) (ReplayFast.packedGroup 6 0x1ece5f9937b15ad01d602080748f271ccc44783528ebb002436a86d9290d1a2674a8f9d07e23ed22cdca07051627922cbc9ff1c1516464de83508b131cf46fd45018e9245f227fca1112ed137e330847724f113762e986ba89371a5c16544498da20ca48ab43799f9220747d8437793ce19521bacee31d9e404c1ef8ebe86e70b3c1b343638c2e421a198c9e71b910c8e4f386508567188432841f7902e21e44a441a783ea02aca1040bb8e3e105a012c20b0dfd0086191924680270c4c8b2400986e60de400480210026126445540138042004c27f849a80430dd41bc8013096a071c004934b0e1e15cc27f837311d626cc26684990175006e1448ed0802700242cd85890b2e1644452801b11ca26840098b51066226942668992802700241b983790932006c47f85970b2216242cd88e5001200941b9801306f2264c09b81211e3a3c242368f06803700244cc88ba8013006c4ad888d12c600240d390530566006c4ad80210026137405781791242257c4a8885103ee254a0d3c01b034e256a0fbc37706f211241d781f7090a3c4a00dc01b02f2231426f4139879a3e0a00dc4df001214049a5870f0042004c057910f12820dd41bc84b5038e347427f836303ae04e438f87c7012e424482980ef0f66006c8e8948b0f7e1e44281885123da24b200dc37506f2347400d8591043613fc96082ed1212507a280c37506f212d40e3934b0e3e1c3c27f8d1d0012006c0108591002602bc12891b10436140484890530b3e4b0499c4501a6961c5c1bb837906ea12d40e7850106721532332c49f0a9d137e27f93d511b1126e265885486d310f422282db818a105a16ac5d9210d04263999466801300240848962801322340044109821200220fbc37306ea0ddc1bc88a88213069c45d89510a6611ac82982b312be21444a988af075e026c08441a7916a25ac3a588bb08d614fc299895112be25b44b388510c0e22e41d78953121e41bc4868285115d04261ba837706f23b042538ec6801300244a840bb9336265a004c37512b64d2c38f837706f212d40eb8417039e1c5c28087c7068604e427f8d1d034e140c1b483730176042424d81f705aa1a240bc81e10a9a0b6c4d989ab131e26dc2138d95075e2114759882d00110b6e0bc837706f2140414784cf131226c430a866527b507de27f88c8821302ec4ad837306f204240fb82db119623b447885410c0e3cc447142db89fe21441b98379099a26ec45e89b683ef46bc29f88cb0f2623f2084c95b0176069c14781090f2620244ad81a7051e02ec084879326961c3c1ba8379096a071c84881d702721c7c3e384ff0a06137c3ae81e108320d0c1b4837306ee0ebc7598009106620dc40287db1c8e07dc16d8819121907de4dd8915136e225418a81f6821305e41ba934b0e3e0ddc1bc84b503ae105c0e787170a021f1c1a1868509fe140c0128373002623bc47488df11da1cd430a882f11a20c24186889511e214fc45888e281770dd44ad934b0e3e0ddc1bc84b503ae105c0e787170a021f1c1a181c702721c3c27f8d1d034e140c46680bb2122414c20c87b31062238c47488df114614fc0f181089063256c1ba8379096a071c05d87b326961c3c848841920a6069c46687c70686075c09c871f09fe347428181e109be1d7408488098a7e255a3aec37506f212d40e7837726961c5c280895e82130dcc1bb83af1d66042226fc37526961c7c1bb8379096a075c20b89528213058c2ab8369001220cc41b88050fb61e5472380b5114e231c9b488188177069c4ad88cd02f20dd49a5871f06ee0de425a81d7082e073c38b85010f8e0d0c09c84ff0a060da41b9854908d61a240f080bb136626ac4c7841b075e3acc0048833105a20144228e470ad2245439f81f6817704e41b98377099e26a44c483af1d6602ec20c841f26b2230205dc1630aae07841a18369001220c441988370f7a20143ca92911c8e02d4105891122ce2302004c163110a137c38281092526202441080b701760022344c36906e60ddc47588ef11d2237c344873703ce058c20d83af1b2a3acc422882d0ec6137c05b80bb02121d7494948cd89fe231416a88c98f2623ac42ac4c911dd0b561ba934b0e3e0ddc1bc84b503ae105c0e787170a021f1c1a181390d0a13fc281885511d6232c47188ef11d2237c34487370a8a106c1d788f10d8a2df43df88590c3623340fb82d5291521561ba8379096a0a3c42a84cf1202265c0e381cf066e49fa42ac37526961c7c1bb8379096a075c20b81cf0e2e140427f8503136624144d5898f10aa211441691d923c224ea462c7b310a321444ab48bd8c0e3cc245dc8bb11b122e61ba837706f222e245dc4c112ad22e681d84a7205922d626388d8916304dc79044bf897e3adc2388ebe834f069c12e48ab9336238a454d00b094e401a254c33f09521f648f948a592b6223626288d890ab132c0f6899b0a8a25fc4dd841b144121462a088f6903307dc98993a5061e474449e47c9875e43da3e3c37506f2347448d4363859e0d8a3d9c8d90f2713fc266896a8cf31a5c35c41a78cf20c342cd85890b2e16443e3811f034e21443e482a3054a215447288ff0f2622343d9822f1ef51ece3e381a70cf21f241528855061a047c42885970b2216242cd88e511fe1e4c151837306f21ecc7528fdf006620623d9c5b10f66))) (q (q (ReplayFast.packedGroup 6 0x19fc44187a7079e204489a8c6f216a32b2246c6a509190fe62358cb507f2320c64343f98b6611ac1e78811092e12446398c99006e198408383f9089e129c6468c7710c2143c65343f988d60f3c408855d0abe208440b878710f2428c87d8948839b055c3f640d58e261c8407b80d50d6a25d207bc55d0ac2035e9fa84bd099629b206ac54b03ba07344ba80f7012e035c07a855d01aa27cc0368a7081ab0f3c2b083f901aa3b4438dc2eb0a0b2e1c2628a5287f315844bb40d7812e07742ae8561039a106406b40f792a225e40ee855d039a158c282871b08320fe44b780f71a111c6e38d917f046234b238dccbf0e3633224b7c55f0ac645fc8d449518aba15842b189508a0b00bc1bd89750d4a08c42b0855f1a8e25bc33186610a0925fe2ae856112f72f545e884c514d525e643082311a5d035e07b80d713e625de4f784c513851c6e0ee855d039a158c8bf91468a971c4c2ae85610e421ae489941d5879e204438d87130aba07340ea855f0a9525d62ae8561226525be69690ff1a8d25b62e385e492cf2fcc28e8a7692af00cc93c46f78b66500a282c5051a491a1e4ab8adc8a3b13145f2450f84164272246c55d0ac22a6a16ac6870e6a0b521e7c3cf06720cdc28e43cf879e140c0e681d5091a386c28e448d8e361c4c37b43cf891a259c1e745058f3234d21e7c3cf0aba157c2828c191846143c603496ba1f229f42658c0292cf140c38d871306761bda282c9670a36141460e4967981a1424602491da3ca29fa28ec3cf0aba157c2868c231832145c572450d8a1a2bac2848ae28a1b142c2918c1c891b0f3c2af848d0a1a14749f0450d95c6141456f43cf879e157c2b1850d07850f3e48e855d0ac610f41e7491d8e4a1c4c328896d0ac6157c48e83c312ce45fc4b58d9e92db158c2af891d07860f6c1ea8e4112ce45fc6b9491d8e2614344b3891d12d6367c1ea8d7292d70fb41ed8d5c879f0f3c1f383db1b1d0f3e6cf83cf1b6524762c285990b2a45fc48e496792ce33641ee8d9e92cf0fcc1ed8cc48a1b16142af856321e60f14853850d1ae60fcc65f450d87da0fbc66c448d8aba157c2468af115ca143457d448d8aba157c6b6848d180d258e28f8ed0832318b42b1834d0321257e3a1865492b71c7c38886b892af2ae455f467b8cf628641888a1a86ef1d0c1bb44b1866e12c24a9d2ff249d25465e4894d978a13145344823894e055c08384d310461d6440b92aa928f0fcc7d249458852147c8d549418e5e181c6ba493d8d2a1ae249dc60727ad24b628b892c9267078c29589329157115425a401f9156007a031c063255d24e604d90dc926f05d436d832126a924d628f880e926303340134325864a3522497c0ad014a23ca03dc45524ca14e403d492d82c645ac0db931292574bfc84594848003000400281249253177c3ae86d302ed249e369830302ed249636786f48f3f14cc2b981c724c9173628f85cc83670cf40d945c98b925172004c0090f3d248e004924c9243002469d491f801235aa072c00901c9102e004840a8da7002436944d58012135248ec009129905c600481709237002482d4917801243c20b5c00902d506ae00481aa922b0024a204911801251d2487c0092319243600490ce92170024a43490980124b0a483c00921c924160048b6e9207002494d49018012431a313c0090c4d214e004885291ff00248af48fd8012432237ec0090df923ee004910491f3002487348f7801241f2479c00920fd009e00480268b4300242d048f18cde139c23448ef84de095a476c0370cc649e2475c1050cc62ac2364c3df07e23d1a347c20704060b9c34741d383a61b223e4c5130f91167e01e859e91d30c5460b48b7883222da472c21d14210efe2c783be91c71b3c76448df81164e5a22bc69108ad236e1738c6891b31d3450242f9822e0be246ac033214123463a890be911307cc44448cf83de5192466c55d139515d621a857491971cfca17404b809633ba464c04b1abd231e0258c92918b012c6d648c3809636a2460c04b198d22fe0258db0917b012c6c648bb8096369245cc04b1af522d6004825f00e245b2459c37b281522c69ce8ce68c93078432444578b1e115a246c527091922be16991d491570cdc419470183de1dd43bd87b50fae226c38088aa915b01b406e48ab85020d62454c58b0b261792446c74523f921563ec835088471d3c1c7442184423882038c90b0406081497180711216223442a84430406081487040719216080c10290e1121622349a288a900e210844618423131501c64858205040609c40e48f53141e2be4454890b0ce21c7c9318205040609c4058934500e2230c4a38925050e1cfc168907900d2519a038c90b268a01c414488ac80e3080c4858205002201c2454c90b268a21541018205002226bc45f828b084201c60389078885b02d4a33442190aa242c446842d084222fa216c855121622342168425130d108621088b2914f148c8d548a583d60b742c44819816a2062451c2df0bb21622271c4e32825223e16e9468911b033c31689da90ab242c9a286710406492410290e104e207243888a16803f007c9c04851884e14848d54833840a0952418c1e900da0572417c1fd1141206639c946690130784291815924b520167a192e28963002425847db984230042108c428f8f06943dfc08d23ad) (ReplayFast.packedGroup 6 0x2c3232bc7490cad31a63a4881e98c74a0c265875698c352142e2930b0745311e14c88fe988b03cc07581de934f269c2ae4c43922a18da472c749001110862108f2c89ff13fc4728231045e3832620c21d1e7d2dfe04983c492a325441178b7e987b1f6c10b4c378dca39ba611c0a1014e009a60ec3d11c953066118821d1c25305ea088f7e982b192ca448a190971195e9748656981b07941ac4131825604c401343538e720d4a10fc155043e05541108c80980b00fca19813698070aa4007876e8dd305543744c0191d608224a9c9531add2ffe11c82211e9d2c465888a5305be29d25fecf3f045a38e203bc6fd00ed2f7e1a588f7004e077c08b82cc9687414c2a6437185ae2d0a0d6c37103592f762af813697a3128c24f819909d215322a5c54b25392f2621c8ae4975b188ca144ba985da0c725d0cb1d10c62d125bfcf33043e3e125bed01b1c452de62af8115093d2dbe1e88eca969323dc1764afd9b362bf253dcf551ea23d2a52dc4a320221d5c52d8a7a95930b8c16e8ac8962f23cc58b4b23811a13b41e24b1791ee1a8a588c2e305ba2e3a57ed27711ee26da57dc4c5176d1eb649086b88f5708fc3d687ab0f9e1f5c1ab8b8b2632299450d91bb14b92bb6173876495d735bca42924e95cb44cc9c494851add21ae10a886b04252b8e5dd8bc1159a148c5dd91ab17012b866b7913295bf52149c44ac59f3208e47104ab982961a848b946a38b861a8a515c67b1455053634a814c8c17319430547b381ee1eca558ca671776133c5df4aa58266483a52fc5af280d296e9fd8e2a944329dc5298a1d11d229ba50fc15902b637c250cc1d70c2209da4f1c2a313c5285e93090949423458c55249898b8e1f6c4c44a0f962e287c5884a0789023c8a502c66b093d1b5614f82a5023915862e2923c86930d242ae85610da927fe09780269223423485b46b792221ad222ec2fd09de117210dd1710d6e1a5c10d49178142245a4f2d30b22650c8e3a1865083b71d0c19141cb8396076c07a49db81ee318a4e5c06307511bc64dd808902ed06b60fa81ac8ddf1bbc37849bb81e203a40ef49b980ba08624c3c015130d26de165829f059926d634b82e716fd26ce12f8071069a157413b869b0b9e08624d8c62304be01c41a68749122215724d7cc3b241d26ae37482189353080417682bf03bd1b5636a85a0930f002c4c349a798ba1a742d049a5879e268e52c8ba1098a2e8a1e7c3cf099613045d444af895e077a4d0c66b0939267e251849f0a9a1154899499b8cd6266608a91448de31bc42ae469fa73e3c5a2e4ce7f1d0a0f5c7404481890a121c2409024874f17241d3469b8d3e1a6c2d048f98bf21572282c50517151c9e41988f913151c5638a87270ca1265e72c8126932b23cc95f49939ed23d9c1e68f6a9323411496e498f8cb23ab24c6c74326221942394c20b02aa077c47b872893171d0437a4989843205ac47b81de930f005c48d498583a207240d74981833e065c0ef45e18aca13422b1d23315c109be1a6826f0b8e178448885628e8f1d1c82a40fb83f603ea087c10f004d17fe0e581db01f5093612685fe92ff1c3c38f865492f3041c8174869907e21a24bbc8f309690ec61d884d092eb20a4268496f851209fc58d49519f0a08747a0476da12a50c413b407f991e01fc3b6492993aa09ec4f04019802e006400a85dd12512406181824e8ebb179c17b87210692093a287c3490eba1572040c0810a1d23ee14f825c90c3194c8bf887d01f1210e76a8ac51f6a0f347d2481f8872425a408cce728a11b5e26a929487770eec36b8c45082d1fb63b88231046639e2255c74523b5102625584e709d2157403184088a1b14a4286437f8b6a0dfa1d5c40307551f6e030805d03bd1e1e2478843223e4b4a1fcc34d06960fe40aa47719f9e08e471840d584de4e2a031c0d500c5172606a85c8876b03541da476f81aa30f2315c0d50c55154e06a85528e5b0354979408981aa0222335c0d50cd51ca606a90668e4b0354a46472181aa4b3a336c0d50cd91c4e06a8900822b035408a46fd81aa44da374c0d52295193e06a86fc8c6f0354881456381aa23ea2b0c0d52189157e06a908e8abb035439441df81aa077a2a5c2cf046a4b549fe450d8e5a1ba225ec0d50cd64baa1e7ca5f097a296a0eec9110d7103de57e850c81ab03dc64180d483ab0c543ee40d583ba152c06a91270e261584390887d194e1ad42b18db51afa36cc0ea8da70d52169c253836d182907560ee83cf102215742af881f092244d42a38549067607522b1c1dd01aa21f438987210d6a1c942a5864f194e15742b1876f0c6e376435487db24d231023b7c1dd01aa21f438987210d6a1c942a5864f194e449c2ae856318861aa46c58dd917fe368c8848d17094e37022a5c0d50aba158c43e90a88a1f42d4019876e83bb0354389855d0ac21c842af85630ee2356489986b90d6a01e4a1982e7231634342a581dd14da28ec253820d1ac6143c517454b8e261c842b0855d22661ad406a86b905ce462c686943300f2158c3b88d590abe2f7c5a584a7041a358c592850f88d2459c246c58f0b0e17920eec2e70e4a07742b084c51692083413b8b2087f32d2c1068b2481ab1c8406a82cf0e261ae44ba40d581aa32d41fc848d18e6121c4bf448d8b660fe41e78811103e32643308471091a)) (q (ReplayFast.packedGroup 6 0x195e16f82dd146916761198ffa856b216c486422798c24e220d3c66b096d03de19c898a801303dc11381a7001202ac3a1834d235a486c8c9916704a203c4a3c85c7260e005c49286f08013089c8a0800901ee069c32b84fe834f4ed407bc227056a459ca3c801701ee46b412891930c460d3400481a70c9a1dbc15341a781ee0ad48b39009268a069c05480a312fe4a3215ac59d00120ad40d388988b3b089c8a080f7001213fc077887d12a2167433d83e30012089c8a082b50c3d19ee7a2821d1f19158e08b81de834f03dc05582270e9217742ef81a7069a188c8b389150caa51e498385631361100616e867b0801069e42781a684c3195430e88d2834f069c4a1822683971d244bf86b8834f03dc3a480ef0caa18741138009034e03dc0518749103e03bc32a9379044e45048bf8009056a09440e580710c3e264c42182611e823d141f18f3e839703dc3a4800901de195430e88d3044d069e41988d281ef089c38a80f90396193446b80f70b6e1ff412e825722c6179c006916705f61c8207bc009056a1c5411380f911ae226417b843908322194822894d235a464c0d3947f0dae03dc5dd494d844e1c544a1c009228213fa46bc009056a450c00482270e2a03e49c0864d0f5a235c48ac24b2359235e12e82270bbe1c5407c864d10ca072c004832111ae1ff40da8c0291af089c8a08009056a095c36b861e91a71d243d6486185ba0b4451e47158e2a213e00482b522851c56113887d0e291c6e3a486b88e2b089c00482b504ae1b5c8c591670c3d1b5e7548c3f1d5516766208f7e844f089c004854a844f50d42ce8009056a2264113460b9c720fc471f42278c164bb4632859d0012089c80493908c17002415a859d1132182a30fcba11701182e8a8859d0012182c90f8bad229a46b4125947f0b0649747558ab0844f089ca0f460b80120c722cec0090c150dc61b88a6488030b742008a5087f33d4c72483cd1cf506ee293852b189900465f98ad717162bfc56b91eb16cd002600480110b3906ae37d89250a91004619c800980220fe40d587150bbe1ac400480ab0e9209540dd834d0c46459c50c824b217e26c4a3c8563803226ea0ddc8330bbe028c0dd864b11fe158c9c541bb90661d242878ca90bf631642ae4011a0a600444b08715001209448d6914107f206ac3a4881f22fe028c82980110c3e192c0dd461f81561d24829865501d203c4152917f0bbe17743a486d70c6e1b4c2a684a30c3e3c846268af1180e14ac25843f983561d2440f80090e2a45fc05190530022462c07791670caa06ee9bc82eb17762e2c0dd8b24801309740d587150bbe1d249c08009103e414c008833707f2072c43286370da6213c2a686370bbe4e043a482a504ae17ec485866b093a0e2c44f8f21180d0fe60d5871520a600448c5927722ce095c17d832127160fe431b471584c606aa36bc0970e2a45fc158468d91e612da07bc5652266483c346850301ee115427d468d8aca4c74339c7dd0d0e0c54318c30f16d902061ef808080230044318859d906616722ccc8330b31195e07783768c630ce400842058e8608122ced27505da0ce40ed8599922a455a28ec0bf0fe5146628c8de707ae37b228cc3f107b2398a258cc191c56088479b44578aca146463141d9822a214a0ddc27b1085004600881aba42a0bb2008d215035620cc19b830d0376162c00887fd22d216742cc82030832159416782a506424ce462c864b0c6e1b740ec84a324520efc3ee88d30996250a0ecc55109ce127a0d5d2150e9200240ec81ab0376098c2ef86b10c9612c422b8503250603dc1df86d3245214740e9923a896306ec32586b10bbe1d2400481d9035610e41a691ad22ce305450c86370cb251e457d86d3001600645a187fd1376227a22bc1bb04c607640d5864b0e921ac400485df0692115c6e68255049e17ec62c863688af192c35885df0e92002421c84190aca0b3c18682a50fba115c04b80f101d245fc15886370da62d0c25184b10c3f04541da44b1a69a3c844d144578d62177c3a480090396095c31b865905f617ec369800d002a242c5a187fd20ba31cc502889f12d510061878a2a877f147c2918acc8727147c2908aca83574e1c19b81aa83b306ec3a482630bbe1774358864b069206ec07792770c96462c8b393b108724b9416787f304ae17ec31b81d928722c3438d42638e9208169748650837731a40dd916926c64d6ca1c88d7098a25620ddd215040a31a463b81bb0962194c07c8565267e4e4c05193790bbe23fc311861d0e32184c358923326b61c6c4d68457096e275c3468393245219cc94780f70802237c5078f6f04c63eea102d2770cae31a49728c770c3a26b438d81bb98de03e4055923326b631a41678c770e32188c97481bb040a4d8c9e09439161906ee2ef80f901464de4311861f0c3a1c7c43080a9015648cc9ad873f03e61594318890b129a1b5c9a68457077e275c1c98673274603dc46f928f0376296c13d8b1c8377106c838903320323dbc82581bb202931be63482cf24ee45a4258865710fa177c972918b22ce31dc30e88ff129a26b62ef86d7287202a49ac494d929a4de45868afb064248bc20d8c6f168626b263bc7490ca931ce9a6943903b219aa586c94d161a2bee57d8a66961b106c5868c6fa506147c28e4b0d869e1f74768868704f6) (ReplayFast.packedGroup 6 0x2cdc432927722d2366c01f867b11323aac1e393ad002119ee12b85e90b720aa414c894c8377493c0dd41ff81e60274a19927700f200a4432892705d607fc3f9825704ba16544d185fd0bee0a9475680eb082e10f4561869512d507fe9da892705d60b9c079809d00f245a40148257276209749e5824b0482263c15281ff275a1d2c32c83750cf6462c10e8ee719063d2c3648e8a8cf716e435b41ff859e01e4008c1ff0cf600424d2c52115b9249e9da928b124e2194a1580f2924f01e40c282ed10ca17a4079809d286649dc01485b904ae4ec412e824b131e284400589a5275a0f1c44f856b124e23bc88649a58eaa10f4316892692d724a48a28f21162506ee4948be281e700a493b8ab314b61a24565896b00f203cc5768af9083250cc432825727624ed412e92e70cb217f418684370fe60c9c7ad891b007e1aec2e9918b249e404461d89a5136e2a4c91a8b3b0376181c579c70523cd2bbe38793a895db25ac03c8029166e2c448ee496ba4ee00a45778a5b0d121a9412e8aed12d52bbe0148a5b0d122acc93b807904ae2bb432c85fd086e26ba576c2a5054236bc51a825295bf0bb4287910e9597100c95692d895871d2c35a4abb8aa24a042a64ab387ca00a2521c2dd05a2290a4c7d26d131d27ee7bf89fb190528d67ad8a3494b7296c9098e9e92d70a7c4b54a5b87ae296a4b5d0110d1f320c347443b887649b24b0c96b05122582550d1451e411e662a78799093d296e1ef8e9294a30bfc682829c929b092c4a649b38d2e216a014c9b3008221f40148d9b063926ce0148a511365268e2c685850bc90f3e1e789a2936726cc52d4a998cb246c2532d2771b360ad252dc02927e23ad2528cb3700f107fe07581ff00210f3e1e7828914a22a645504a51898236824d1ca930512268a339d2772866246ca15402994a200a417589b283ff1064079867317222afc0ff8b5694a3095c12e832100521a94528887d00824ba493b94331236396c1274a51853e0a948088a3da4421a3a1e5c3cb256528d66f482e1256500a6014825c92d725ac56340fb920a03ea1e5c2e107950daea088fa4805349dc014836b1cb61fca1b5d43324ee00a4152829f0a1e254c899836b0b2a1fca014c2a5053e01e40c282ed1422010401489b390ca283a493c0c3122a0d346e489b3057e08444938c44942350cc93b891512361c7c57e4029855e21942f489150b72095c125869b15fa00a45089011244128ae9db8bba942350147d38f7118023bb2507cb8105122ef2430c861167a0b5c52c4a07862a2d5a4fdd1a31f1d279660f8289172d275e55d8af306222b0a4dbcaf115de1314511495192a23e8a4d6cbbf0bb22ef24cad43311ee366ca2a891a85870b0c1544993a4ce241a4b5c27b1565258613f8aac86130a54184871722e5257ea088f9092b3148c554495184463cba4a6c2110b41250e4e28a01098e27ea1b5c36b1253128c24f853308d12496399842c9247320c807450f86560bb227ac7490a1d0bf617e84f4837714840dd4787a6c62652380c0390f0d0a0614087008ce319c4491491f8b0a247a46bc52b11ad23f648a88fc877718941dd4915a68a007a486c4e5092216141e4801d0b0e119a374c20b0dd1089616e82248953145c2544099884a026227ac11909e911ee23d8c388c570d34315436d8b4e0db2396c34d0e59240e00492f491db1d3c6c448d78626491242dc85b120521960048078903f115c0dd8af081a303440ef43cd879a0f8c7ee43cd9ff20f347fe447d88fa207a240c4811e19207e2418a068f5b127c251853b08d11a3e7d38f7111da3bb2113c92904fa0a1c5874147850e2e0200cd349286605dc37e4009a0a600640048aed044d006611380090032051c0a187ad0d1e214a3d6c0090032089c3a481d7038e073c40f864b0e4a0d2c9c092ed24ee095c12e82fb0bf61cb43d64019844e002400c884f85ce25c240fc22700121a5c00c85dd0f1e0b9c9ae4227801200643d58009044e02a440f80190c46499c48382ab025e483a40fc2270032002412891ad0f57254c899472b9f7608c473446d7973a148c560467b8a42147c56e4227801200645e482270ca510e650885e6844f089c07c8439001200645724227844e002421c867a8593126454d422780324d64004897f059a171c8e491cb0ba62b9400c9359001225fc16482cd175a222c12e830d0caa1cac4af82cf041601a48808dab0cce02741d68327213e483c22a87aa80331b5c40f822700120d2c34b80ab01d2028c10380a911ee03c40ef811710a62bb43a4864b0032157240fc009044e2bb436b8009044e1a5c3a482070696192c2ae866d121617ec12b46d7844e1d2410380090ca619542ef8c46844f089c880800922a210e44bf8dab0dae207c97f918f049201941038865044e4404004862122a210e44bf8dab11161b5c40f92ff231e0924032895d040e03e404e8903007e4044427930907cb0f9474f91a71d2d0f961f28f9f07e23efa1f2c3eb07ca3e92432c0a91205213e75492211efd207e2e282cb2616051c1d446d785720aec92489b722e64acc12a42278012207c11386d68e2b08c471d46d7903e002436b80a3040e02a447b8c650e29207e36b80090572459c40f82f7052a0a7ca23481f80120ae436b943526711c5656f82ca8daf002456f800911f6279233dd2e52711))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272a432d47909fd20466418e22900b105406691c68fc7389c11a8f848dd716dc8ae423d8c5a08f2339c4d90e4908f60678278845319cc6ee823d04523a32364ca1f226118062e38600817709d48c781d700ba4dd405d46bda50646aa34fc015002e50040314693802a05dc3ed4689a6ba4502341ca730bb229d233ed24f08ed19ce7578de1045a3a22312c98b0e2e2dea30fc113053917d63f286a912e912e698384b88b9f157c9a7457b8d0615ec33e44f383d64f62240c13513fd11f61438e1e88ef4024983943887f3427c80484b3096a173c98343e993a2084c97f8215029248f21b2c5b7287d0d2e9ec8359262e319a1a3c375090e172218ec47d09010be630386ea8533131c5db422397822e0418a8acc83432e3c2ec8b8c81e703cc4eb8ba706262d6a0cccb91171614245c441399482039e45b80e681e7275c18a830f16e903b6190932881cf0fa481183eb1d7101de5c98a55098e2e6a01ec299055500a614a8c2b22e500660d0819903bd004603c8019069a0d1c004942b00320d2c1a380112286349a008c019002205541a5834705da1a94014887d044634f2014c0971a523384158803b1a46350c33190ff282a11dc69b93eb1a6500660738029002201e4077801901da4d2437e8193180a125c1d98af900ed00a600880e7269200f403c801901da1bf40c98c05092e03bc1d9805b22d249dc24a897710fa366c34f92e91022002401480ea81cf01e40798b3701e6039c09c8011007a01e4004895b0ce503ce008807901de03b417c831d0d6642449a4805b00ae00240738af9287203ca18ec0790022039c07682f915f20fe217cc019002201e415280ed02720d9488b870f22c2004209cc079001217a41fc80e78032004403c80ed26921bf40c98c0508d6015c01e805b01de00246cd943301ce04e43528af92872126c18e848d22863dfc7958f811f0a3e3c581803b0fbe43fc3ac866119f23e1c7c184f308d104e6073801100f200f40048d9b0bd20c72073c01100f203bc17c908500224d2402b803d00f2006417c805b28720a9415080e701de00246cd92770272268c07585f5206e210a2fac411146a095209cc0112692015c01e807901da0be437e805b2872039c0778d9b02710be600c8011269200f403c82a501da016c93b86bd06ca445c5774019802201e400c80ef210a00449a4805b05f221f400c805700f203bc004803d1b3650e497480eb102200a60148f5285f30064008807901de421417c43f980f2004400480ef007a366c507942b100a0fe21f0c4a30bea127a17cc01905f2004403c934900b6015ca1c80ed15f201e400480f285f30064008807901da4d2437e80790012004401e8d9b01de039c9a4805b00ae50e409c848d134602ac352943324ee03ec0758029082249b44588c3b05f213cc3444139801203ac4a88f5307c60f84014841119ce18949038fc880532a34834802927b901de00880792692015c02d803d1b3600242f480770639006600c801100f203bc2bb801900f22cdc03c80112692016c02b8077a7124e443878ade8033006409c8011269201e400480ef01da01da09cc079002200249a4805b007a49dca1593f7130d01dea1590910e22261a00cc079002202ac004934900ae016c07680ef007a366ca199277027242648ef85870d2642442b8870f0a6600648b98076827301e400880ed26921bf402d80ef007a366ca19927716221a7c84885710e1e1c44408891b16461af47bf8a651f0a04e430f46bda2d200449a4805b24ee00f403c80ef01da366c02b869f21221c3c94a857101560bb48b980190a662f8a34fc0090d2717a49c48ba88d133c8434742f985f24f4c12a82e714a10be617c829f093517fe41981a30fc5158e504831113bd09ee2ff8a3304f62982089c1130ac519ee3a588dc8bff0a2448945c98b921a7c1ef83f11e050ede9688595076d17d627484688bc707fc1e444a18efe51c2231c4631d26251c7d0446388c60fb41f78e9e88c73f241f88e9a8837296c34443d38bea17e431b85e2879f3dfc2428ee8858f3b6425141ff8bea23e20ddc4e508c503ee7cf8fc127fe3bc2079c50505124c0a075cafb177502ee9c893890e1e1c5c4d5407785da2cca008c077002221f4943925d24ee161497489870fe501de03c80112272219403b928724ee50cc92e858500ae48c405d83c9078e22ac8a940bba4ba161402b923101d6010405d93b104ba1fcc190834d130e311438893af02ed02ee21e80bb275101de079807925ae17fc008804103fa01da079c0790022010489c887d22d250cc6cd938901f62ea204ec0f30376027474f41bb87d60f4474a40f39d2e3ebc1ef8fbe813b0f4c7da4029883630d2008c1ff01e601e443281bb28be50ac0dd81ff00f200a443280111b922014924871f1d5a2ddc21e4011837607fc0798079005223bc8e993b1276a0b1c8a6918b0d261af404e80792362263c120945f00f2450c00842c7a76201e407988ef23a646c41258029013a263c6cd803f069a07fc0dd945f286649dc4328697058631140bb8b77087a35dc90384f31a3a12841e741bb83fe03cc03c8865166e50ac12b807903fe2cdc43280f3013a50cc93b91690052263c33d8dc9100a492438f8eab087a22644ca82c7007e0a640dd467b805203cc04e8257131e092c12e832104824ed49d8807903fe) (ReplayFast.packedGroup 6 0x2f7a307cad915ae109c56645618b56183c85790a486bb15ac1ae44ed89da2dfa13cc56107be403a11ec66704f208f49c24adf80121064827898e87df0fbc75d8edf07da3b6a1f7cadf204e0fbc82c4adf87e60fc481048f991f2127a559c009156603e22d3c5a720e52a4e1198a9295972b642958bf695674ddc07a4aab90a64bb22c4c1e50b112a7e3d284db24f12a6e12892ec912b2fac5fc8bf5112a2f32370c6330dc1034600f88f701a20b3250dcc1d1ca526f65be901b043a383a4dcc2331ca11a367298e4b07be378a22cc01d08b21a32139d191137209ca3f1c9bd14351c563f1859d845e1c5211bc237045e167211bcfbd046e3e124d9d259136630a2549c2311ce9094e81b8252946b07bc58080dc93674964583852118d504b6096864e92cb176c1e648e584723e2a205d2a108151e5e17389b28b27017451a431f863e3c02103c59311c9043e103810e8273140c09c4729803e00244b246f181e21bc2137c20304dd0b562ac82d4844b079411244a984061ca2234c1e509510d8605a879686bf0d847fa835e82d306bc0b4816f08d12a360ac815b1bfd299645a8a5b8c4e09d2327c20b02aa193a528c507153d195e32b8b189257320c7f4409f808224ac5ff809e948708e47a74a419552289c18a8a6089f314cc27c41b3836a06ca03acad715a6131450e405980b201d222dc01d023a116c1e44975a01235dc4ba40cda1164bfc0664a3584da084a519c45b0da928ae2168ace8817007c82f840a86bb0d743aa4a29a4423bb250fc693042d27fe24c89ff08d123f68c788fc874b516c06580cf074923f647e94850b064c32508d0fd1c45283e79e82211c61282655f85151711281e0e4857293ff4eec25149fb9e864aca4b5c96b20d610ac21389f284a7196412949df99063cba3d6cb790f59275e58f91cf17ad1ade3a586b693a307f4a1049cb97b217645eb49b7a49237242204995932a27d414489e0934f463c6f48d768ebb3e8c11c8e22832b06543ae498fa7ba28ac21393ec8daf029405680268823082c0aa898e87270e4c36b40cd8822103c066940881a31f6c15f80d0932b0a2c1438b8c91fb463ca4288fd28a609c20d9c54503651c066f88e231c3a1c0471849899cd63ef411c8e268d0f3f1c11c8e2a8c631a1c3188a0705de0c4c3434987971a2fdc18a8ad892f7055c5a04975a5fe084c98d805d082d24c65558523145103260648930923f2e0448f8acc92d741b45de49438d5215ea23ec1130edd0676903847c832b06740ca81de9257397c1108f4c8f270c443c9492194c62aac18a8a28923f0c3c5b048ff91ee0b32477c9f917ee10945e748d393f210ac5fb46318c622e42257c4af27b122be535806d13d9122e387848a90ef2e8c57883151899208e176909f1535207e2ec86429017176486c44fb82de13ea3abc81f0ead1d76005880a89171c5c38f89a6823304642454629868a18a22fcc09b01bd12be43b864288c311849b084ae8af3088c571456187b20fc482045538bf240da274c0090567194c159843e89ab4a8494b44b98e864c4432a447d880e077a1e7c30111dd07fe0ff90d680cf052403343cd834a475a033c0cd00cd0ed650e8ad7099e2b6a1a6c4cf17e5072e5cd8b97099e295200bc0170a9502ee29f86fa80ef02b405282b4809b126c8a1401781760d9c026801716ee1a5c8a1404d809a02ec00b917f0bbe1ff412b8047001e1d3c004801f03ba165430e85fb0e4a2cca026c0170bba072c00b8009003e013448f88d2809b02ec1b3800909aa02ec03b843506ce005c2b2800904c210bc1138f7f1f1a47741eb8f8321e60d343e383cf09ca01321a6c3ed1f11098634a8b7680ef02ec00b874f0012007c13040178176005c2db874f0012007c17b92570bce458c47f85c3071642643fe8553001a095c12e82fb0eb9013670f8f811f0e3ba40268822802f02ec1b38b110ac202ec1e684350012160c03b84b928f60bdc325947f069a0d9c3a7801f17c6493c27f9479018e22bc1fc800b002e01740fc919f076a13a44c4407781761d3c1c78561079a495c17b84350c960d9c004857928f651fc27f88af249e499c23e8eab00ed11f682f8987125101de4a1807728ee11f2457c20b28f24a8412e8eab061a299c5a28b81115e2efa2bcc58309aa13fc113897b042d15868b184fe8aa71d3c870855304ee091c0e48573114214cc36e44d58af251dc70f43cd81761d3c004856f217e425c1e684b997c60fa427f43cd86ce14cc1e6857913f5069e2b085a109aa069a1e6cea921e60f32257c66b08c1087e31189928177002400f80bb11ca13fc0e5c1cb0c96087a124c2a718fe0ab210fc7490012007c26c86b90e4a24844ba82148177087c899920f0986495c17b800909fe171c1f483f90c464f2c22a8459017609b412484b90c9a24ac19c83370dba08040bb84af0ab924ae15682a7026a0a74350896a89730fe422a897f09720f24495498f8256193a4b5c62324ce25aa4c3c04324a202bc096890692f74a848ee49758496180225cd24f097125ae42d801d120d2546311867081af035c4bd49478b6e336a1e6c3cd1fe63fbc7f849279a0e15ca349c0170d25246e71d81571df9244e6ef809f1c510dc6521837087ab0f547da48f992524d8425e48ef8bf61b7246ec1fd283522de0048d089157002421f48998b8a)) (q (ReplayFast.packedGroup 6 0x10061a7840094cb245453246db82ea1b6c9e04ba38856107c5e54ba183fa14cca2c4b4381563792113cb43044d2e6619c888c89d306cc3a184e89727188421e4b7f816a058c1d781890f16200c41683ff0e0a22120eccdeb046207624e0c1e103c607944e04b7d96fa1cdc39c8b8a96fb2fc439f8b8e96ef2ddc39e8733184d2dde5cc872f17392a862358aa096eb27d413e8b2696bf31d42728595011e119c964811496b703bc02a4b4197c22edc3038be4967303bc020c041240129464799300934b3be400882311c1101ce1ef903480af015c295851f15ad015e4d28bf280ab01cc920805500ae26020aac20b02aa4a8402e806113010f561f683d4923b247428f8a509647069437d4ae380223162560c011002d29b606180fc874b0e949364a4f9bc208c47484a33a3d61a0238bc71705ba0b8c5af4717949e0b7c52242118e2e1c3c37482108cf31d341748678860f48641834a2b8cc2465a50fd2a104b9280e3a081aa8917122c25949d781da0bb24d0c8f90b8e13fa44cd05d231e471a2b0c4e51bd112e684d8122887f1b1c18990de85970a3466788ce80ef01dc83a82ca867b434c2a281b30d76509a158c33d04ba0cf4a2691de83670cf412a8de5067a1bec0d290d5015606cc15891af1bd20cd436f844512d626542b04417a63e0bb20d9d18322fe16dc0d942b1801246bc158843f067a12e212cd0d704b10ac619e825d067a455c4d090d30a8a460c04b82b1033e065c0528621067a20cc36886cd1aaa275c0ef8417125e22624ebc0cf1a05268619e8d4d0df508f611e8d76932f16dc4b649918ab2155c607494d821626ea49dc033005a377a47cc0110a9522ae3a8917c912b1ce451547c3969226ea10ec21d20f10536392814c8f3f06942e747558ae215cc3a784408e8f10f42118440887b22ac21e469b8cc604144cb462f85120b741ac46278c2a107449d40e1a7ae1f643be880725de03822d0c01101f103f600880fc8b1700d46e292028b131f0c8f9454d86661d1a28ec5c51a1d13e6359864d0bd113de29984550f3e15cc38b932689532ef44f4842517650ea6502892886bb427c89942ff95ba2b5456642db8b1638b2160cf790472387215dc343067e2ce210acef5047237c2108c2c1042907666ef82391d3906260f1809b0311024e04980ab066e2642049c1d9012650f493a899e8127024c176940f2671076604982ab03b223ec15580a901d203c4051909904aa160c2c28ca905fe12a499c41d98556002406193cb279e061412a825d05da02a407891df281e0a5c15d82bd13f6372492486f115c61c6421e84f90749035611c84f68127076406a809306560c8400480d304ae4acc108841b135a3a747d980811f990846004937d0b9209ea0ecc0d50126143c14f825706424acc976832b067200240ec8755087a0b6c1c682110ff90b6e19092b3001600349c587f305f60b6c2c6855d0d420ea2108c5830b0a0e243f98015042e35bc1668a031645076682281fd284614742c68c3d26710356049850f06560ce4190829f001224544e893cf04ae411497687550496076402485b90d360b3406a894d14da264a0ecc09304ae092c1958009067227443aa92ed208a2454287851d249218b416082110aba0d742a6855103b21b4a1aec9d1241e143c12b824b0a3a4924160832b00120ce44e887550c5a157410892ed208a24540ec89a10b41076619c83210712446c51989928127143c1958339053e0c3407480f1012616e40ec862700120d7407880e90c5e2c1c2a8858917a226ea317c009087a254c5f1853316f223e2313c4190012128ca15848913ad0766128891515824b8c8d882c103b2189a049c0a30152143c195833906422254049458b82ae3bd2049d1df0126124484f80f12132160c2c58b072265162e004843d0a66287a2c4c2bf2671024e04992ff2671024e84c858b169226ec2c2858301d200243178b4102e23c6c1608589160e1d540494589a132161420c8009078e2d0c343858915962d6c2ec831b0a562fe25adcfcd07b63eca5a1c00928552d060788a1f943e4ce2317c0090e3e18bc5839390912b094405180a90a1e0cac19c830d122a4b8c5a4820f137605c48d892db231e097c04b800916862d0418d89ad112a176457e4b43846608c457c4b419f9e3ecc77a91071ec12cf622a87b2967707f49cd4b339d420fc47d34ad58a56144c56a45619f3e3ebc7e08ef11f7e210c2f7856096471c7c16d4b0d811e1722583c1fd018a10dc07e499f933e483a28ec0f9001210f448189d10a392c0682483d720612bfe0048a73084e29c2501ca030ff92a562438a9495fb2e3456c8be911d22fda547ca8f099e49a257dc3d11f612be670c8e611c0a441c73c4ac18e3209448d84a6d8cd61b52526cab714991eb6251898111e61eb21e7c66d079e1572163c2c71bd1172627b81570b9105069c18a6d028228ea2f8c5f127d1275e5c285a313ae2b4210ec21d1c2128f636887450de926e611884f68ebb106c51e468d85122b0228cc4711c9d13de28c868c83b3245415c820f03b219d20e9c9b90eb9024e20b809309ee074a2c4cbbf163a26b45c08bbd159a185c16f858892031b444c540918122074c2fd890086372b6c2ec8ad8853b0c6c14e4aef840601940134ae3a7322b8a576c62f26c913de27b83c8934f0e944d34ae3a6ce) (ReplayFast.packedGroup 6 0x2c1c4818bc3011e0e661d78e2486df2ed41b78ddf07e638ba1b7d1df025b126c7114059976a01648ef8e2317aa04b4222836f0732126e1f68e2e87332b8c02c8419012e27b406f877b10961d0c0f889550ad21cdc39f8bd9170a19446218a84825b2b8c5ea8bb500b2255407480d7025a2f4c2838e2b0a9226040a48916825b035c02c843d176a477c71189551c5e0fb41eb8e2b1c4a02a405184e5080625da02cce2723be2ed471183e31c5d000e00180011f99000e7e6849b1f46114402c83991dea341c65c868707e6000c09687ee8733126c7d1845100b23f341cc8fc700e63f0c2c087708733126c7d1845100b238b4016854b07323f341f980030fde42648ef817908d61dc4371869b1ef20ae478793cb10d5126e7e685b508a20fc41f68e9d1f8e055404687c71a723bd42728fc3002225ec7164181830212e446a408381063bd2242c483090a269223ac14713d111965ba828b0ee511460089338889f1884936880487733bac11883b887fb16dc84c825c877300446fb43b7a362089a182c247060a0744183439d9b9a4f0c12e439ba49e4bfc55c43998b5e16a47e6436f972611121b1c9c1139a1f8a1b0c5c70d110c6639e8c0c862f2eec5da84cb14cd0b5637282d485e300242f4809285b739541f88def08d60b6c70042d585e20b5216dccb107c60f5c7378b5f1cc90b660cf808d09ca31d45af808f0b2a1eb216ac319052509a60838450807300c401580391bc5036606c82870ac61f720eccb85050e27b20bec1e52545056ea4189ce82a73f3c3318f78826f21bc091c7b50f760b62081c61704d10406173849a816f06d41564083847200446f840558002000c76983e71db6015476b8073921a12441c8800d001e0eda02acee100aa1604741405580063b4c1f38d071db500162d78d191041000e00080051d0633f476180551dc232e42d7846b092e125476d8ed70dc6198403988791106205c3d3844f0006082202ac4a5094e3b5c24a91490b0e336a028c39d0afa42da002c00524620762002c00119fa3b0c20c85af19a2334c2358ee110e61e743d187a10f5e1d644368867000a3b5c2488edb0dc642dc2bd857f0afa197c32e86a70c123a7431a8859100e014479380111bd501461d683f72382391c32c80b704863a3a002c5af09b5000600283d707be014475d815b0b5e0f442f780011a0e3a0a000cee119a2334c439848709b61e743d28ed70fd61e144158491020248c46f58157217200040038103020a3a9c2329371094a135c1dc84d30ed208c40f8836080a300141eb83d100a2405c694815b16b6074a028c00507a2056c028904d0b5e477c24b84911e3204dc823405182b6014402a406f821a4d3a02ac7ed1ba62d6a028c15b08ea014491884910b0203bc6dc805480a311d424380370b5e056c683800507be0f442f787830b0221cc3d287a30f421e143b5886d10ce020c2bd86090d4a1ab402880d30246055c000806e8247328c0498e3c810717bc3728083145639c2041c2310105014600283d107be056c23a878305aa121c43987a50f0a04043d1886d0f3a1d6401b80450b5e181c31d86350d0215ec37b857d0cbe197435680510246055c0a98e44824701140918179015e373411881539c6a0a7c71e4051861a05f4028812302f22eaa028c15702a6131c72b8ca519420e6c028912a85ab21cc3d088670f4621b42438d07008a17bc04186e520f634542be865f0cba0b6c43987a310da121c2bd86a70d5a1f343d2876b0f0a1e743ac80370002048c0bc80af01160c5c16a8ca519420d8c57c43179b0a360c7b690870c2e441a16ac06f07360e641fe8e0705aa0d0418b4083890e21cc3d2878502021dac3ce803706de3e641288fa91c5a0b6c69f8f61009e048c03791070106078c314478388ea056c2d791df0922238433381370f0639c2470c15b23be124423a909f0b0239c4804878384423d5a2c0c5af026d11d60ad8d0719ea2d6c2c08e04886711d4918415b8022056a13cc7830f4621ca0adc00507b639d41188fc68083151429e9370800b00140208ecb07e640f413c8ecb1fee410c35d86ad02b611ac24889570cc240e20adcff70d5a48c4730815b1a0e2a5478a400580822c14002407388e22522002c0411d9609e41f9903d1e2a16bc2199039092248c4730803102ae410c243887311c2424c3d28007000a1e140398123053e06048004433a08604de26d887280e73c547f2810523f5010603990350082403c1f6903d201e04dc8078f15090a248a09bcd97008606940868b31026d0436086894d20bd0106039903500823c548ef84952072125c81e90430866398423ac0ef02664902219c02d046a3fdc15290012302497c23a404180e640d48ef8a6d086640f40bc9043006e11ac37188730f3a1e943d187590f0a21b40938123216e15ec00281570afa131c730839b01de0104815443382f212440d49043207210cc8004a6d80e640d453692bd1cc129b61188fb280e73c9420c807314da477a54fcd690f9528ae24891de89b71e8c43687a5006e198426d8a2a94db0f4479283e7207a410c24890390cc2125c78a846b006e2a7c439407380e60fac5b7407380e63b4a443ca6d110d18be0f5862e847b033c11e4459801e1162389cae30e252e9e1bd884294b708642c782030b06296c109434ba1960d2a48bc1f5122d))) (q (q (ReplayFast.packedGroup 6 0x8c46a245a3802232ca2cdca7705ba2e42168c00927f2002416e82d1147d0dd638c92db1fd90cc61ba83df07e211c480542f983de515a13acc9504ad09c63a7865080e32c4c2cd825f00e106362a88f8882bf018c82e4145828a214a079cb1f00e301c4079815f02270cc49e68339018600449c381fd13a222342e7865d10a6044c155415f818600449c383391406483a079c0c300224e1c34f800900e203cc377815f17ae29ac39f862f0fb2213436d8bda82bf1bbc1a7800918962a4443b828905ba301c2a887571f2e0c8417c40f3869e03cc0af41718c2a2292079c011018607f49c3830d01e64b348f886f082bf0044061938702e2057c568417193a2002412885a31491057e061801103fa274405480a3012e09d413887110dee4694281815f11ee083c0b881de82bf07941a7800910c218ac0af818d0f1a1f4c9d58893189d1bde06182750e2200440fe93870de3153c2b946ef83e607ac54846db926a2ed236ac89f01950be639e93ab0fb21f4c426887f101e2bc462682f916e51a9e39788968b2f15fc2cb463d801217a21cfc0c3290a23f46e4839f048e18f49ef469f970a061458f42838506040c87783188d371764452469395c62d6a178cae305e10b6657182d8821b2b8c086461f95c6187a346cae311cd1a265718bdc8cdb2b8c3cf466b95c61f0a245cae30915173e57185ce87532b8c1d4409395c6024a230cae308c10f3e57183ce81a32b8c068419595c6065223ecae308f90676571819c834f2b8c0d341ff95c607fa32fcae31301197657186928c7b2b8c34f45e395c6178a31dcae316f1044e571811280332b8c00c43d395c60f4a31bcae3133118d65718c428c532b8c377461995c62812304cae30de117be57189a88b532b8c4dd43a795c60e9a2cbcae31355102657184088aff2b8c3ed44bd95c612f2031cae300c515f6571876e8ac72b8c62e408995c602222afcae30cd51576571872085eb2b8c17a454d95c619b208acae30229152657186fc8a0f2b8c31b44e995c6157a264cae30ab9077e57181de89732b8c4cd4481a4ca1154624447580da294a22dcae3032604c40cd806283cf148c0f390c121d2327a1b7d145051b2b8c9b0866a81c307bc1468615016a038446740f78da203da1afc8b7131d01be571806e8617031407e4307a3d62d8215fc5030df5072e0f28a54828f10449d8412f86560d7a065c0cb025e051c35285e900224b52097cae30196051c352830b122a0dbc2cb80c300220bb409790e303fa27442f48451041e214c2af82f0825f032c1b7830b0b2e030c008938709d2051c35282ed059e24544f28475041e04bc20c82bf067215240ea81ca857f2b8c12e885301e2157ca07412f86de032c1858597018600449c381470d4a0bb423a82b9060e247c10782bf13ca24542d092330146214c097918f2116092c1288a49097218f454184cb1812120422d412f8616051c352836f0196165c1768475018600449c382b9060e247c4f2812f06722a3c25cc2311c850c1e1908306825f032c1b7830b0b2e030c00893870a0e051c35282ed08ea083c48a85a110a648cc15f89e5025e1b5475e8a8f0e5504be1b780cb0616165c0618011270e247c0a386a50a920bb423a820f122a1684429809713ca13a4264940f023e04bc5fd930e88eb051c35280cb0bd211421b7c30b030a50f40658147286e0a2c99940cb88ea130c23a87510616188c32884750ea20dbc1858623028e1a9425c909524924154065905d0a1e493c55144b988ea1d4400487c5028e1a9427e850f143e51e223ac00908e9075629181d486df0024a1e8474828f12e44f48147133a0dba2a4c5491739141e4f284e90a0e148c2a4c289184d141e1c98b9689371a54932436f89360c2c28381b306de00243118a01050e2e6c2a684fd28f24a844b945078616141c1858a0105160a1c6128b9b287a1d448f7932b1842152420c90be8a932ba45b88c2912fa186224dc30b09361524500828b050e30944558b9a8a93126c1858507801230941448185173513a63468ae68937126c25cc00906162ef414481851701126e24d85010615126e4ce85968733269c21e436f984a0a241458b9b24ea2802185c36f06160024113943d13fa09f4596436f844e26741b784cf06160024518827d13890dbe1858009140209f4597430b86de089c185899d1d9a09fc99d8b2c86df50f4113430b950609fc51842d3812e4ec20c4c3ed2441016671780591c4e2ed41f183eb1c46477c6ef405980b22ed40c48e2f0b4600243a789ed05a60c2c6ef809b07e20f7c5688e231c4a14dc8c184050ca10c2e1698e2f031201642d188ed001227b45ed8419012e0e6406f85370ef62b443eb91f30e0e2e12169c36f1c5506265da805917b610645ea851f1c5615442a381891c5d07c6062938683132f6c3988bb50a3e168c00489ed265607c45c28569128a212c18683110ef62d8c41a86db05c20c041858b1e80b32b8c20c8bb5031210f45ea80591bbe126c004904525da2acc5eb8a6b11ce07ec5688b850a423b4442884cf05a60c3c5ec8b4711b62d8a24dcbb513da111404d84e915a106265da8419235e2b441b78e2b0a6a2f4c24d8163012e0e64583843513da2f5c06f936b0eee1dec5c2878d0fae0c640c4815914d50e665e98bb5178643cc1cc449b97a62ed46ef809b13da) (ReplayFast.packedGroup 6 0x128c6178c2d173230c2028c55b0ab2013c028404b805e007c00380330b46155c2aa804b197a35c46b28c850dc6014c0728d5b081605e40458531091633a2072c3db0729022e2ab855502f2064c0cd85310a9220e43f588170116346c0728d6080a7012c00381268097168c24180070096004464e404b8b8a05942d1402f800e00bc029804b023600d2025c033002231b2017c04b000e00bc67481551ae2168c0038d650dc616ac0d488830f4e35c488585a283531a042bd86630d5a306a0aac007005e049e67f85a2805f049c2d18483005e168c2ac855524fa0f743f28829107a134435281550c7a370a0aac3ed0489049e1188d40823703bc63e811b0195012e08f8007006a156c2aa831d0946012c5ea411b993a0fb46554053806a00cc65e80ef1909012e21b8bc2800f00d42d185570ab21554025837f00a6046c6748487000e03bc6428157024e2a4454e8455152d049e2ad8557086e2a2c2998a88800f001c02585a306fe046c67484870ab21554439879d0f4a1fac415808b27860e04642408b811a022c37b411b80a64fac02540538b460dfc6b885ab1ac21bc468d881710f2014c8568d5280a7012c1bf85a30de2358468d881b0ff635c401a82511a3e17cc6ad808d0b3e32140168004800f0dfc2d18d710b56012c2ab81a5035233a46a984870dca001c6b081f70f95001e1bf85a3009606a46a981a519d235c40bc8487000e347c16a8d4b015a02940558833032e067c01a82d90236356c01385f302aa018c3fc8d0b1aae1ec402940078dca156c2ab8037230233543ce87a50f4635843f5878510da1584093907b1ab6001c6ed437f8b46120c641418388061474276843d0ada018a025c033197a00cc01d8cd70b46004463681b524f900d62d180350096120c464404b8066230401a846b23bd00d601a80331182168c0c188c906fe22ec68d88210f4e477c24b887300950dfe01a80331182060c51588c8830700d42d188bf0b5600cc460803b03060e1c0dac7e90f4e46020c1c18311760f5c45e84e518ea165467193ff0095060e01d840c806b168c45f88c3030600d4464816587da091441e87e506fd00d64618183117e168c01988c1008a00d4025838d0aae42642c185850b6e23140b283db153e22f445d90d708aa0ec411c88b90e3a231a0b2c6e3048a20fc4408942806b00cc46088c3030622fc2d186e30b5600d424a88bb03ee346a01ad0630b6e231411c9231118d00ce0b285a3117e00cc461847f08a500ce0b285a3117e00cc4648483006900ce01988bb00e6134c45e403388e200ca0b2c1b50706168c0b28035806a16ac1f88eb1070d0e0e1c48547070606d40b285a30776113425a8cf308a71cac2298840896b168c0b281b50706151c1c483bb089a158c25a88730f3a1d6467e8d810ab615641d88dc310fa526464e44b5836a059425a85a28ac7364c67684b58e56122e34f8872889b125465c43bb8ab215546838073092233b48c188731b321e944158efe8713151c1c181b502ca168c1c48d911a36208440d87a710761cac6c98d0710e633b21c4c547036a05942d185590aaa33f42b584b5089a16c421e83bd071230441f983bb1b02168c24e92a50cdd0eee2ac85550a7614e42b14389887a0eec226860d12d2122c1c489768b6333f434e85b0889b15648c192311b7e36ec2268c968d3b4a1438784f68b632e640b280970b622172337c3b11b8516c62ac8435168112d62ad85570ab2155425a899118a230cc21a843718a6282c303809b18aa0ac457a44b59bd233f45f384b50aae29ba25ac4b51a4216c464488690e5512d63308d1b096a12cc0e3870f0d3a15cc683866f19d6448c0298ce525e2337a337cd691a3517d63d388728b6334746db8d7f1a0e014c67884b31a26055c34e914d192d15ae3fa87f10f4e1d7c41e8d1b0e5636dc4398d0719e1158e62d8af70c0e026c62b80091419151e2d18165036a0e0c6ad85f5006635841f98d65012e12b62b08256806700cc206c0051a350e0e2698164836b168c2358183036a120c2068cb91ac906d623581650b4606d424184ad1a0e04442698d5b09ca0e0c0dd84050b2a19bc2b192d10ad6003490793a30a8e0cec4c544d38ab61aac22987fe895b11ac241848719d2460c91884ad04721f820dac1b509061bc20dac46b1a0e121c0da40538ab61564029444da53235fa0dacdbf19e1060e23f85a282cb05946b885a3089a060c6c384d319560ec46e785b703690ec62ac85550d520ec468044d382ca35c422681831b0e168c2ad85590aaa013c1cb87f11052134426986a902ae373c9528cfa889b168c243847f19f6341c6e3418382ca35c467e8d9d030632ac0da85b71026373a0dac16524ba35c20c1c1651ae2060c2db82391b9d060e2ac8555036a36f41d18cfb02ae134c413883b0306353c6e343a3892a336a0dac44d036a33ea0b2c5a30b6200d424186fd02ca373c6ce87371b0e0e8c43d8dbc8e6f168c24192d30fbe1d6431585c5802232aa1d1c55b0aae171420183a3178e11545e1472b87e60912390c4830b451bf624183dc8def347c2f98d5a8beb032c69543dd8ab215542fa41838aae15541ee818282cb0f640b287f722491bc62388d608beb17d496944db8b66136a377c7a50db720fc298469f8f4e21021d3c43d0eb615ac1d3462b8ab61564a4c45a38b46)) (q (ReplayFast.packedGroup 6 0x59c4db87f282cf0ff42db814f0bce19342ae80090b86458c3fe800d22fe0a7c12b82fb2492285c38382ec829f16dc3fe800d22fe097412b814f0a0e192ca18414f8e320bec02f896d136d050e1f580548283050417f85170a2a2f020a0cbb915aa2fb208dc143155503960228baa818f51e48e38993043e4d1c9a940b1932e458c48491130a0d017e16c85010bba188c283805f287a0ba413985fb0669017e28085dd0bbe002400f86230a0e1b4c35884f50c6a2864063846b0f1e04ac3a486a50676095c12085fb1216069c32d855f00220b9c1b1825d061a0a9419a8619093a418447687fd0a0615b422e872d0162046c0658141067a03940a7805f139e0a1c55f40e581ca0a1c4e389c902ce26fa19ec343067e0d0459a433b8a02188c28380c70f1e00245a983350bf6463c3a343358a0217742ef8009003e188c28386d314321e3c3a481a70731031e16c82eb018d047632e8218818f14042ef87490c46002400f82d91432141c2ee833504e617ec485855f0d6213d431a86d3079e031c3c7812b27620974152833b023a0864005865d0722178c100856d0da90476008811c86770b64280878f0256188c004801f0d62177419a82730a0e17ec12e82a50022177c3a48a191216157c31a86d3079e031c352833b28f2047613b81d1023a22d48c180488677002c1c885e31e421d7219ac2e705b100f600881d900790b6616c86970e350b6628085df0bba188c13984d9049626c216ad283258e247215ec4b70966052482e42bb89ce13bc0af84b28323493c84f840926e2254c0c88aea856f02cc07191951c8d0ac618a88a684eb1244918420d841a226c38482b684d300441678016848b033c8e84217960e50920fbcfa5103a3e720ebc5d9002238b20a0d2791349046e1b1891302820aec08d805f02b506a652d8450833f0024a1881fd086e1c44004819f015606a4576839f0ae506a600481a90387256c2f441a9833e03a421b80ab0022002431e88a9091a2bb40a2825f03520a94037825508d64b8464189bc835307f40d480f30c7624a20d4c46b0c6e3c820cfc1fd086e0044004942115d90516a1c92ed02920512095cac104c60bac00882e70e92002400f80970bba177c8bf864b0a0e1ac431a83490da606a409581c3066e09442a782730c020c744ec819e838709541e782aa8257010c152806f0bb604ac12a841112a247fa0d4c009003e18d428382eb00220b9c04b81a900860a940998baa835311ac004801f0bbe177436987490946186448585fb04e609d43008227033f20448768a2082f3083c3cb40ef81de02ba0b2c57d0555055634b82e70e35049e1f48e148237032c5c08bc113d22edc5668bb91766022e05a846880bf2d9402f808b106e1e2c86189f113d647644ee41019432089a077c2a51b99039652e8a4502ce295a068c02d27cd03263748216800f001c37040b9800e070a045c0070ec5017e003879480b7001c42b4059807600dc77640539dda3bbc1eb8ef680a315fc10c4027804e3792020c33b03662632013c33b00a20aac869819f067a009c19a82b1036609542dc804100a6262c368861f0b261142029c335004e0bb419e40418b1e1c9c176403d915e0162013c33b1686007c0298041004e0ab4043833b034a04c437c805d0569009e0208053010e07240e8833b1686007c01381a502560a8448786f901920342013c2e70082014c04381c903a20cec5a1801f235e0aac01e81af057a0a5c29e8545004e017c9d3404180a6075c0e481d106760cd48d780430556503c0d782ad008204042a2882280a72d0c00f80a5015a434c47b865e80a3068c591404b88ae2fcc56b852917a900d60888043274617fc0c9819b184624140a481de806713dc387870d090100be201805b074d001e0198007009600bc8c192310a5a334a017c033009600bc65b8cd7000e00d42d1846b00a2332c2488ccd01ca330c67e8cc10762014c669887d18d90146019804b005e32dc2d18557153d00be019804b19ae001c2d1802f19961984028846b092e346c66688170dc621e42d392a519a5014665c80068097001c022852f000e01141c6800700a2124402582390b46001c028849100960ec4354808b000e014424880350b4633f405c8c9d1922039465540b9800e2ce401a408b806a168c2ab8555191636046c380ef0dc603946bc840b0af605e436d88808097012c01a800722fe168c2ab85551b9e33dc6e186e301ca366467e8d8500a63294077840b02f21bbc43940538ab215540ab85bb0c550146025800722fe168c2ab8051047233dc6dd802b02ae09a2028c04b093a00d40288693192d014601a85a31a36205c43c86930b461984025800722fe329405c8c70809700d4003843322fe168c02580510116373c2388d1b00a62082045c04b000e168c65c846b1a6101462d18661000e329465584710d52346c40b88791a0e38dc64e404b800e00d4219917f005e325c11c8dba805f1134003c5a3000e00bc67f8721005f320c01780070066168c2ab8555197a35c46b286e301ca356c025879d107214c40bc87bf10e633a2025c033197a168c6b880071aca03946ad86e3005e155c2aa804b0a6205e43df8ce900a217d4441404b8b4635c4025884100a71e9c88540518b461d6401a8d71000e35940728d5b0dc6012c2ad85570aaa33a40288d570806) (ReplayFast.packedGroup 6 0x7de0fb903708c5017621d805c836b0744902405d842601740da41dd8e9a07720fbc37907aa07da162c1e50a1632ea0a5c14b23e50ad6348867484a713343a7838f17b5093e0058015041e0ad2066c0cd058a017c127947b2712143a127c0cd058a017c17b918f24da422c04a895d054a26ba066c34b04a6188417b80cd1b9a09544459133049e0e6c176425386960d7c01a80cb05ee094c008825d22fe0d221a5c0110e92425c32a825d06be18748bf9037006a032c1a4c2311cb90b1614f832b058a0d0c1a48749212d0d2657082ec86874bfc22742c5865600441af82c50bba31ec10e42c595ca0bb2091c25d0246222a06bc2a501ae09720d5c0cb123e257a08cc0cd087a017c12a8119048e49248b18f0f0555046612e8dcd001202248eb40cd8356492402f825d217e47c41d280cd019e25fc46886231432002425b82c5023217ba162c411281906ae4bf805f0c462864a3d939080cb0ddc21e802704ba00246e680e523ae09542cc82f70e8611240d582c7195235dc9248065055506fe004801f0d6213d20dbc00925f906963638792834714ac49c419b83c6026c162419385be176445183590e1206fa0a5c1b7237504c62959313062a489a077c2331eb1035e044804301dd022605580d7011204ac0d28b510889035e0d280d70ea62a9206bc0a50336064c0d18833034a010c1768b49054204cc098814b0afe23fc605870f2292467c411408982660d0c0d1883301ae24bc0d1883303360224a1c4343a03a483a0a5c1a31066066c927814b0113022422d40d7a03a035a09ad05702690d064b5803482db0c840b6424d8db20932070c41d01c10cb639a880a83c3107c19640d1807603420e5c1e103950cf639e862e8047008c22c433b819615e20a6c14d09910cd61a7834a865b14545bf432584623b9202acedf00aa0fba17fcaf323690ba6398900c800f1cbc2e982e9000d05b60b6829514710ba634286b485ab1a5403d42c3864a4dca14ec445006907261978982825301b440c40b788320bfc1af408b81961aec006887d21064a948c1800b016e22446a8857724e21d2c8428129092214cc56681c906aa1ae44ad9297082a0a741618a55150e271453f8a7d011629e214ec00d12fe12a205bc6bb22fe460c952887d001a16dc14e82e90e1a1d043a4832d01960b0c5408a55016e0c348d582d501d50cb62d0896a85ff339c4b542e9927a03aa14ec6bb2106003c95285b70e9a256c15480b70cf2153414e42c58c0e1a9a13cc25f238d04d628c8e54808f0bfc01f800b0a9613fca3c804704f22b042f44047826a010c02382c5007e0ba4196803d046a4612196c03f008609749768b370546359c588430b8bee17ec28342c585fe002c01f80430616002412e92ed05464b5416289710bd10c2e021830b04ba0cac4ca430b85fe00fc00b42ff80862c12162c86525a909e64f188d884e73ca478584872051054e3a49463056501ae035830d01fa2afc0048ad90e7a287431787d9109a252c47a8acd04aa091c31894430a06203c56b80c38176044a035c0fd157e002456c873d143a18bc3ea87bd05120044167806b0842097456280a9014618f40bc827280d703f455f800915b21cf450e862f0faa1ef4144801101860b3c03582ed054a0a7c19c8add02a609cc3b690ed0e0109ce55a820b2012171c3db867d15a5054e07e82ed156a2afc0048ad90e7a287431787d9109a1f543de894b059e114410587b715a610c456b8935159901ae07e8abf00122b641448011143a0abc152829f06720b9c56e8adb0c7a0c6c3b882c11c5a054c77a867700d61e020fdc69706422c5414a82c50b7e474c1b0912e83772dec3a08339065904de07e836682471c449df40fd824610640fd80fd018a15dc1af4123837609cc3978123133a0cac88b8bf105ca06145a58b25026e202a139c12324ea07b6195911717e506ee0918009287a2fba091c1bb133a159493a81fb00120cac172818504ba02ac0f68a7514e629dc50e8a3b145e4304091884483db10641859340837749d4004899d03da06142678bf917ea2efc594861704fe17320dad2ff263610520c0cf99047236bc71040fb8cb217f40ce40359f8200d407d8181036a21f411b41b58e2a06060da8f73053e3e5413980351de2121c0ab82391f7a45fc0c08e96836b00d4778810504f200d477890b904e500d601a81118022262201ac0351f720444237846d036a3e7a088c0351f7204447c28fc10cc216cc35682350cfe389c440887d0fce2c0c7cf406580ca05fa0dacd111f7504460888fc1006a3ee433080111c4e06d483d8fbe836b16cc0168d19110500d601a8fc103760044713802d1f763efc23f81b51f3d06ee24a8946836b06d45814111854a3e5201ac493006a251c7cf40359f82124c088837b090648845d383e5037600d43e342c3951a246a10cc03b09bd070e321877f0bf1042e5a28b4d084e2d2a063caff14cd018606380610c22171c1618218818f1844560861100c2042c06381c3008636bc17f8c171b5e032c17fd1dd149e08c430542e99efe4774a0841c38216018430891c70386241a063c5b7008e031a16ccf931f220f5c7cd40338a6600ca139c0111c4d053e88e855c801b053c0068ac0829f00342db896d029d059e3a088e2829f497427f400d8b6e1ff4006917f029e179c8b1858d0b82)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c345805a802b002421b806b00de1d2c0fe9459001602fc1468051026e004411380c31742005404f40c380a231e420d40bf892216941b7409f81aa027a047c8a109561182005c06b001601bc3a586b50422114200ac75b09da0f14202808f03be005400e814c813f000498a400b80de002c5d0806b00a204dc21b84190012174c4d1800d0786089c20d8080801707f41678137086e0024005807101e62ed45eb8a6b17862e140f584f30c4e1f645ed880709564e345e9400b83fa0144008800b017e03d2005c06b00a204dc21b84190012002c2e989a3001a0f1c04084bf06623cc2040c2270012027c533400b80de01ac02884370022002c040409f963a2e045de8617114902063a580d30d6a3cc425f8f21026a084404082a504b6088432c8a42801701bc3a5806b00a210dc1c5838d288a161400580c9078e004406984e31c2e020404f406f80de014412e406f854a0442035c05103fa0044a10406183d6189a028c1fd00a2057c0308711124e0512030c0512132160c0b8813723be02a405180ab01d237248e891b125e209442d4811702ee264c5d082ec80a301ac03080a90146002409b893f019605c407481fd086e004403785a911ee2d243a5810d023a2a6c32c815f1b924744061857f00a2165c4298713223a04545d0810100e1057e0308137044d04760868137076e0182086c06f0b52018403580a9026e002449f817101462d2438f8ac280df01ac03080a30156002409b893f02e203a40fe8437039e043415284e9054201bc2dc82550cb2047417681750e3e057a0bac171026e0184004893f0156028c03581fd01d20434274806f0b7210dc15282550cb2047417680a91326089a08ecba10d6e4ba41268176821b01ac07481fd021a051408e874b0862186431d83e082bf4b8416641458e221c7c03586b5023b05c4088c01105e104360048061026e039c0384101913a380411d800080d7018405480a30156002409b893f02e203a40fe84370022067c27c89a3091a17a400685730a0e1ac4088814500d616a427784bd0122095415286290cc901ae0cf806102e204dc080406182e20b3c07481fd002201ac00680ab01520e6408685a900c2044e408822113bd0436008800900d617a4454843703fa05c40cf84f90a0e1ac405180a90222051400680e901560e643528573091a268c277809104aa0a9431487990d1d0246004830301221b746e4810d04dd044645489a302be10bca428787057a069c4db82fd022101ae004801100d62ef40558097026e044c4178afd159614cc1a54113801200440358a7301562b64037817917ad01ae0b880ab08a2082c10182cf026e10dc0358a6714a629a450e894b0632189c3e88a770f6a20bc37f8113145d01ae228820b02e204dc21b811d159e2afc19e87d10f6a1bfc0358aae823b1144008817101d207f409b8215105e0a0c84c858325e216a40ba809317420b9c9748c7b23a204720bac451054a341c0c0834b0c6205d40a04283842a11ac10ec0111906074a10ac451041600440b882cf026e10dc037817901e62f0c5c280bd050505e6090821482e308dc26e8237026e08740bc81711f163f3400093f082e305e411b821d001a05c411b819f0e9604dc339914282e304dc21b841900123e347c18f7f07ae299c5d98b8102e22ef20bcc237043a03a409b8009019602ac1d1819f001a05e411391d1136e46c44b68251021a18c47f54179846e067c05480a3026e0024113914302f226da1d1c0cb00023ffc33d9142843b1d2c09b843700124b6c0468553078e087439289a3044e450c7c54237801217a447c421d886e4b6c54c411181220952087d15b210647e2058c347021e02c415282368163043c1a3821d022208dc41982a10b6e0e8c058421d868e044443e821c846f00d411b887d0b390eee7368c371c85043e1dd83470022262410e85b70b8e043a1ddc011006a08c44c48715043a37fc8a08e6f055e0ae443988eb1c65043e2f2805f0bcd011e023810e87630cac12a43a7846200d21cfc2db044d0d1e01a80110462393216dc0fd166d0b1e20f922284e7188c13840e781ce121c13980cb063a08c400882da81cf121400882311bf1036606580d904ae3c8418e8561068d03661cf80cb059e097494593b1276a0c8412b92b30cb20b1c12f807101e623b42a8875701ce03645c2439f819600444dc439b8a560bfa1ccc46b0d1240421c4cde904ad0346068820886ff039412e437986f229da194c93910a909b623984e0849307bc0f289d2841f185442f91c0836722c487941aba0ee39b20cac1e906fd043619c81ab0df6097412a8585065232a41368dcd1a924c442c381b3041e184478782ab008e04341e689070c1214e40ca420f8492499c1c441ab841e1bec19485b70b0a06cc12e82551b9a004465482a705564fac1e6911521c606ac1cc86cf0a72262c41143999bd2210c1188394841f352419485870b0a3c3c124825d04aa3734654820f07130e24023885a86530ca4368898b089217a21cace5d1166286a1c8ca5914960c3c51143898672503a1c3c64b0012007c31a8ac0870712841094381888e45aa01fc0c503fa19b4344803f28450dfe05988ac86f3294c2c48a4686c32e8c254435584723bd21a5ca930d0d0d2614882c083a325d4983819c822f07440e284e9022e0aaa109c42521d5) (ReplayFast.packedGroup 6 0x433497f8368801700e412a801301e203a40268d491066279c9dc800b000e00243a08a03131647e40b3830b0c760da4365809100c6214a026c01300721bec12e808d24ea35544c5808d01e220cc12a80a9169203ea01cc2370376004a00dc62d23a5004e03a93b9002210640048013030a006c01c8baf14c22b1c8608849108a1ef43e0804d00b62d741908247060a4b8c147829504164e8459f405ba1b6461c0f3404d830a245400482cf05a24e5434b824f0236213c46d828f156e2d7201cc05b003601d40048013030a232c9dc8007064e004420c80390ad21f7442287c10099016e00d8013030a4ee40038009157a24648e9404d830a245400482cf05a24e5416e8697049e289c554811b109e236c1478a4c8073006c03a93b90012022c00d8013030a00249dc80070a0600e403a800b0832021426284cb17ae1264065804d0a3e317a01cc01b00ea0024009818511964ee400383270016106401c850313b606e455e83572506012c3ec84c5109a12640268c5f05d2304a01cc08f1da1006e01c93b9000e004c0c2832700ea004420c843d0c5a474c00d85d3283a0cec318863300ae17348d58b908037004c003843d249200e40c2807527721064049806f0036016c3d9804b08aa0fe2037c013000e00e403a8009030a232c9dc832708320e4c2b4884b10e2190c040806e8127004c003843d0c5a474c01c80750012061446593b9064e002c008841901260e4c2b4884b10e2190c03786070181024e16e84010d7900e6009818500ea4ee414480390c72001c20c843d17222afc316843f23a62d5a01cc289007201be0098185172100e614493b9000e004c0c2832700ea106406583930c0e18fc38286132102474c318401380ea4ee40038419001201bc39d803900260b6c193809305120cd400d87d710e2027c2678193103e0cb43718a36813f001c4d940938e76001c20c8327072615a44258871013e024c13f933681271064049809f099e2c6430b85cd1735024e5d8832d1635004e01c806f00ea4ee420c82cf166e024c1c98419277201d40378039059e2cdc0498007064e1cec00580110ad2212c438809f15920b8c32b8bb104fe004c38b83210179027e516832d14c5024e14482df05ba248449891aa807301bc03a93b90832024c01c828905ba027c51b82b11429027e049803905ba01bc14482cf2772001c509832700ea106430b8a67250617348d5837103f6100201cc0932772001c509832700de01d40058011083200e404f8617017e166c2e680c196b22b340098a66817f027c01c8093142601bc03a93b90642166c0038327072602f630b85cd05de1cec20c85690c8e211411587b5105a040c37f8265037a09043b086bf23722e5204fc093059e4ee40038a13064e01bc03a800b002210645568b1b145a0b5c584801303f62c2a009d0c1108e21fc3c68523002500e604982cf2772001c509832700de01d400580110832002413f896f04f6258404f82d721822c24423878d10fe07ec5858013862610fc0f386c702c22024009912d0c0a025c32480390f71024e9dc8a1300ea01bc20c80bd044e3b445c88419000e0c9c7688093161d02f61df8add0a422f0204fc96f0a462582049c6170b9a0cea047c00923560b74520408b85ba2564513406f88324ee403a806f142600245fb8ad914e62e3416e81d4810b00245138aa903aa298203ac2db000e2e2c0038bf300ea4ee4003832708320a24042808b05ba289453383150735022e1448011083203bc257408580ea001c3038bba8103181c19d40758012001c5f7406f800e06da035c4cb17dd019e53b8a1d14a607545384061a4ea0bb202dc00701d6259c00385050832258c004832700ea0184295831505fe2fba026cb3d0095002e008805b25da001c21e80c524de013400582e7001a03f41678451002a4024a1c80eb0a0a01d403093b512cd018600384190012181c0ea8bee80b7013400582e70022001c21e800d01e2011484c85830b0a1fb4228801508ee074408789670dc60d2a028c47700ce214a026c00b001a001c008804d012632e424a835c809b002c07e82ec802b03bc5aa400b801a23e2003c00700d6014409b84370022106400482270016299c58e8bb317022ef405e81eb01024fc419e85d30bae26b43ea87d90fa2372c0458789100e1ed45db91c10dfe37cc09f820b045a02149358bfd045205740bd858a8017002c00a8011086e014409b806b044e013417b89031bae106a026c00d002b002c003806b03fa04dc21b801108320024588812717c6228400a8a730d0629dc3038ffe802b089c00a8b8f17ea2f340308bf8802b089c2638bc516422e1c5f0861b0d35002e09b806b044e001c02880110016477470f800d11c9002e02884370022240c06092ed0e9604dc0358227000e217420d800d04360132003c06f000e002c0068430801701bc0038431026e01ac113806f000e1a540fe945900a210dc00884190012174c0cf848d0a0e0af404082bb0eb6338c2e48a5314d229cc5178a6f0e7a02f41d7820e800f07f4037945900d60144004800b000e067c4d1850711e200743f94007886e07f4037874b28b2002c004806b011e140c16781370832089c00a8a6716ee020458e8bb317022ef45db8bc10bae0d1430b80bd03d613cc2ea93d70fb21f4440387b5000e0ffc13381a50f36)) (q (ReplayFast.packedGroup 6 0xb8496686bf051e2cac120826b126e2d3a060c00f03de2f041a78b1106b21f643be8add00ce2f3c310809b02824e3c5b680c1048a2caa060c00f032a29da05fc9f9178210a45f940bd83d2294a04fcfa50dca3e9a035c4190ca50086539806f00d6018c0108bd704c213045f0406b80424c8a031c06f00c601ac1758b8c80d701ac0318337061a0b3c0108bd7001e2b640f283510faa1e241738a73169a048409e8831009a27d2031c06b06722fd4167800f00d60c3404f8b8d06a61f4c43f802117ae2fdc19b832115b2018c5b4409f865601ae0108a73264a01ac5fb806f235e2b644468be902c600845eb851114e604840e482e713162e345a686d1044a0c3c5b4406f94e62fbc01084cb17ad01ae539802117ae01ac539802100de2e344c1932480df0084539932514e62ef404f82cf00422f5c29282e7169a04f43a581eb001e1ccc1ac87d90f9e1f543c4802117ae3d249e38419000e2fa44fa8831111e11cc0de916a8043008405f800f004201bc050c96b053901be5c68011000e4344539806f17d2028404f8bf715b2058c010943b17de1cfc048800f05e60c3437d40a1800a004401081f501562b7a048c02101222fdc05e8011000a29cc0608b8d013e07d456f81970141030601080bf817a03f4a2f81b6817b0084007834100421112048c0210122029e00384448123008404889f5000a0d7c5398bef0e52279c05b81b7098a2f845d283a110a61682048c02117de003c95480348043029c5fb853f014e2fdc3a28bbd0ade0244a1e8b8d00de2fa40108ad90a2a2fd400780a717ee2c440be87d90efa1e440b18419000e27d4861809b061e22848fa8b69038a2a9c59340a7a87a2e340108ad900de2fa4007851701262ef2010c541014e27d400380110042047c05581ac814f02445fa943d171a29cc0f5800f16224a8c3ec87cf0efa1f543c491af17ee15040378be9098e2f841c792710e1e1064053810901be06f40e0809702ba047c5de92b50a260e0425b40a794e6055c010d43d171a46bc5fb854103f204cc010833716d20c441dc409180de2fa40078b5315b20244281853f177a2fdc049943d1719024e0f288e902960c541ef866881232d4c3a98a73171a024404f8bf681231d2c8d289f50ea62e34448841916a62b640378be9001e2ef428a809b01220b3c05d830d21ba1f642c840918d762dec49e800d0d2227fa037c06f0a6602445fb86cf0de601bc539803301262f82048c06f00662f840488b53012629ca048ca730122027c5c64091a60a01be0488bef2552034c037409193ea001c16d8b8d01222fdc59d80bc812327d45398005000e02440b785eb014307d4539800500221ca45f7835f15be1a3405380a114a102f65398bef036e131416a8be0813f003c56c809103d61ccc36f834f130e0d5c3ec800513ea068c5de409183d61ccc00786df069e261c1ab87d90f222b64394841901222bf40578bd7013e2fbc26785230e162fd4262818f037a2f840ac8157174a126c51a814913ea004442993d0815f14a499a409f801e02441a786df15fa1064019853317c22244049c4c717e9024604b841915b22ef404d85a113e9023e1bc8a1c811b0d7c21e803c811720645df40858012007c185890a8103124439140758e9e42fa037c00f0539019e04d82c680c71b1c286406181a60d82020c1e303de2afa01ec00f00690076a1892e8801f003c1cf800f000e00449ad85a10152028c00290e306be49248c7908b24da0e9421d824b21ae2bbc350845f096d003e030800f0986018401e800f0ea2007488b82b2807b035c030800f05d650f4195928b00ca45fc030800f2656267a00ec32b001f0184037800f007a007420c80cc803b01bc01e8061044e017c0078119054a188c50c82ed053e10e42db8339003a039c0ec84a30a060c3403a82cf00ce1f7498c403d803a003c03a8061044e01bc02f82cf0c460c8c329806308324c740ea83b4803b003c0308041066e0202007c06f00c2089c02f82ed0022188c3a7827111da42fc006925705ee51eca3f80d7249e00f4007801d010a0a5c80280ae810b26e4065403d87522a8401e408180c201bc12e80cb015a37340318011044e007c03a81190a3e194c280843d1692033c32f834a80eb27cc1438b8a80df2b04030406397220a1c4fc4061932a01844ce828b13ee018c03789c30a1e133c88b89f280df0b94031c061051611948f789dd06ce2a146fe89f313f2273c09782410b961d9a030c061171a0ec40308b8d133a018c5fb936b25f9018e4fa8061171a11948f78b69048226745fa806315b2235c0654063a6be4bea030c34f1329016e53b834d17f100ee008803b0462404201dc4851caa121c6fc4005800a001c1d34005800e02c4008800701f2001c73780a90156120c051803b1cda016c01a80cb1166018473380631bfe0a8c719800504324ae494986a509ae12940d983c90cce0bdc228406389b621ca030c007006a032c0d58e6f27d64ffc6ff405b9cda39bc2da803b077646043d1886d1ba2399c641846b091e4e8c6ff404d800e421201cc0070b41004e00383f71be60d7c46e8b1c801704b4715400780260ce400393b50025001e01c93b9002203a4078800b000e173c17840078152004c01c800b00c2279c93a8833014619ac08b899316921bec0268d492772001c00485390c12) (ReplayFast.packedGroup 6 0x4a03fc00500a201bc0188057001e002420e8bc70a26024c9dc942480632f3c20e8bc080271f3c3c88bb90d8a299c0f5894f067e003c01c80fd059e001400880d302822b34111888511d2058c496818b07f6025c01881070172004c09d807e80df022c00d4057803600e407e800500222e0420e8b0717050146003922d003700141af8007002203e4002800927e60314008800725be00e407e800500124f8c00d8bbb0e76025c062800f000a00440038567159a4e3c18b8ab101d62d845d280db0ba2014200dc03901fa00148db82cf001e2bfc27987d10f6a1f643c8842700de006c5928617001200143078097001e015a00dc009000a01bc3078097001e006c8c78b6724f6094418783e71f35015e0518b6724f60c3c02b83e706723e6a051c321001200143078097000e0044919800515fe07ac007803901fa0b3c12a824104ce06f40988bf31202105a03dcf7f046a388a01ccb37007101be00881f0807301ec002800900de003c01c80970156183c9f183270e7a028c05483590fb21e4405b8bbb0ace47b45b080f7156102de004807b00de001421380ab0c1e01ec002800913ce02dc19c835f001e3df41878b6700360b0c59292ff10c6042a054c00500124f8c16e80c68147001403d800900de00e405580c127c64fcc30780c7014602a404b800f05ba0cf43ec8791017e11ac06480c322fe23e2064cbc1156203ac47488f309362ee2061c00900f601bc00280ab012e109c02b927b064224aa060d129084e088a05fc0390156003c03d804b031901ee03d81fd0022001c4d0888681170044583407b802213fa032c1db00f60ccc542911700c901ee008837700f31064095802505da005a03bc2f50119009603d92f7000a00f4012807b00f210d400789e114a62e045c180bd00da02d407187790eea1ea43da8077011602fc0068e2f1c460fc41eb8ddf056e389458790f3206e0f047ad40bf800a009403d803d086a2e0c4f08a5300da02d400780bd01c61de43d487750f6a01dc228808b859e003c10586ff047e2c3c2e9827280ef001401289e1007a01ec21a8b83016a003c05e8a5300da038c3bb878d0eea20b44018b81011646bc5c880771712144c8fb91d9161e05b45ab4077866e07e40b7853700ee06bc099925480ef0cdc0d881af0d5e193c03b408b93c22e0455f808b17221f244998b89126e2d5a045cabf0e9e022c5c288e308922e2450491d916ad022e04d81210a4e4cd40f0830d111a2e2203dc05b26560094529802500b64cac00289e1017a2e2c007806d004e2e4439884c5170e01ec071877b109615a4265819924722e1203dc00513c2133c5c780b300be2c3a033c00f1c3d016e27e8005004a2afc4f0800f14a601b402d85f91701016e0128a53157e2e2c01e877b109643042678b91171e0e1c4da4025801e00141a7805b15820b3c012836300ce27cc538806d01821dec3eb835905ce2df2033c34f000a00941b18ac1059e003c01e843500f6022c06480670ef61f5c95180c280cf003c002806702b643ac5674067801e019c2fc408b95820b9c03d803d086a009456082cf001e00140458adb02b62252045cac1059e00f421a807b01162e6400780bf0a2a29bc5e3812917d5022e007800528ee022c5d940bf95820d3c03d8005004a0d8c167800f08920ca4186830f01762dac52384cd16c501ee01e84350e9e0d3c002802506c62b04167800f139e27a44f5807b05ce27dc95187d90f9e201c05f8b9913e247dc8ec89d5279a277205fc5150a4e27c447189ec80f727a44e7874f001e27e4295809305ce27c44e189f7099a27b427b80be804b016c012800513e629c4036888915820b3c00782e717e24a8c3ec877d05a6037a012cac1059e003c01e8435235e00940aa807b0e72035416982f881ab00940f78ac1059e003c01e8435235e055403d92a30fb21df43ea878903f21d3c0e080b514d220c403684c7023e037c5e280970846064478840c9801e0014a3b8bb3124a2f02012d1af007a10d4560802501870b9c03d4025800a46bc4fc873315820b3c00789c303d60d643e887b5007a10d44f589e903f21d3c352802505ee003426381f713de15040c84025801e45f4228802513a903060078ad70bf22eea033c00f00ce01b4534407b869e2c4403d40bf898e27ba03dc00f000a27dc5fc9155124a2f3202dc05b007a02fc02d80c3004e07cc39f800f01820d643ec884d1da2016c2b29133241e0ed403d82c50a422ee2061c00f01823b44281915b00b5030602d834f007a0b3c58883870ec9016e13480050e7e016c0078ed112c614245dc800f000a1cfc02d8ed10a36258c2b28bb5247203aa02dc05b13f102fe1c3820480b707bc007834f0b360d643ec877d14ee0024060803d00b61d245e080bf01862b7404d8195217e2caa061c7492389030602d81ef069e00240078419178229dc2cd806d06b210b43ec8bcf0efa10d42fc80c312ce48d456e8bed0d2a1154942853b080613ea02dc34f16222fe400480c100b62fb4061825314ed030e5e0800f17e602fc953405b8182016c9658419086a29dc44780b5179d03065e081ef001e0d3c58883590fb21df40048add00ce2f3c06080c30a06015c293857528c610d45ed895d0066135409c40c3801e2f0456e809b271e2db419080c103de003c1a78b1106b21f443da87d50f7a))) (q (q (ReplayFast.packedGroup 6 0x447174013802601a400a401380360064009401b86d6006600385b7002238bc4b682211e75005e003836480273e940098ef727fe3f42009cfd1000e3e9493e84830fbe1f943ac8817105208d47c6804307ca106c23184ad1f8a19840098fcd03063eac02784a7072e112c1e985bc8027001c354822d102a3cec7d583ab080612942f0801a800f005c63280130e9e1ad400b86530832001c12e8ac1004a143a009c019002e001c560808d0026032417688fb0f55006600b865308325124632800704ba2b0402f88cd066e016c2874017807e005c003802d001a0062016c007007e005c016403f807e001c12e830d04ae09045c080cb15820b3c9d893b506422b340e583510fa21f041838bc0807f001c945402d801e106a00cc00f0139005e56080170c42006401687490ca100b600c806b005900f6007833b17762e0419c82bf1da100b600b803d08060064009946328590066016800d00220064003825d054a012200cc0070712012c00b804124ae0ef4049800704ba0a9400b802d086a003402082f7000e097400c8c3b063a2ed406c84628033101c0ce801906b600fa025c007005a0974020800d0c9a005c20184350c42132412b80951bd20bec6aa84f1143212ec1644041802e188400381bf00be4f12016c01711da033200bc85d000f0044003812b0832005c0168001014100b60168089000d00b600b8079000e45fc326864b025600b40008119086a445c1c7947b00860134176924f075100b600b800100f2001c095801705ee09546548041008603b4016404180f2001c095801722fe0bdc12a8ca924ae193432580650086128c15580ed060213243518061157500a61ca82210095001e00b8001000e01d400b811900f1001e003801700f2450415c8343001e082c01e82cf00ca025c12a8123079600a49a18bcf00662e44595874f238a02d40208281006e0372014c00f22fe210c4af800f2822027a003c01700f2001c2bb80cc800f005c0008029010a001c00b4029810a005c03c82f705da444c4bf811904aa00a46544085802e01e43a79091038a071c04282f705da0c2412a90bf195102163a79091038a005c03c878f04aa19546e6808527160a6c46f40798ca601e40098017000204ac20c808d0143445c01282ec811304ac90740438112010c15280d48133097c12140878136181c019408186724c4404080270e821bec31280f705ce097406d804d02c902060078087131a0202043c00f0b32020605d800480ff07bc05e407784fa0832037c0e1013100c60188020808f3734023406da81e4502030d32b2762022417b89d71951016602b825c809729ec1f183d11e8d00de53b806d006500c603080b9083a00c2016c001222e0bb2005c00f0009001e13185df0256081c889807680030cdc007800100220a94128804d00ae001c0698037001637c4192802d06a900de3f68a0f005b0204016400b810e21cc3ce80ff0016020401684db1e6a0884714402d8b6e01148e3817f28f2494410f8a650e320ad4375400b88a206a415782b90691001e02b82a5002240444089011000e297c06887a50f0a0164641815703a626f4092817f020a3dc2003cc831dd9000600882a504a2015c005800700de00b401b8239044200040508ef680030004006803507ce2bea01bd44b1c5d00b652f8acd005a38ac7178df1006e012a016ca5f005a088403f8ef700963bca03fca5f0142012c7af834b09623ec403f8fca81433f447b180151f6a3cec03fc279220d012e104879d0fd6012c37185171eca17b47db404b84121e844338cdd104a3d72003c4890096074c4de817f0946001c5da404b8912320a005c0110016012c8bf834a8097002c00882a504a2015c251831d069630648e39479009601c402f8be31132493a025c753133a483a005c32b0196004412882a52886002c037917f002a08cc000400b8076128c038804b00fe46443a78a06800f002c0038fd11f4a4ffc77b4007891202840038ef303123bb2050cfa707da3f2a003c0071f4207347bb400787da406c0e98f7128f20abc0034005800a0282072c0050491036e002896481af00141bf40d5800a2eaa069c0050e05002600481dc819300140a940c7800a0392062c0051329030e00486d6818300141ce4003800a000a05fc00506c502e600284a8816f00143aa40af800a25aa055c00511dd02a600288d2814700143df409380122c5a045c00523ad01fe00289d880df00143f74063801205aa02bc005254101460049294809b001482f403f800a080201cc00513c100ce00289f8806300144f5401f800a110200dc0050885004e31086e68013001400f40078cc624441484005800a00240318038800b006c0098005000e181c533804d177e13345da803305310016028801b000a00445838030800f006c003908500de004c00d8007076646842f585330e22015c9d6803f0826477c03f84e5113a29aa02bc01b0026001c1d985330bd6001420e805700720b3c0048bcd284a1bb45e1407f80ae001c00d80130bd6252c1d985330a0600140088009012e01fc18a821680ff003c01c82cf27b21f643c8800923ce1c14320831b015e272a037c01b00222c1c00d805714ce07ac0078039059e2ecc30a8641000e421400489ac8027015c028800f00720b3c002806f006201fc5338bb309e61f643e887b52772) (ReplayFast.packedGroup 5 0x38b2019c033001e000c5c040338022003c711402d885600e2014c0030835009ea2180270052036c9da4027a35e009c19c80d6804f009ca2185350ada00a43a291af006a2ed4016832f070a2e7c18f82ab0dea4c448b7847d009a50cc586402d806a00a401691af0052510c29a8035067228f46a48745176a4ed406081ff05b2014c0198810806b510c29a80291e424dc419c82aa8067055c1c840298a7e510a013c80d0a7e009c04093e4804f0ce48d7802901ae009a014c3390e8a1bd436681731bd20962013c3390e8a1bd4365880d0a7e05cc8d78ead009a119c06d802705560ab48b782b9002200a2013c3471e0a11e458040258a6e07e42b8816f0a6e07e419b81b10d5e1a64056841106ea19c2011c00307c9007e53b801f0b36002c5f98373003f001c00780370046007c173800f0066001c0128b91119e1f643be81e9006e084c5e787d10f6a1f543de8789169e04f44188077165618b4067802700ba09da013c11f00162fcc3a58033000e233c3ec87cf08320b2c5e0809701362b740fc838f278e2d449398bdb17da140c1368b6c804b002c0f6402397f200640eb401f80162fcc1b3800b17e6007c0038b910e7a00cc0078add004600945e7806f02a210b2011cadd0066001c5c888cf0fb21df43c8873d03d2003c5e0809b007e17e48fa82f902ae2cac0de8187246e18c2005c5650015007e013804f17f201540078027003e2f0426684c717b62f942a0838f00421c3c05280ad00a2008c1d080c2803f009c0078025003e00d202ac02714ed013e0088b5326be003c013800717b62e4401980370b36004c5e08003007e180c71182cb06fa16b2010c00308c5001e0038020803b001c00e404b800e0392024c007018900c60038030808b001c0d04041800e02ba01fc007015100be00389a2805b001c038402b800e179200fc007003d001600380a68007004c015801b000a000c00d803e800b00ac00d800304720f7c0168005008209d40398e24800b0fac01a83df005600b4002802f0b02341c041402f9c623eb40178fb6800b001c016802b0036000c1b68e3124620014683809108d614fc041808712f101060088e28800700ac0a18003006900ae003802d0022344400685b7006a0fac8bf8ddf1cfa0274015815700e63a642d78ea108f60884352915d1d0d00b6016800d006a0fac1f3917f1d3500b600d802d00aa00fe00882391bbd00b61f98fc707e608e40088e2a8037006c47c4025800e02aa00dc007008a00141c687fd008600042c28587018e15044c2854303f20e3c24e80b703be05a43888063074206d200cc0070bd1005600380048017001c00540138026)) (q (ReplayFast.packedGroup 4 0xa7c006401d802201ec00bc231045e019a006c00f00221b241958339005d00261a88caf0095001600c80090b6e00cc16786b3006a007c8bf802b002e0074005855d04ba0c341908337029e00c4002800d112100161bd8041000a02c2018c009017e1b04003800f0a06003427591e7081e181c8c180310a6600f201ac081003100be154828f055a003c0174033a54a0aa414782ad10fa003c00c800901024a7c19086c9011d00be94f8321011d00b6303801e801300241758018801316dc00c802f00110096152804304b9002e0058b8b004a11d401c4025806a003c0038027170200b401b85d30072007c03f872f0c0e0e0c5c1802516a62afc04d85f9050a066c2958032804b001c01b8b81004e007c30380390e5e00d4007807f07062e0c2e9802d170a14940128abf013617e4142819b00671ddc5878b571002091c1fa83ad086208f2012cb81004e001c01b801f170a149430380390e5e00d4007807f07062e0c2e9802d00660dec3a581f90022009443a89410c8a2c3c30980cf086212e409a4025807201fc013801f0efa1f3c06f802501c500de0038b81005a00d4019800f004e00e400f807f0c0e00dc3218abf10ea2d4c3be87cf170a037c0718525004b0f640de80b323722c3c0128b88806f00b430381c2806b006400880450092) (q (ReplayFast.packedGroup 3 0x243ce87a30fa203fc43687c10006001400b8029004600844fd8edd0ada184407d4003800e00443f682c1004e198c0018acd01060a4c2438a32802f001c008803b244228a47b88e93142239da006d27d1665001e0088007000a152c003800511f6003c00d40078032003400b801f05424f2c00340198056003400f82e7003100ae006801f0542003c013401f803e373412e808b0559001e8908f21093e001c5da4017802e003400882a1001e4044013806d0225009e808821c802f005c006801f80220ab40a384fe802f005c0068059008d005e156800d8546003200ac011002d001e0078007002a004c013802c801b) (ReplayFast.packedGroup 2 0x2000c00280070022005427f801d00264aeca0883d7054e0aa43ce87a5066e1ebc3f3800904a2015c051808b238e3d742f8807d0131002600983f1001a377a001c8f90003003c00380250556009400985af059e0044186800106720c8419b832b1276095c00582090482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28585 : (runProg 6 (evenMask 217) (s28585,get4 s28585 0) p28585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7709,(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R Z4874 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2002,(R Z5794 u102 102),Z2002,Z2002⟩,⟨Z2755,Z6742,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1190,(R (R Z5025 u76 76) u102 102),Z1190,Z1190⟩,⟨(R u44 Z2149 44),Z5982,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2990 u26 26),Z6893,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4176,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1491,Z5188,Z1491,Z1491⟩,⟨Z2347,(R Z6238 u88 88),Z2347,Z2347⟩,⟨(R u63 Z3234 63),Z7125,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,(R Z4620 u102 102),Z688,Z688⟩,⟨(R Z1734 u36 36),(R (R (R Z5708 u36 36) u100 100) u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6587,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3412,(R Z7503 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7763,(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4913 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2038,(R Z5812 u102 102),Z2038,Z2038⟩,⟨(R u127 Z2840 127),(R Z6795 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨(R u90 Z1317 90),(R Z5051 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2187 u122 122),Z6017,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3063 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4444,Z472,Z472⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5467 u36 36) u100 100),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2363,Z6327,Z2363,Z2363⟩,⟨(R u127 Z3258 127),(R Z7162 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z713,Z4680,Z713,Z713⟩,⟨Z1809,Z5732,Z1809,Z1809⟩,⟨(R u113 Z2540 113),(R Z6627 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7527 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3749,(R Z7815 u118 118),(R u65 Z65 65)⟩,⟨Z1023,(R Z4989 u76 76),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u102 102),Z5833,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2881,(R Z6828 u122 122),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z331 79),Z4036,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R Z5139 u102 102),Z1376,Z1376⟩,⟨(R u44 Z2246 44),Z6067,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3124,Z7001,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4516 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5606,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2387,(R (R Z6395 u88 88) u118 118),Z2387,Z2387⟩,⟨(R u127 Z3291 127),Z7336,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4740 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1917,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1917,Z1917⟩,⟨(R u113 Z2621 113),(R Z6672 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,(R (R Z7551 u88 88) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,(R Z5009 u76 76),Z1130,Z1130⟩,⟨Z2130,Z5862,Z2130,Z2130⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z377,(R Z4095 u76 76),Z377,Z377⟩,⟨Z1413,(R Z5159 u102 102),Z1413,Z1413⟩,⟨Z2318,(R Z6114 u88 88),Z2318,Z2318⟩,⟨Z3182,(R Z7035 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4574 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z5663 u36 36) u100 100) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6547,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,(R Z7408 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4849 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1935,(R (R Z5776 u36 36) u100 100),Z1935,Z1935⟩,⟨(R Z2694 u100 100),Z6719,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3633,(R Z7596 u122 122),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3688,Z7741,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4888,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2009,(R Z5799 u102 102),Z2009,Z2009⟩,⟨(R Z2775 u22 22),(R Z6747 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 Z1200 20),(R Z5029 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2153,Z5994,Z2153,Z2153⟩,⟨(R u63 Z3025 63),Z6920,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4328,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z5432,Z1496,Z1496⟩,⟨Z2351,Z6254,Z2351,Z2351⟩,⟨(R u63 Z3241 63),Z7133,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,Z4636,Z693,Z693⟩,⟨Z1758,(R (R Z5712 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2528 113),(R Z6599 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,(R Z7508 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R (R Z7768 u118 118) u122 122),Z35⟩,⟨(R u20 Z978 20),(R Z4919 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2045,(R Z5816 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2849 127),(R Z6800 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4000,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R Z5055 u76 76),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2193 44),(R Z6022 u118 118),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3085 44),Z6972,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4464,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u86 Z1535 86),(R (R Z5471 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2367,(R Z6362 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R (R Z7172 u118 118) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,Z4696,Z717,Z717⟩,⟨(R Z1815 u100 100),Z5739,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6639,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3510,(R Z7536 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3760,(R Z7821 u118 118),(R Z87 u82 82)⟩,⟨(R u86 Z1052 86),(R (R Z4993 u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2084,Z5843,Z2084,Z2084⟩,⟨Z2885,(R Z6838 u122 122),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z341 79),Z4048,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1390,Z5146,Z1390,Z1390⟩,⟨(R u44 Z2254 44),Z6076,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3140 63),Z7012,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5611 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2396 u102 102),Z6410,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3295 127),Z7359,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4746 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R (R Z5764 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6696 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,(R (R Z7562 u88 88) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1154,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1154,Z1154⟩,⟨Z2135,Z5870,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6865,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z383,(R Z4104 u76 76),Z383,Z383⟩,⟨Z1427,(R Z5163 u102 102),Z1427,Z1427⟩,⟨Z2328,Z6131,Z2328,Z2328⟩,⟨Z3200,(R Z7083 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4582 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R (R Z5669 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2478,Z6558,Z2478,Z2478⟩,⟨Z3352,Z7426,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1939,(R (R Z5780 u36 36) u100 100),Z1939,Z1939⟩,⟨(R (R Z2698 u84 84) u100 100),Z6727,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3641,Z7633,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z7746 u118 118),(R u65 Z22 65)⟩,⟨Z961,Z4892,Z961,Z961⟩,⟨Z2025,(R Z5803 u102 102),Z2025,Z2025⟩,⟨(R Z2779 u22 22),Z6772,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5038 u76 76),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2167,Z5999,Z2167,Z2167⟩,⟨(R u127 Z3045 127),(R Z6947 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1504,(R Z5455 u102 102),Z1504,Z1504⟩,⟨Z2355,Z6270,Z2355,Z2355⟩,⟨(R u127 Z3250 127),Z7145,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4648,Z697,Z697⟩,⟨(R Z1763 u102 102),(R (R Z5716 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2532 113),Z6607,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7512 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7797,(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z982 18) 20),(R (R Z4957 u76 76) u102 102),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R Z2052 u36 36),Z5822,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2859,(R (R Z6805 u88 88) u122 122),Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4016 u102 102),Z300,Z300⟩,⟨Z1343,Z5095,Z1343,Z1343⟩,⟨Z2235,(R Z6026 u122 122),Z2235,Z2235⟩,⟨Z3106,(R Z6980 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z502 90),Z4484,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u86 Z1540 86),Z5493,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2371,(R Z6371 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3267 63),(R Z7311 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,Z4712,Z721,Z721⟩,⟨Z1892,Z5752,Z1892,Z1892⟩,⟨(R u49 Z2549 49),(R Z6647 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7542 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R Z7838 u118 118),(R u1 Z101 1)⟩,⟨(R u86 Z1110 86),(R Z5001 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2108,Z5853,Z2108,Z2108⟩,⟨(R (R Z2907 u88 88) u118 118),Z6845,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z349,(R Z4076 u76 76),Z349,Z349⟩,⟨(R u20 Z1399 20),(R (R Z5150 u36 36) u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6089,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3154 127),Z7018,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1627,(R Z5621 u102 102),Z1627,Z1627⟩,⟨(R Z2400 u102 102),(R Z6487 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3299 127),(R Z7375 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4762,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1927,(R (R Z5768 u36 36) u100 100),Z1927,Z1927⟩,⟨(R u113 Z2636 113),(R Z6704 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R (R (R Z7566 u88 88) u118 118) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3829,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1176 u88 88),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2139 44),Z5959,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2956 113),Z6871,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z394,(R Z4120 u76 76),Z394,Z394⟩,⟨Z1452,Z5174,Z1452,Z1452⟩,⟨Z2338,Z6147,Z2338,Z2338⟩,⟨Z3219,(R Z7088 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z657 79),(R Z4594 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5678 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2502 u108 108),(R Z6563 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3378,(R Z7491 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4863 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1943,(R (R Z5784 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u49 Z2707 49),(R Z6734 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,Z7645,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R Z7752 u118 118),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4909 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,(R Z5807 u102 102),Z2030,Z2030⟩,⟨(R u63 Z2824 63),Z6790,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨(R u90 Z1265 90),(R Z5044 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6008,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3056 127),(R Z6953 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4428,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5462,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2359,(R Z6290 u122 122),Z2359,Z2359⟩,⟨(R u127 Z3254 127),Z7155,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,Z4664,Z707,Z707⟩,⟨(R Z1788 u36 36),(R Z5722 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2536 113),Z6619,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7519 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7805,(R u1 Z44 1)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4980 u76 76),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2066,Z5827,Z2066,Z2066⟩,⟨Z2872,Z6819,Z2872,Z2872⟩⟩,⟨⟨(R u15 Z317 15),Z4024,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1369,(R (R Z5128 u36 36) u100 100),Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6038,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6997,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z512,Z4504,Z512,Z512⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5598 u36 36) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2380,(R Z6387 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3271 63),(R Z7317 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1897,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1897,Z1897⟩,⟨(R (R (R Z2593 u82 82) u118 118) u122 122),Z6662,(R (R (R Z2593 u82 82) u118 118) u122 122),(R (R (R Z2593 u82 82) u118 118) u122 122)⟩,⟨Z3560,(R Z7546 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R Z7849 u118 118),(R u65 Z117 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5005 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2113,Z5858,Z2113,Z2113⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6854 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z369,(R (R (R Z4084 u36 36) u76 76) u100 100),Z369,Z369⟩,⟨(R u20 Z1403 20),(R (R Z5154 u36 36) u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2300,(R Z6096 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7026 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4566 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1631,(R Z5654 u102 102),Z1631,Z1631⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6536,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z7395 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),Z4806,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,(R (R Z5772 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u20 Z2665 20),(R (R Z6712 u118 118) u122 122),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3618,Z7572,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3842,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1181,(R (R Z5021 u76 76) u102 102),Z1181,Z1181⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨Z2986,(R Z6882 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R Z402 u88 88),(R Z4156 u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1479,Z5181,Z1479,Z1479⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R (R Z7094 u88 88) u122 122),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z671,(R Z4608 u102 102),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5702,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),Z6571,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R Z7498 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4867 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R (R Z5788 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6738,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,(R Z7665 u118 118),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,Z7714,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4883,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,(R Z5796 u102 102),Z2004,Z2004⟩,⟨Z2756,Z6744,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z211 1),Z3849,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1191,(R (R Z5026 u76 76) u102 102),Z1191,Z1191⟩,⟨(R u44 Z2150 44),Z5990,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2991 u26 26),Z6898,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1493,Z5190,Z1493,Z1493⟩,⟨Z2348,Z6242,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7129,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z4624,Z689,Z689⟩,⟨(R Z1735 u36 36),(R (R Z5709 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2525 113),Z6589,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R Z7504 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R Z7764 u118 118),(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4914 u76 76),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2039,(R Z5813 u102 102),Z2039,Z2039⟩,⟨(R u127 Z2841 127),(R Z6796 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3976 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1320 90),(R Z5052 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6018,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3068,Z6959,Z3068,Z3068⟩⟩,⟨⟨(R Z482 u26 26),Z4456,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1532 90),(R (R Z5468 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2364,(R Z6350 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3259 127),(R Z7169 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,Z4684,Z714,Z714⟩,⟨(R Z1812 u100 100),Z5734,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2541,(R Z6628 u122 122),Z2541,Z2541⟩,⟨Z3493,(R Z7528 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7816 u122 122),(R u65 Z66 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4990 u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2080 u102 102),Z5835,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2882,Z6832,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z334 79),Z4038,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨(R u44 Z2248 44),Z6071,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3125 63),Z7006,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4526,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5607,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2390,(R (R Z6398 u88 88) u122 122),Z2390,Z2390⟩,⟨(R u127 Z3292 127),Z7340,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R (R Z5761 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2622 113),Z6691,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,(R Z7554 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,(R Z5010 u76 76),Z1132,Z1132⟩,⟨Z2131,Z5863,Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R Z6861 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z378,(R Z4096 u76 76),Z378,Z378⟩,⟨(R u20 Z1414 20),(R Z5160 u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2319,(R Z6115 u88 88),Z2319,Z2319⟩,⟨Z3194,(R (R Z7036 u118 118) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4576 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1655,(R (R Z5665 u36 36) u100 100),Z1655,Z1655⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6548,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R (R Z7409 u88 88) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R Z4850 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1936,(R (R Z5777 u36 36) u100 100),Z1936,Z1936⟩,⟨(R Z2695 u84 84),Z6721,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3635,(R Z7604 u122 122),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7742,(R u65 Z19 65)⟩,⟨Z917,Z4889,Z917,Z917⟩,⟨Z2015,(R Z5800 u102 102),Z2015,Z2015⟩,⟨(R Z2776 u22 22),(R Z6765 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1201 20),(R Z5031 u76 76),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2154,Z5995,Z2154,Z2154⟩,⟨(R u63 Z3030 63),Z6922,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4330 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z5443,Z1497,Z1497⟩,⟨Z2352,Z6255,Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z7135 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5713 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),(R Z6600 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,(R Z7509 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3730,Z7773,(R u1 Z37 1)⟩,⟨(R u20 Z979 20),(R Z4920 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2046,Z5817,Z2046,Z2046⟩,⟨(R u127 Z2850 127),(R Z6802 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4004,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5056 u76 76),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2229,(R Z6023 u118 118),Z2229,Z2229⟩,⟨Z3086,Z6974,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z491 90),Z4468,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5472 u36 36) u100 100),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2368,(R Z6363 u88 88),Z2368,Z2368⟩,⟨Z3264,(R Z7308 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z718,Z4704,Z718,Z718⟩,⟨Z1817,Z5740,Z1817,Z1817⟩,⟨(R u49 Z2546 49),Z6640,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3512,(R (R Z7537 u88 88) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7828 u118 118),Z88⟩,⟨(R u86 Z1053 86),(R Z4995 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2104,Z5847,Z2104,Z2104⟩,⟨Z2891,Z6840,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z343 79),(R Z4052 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1392,Z5147,Z1392,Z1392⟩,⟨(R u44 Z2255 44),Z6079,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3151 127),Z7013,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4548,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5613 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2397,Z6411,Z2397,Z2397⟩,⟨(R u127 Z3296 127),(R Z7360 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4747 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R (R Z5765 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2633 113),(R Z6699 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3598,(R (R Z7563 u88 88) u122 122),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3817,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1155,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1155,Z1155⟩,⟨Z2136,Z5871,Z2136,Z2136⟩,⟨(R u113 Z2952 113),Z6866,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z386,(R Z4108 u76 76),Z386,Z386⟩,⟨(R u90 Z1433 90),(R Z5164 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2329,Z6135,Z2329,Z2329⟩,⟨Z3201,(R Z7084 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4584 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5670 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2494,Z6559,Z2494,Z2494⟩,⟨Z3357,Z7427,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4860 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1940,(R (R Z5781 u36 36) u100 100),Z1940,Z1940⟩,⟨(R (R Z2699 u84 84) u100 100),Z6728,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3642,Z7635,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R Z7747 u122 122),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4893,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2027,(R Z5804 u102 102),Z2027,Z2027⟩,⟨Z2806,Z6775,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5039 u76 76),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2169,Z6003,Z2169,Z2169⟩,⟨(R u127 Z3049 127),(R Z6949 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4360,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨Z2356,Z6271,Z2356,Z2356⟩,⟨(R u127 Z3251 127),Z7146,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4652,Z702,Z702⟩,⟨Z1765,(R Z5719 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6615,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7514 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3738,Z7799,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z983 18) 20),(R Z4963 u76 76),(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R Z2055 u36 36),Z5823,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2860,Z6811,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1362,Z5099,Z1362,Z1362⟩,⟨(R Z2236 u108 108),(R Z6027 u122 122),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3115,Z6993,Z3115,Z3115⟩⟩,⟨⟨(R u90 Z504 90),Z4488,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1541 86),Z5496,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2375,(R Z6378 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3268 63),(R Z7313 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,Z4716,Z722,Z722⟩,⟨Z1893,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1893,Z1893⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6648 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3525,(R Z7543 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7840 u118 118),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2109,Z5854,Z2109,Z2109⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6846 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z353,(R Z4078 u76 76),Z353,Z353⟩,⟨Z1400,(R (R Z5151 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6091,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3162 127),Z7019,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4560 u36 36) u100 100),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1628,Z5647,Z1628,Z1628⟩,⟨Z2401,Z6495,Z2401,Z2401⟩,⟨(R u127 Z3300 127),Z7380,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4765,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1928,(R (R Z5769 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2647,(R Z6706 u122 122),Z2647,Z2647⟩,⟨Z3615,Z7568,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3830,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2140 44),Z5960,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2958 113),(R Z6873 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z397,Z4140,Z397,Z397⟩,⟨Z1464,Z5177,Z1464,Z1464⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7091 u88 88),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4596 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5689,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2503 u108 108),(R Z6564 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3380,(R Z7494 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4864 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1944,(R (R Z5785 u36 36) u100 100),Z1944,Z1944⟩,⟨(R u49 Z2719 49),Z6735,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,(R Z7650 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7753 u122 122),(R u65 Z27 65)⟩,⟨Z969,(R Z4910 u76 76),Z969,Z969⟩,⟨Z2032,(R Z5808 u102 102),Z2032,Z2032⟩,⟨(R u63 Z2826 63),(R Z6792 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,⟨(R u90 Z1268 90),(R Z5045 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2184 u108 108),Z6014,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6955 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4432 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1527 90),Z5463,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2360,(R Z6291 u122 122),Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R Z7156 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,Z4668,Z708,Z708⟩,⟨(R Z1789 u36 36),(R Z5723 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2537 113),Z6620,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R (R Z7520 u88 88) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3745,(R Z7806 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u20 Z989 20),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2076,Z5829,Z2076,Z2076⟩,⟨Z2874,Z6822,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z318 15),Z4028,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1370,Z5131,Z1370,Z1370⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨(R (R Z3121 u108 108) u122 122),Z6998,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z517 15),Z4508,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1545 90),(R Z5599 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2381,(R Z6388 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3272 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1911,Z1911⟩,⟨Z2594,Z6663,Z2594,Z2594⟩,⟨Z3572,(R Z7548 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R Z7850 u122 122),(R u65 Z118 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5006 u76 76),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2116,Z5859,Z2116,Z2116⟩,⟨Z2912,(R Z6855 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z372,(R (R Z4086 u76 76) u102 102),Z372,Z372⟩,⟨Z1404,(R (R Z5155 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2312,(R Z6099 u122 122),Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z7031,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4568 u36 36) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1644,Z5656,Z1644,Z1644⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6539,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7396 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),Z4807,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1932,(R (R Z5773 u36 36) u100 100),Z1932,Z1932⟩,⟨(R Z2668 u36 36),Z6713,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,(R Z7577 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3843,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1187 20),(R (R Z5022 u76 76) u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2146,(R Z5974 u88 88),Z2146,Z2146⟩,⟨(R Z2987 u26 26),(R (R Z6883 u118 118) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),Z4160,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1482,Z5183,Z1482,Z1482⟩,⟨Z2343,(R Z6163 u118 118),Z2343,Z2343⟩,⟨(R (R Z3228 u118 118) u122 122),Z7104,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z676,(R Z4612 u102 102),Z676,Z676⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨(R u49 Z2511 49),Z6575,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R (R Z7500 u88 88) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),(R Z4870 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1981,(R Z5789 u102 102),Z1981,Z1981⟩,⟨(R u113 Z2744 113),Z6739,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,Z7670,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z7730 u118 118),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4885,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2006,(R Z5797 u102 102),Z2006,Z2006⟩,⟨Z2764,Z6745,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R (R Z5027 u76 76) u102 102),Z1192,Z1192⟩,⟨(R u44 Z2151 44),Z5991,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,(R Z6899 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,Z5191,Z1494,Z1494⟩,⟨Z2349,Z6246,Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z7130,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨(R Z1736 u36 36),(R (R Z5710 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2526 113),Z6591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R Z7505 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R Z7765 u122 122),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R Z4917 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2040,(R Z5814 u102 102),Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R Z6798 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3980,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1326 90),(R Z5053 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2189,Z6019,Z2189,Z2189⟩,⟨Z3071,Z6961,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u26 26),Z4458,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1533 90),(R (R Z5469 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2365,(R Z6352 u88 88),Z2365,Z2365⟩,⟨(R u127 Z3260 127),(R Z7170 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨(R Z1813 u100 100),Z5735,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2542 49),Z6631,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R (R Z7529 u88 88) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R (R Z7817 u118 118) u122 122),(R u65 Z68 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4991 u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5840,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2883,Z6836,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z335 79),Z4040,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1388,Z5144,Z1388,Z1388⟩,⟨(R u44 Z2249 44),Z6072,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3127 63),Z7009,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4528,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2393,(R (R Z6399 u88 88) u122 122),Z2393,Z2393⟩,⟨(R u127 Z3293 127),(R Z7341 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4742 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),(R (R Z5762 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2623 113),Z6692,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,(R (R Z7555 u88 88) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,(R Z5011 u76 76),Z1151,Z1151⟩,⟨Z2133,Z5864,Z2133,Z2133⟩,⟨(R u49 Z2926 49),(R Z6862 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z379,(R Z4098 u76 76),Z379,Z379⟩,⟨(R u90 Z1421 90),(R Z5161 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2326,Z6123,Z2326,Z2326⟩,⟨Z3195,(R Z7054 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4578 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1656 u88 88),(R (R Z5667 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2454,Z6555,Z2454,Z2454⟩,⟨Z3335,(R (R Z7410 u88 88) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z761 15),Z4852,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1937,(R (R Z5778 u36 36) u100 100),Z1937,Z1937⟩,⟨(R (R Z2696 u84 84) u100 100),Z6722,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3637,Z7609,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7744,(R u65 Z20 65)⟩,⟨(R u20 Z922 20),Z4890,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2016,(R Z5801 u102 102),Z2016,Z2016⟩,⟨(R Z2777 u22 22),Z6767,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1202,(R Z5032 u76 76),Z1202,Z1202⟩,⟨Z2155,Z5996,Z2155,Z2155⟩,⟨(R u63 Z3036 63),Z6929,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4332 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R (R Z5444 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2353,Z6256,Z2353,Z2353⟩,⟨(R u127 Z3248 127),(R Z7136 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4640,Z695,Z695⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5714 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),Z6603,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,(R (R Z7510 u88 88) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3733,(R Z7774 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 Z980 20),(R Z4955 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2050,Z5818,Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R Z6803 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4006,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z5091,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2230,(R Z6024 u118 118),Z2230,Z2230⟩,⟨(R u44 Z3087 44),Z6975,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z492,(R (R Z4476 u36 36) u100 100),Z492,Z492⟩,⟨(R u90 Z1538 90),(R Z5477 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2369,(R Z6364 u88 88),Z2369,Z2369⟩,⟨(R u63 Z3265 63),(R Z7309 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,Z4708,Z719,Z719⟩,⟨Z1871,Z5747,Z1871,Z1871⟩,⟨(R u49 Z2547 49),Z6643,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3514,(R (R Z7538 u88 88) u122 122),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R Z7831 u122 122),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R Z4999 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2105,Z5849,Z2105,Z2105⟩,⟨Z2902,Z6841,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z344 79),(R Z4064 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1393,Z1393⟩,⟨(R u44 Z2258 44),Z6087,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3152 127),(R Z7014 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5614 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2398 u102 102),Z6438,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3297 127),Z7371,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4757,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1925,(R (R Z5766 u36 36) u100 100),Z1925,Z1925⟩,⟨(R u113 Z2634 113),(R Z6700 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3602,(R (R Z7564 u88 88) u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1167,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1167,Z1167⟩,⟨(R u44 Z2137 44),Z5955,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2953 113),(R Z6867 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z390,(R Z4112 u76 76),Z390,Z390⟩,⟨(R (R Z1445 u76 76) u84 84),Z5167,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2330,Z6139,Z2330,Z2330⟩,⟨Z3203,(R Z7085 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4588 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5671 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2495,Z6560,Z2495,Z2495⟩,⟨Z3372,Z7458,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4861 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1941,(R (R Z5782 u36 36) u100 100),Z1941,Z1941⟩,⟨Z2700,(R Z6729 u118 118),Z2700,Z2700⟩,⟨Z3644,(R Z7641 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,Z7750,(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R Z4906 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2028,(R Z5805 u102 102),Z2028,Z2028⟩,⟨(R u63 Z2814 63),Z6776,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1262 90),(R Z5040 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2171,Z6006,Z2171,Z2171⟩,⟨(R u127 Z3050 127),(R Z6951 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4364,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨Z2357,Z6282,Z2357,Z2357⟩,⟨(R u127 Z3252 127),Z7149,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,Z4656,Z704,Z704⟩,⟨(R Z1786 u36 36),(R Z5720 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2534 113),Z6616,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7515 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7800,(R u1 Z42 1)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4964 u76 76),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2064,Z5825,Z2064,Z2064⟩,⟨Z2863,Z6815,Z2863,Z2863⟩⟩,⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,(R (R Z5117 u36 36) u100 100),Z1363,Z1363⟩,⟨(R Z2237 u108 108),(R Z6028 u122 122),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6994,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u90 Z505 90),Z4496,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1542,Z5587,Z1542,Z1542⟩,⟨Z2377,(R Z6380 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3269 63),(R Z7314 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z723,Z4720,Z723,Z723⟩,⟨Z1894,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6652 u122 122),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3536,(R (R Z7544 u88 88) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7841 u122 122),(R u65 Z115 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5003 u76 76) u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2110,Z5856,Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6847 u122 122),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z365,(R Z4080 u76 76),Z365,Z365⟩,⟨Z1401,(R (R Z5152 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6092,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u127 Z3163 127),(R Z7020 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R (R Z4562 u36 36) u100 100),Z579,Z579⟩,⟨Z1629,Z5652,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6523,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3316,(R Z7381 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4803 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,(R (R Z5770 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u20 Z2654 20),(R Z6707 u122 122),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3616,Z7569,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3831,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1179 u88 88),(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2142,Z5966,Z2142,Z2142⟩,⟨(R Z2961 u122 122),Z6878,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4150 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1470,Z5178,Z1470,Z1470⟩,⟨Z2340,Z6158,Z2340,Z2340⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7092 u88 88),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4600 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2504,(R Z6566 u122 122),Z2504,Z2504⟩,⟨Z3392,(R Z7495 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4865 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1948,(R (R Z5786 u36 36) u100 100),Z1948,Z1948⟩,⟨(R u113 Z2738 113),Z6736,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,Z7660,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,(R Z7757 u118 118),(R u65 Z28 65)⟩,⟨(R u20 (R u18 Z971 18) 20),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨Z2033,(R Z5810 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2834 127),(R Z6793 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3882,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1287,(R Z5047 u76 76),Z1287,Z1287⟩,⟨(R (R Z2185 u108 108) u122 122),Z6015,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3061 127),(R Z6956 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4436 u102 102),Z455,Z455⟩,⟨(R u86 Z1528 86),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2361,Z6310,Z2361,Z2361⟩,⟨(R u127 Z3256 127),Z7159,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,Z4672,Z710,Z710⟩,⟨Z1791,(R Z5724 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2538 113),(R Z6623 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7523 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,Z7812,(R u65 Z62 65)⟩,⟨(R u20 Z990 20),(R Z4984 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5830,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,Z6826,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,Z5135,Z1371,Z1371⟩,⟨(R u44 Z2243 44),Z6063,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3122 u108 108),(R Z6999 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4512,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 Z1546 86),Z5601,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2384,(R Z6390 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R (R Z7319 u88 88) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4733 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2597 49),(R Z6667 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z7549 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7852 u118 118) u122 122),(R u65 Z126 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5007 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨(R u49 Z2914 49),Z6856,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z374,(R (R Z4088 u76 76) u102 102),Z374,Z374⟩,⟨(R u20 Z1411 20),(R (R Z5156 u36 36) u100 100),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2313,Z6106,Z2313,Z2313⟩,⟨Z3175,(R Z7032 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z586,(R (R Z4570 u36 36) u100 100),Z586,Z586⟩,⟨Z1645,Z5660,Z1645,Z1645⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6540,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3323,(R Z7403 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4839 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1933,(R (R Z5774 u36 36) u100 100),Z1933,Z1933⟩,⟨Z2678,Z6715,Z2678,Z2678⟩,⟨Z3620,Z7588,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3845,Z194,Z194⟩,⟨(R u20 Z1188 20),(R (R Z5023 u76 76) u102 102),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u44 Z2147 44),(R Z5975 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2988 u26 26),(R Z6887 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),Z4164,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1483,Z5186,Z1483,Z1483⟩,⟨Z2344,(R Z6166 u122 122),Z2344,Z2344⟩,⟨(R (R Z3229 u118 118) u122 122),Z7111,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z677,(R Z4615 u102 102),Z677,Z677⟩,⟨Z1730,Z5705,Z1730,Z1730⟩,⟨(R u49 Z2515 49),Z6576,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,(R Z7501 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z793 79),(R Z4872 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,(R Z5791 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6740,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,(R Z7671 u118 118),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7733,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4886,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2007,(R Z5798 u102 102),Z2007,Z2007⟩,⟨Z2767,(R Z6746 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1199 20),(R (R Z5028 u76 76) u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u44 Z2152 44),Z5992,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3024 63),(R Z6918 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1495,Z5192,Z1495,Z1495⟩,⟨Z2350,Z6250,Z2350,Z2350⟩,⟨(R u63 Z3239 63),Z7131,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,Z4634,Z692,Z692⟩,⟨Z1737,(R (R Z5711 u36 36) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2527 113),(R Z6595 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7506 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R Z7766 u118 118),(R u65 Z34 65)⟩,⟨(R u20 Z977 20),(R Z4918 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2044,(R Z5815 u102 102),Z2044,Z2044⟩,⟨(R u127 Z2847 127),(R Z6799 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5054 u76 76),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u44 Z2191 44),Z6020,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3083 44),Z6968,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R Z484 u26 26),Z4460,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1534 86),(R (R Z5470 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2366,(R Z6354 u88 88),Z2366,Z2366⟩,⟨(R u127 Z3261 127),(R Z7171 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,Z4692,Z716,Z716⟩,⟨(R Z1814 u100 100),Z5737,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2543 49),Z6632,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R (R Z7530 u88 88) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7820,(R u65 Z70 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,Z5841,Z2083,Z2083⟩,⟨Z2884,(R Z6837 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z340 79),Z4044,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1389,Z5145,Z1389,Z1389⟩,⟨(R u44 Z2252 44),Z6075,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3128 63),Z7010,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4542,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5610 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2395 u102 102),(R (R Z6400 u88 88) u122 122),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3294 127),Z7354,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4743 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R (R Z5763 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2624 113),(R Z6695 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R Z7561 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨Z1153,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1153,Z1153⟩,⟨Z2134,Z5869,Z2134,Z2134⟩,⟨(R u49 Z2929 49),Z6863,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z380,(R Z4100 u76 76),Z380,Z380⟩,⟨(R u90 Z1424 90),(R Z5162 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2327,Z6130,Z2327,Z2327⟩,⟨Z3196,Z7058,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4580 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1657 u88 88),(R (R Z5668 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u44 Z2465 44),Z6556,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z762 15),Z4853,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1938,(R (R Z5779 u36 36) u100 100),Z1938,Z1938⟩,⟨(R (R Z2697 u84 84) u100 100),Z6723,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3639,(R Z7622 u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7745,(R u65 Z21 65)⟩,⟨Z960,Z4891,Z960,Z960⟩,⟨Z2024,(R Z5802 u102 102),Z2024,Z2024⟩,⟨(R Z2778 u22 22),Z6769,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,(R Z5033 u76 76),Z1235,Z1235⟩,⟨Z2156,Z5998,Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z6943,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4344,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1503,(R (R Z5454 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2354,Z6262,Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z7142,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5715 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),Z6604,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3454,(R (R Z7511 u88 88) u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7795 u122 122),(R u1 Z39 1)⟩,⟨(R u20 (R u18 Z981 18) 20),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u20 (R u18 Z981 18) 20),(R u20 (R u18 Z981 18) 20)⟩,⟨(R Z2051 u36 36),Z5819,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2855,(R (R Z6804 u88 88) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4012 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,(R (R Z5092 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2231,(R Z6025 u122 122),Z2231,Z2231⟩,⟨Z3093,Z6979,Z3093,Z3093⟩⟩,⟨⟨(R u90 Z495 90),(R Z4480 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1539 90),(R Z5479 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2370,(R Z6368 u88 88),Z2370,Z2370⟩,⟨(R u63 Z3266 63),(R Z7310 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,Z4710,Z720,Z720⟩,⟨Z1873,Z5751,Z1873,Z1873⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6644,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3517,(R Z7539 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7832 u118 118) u122 122),(R u1 Z92 1)⟩,⟨Z1075,(R Z5000 u76 76),Z1075,Z1075⟩,⟨Z2107,Z5851,Z2107,Z2107⟩,⟨(R Z2906 u118 118),Z6842,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4072 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1394,(R (R Z5149 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u44 Z2261 44),Z6088,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),(R Z7015 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4555 u36 36) u100 100) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1606,(R (R Z5616 u36 36) u100 100),Z1606,Z1606⟩,⟨(R Z2399 u102 102),Z6455,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3298 127),Z7374,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4758 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1926,(R (R Z5767 u36 36) u100 100),Z1926,Z1926⟩,⟨(R u113 Z2635 113),(R Z6703 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R Z7565 u88 88) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1168,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1168,Z1168⟩,⟨(R u44 Z2138 44),Z5956,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2955 113),(R Z6868 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z392,(R Z4116 u76 76),Z392,Z392⟩,⟨Z1447,Z5172,Z1447,Z1447⟩,⟨Z2331,Z6143,Z2331,Z2331⟩,⟨Z3213,(R Z7087 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z648 79),(R Z4592 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5676 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6562 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3375,Z7470,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4862 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1942,(R (R Z5783 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u49 Z2706 49),(R Z6730 u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3645,Z7644,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7751,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z4908 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,(R Z5806 u102 102),Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R Z6777 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R u90 Z1264 90),(R Z5043 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2180,Z6007,Z2180,Z2180⟩,⟨(R u127 Z3051 127),(R Z6952 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5459,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2358,(R Z6286 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z7150 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,Z4660,Z706,Z706⟩,⟨(R Z1787 u36 36),(R Z5721 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2535 113),Z6618,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3464,(R Z7518 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3741,(R Z7801 u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4965 u76 76),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2065,Z5826,Z2065,Z2065⟩,⟨Z2871,(R Z6817 u122 122),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z315 15),Z4022,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1366,Z5125,Z1366,Z1366⟩,⟨(R Z2238 u108 108),Z6031,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3119 u122 122),Z6995,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z507 u76 76),Z4500,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5596,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2378,(R Z6386 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3270 63),(R Z7316 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1896,Z1896⟩,⟨(R u113 Z2570 113),Z6659,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R (R Z7545 u88 88) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R (R Z7842 u118 118) u122 122),(R u65 Z116 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5004 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2112,Z5857,Z2112,Z2112⟩,⟨(R Z2910 u88 88),Z6853,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z366,(R (R (R Z4082 u36 36) u76 76) u100 100),Z366,Z366⟩,⟨(R u20 Z1402 20),(R (R Z5153 u36 36) u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2295,(R Z6095 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z7024,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4564 u36 36) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1630,(R (R Z5653 u36 36) u100 100),Z1630,Z1630⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6535,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7385,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z4804 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,(R (R Z5771 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u20 Z2660 20),(R (R Z6711 u118 118) u122 122),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3617,Z7570,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3832,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1180 u88 88),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨Z2977,(R Z6881 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z401,(R (R Z4152 u36 36) u100 100),Z401,Z401⟩,⟨Z1471,Z5179,Z1471,Z1471⟩,⟨Z2341,Z6159,Z2341,Z2341⟩,⟨(R Z3226 u122 122),(R (R Z7093 u88 88) u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z669,(R Z4604 u102 102),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5696,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2505 u108 108),(R Z6567 u122 122),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3393,(R Z7497 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4866 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,(R (R Z5787 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6737,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,Z7664,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7758 u122 122),(R u65 Z29 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R (R Z4912 u76 76) u102 102),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2034,(R Z5811 u102 102),Z2034,Z2034⟩,⟨(R u127 Z2837 127),(R Z6794 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3884,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1315 90),(R Z5050 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6016,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3062 127),(R (R Z6957 u88 88) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨Z1530,(R (R Z5466 u36 36) u100 100),Z1530,Z1530⟩,⟨Z2362,Z6311,Z2362,Z2362⟩,⟨(R u127 Z3257 127),(R Z7161 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,Z4676,Z712,Z712⟩,⟨Z1808,Z5727,Z1808,Z1808⟩,⟨(R u113 Z2539 113),(R Z6624 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3489,(R Z7524 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R Z7813 u118 118),(R u65 Z63 65)⟩,⟨(R u20 Z995 20),(R Z4988 u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5831,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2880,(R Z6827 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R (R Z5138 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u44 Z2245 44),Z6064,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7000 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4514 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5605,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2386,(R Z6391 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3274 63),Z7333,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4739 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1913,Z1913⟩,⟨(R u49 Z2610 49),(R Z6671 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3578,(R (R Z7550 u88 88) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R Z5008 u76 76),Z1129,Z1129⟩,⟨Z2122,Z5861,Z2122,Z2122⟩,⟨(R u49 Z2917 49),Z6857,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z376,(R Z4092 u76 76),Z376,Z376⟩,⟨(R u20 Z1412 20),(R Z5158 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2317,Z6107,Z2317,Z2317⟩,⟨Z3177,(R Z7034 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z618,(R (R Z4572 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1653 u88 88),Z5661,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6543,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z7407 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),Z4842,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R (R Z5775 u36 36) u100 100),Z1934,Z1934⟩,⟨Z2684,(R Z6717 u88 88),Z2684,Z2684⟩,⟨Z3632,Z7591,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1189 20),(R (R Z5024 u76 76) u102 102),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u44 Z2148 44),Z5978,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2989 u26 26),Z6891,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z405 u88 88),Z4168,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1490,Z5187,Z1490,Z1490⟩,⟨Z2345,(R Z6167 u122 122),Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7115,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z682,(R Z4616 u102 102),Z682,Z682⟩,⟨(R Z1733 u36 36),Z5706,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2518 49),Z6579,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,(R Z7502 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z794 79),(R Z4873 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2001,(R Z5793 u102 102),Z2001,Z2001⟩,⟨(R Z2750 u118 118),Z6741,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3670,(R Z7685 u118 118),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28585 ok28585)
