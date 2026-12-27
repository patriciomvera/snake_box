import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21054 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 122608700391436) (lf 90117) (lf 90117)) (node (lf 64325255864341) (lf 103361341259788) (lf 64325255864341) (lf 64325255864341)) (lf 16980353181) (lf 3293443)) (node (node (lf 1946296333) (lf 122606955888682) (lf 1946296333) (lf 1946296333)) (node (lf 138001394393267) (lf 972858890620960788) (lf 138001394393267) (lf 138001394393267)) (lf 16175112393) (lf 3539297)) (node (node (lf 51129237020685) (lf 891787497707765768) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177416278150) (lf 90167201890340) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 136905641320629) (lf 123157516910646)) (node (node (lf 3959775243) (lf 972852292208951304) (lf 3959775243) (lf 3959775243)) (node (lf 1522279352254488594) (lf 9002983983354093436978) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 68727329366077) (lf 131953878499386))) (node (node (node (lf 2483101701) (lf 1004403881905946644) (lf 2483101701) (lf 2483101701)) (node (lf 134702859493557) (lf 6789140490831622602772) (lf 134702859493557) (lf 134702859493557)) (lf 141302345474265) (lf 3506473)) (node (node (lf 1204243) (lf 1004418177973239864) (lf 1204243) (lf 1204243)) (node (lf 8389107771) (lf 6789167521225479897124) (lf 8389107771) (lf 8389107771)) (lf 15772246187) (lf 3539321)) (node (node (lf 1319055) (lf 7231862342004387381256) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 828753596270444582) (lf 110514274869385) (lf 110514274869385)) (lf 7986667575) (lf 136353267253326)) (node (node (lf 7315365925) (lf 81369229328396) (lf 7315365925) (lf 7315365925)) (node (lf 9076798002144061571270) (lf 101162318168120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606779068) (lf 9298167932724164952142))) (node (node (node (lf 2617319431) (lf 1004400584444756004) (lf 2617319431) (lf 2617319431)) (node (lf 11437512781245968695318) (lf 9002776801278559600660) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1990891) (lf 3178821)) (node (node (lf 1243022086335799314) (lf 1004418178912763974) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1564859) (lf 9002812838871671652388) (lf 1564859) (lf 1564859)) (lf 16040911023) (lf 136349106503696)) (node (node (lf 794657) (lf 765686708812726280) (lf 794657) (lf 794657)) (node (lf 15772377291) (lf 6789203553321033809962) (lf 15772377291) (lf 15772377291)) (lf 13872528070710259286072) (lf 9297996768450533867548)) (node (node (lf 1966224) (lf 765703198936973324) (lf 1966224) (lf 1966224)) (node (lf 136354476007638) (lf 891820483728162884) (lf 136354476007638) (lf 136354476007638)) (lf 2056415) (lf 122604673400840))) (node (node (node (lf 110510650499207) (lf 860285396503117862) (lf 110510650499207) (lf 110510650499207)) (node (lf 466999) (lf 7231970434992514236436) (lf 466999) (lf 466999)) (lf 7449927719) (lf 3342667)) (node (node (lf 3959660571) (lf 1099000918718709842) (lf 3959660571) (lf 3959660571)) (node (lf 125357748953220) (lf 8117414159328276348964) (lf 125357748953220) (lf 125357748953220)) (lf 16577896691) (lf 1277980)) (node (node (lf 56628540137479) (lf 9002839845076273135624) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998050958) (lf 882798992701292586) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389615707) (lf 8265042163909842763828)) (node (node (lf 1482805) (lf 828760191729549324) (lf 1482805) (lf 1482805)) (lf 138003407855771) (lf 8657969249) (lf 122604674187272)))) (node (node (node (node (lf 155659) (lf 122609640030220) (lf 155659) (lf 155659)) (node (lf 64324987297813) (lf 108857020432396) (lf 64324987297813) (lf 64324987297813)) (lf 778327) (lf 3211529)) (node (node (lf 11745239183) (lf 1004411580500721714) (lf 11745239183) (lf 11745239183)) (node (lf 102816351084699) (lf 6272640672762163413028) (lf 102816351084699) (lf 102816351084699)) (lf 136355549855972) (lf 3342691)) (node (node (lf 121508719730843) (lf 74774038544392) (lf 121508719730843) (lf 121508719730843)) (node (lf 44535120453701) (lf 9002983975657512042532) (lf 44535120453701) (lf 44535120453701)) (lf 136905641205941) (lf 113263120072776)) (node (node (lf 102266259726474) (lf 8117513223126915891208) (lf 102266259726474) (lf 102266259726474)) (node (lf 119861130453138) (lf 7748479288848530505784) (lf 119861130453138) (lf 119861130453138)) (lf 114852675792889672121417788) (lf 113263120072776))) (node (node (node (lf 4630618117) (lf 1004413777510744084) (lf 4630618117) (lf 4630618117)) (node (lf 103915996881045) (lf 738671708118220820) (lf 103915996881045) (lf 103915996881045)) (lf 1153045214564941984) (lf 3309875)) (node (node (lf 10134659219) (lf 1099000916973879352) (lf 10134659219) (lf 10134659219)) (node (lf 499741) (lf 765702101975515172) (lf 499741) (lf 499741)) (lf 7584194661) (lf 3416479)) (node (node (lf 1269903) (lf 7748371176069194350600) (lf 1269903) (lf 1269903)) (node (lf 14564270277) (lf 7231970444888118886438) (lf 14564270277) (lf 14564270277)) (lf 16712130743) (lf 1966192)) (node (node (lf 1433647) (lf 747687700647411724) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 972878681830260792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056887) (lf 138552827412566))) (node (node (node (lf 10134560903) (lf 882810541331480612) (lf 10134560903) (lf 10134560903)) (node (lf 101717107859607) (lf 7305712375291212873748) (lf 101717107859607) (lf 101717107859607)) (lf 7315693637) (lf 3293509)) (node (node (lf 85771907383428) (lf 122608834936902) (lf 85771907383428) (lf 85771907383428)) (node (lf 175930450870328) (lf 7453313358275015016484) (lf 175930450870328) (lf 175930450870328)) (lf 1657395039200723052) (lf 8264952072126085890064)) (node (node (lf 123156108116112) (lf 6936777487219280986120) (lf 123156108116112) (lf 123156108116112)) (node (lf 14832722117) (lf 6936804527508742930474) (lf 14832722117) (lf 14832722117)) (lf 16712130745) (lf 119857237147676)) (node (node (lf 11289920815357093109778) (lf 91264834125836) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1794139) (lf 107759387934788) (lf 1794139) (lf 1794139)) (lf 2023615) (lf 1004393985495842824))) (node (node (node (lf 109960827576454) (lf 1004406082137194534) (lf 109960827576454) (lf 109960827576454)) (node (lf 991289) (lf 7748479269057321205780) (lf 991289) (lf 991289)) (lf 2023655) (lf 3162451)) (node (node (lf 10537361555) (lf 1098997069152944216) (lf 10537361555) (lf 10537361555)) (node (lf 12027664488512367419398) (lf 882795692287361060) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16577880275) (lf 109962840309806)) (node (node (lf 100067236438150) (lf 7969840191345168711688) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535523123217) (lf 6936804531906789441586) (lf 44535523123217) (lf 44535523123217)) (lf 16980599019) (lf 8265069185507607035956)) (node (node (lf 64325255864371) (lf 972875381952888844) (lf 64325255864371) (lf 64325255864371)) (lf 1810525) (lf 17249050865) (lf 105014366601228)))) (node (node (node (node (lf 1204357) (lf 12818677772) (lf 1204357) (lf 1204357)) (node (lf 134702591025331) (lf 118753162035212) (lf 134702591025331) (lf 134702591025331)) (lf 1827023) (lf 3178773)) (node (node (lf 11745222791) (lf 972882534818578482) (lf 11745222791) (lf 11745222791)) (node (lf 7010609527555859234970) (lf 7231871364596804927524) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 136355549839560) (lf 3482023)) (node (node (lf 121508719730837) (lf 666607517010395144) (lf 121508719730837) (lf 121508719730837)) (node (lf 44535120453641) (lf 6936741474914936373286) (lf 44535120453641) (lf 44535120453641)) (lf 1135043461982863540) (lf 123158724870216)) (node (node (lf 1053944579064422538) (lf 738671705165299724) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1761367) (lf 7305793459875714990136) (lf 1761367) (lf 1761367)) (lf 139105067049149) (lf 131954818023496))) (node (node (node (lf 10000343173) (lf 1004421474092253204) (lf 10000343173) (lf 10000343173)) (node (lf 6936804533563976614036) (lf 6789149498030877360148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 942183) (lf 3350935)) (node (node (lf 12013723795) (lf 1004423675799896124) (lf 12013723795) (lf 12013723795)) (node (lf 103916399665309) (lf 9002776810074652622884) (lf 103916399665309) (lf 103916399665309)) (lf 7584211023) (lf 98965710602256)) (node (node (lf 1564823) (lf 9002749773083725561864) (lf 1564823) (lf 1564823)) (node (lf 972888033719779464) (lf 7969876236634862157862) (lf 972888033719779464) (lf 972888033719779464)) (lf 16577781943) (lf 131955757547606)) (node (node (lf 11745419407) (lf 846766893925957644) (lf 11745419407) (lf 11745419407)) (node (lf 66526426882121) (lf 7969876248729490063420) (lf 66526426882121) (lf 66526426882121)) (lf 14093889000144529899614) (lf 138553095848026))) (node (node (node (lf 13355835527) (lf 122606553006116) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418983) (lf 6936804515414115024916) (lf 135801968418983) (lf 135801968418983)) (lf 6778560549) (lf 3227975)) (node (node (lf 5838921751) (lf 122609103372362) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 8117396144929766834212) (lf 1613893) (lf 1613893)) (lf 1657395039200706640) (lf 9298086833846011674640)) (node (node (lf 15302295717) (lf 6936804508817045258248) (lf 15302295717) (lf 15302295717)) (node (lf 1802442) (lf 828755797172748330) (lf 1802442) (lf 1802442)) (lf 16712114361) (lf 98967723868206)) (node (node (lf 133603213615283) (lf 828755793682972684) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439179) (lf 972886378411655238) (lf 121510733439179) (lf 121510733439179)) (lf 2105473) (lf 891817738707189768))) (node (node (node (lf 5033271307) (lf 122606687453222) (lf 5033271307) (lf 5033271307)) (node (lf 136351858475188) (lf 882786898073387028) (lf 136351858475188) (lf 136351858475188)) (lf 16040911015) (lf 3424599)) (node (node (lf 12550627475) (lf 134155384815724) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 891802891542118436) (lf 127007486189767) (lf 127007486189767)) (lf 16309182643) (lf 1474612)) (node (node (lf 3825524773) (lf 882780299124572168) (lf 3825524773) (lf 3825524773)) (node (lf 53331750363153) (lf 7231970451485188653106) (lf 53331750363153) (lf 53331750363153)) (lf 16846315707) (lf 131953475846196)) (node (node (lf 29140480991253) (lf 101160438923276) (lf 29140480991253) (lf 29140480991253)) (lf 68725987057693) (lf 17248952545) (lf 105014769303564)))) (node (node (node (node (lf 80273610948740) (lf 1004392886789505044) (lf 80273610948740) (lf 80273610948740)) (node (lf 99517816152213) (lf 1098997064119549964) (lf 99517816152213) (lf 99517816152213)) (lf 53332287299617) (lf 3490077)) (node (node (lf 44531361882121) (lf 1004406083345154104) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227823600260169882) (lf 8117315080136474017828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943819) (lf 3309941)) (node (node (lf 990895282651873428) (lf 6272631650169745866760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933166948361) (lf 801732000385220646) (lf 48933166948361) (lf 48933166948361)) (lf 2023543) (lf 1687630)) (node (node (lf 4093992973) (lf 828743699054886924) (lf 4093992973) (lf 4093992973)) (node (lf 135804250415315) (lf 891813886658396216) (lf 135804250415315) (lf 135804250415315)) (lf 139104664395965) (lf 119860592590926))) (node (node (node (lf 13221666949) (lf 860278799299035172) (lf 13221666949) (lf 13221666949)) (node (lf 9002857884217955877012) (lf 747678909252026388) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1925349) (lf 3473729)) (node (node (lf 14161436819) (lf 122608700719172) (lf 14161436819) (lf 14161436819)) (node (lf 138551150198964) (lf 7305712384087305895972) (lf 138551150198964) (lf 138551150198964)) (lf 16175194287) (lf 1179664)) (node (node (lf 8191210140627507527822) (lf 8117315064743311228936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486246157188947978) (lf 945847188461338662) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 66528305946681) (lf 136354475212896)) (node (node (lf 8781505959233624260750) (lf 945846087204503564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136904298930391) (lf 103361341423676) (lf 136904298930391) (lf 136904298930391)) (lf 2105567) (lf 8855446081551400173658))) (node (node (node (lf 7305658333200028598407) (lf 1004423674189283364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925142) (lf 828743700665794580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16443547845) (lf 3195211)) (node (node (lf 14429642887) (lf 134155384815696) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259681832964) (lf 7453331372673524531236) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 7852679251) (lf 138548129792016)) (node (node (lf 1368103) (lf 828737103596027912) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 7969840210036866383914) (lf 44535523139655) (lf 44535523139655)) (lf 141303956054201) (lf 100067638165556)) (node (node (lf 1089973376620331187) (lf 93463857414156) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 121510733373595) (lf 1056893) (lf 1004418174752014344))) (node (node (node (lf 13624369291) (lf 1004410480452206634) (lf 13624369291) (lf 13624369291)) (node (lf 11585104750433446281242) (lf 909808495837659156) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16712081639) (lf 3318163)) (node (node (lf 14698373275) (lf 765686706262343688) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 7748542328248197529636) (lf 127008023109831) (lf 127008023109831)) (lf 13724918087124272316468) (lf 138550545711156)) (node (node (lf 162731479318564) (lf 7748524298456525225992) (lf 162731479318564) (lf 162731479318564)) (node (lf 12396716473473078722576) (lf 9002902918560800620594) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 9298289549712696230074) (lf 109963645616186)) (node (node (lf 33538930286613) (lf 1098979471933243404) (lf 33538930286613) (lf 33538930286613)) (lf 14832853149) (lf 3219847) (lf 105015708942348))))) (node (node (node (node (node (lf 155653) (lf 122608834625548) (lf 155653) (lf 155653)) (node (lf 33538661720085) (lf 1098981670956531724) (lf 33538661720085) (lf 33538661720085)) (lf 1135030266232520860) (lf 3318163)) (node (node (lf 9887580933094851559428) (lf 1099000916034355242) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399583387) (lf 9002983966861419020308) (lf 103916399583387) (lf 103916399583387)) (lf 16711983305) (lf 3162467)) (node (node (lf 85837127663781805736280076) (lf 74772159496200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575462789254) (lf 1098968476817162276) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 139104664576181) (lf 136351656640566)) (node (node (lf 7181131819) (lf 74774039101448) (lf 7181131819) (lf 7181131819)) (node (lf 133605361377491) (lf 1098976173398786098) (lf 133605361377491) (lf 133605361377491)) (lf 68727329235005) (lf 8265123232001670463546))) (node (node (node (lf 4630585349) (lf 1004406080929234964) (lf 4630585349) (lf 4630585349)) (node (lf 101716973625493) (lf 6936714443421567451156) (lf 101716973625493) (lf 101716973625493)) (lf 123709890961569) (lf 3391789)) (node (node (lf 3422724115) (lf 972882535221231672) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 6936741473815424745508) (lf 68723570860061) (lf 68723570860061)) (lf 1126030764498567338) (lf 3187075)) (node (node (lf 1564833) (lf 7305649318299359805448) (lf 1564833) (lf 1564833)) (node (lf 14564270279) (lf 7969822193439333613606) (lf 14564270279) (lf 14564270279)) (lf 16712130803) (lf 1753174)) (node (node (lf 7315169293) (lf 972858889278226444) (lf 7315169293) (lf 7315169293)) (node (lf 8191327264458147414166) (lf 1098979471933440056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054572732) (lf 119861129461846))) (node (node (node (lf 4764803079) (lf 860288694903832612) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957927) (lf 6789203541226405904404) (lf 101717107957927) (lf 101717107957927)) (lf 133056612319460) (lf 3195205)) (node (node (lf 1243022085866012676) (lf 972886383981690950) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564855) (lf 6936804524210208047140) (lf 1564855) (lf 1564855)) (lf 16040714415) (lf 85771570872336)) (node (node (lf 10805813393) (lf 7969759126551875895304) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 6936777505910978658346) (lf 14698504331) (lf 14698504331)) (lf 13872528070710125068344) (lf 109961632350236)) (node (node (lf 1466419) (lf 801731996492808204) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 7969885260326791331908) (lf 136354006221000) (lf 136354006221000)) (lf 2056383) (lf 1004384089891045384))) (node (node (node (lf 110510650499205) (lf 860288695038050342) (lf 110510650499205) (lf 110510650499205)) (node (lf 8120639543) (lf 7305757411287486660628) (lf 8120639543) (lf 8120639543)) (lf 7986798631) (lf 3178833)) (node (node (lf 6107144219) (lf 990910678095855704) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 846766897147379748) (lf 1630279) (lf 1630279)) (lf 16846332147) (lf 123155772080156)) (node (node (lf 10847144912193109417990) (lf 7231970428395444469768) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1071978770998018190) (lf 891806191956049962) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389615675) (lf 8855337974269622157364)) (node (node (lf 33538930286643) (lf 846774590507466764) (lf 33538930286643) (lf 33538930286643)) (lf 9224371956933029675162) (lf 1056881) (lf 1099000913752653832)))) (node (node (node (node (lf 1161938600137375748) (lf 118760074313740) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103916265447603) (lf 972886377069330444) (lf 103916265447603) (lf 103916265447603)) (lf 1843423) (lf 3260681)) (node (node (lf 13892722831) (lf 1004413779524010034) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109995) (lf 6567788577942053109796) (lf 138001260109995) (lf 138001260109995)) (lf 131956832239816) (lf 3244397)) (node (node (lf 103914654638229) (lf 6051198663690790535176) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933166964805) (lf 1098968476817391652) (lf 48933166964805) (lf 48933166964805)) (lf 139104664461493) (lf 1638472)) (node (node (lf 128655344124075) (lf 972852293551194120) (lf 128655344124075) (lf 128655344124075)) (node (lf 133055269986450) (lf 7969840217733447778360) (lf 133055269986450) (lf 133055269986450)) (lf 114852675792886373586534460) (lf 8043708267617806041160))) (node (node (node (lf 2483200005) (lf 122605479264276) (lf 2483200005) (lf 2483200005)) (node (lf 134702859460773) (lf 7969732111551181389844) (lf 134702859460773) (lf 134702859460773)) (lf 1153045214564909216) (lf 3424567)) (node (node (lf 10403094675) (lf 1004418178241675324) (lf 10403094675) (lf 10403094675)) (node (lf 1024061) (lf 7748398213060121411620) (lf 1024061) (lf 1024061)) (lf 8389533805) (lf 3383707)) (node (node (lf 1564827) (lf 7969732104954111623176) (lf 1564827) (lf 1564827)) (node (lf 119310502109321) (lf 7969840207837843128358) (lf 119310502109321) (lf 119310502109321)) (lf 16577880279) (lf 2031736)) (node (node (lf 11745452199) (lf 765702099425329164) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 9002983986652628320312) (lf 1777753) (lf 1777753)) (lf 1056879) (lf 123159932829786))) (node (node (node (lf 11208302727) (lf 1004410480049553444) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 801722102901522452) (lf 135802102669479) (lf 135802102669479)) (lf 7315693605) (lf 3342661)) (node (node (lf 98966516703378) (lf 1099000917913403462) (lf 98966516703378) (lf 98966516703378)) (node (lf 1441222253529727008) (lf 828752496758816804) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 1657386792662171728) (lf 8043681215233716191248)) (node (node (lf 1351717) (lf 801715505831755784) (lf 1351717) (lf 1351717)) (node (lf 14765605060) (lf 7231952432688632627242) (lf 14765605060) (lf 14765605060)) (lf 136905775325369) (lf 123155772080156)) (node (node (lf 102816619602099) (lf 945847186716147724) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 972885278900027460) (lf 51133398278219) (lf 51133398278219)) (lf 1958111) (lf 860288693024784392))) (node (node (node (lf 109960827576452) (lf 882810541465698342) (lf 109960827576452) (lf 109960827576452)) (node (lf 136901614297269) (lf 7969840197942238478356) (lf 136901614297269) (lf 136901614297269)) (lf 1892551) (lf 3227987)) (node (node (lf 10537361547) (lf 1099000919121363032) (lf 10537361547) (lf 10537361547)) (node (lf 12027736546106405347334) (lf 7969876235535350530084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16577880243) (lf 1425454)) (node (node (lf 126456052433063) (lf 846751503984590856) (lf 126456052433063) (lf 126456052433063)) (node (lf 62128917192783) (lf 7969822200036403380274) (lf 62128917192783) (lf 62128917192783)) (lf 16980599003) (lf 8855364995867386429492)) (node (node (lf 33538661834789) (lf 1098976173398310924) (lf 33538661834789) (lf 33538661834789)) (lf 68725987057755) (lf 17249050849) (lf 122606552645644)))) (node (node (node (node (lf 1138823) (lf 14966161420) (lf 1138823) (lf 1138823)) (node (lf 103915996995749) (lf 7248412684) (lf 103915996995749) (lf 103915996995749)) (lf 1843297) (lf 3277077)) (node (node (lf 13892706439) (lf 1004423675128807474) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 7305658340891777351716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925227) (lf 3539313)) (node (node (lf 846764701413228692) (lf 7969660047360073564168) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 48933166964745) (lf 7969759143044550311974) (lf 48933166964745) (lf 48933166964745)) (lf 1117027414004498612) (lf 131954818023496)) (node (node (lf 4093992997) (lf 747678904554258444) (lf 4093992997) (lf 4093992997)) (node (lf 48934106587207) (lf 882806687403638840) (lf 48934106587207) (lf 48934106587207)) (lf 141304224719069) (lf 138551887888456))) (node (node (node (lf 11074084997) (lf 1004423673115541524) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424759972) (lf 6936723450620822208532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 942187) (lf 3375425)) (node (node (lf 14161207443) (lf 1099000917242314812) (lf 14161207443) (lf 14161207443)) (node (lf 139100906021045) (lf 6789203550022498926628) (lf 139100906021045) (lf 139100906021045)) (lf 16175194347) (lf 100065222246416)) (node (node (lf 1826967) (lf 6936723444023752441864) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 882796793678037030) (lf 1663051) (lf 1663051)) (lf 16577650871) (lf 136353804124246)) (node (node (lf 16040452263) (lf 882795691481792524) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 882808888305942588) (lf 66526963769417) (lf 66526963769417)) (lf 2105595) (lf 136354475212896))) (node (node (node (lf 11208417415) (lf 1004418176631062564) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 7231952420594004721684) (lf 135801968320663) (lf 135801968320663)) (lf 2007269) (lf 3260743)) (node (node (lf 12282159251) (lf 1099000918181838922) (lf 12282159251) (lf 12282159251)) (node (lf 178127595176005) (lf 828752498637864996) (lf 178127595176005) (lf 178127595176005)) (lf 1974511) (lf 119856431841296)) (node (node (lf 15302172804) (lf 7231952413996934955016) (lf 15302172804) (lf 15302172804)) (node (lf 14765605060) (lf 9002839863767970807850) (lf 14765605060) (lf 14765605060)) (lf 136905641107641) (lf 100067235512366)) (node (node (lf 102816619585683) (lf 846770192460890124) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 118754504278096) (lf 138003542139091) (lf 138003542139091)) (lf 8658067577) (lf 1004411577682149384))) (node (node (node (lf 11476787339) (lf 1098983323579875366) (lf 11476787339) (lf 11476787339)) (node (lf 16644513974) (lf 9002893894868871446548) (lf 16644513974) (lf 16644513974)) (lf 16577781959) (lf 3277145)) (node (node (lf 14698111123) (lf 666607512983797768) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 7969885242734605287460) (lf 113812943986823) (lf 113812943986823)) (lf 9224480056519836713138) (lf 117659824472116)) (node (node (lf 2617548809) (lf 7969876220142187741192) (lf 2617548809) (lf 2617548809)) (node (lf 62128917192721) (lf 846774593728774194) (lf 62128917192721) (lf 62128917192721)) (lf 16846250203) (lf 136351522422836)) (node (node (lf 64324987412517) (lf 945857082320945164) (lf 64324987412517) (lf 64324987412517)) (lf 15101305051) (lf 1157563659344281824) (lf 122606955347980)))) (node (node (node (node (lf 1089541) (lf 860278798225293332) (lf 1089541) (lf 1089541)) (node (lf 134702322573477) (lf 134148204101644) (lf 134702322573477) (lf 134702322573477)) (lf 106390194929471084095537184) (lf 3326247)) (node (node (lf 9731956873) (lf 1004410481391730744) (lf 9731956873) (lf 9731956873)) (node (lf 1548349) (lf 747687705345048612) (lf 1548349) (lf 1548349)) (lf 16040943787) (lf 3252619)) (node (node (lf 990895282853224596) (lf 6567779555349635563528) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 48933703852041) (lf 9002812839971183280166) (lf 48933703852041) (lf 48933703852041)) (lf 8121147507) (lf 117661569302606)) (node (node (lf 7315365931) (lf 846758097832804364) (lf 7315365931) (lf 7315365931)) (node (lf 135804250415303) (lf 7969885253729721565240) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975708) (lf 136353267253326))) (node (node (node (lf 13221798021) (lf 1004393987374891044) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424645268) (lf 9002758786880050085908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1990885) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 1099000917779185732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135011022429913244) (lf 801730898994544676) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16040943823) (lf 117657408552976)) (node (node (lf 270365) (lf 747672312182259720) (lf 270365) (lf 270365)) (node (lf 14698537163) (lf 972868786225610790) (lf 14698537163) (lf 14698537163)) (lf 13872528070710259515448) (lf 138553498501216)) (node (node (lf 16174669969) (lf 972867685371379724) (lf 16174669969) (lf 16174669969)) (node (lf 136903762043081) (lf 1098981670956695612) (lf 136903762043081) (lf 136903762043081)) (lf 2105535) (lf 9298167939321234718810))) (node (node (node (lf 1122313) (lf 105014367191076) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651826838) (lf 7748461254658811691028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443547813) (lf 3244363)) (node (node (lf 14429905047) (lf 972892981051457618) (lf 14429905047) (lf 14429905047)) (node (lf 178127595151364) (lf 846766895268331556) (lf 178127595151364) (lf 178127595151364)) (lf 7852679219) (lf 8265123208911926280208)) (node (node (lf 3691372583) (lf 7969822176946659196936) (lf 3691372583) (lf 3691372583)) (node (lf 131405532717255) (lf 846770195682263082) (lf 131405532717255) (lf 131405532717255)) (lf 16711884985) (lf 102266661453876)) (node (node (lf 1089971177462849682) (lf 972870983906312204) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 138003542139035) (lf 8658034801) (lf 972882532000006152))) (node (node (node (lf 13624500363) (lf 1004418177033715754) (lf 13624500363) (lf 13624500363)) (node (lf 11585104750433446215706) (lf 81371108868116) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16175128777) (lf 3408225)) (node (node (lf 8043618171440365453450) (lf 828737101985054728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 7969903257133114802212) (lf 118211393151111) (lf 118211393151111)) (lf 13724936101522781798452) (lf 109963377180726)) (node (node (lf 162731479302152) (lf 7969885227341442498568) (lf 162731479302152) (lf 162731479302152)) (node (lf 1728595) (lf 1098976173398556722) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 9298059835337991585850)) (node (node (lf 64325524332597) (lf 882808885621522444) (lf 64325524332597) (lf 64325524332597)) (lf 16980386013) (lf 3227907) (lf 122607894986764))))) (node (node (node (node (node (lf 90119) (lf 122609103093772) (lf 90119) (lf 90119)) (node (lf 64325524299813) (lf 107757508788236) (lf 64325524299813) (lf 64325524299813)) (lf 794719) (lf 3326211)) (node (node (lf 9731956875) (lf 1004403883919212594) (lf 9731956875) (lf 9731956875)) (node (lf 138001394393259) (lf 990873289130475540) (lf 138001394393259) (lf 138001394393259)) (lf 16712081609) (lf 3260771)) (node (node (lf 103914386186389) (lf 972852292208394248) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575865442438) (lf 945846088949710884) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 139104933028069) (lf 109963645616186)) (node (node (lf 102816082649227) (lf 1098953083654373384) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 7231970454783723536440) (lf 133605092909203) (lf 133605092909203)) (lf 114852675792889672658419772) (lf 8855446063959214129210))) (node (node (node (lf 1409392645) (lf 1004410478975811604) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025317) (lf 7231862348601457147924) (lf 134702591025317) (lf 134702591025317)) (lf 1153045214564942040) (lf 3162419)) (node (node (lf 5570207763) (lf 1004421476508172344) (lf 5570207763) (lf 5570207763)) (node (lf 499765) (lf 7231889378995314442276) (lf 499765) (lf 499765)) (lf 7584194667) (lf 3219847)) (node (node (lf 1826977) (lf 7453223270889304653832) (lf 1826977) (lf 1826977)) (node (lf 119310502125705) (lf 8117396146029278461990) (lf 119310502125705) (lf 119310502125705)) (lf 16712130791) (lf 1785946)) (node (node (lf 7315365901) (lf 81371108376588) (lf 7315365901) (lf 7315365901)) (node (lf 9076798002144061571222) (lf 945857084065988664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609204125884) (lf 123159664394326))) (node (node (node (lf 4765048839) (lf 1004403882979688484) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 6936777493816350752788) (lf 101717107957911) (lf 101717107957911)) (lf 1876069) (lf 3227973)) (node (node (lf 10182836931262867980292) (lf 1004421477447696454) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564847) (lf 7231952429390097743908) (lf 1564847) (lf 1564847)) (lf 8855513644349823500462) (lf 7379508356586416799760)) (node (node (lf 15100813469) (lf 765686710691774472) (lf 15100813469) (lf 15100813469)) (node (lf 15772246155) (lf 7748434245155675324458) (lf 15772246155) (lf 15772246155)) (lf 16712130805) (lf 113260167282716)) (node (node (lf 11289920815357227335731) (lf 828753594659684364) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1117015867454570696) (lf 891820485607211076) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2023663) (lf 860277697908342792))) (node (node (node (lf 79174032212100) (lf 1004403883113906214) (lf 79174032212100) (lf 79174032212100)) (node (lf 8120639543) (lf 7453331363877431509012) (lf 8120639543) (lf 8120639543)) (lf 6912794663) (lf 3211601)) (node (node (lf 6107127827) (lf 118760074477656) (lf 6107127827) (lf 6107127827)) (node (lf 47833655336967) (lf 9002857874867945439268) (lf 47833655336967) (lf 47833655336967)) (lf 16443662547) (lf 136349911810076)) (node (node (lf 100617059360903) (lf 846751502105542664) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412361) (lf 93465736773674) (lf 53331750412361) (lf 53331750412361)) (lf 8255135803) (lf 9298059832039456702516)) (node (node (lf 31339638579237) (lf 97861903990796) (lf 31339638579237) (lf 31339638579237)) (lf 9224371956933029609626) (lf 1056865) (lf 105013292728332)))) (node (node (node (node (lf 1106053) (lf 122610042732556) (lf 1106053) (lf 1106053)) (node (lf 101716973740197) (lf 108858899480588) (lf 101716973740197) (lf 101716973740197)) (lf 1827035) (lf 3326217)) (node (node (lf 11745222795) (lf 122607492530226) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109979) (lf 6789149506826970382372) (lf 138001260109979) (lf 138001260109979)) (lf 136354878750920) (lf 3285391)) (node (node (lf 121506840682645) (lf 6789068426640514777096) (lf 121506840682645) (lf 121506840682645)) (node (lf 40136939708425) (lf 6567806593440074252326) (lf 40136939708425) (lf 40136939708425)) (lf 1135043461982863588) (lf 117661166649416)) (node (node (lf 128654538793098) (lf 9002983960264349253640) (lf 128654538793098) (lf 128654538793098)) (node (lf 133055538421906) (lf 846777892263657528) (lf 133055538421906) (lf 133055538421906)) (lf 139105067245789) (lf 9298086864632337252424))) (node (node (node (lf 4630683653) (lf 1004418175557320724) (lf 4630683653) (lf 4630683653)) (node (lf 134702859460757) (lf 738671709997269012) (lf 134702859460757) (lf 134702859460757)) (lf 942181) (lf 3359035)) (node (node (lf 12013707411) (lf 972882535489667132) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 7969759141945038684196) (lf 8389107741) (lf 8389107741)) (lf 13429788193594314408036) (lf 3506559)) (node (node (lf 1826971) (lf 8117306057544056471560) (lf 1826971) (lf 1826971)) (node (lf 13490495625) (lf 846767996659007526) (lf 13490495625) (lf 13490495625)) (lf 16577880247) (lf 2064508)) (node (node (lf 11745452175) (lf 801730896981164044) (lf 11745452175) (lf 11745452175)) (node (lf 53332287348809) (lf 1098979471933669432) (lf 53332287348809) (lf 53332287348809)) (lf 1007727) (lf 131956025983066))) (node (node (node (lf 13355786375) (lf 1004411579561197604) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669463) (lf 7969795161945964691476) (lf 135802102669463) (lf 135802102669463)) (lf 7852564549) (lf 3162439)) (node (node (lf 98966046916740) (lf 1004418179181199434) (lf 98966046916740) (lf 98966046916740)) (node (lf 175930450870304) (lf 7748461263454904713252) (lf 175930450870304) (lf 175930450870304)) (lf 13577380161132323242064) (lf 9298059812248247402512)) (node (node (lf 434213) (lf 7969795155348894924808) (lf 434213) (lf 434213)) (node (lf 14765605060) (lf 828755795293700138) (lf 14765605060) (lf 14765605060)) (lf 17249018101) (lf 136349911810076)) (node (node (lf 100617462112403) (lf 972868784883023884) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961242) (lf 1098986069003436100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079) (lf 1004403881100640264))) (node (node (node (lf 1138699) (lf 1004423674323501094) (lf 1138699) (lf 1138699)) (node (lf 12416630964) (lf 846758101054357524) (lf 12416630964) (lf 12416630964)) (lf 1892519) (lf 3277139)) (node (node (lf 12550643867) (lf 122610311331932) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504451858438) (lf 882795694166409252) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16846315731) (lf 100067638165556)) (node (node (lf 126455515504774) (lf 9002857859474782650376) (lf 126455515504774) (lf 126455515504774)) (node (lf 53331750412305) (lf 828760195219259442) (lf 53331750412305) (lf 53331750412305)) (lf 16980598971) (lf 119858847760436)) (node (node (lf 33538661834773) (lf 846777889042399244) (lf 33538661834773) (lf 33538661834773)) (lf 53332555816989) (lf 17249018097) (lf 105014500835340)))) (node (node (node (node (lf 1204359) (lf 134153237331980) (lf 1204359) (lf 1204359)) (node (lf 103915996995733) (lf 134148203872268) (lf 103915996995733) (lf 103915996995733)) (lf 53332555800657) (lf 3293461)) (node (node (lf 13892968591) (lf 122607492759602) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029082) (lf 747687703466000420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 3178869)) (node (node (lf 990879889489084564) (lf 666607518889443336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933703852101) (lf 765703203366191142) (lf 48933703852101) (lf 48933703852101)) (lf 1135041812513980596) (lf 136352864600136)) (node (node (lf 2885984269) (lf 765693303332175884) (lf 2885984269) (lf 2885984269)) (node (lf 103367511432038939215052822) (lf 7969876246530466807864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719037) (lf 8265123239698251857992))) (node (node (node (lf 13221568645) (lf 122605479493652) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759956) (lf 747678907372978196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1594336947366314084) (lf 3408193)) (node (node (lf 12013756563) (lf 1004423676336767044) (lf 12013756563) (lf 12013756563)) (node (lf 139100905971869) (lf 6936777502612443775012) (lf 139100905971869) (lf 139100905971869)) (lf 16175194343) (lf 109960827043856)) (node (node (lf 1564815) (lf 747672310303211528) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 972868784883367974) (lf 50033081278475) (lf 50033081278475)) (lf 9150697582724241866934) (lf 123159932829786)) (node (node (lf 131403384971407) (lf 891802890870751244) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248486510664) (lf 9002893916859104002108) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 2105591) (lf 138553498501216))) (node (node (node (lf 13355901063) (lf 972882533879054372) (lf 13355901063) (lf 13355901063)) (node (lf 7010591510958326464662) (lf 7305739396888977145876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876165) (lf 3342663)) (node (node (lf 14429642899) (lf 122609640030288) (lf 14429642899) (lf 14429642899)) (node (lf 178125716103172) (lf 9002839860469435924516) (lf 178125716103172) (lf 178125716103172)) (lf 2105585) (lf 123154966773776)) (node (node (lf 125356406513796) (lf 7305739390291907379208) (lf 125356406513796) (lf 125356406513796)) (node (lf 1802436) (lf 7231970447087142141994) (lf 1802436) (lf 1802436)) (lf 17249018073) (lf 102266258800686)) (node (node (lf 133603213631667) (lf 882798990016725004) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 134148204101712) (lf 121510733439131) (lf 121510733439131)) (lf 8658067569) (lf 105012487913480))) (node (node (node (lf 13624270987) (lf 1099000915765919782) (lf 13624270987) (lf 13624270987)) (node (lf 16644513972) (lf 891794097328144404) (lf 16644513972) (lf 16644513972)) (lf 16577781927) (lf 3391835)) (node (node (lf 12550627467) (lf 738665108095467528) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 891802893421166628) (lf 127008023060679) (lf 127008023060679)) (lf 2007157) (lf 123157382692916)) (node (node (lf 3825524745) (lf 882780301003620360) (lf 3825524745) (lf 3825524745)) (node (lf 12396716473473078771784) (lf 9002857882564526833714) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16846250171) (lf 8855446060660679245876)) (node (node (lf 64324987412501) (lf 972878680487821324) (lf 64324987412501) (lf 64324987412501)) (lf 139103322218715) (lf 3162371) (lf 105015306240012)))) (node (node (node (node (lf 872488965) (lf 1004393986301149204) (lf 872488965) (lf 872488965)) (node (lf 103916265447589) (lf 6272631656766815633428) (lf 103916265447589) (lf 103916265447589)) (lf 106390194929471084095471648) (lf 3424553)) (node (node (lf 10805715081) (lf 1004411580903374904) (lf 10805715081) (lf 10805715081)) (node (lf 499771) (lf 9002758795676143108132) (lf 499771) (lf 499771)) (lf 16846250187) (lf 3424633)) (node (node (lf 1319067) (lf 6789140484234552836104) (lf 1319067) (lf 1319067)) (node (lf 119310502125765) (lf 6936804525309719674918) (lf 119310502125765) (lf 119310502125765)) (lf 8121147495) (lf 123159127523406)) (node (node (lf 7315218445) (lf 882786895388639244) (lf 7315218445) (lf 7315218445)) (node (lf 119311441649815) (lf 945857082321141816) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606975676) (lf 138552290541646))) (node (node (node (lf 882795696851320965) (lf 860280998322323492) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1499191) (lf 6789167512429386874900) (lf 1499191) (lf 1499191)) (lf 1925351) (lf 3522881)) (node (node (lf 1220629) (lf 108864469598278) (lf 1220629) (lf 1220629)) (node (lf 138551150198940) (lf 7969795170742057713700) (lf 138551150198940) (lf 138551150198940)) (lf 16040943791) (lf 123154966773776)) (node (node (lf 6509830173) (lf 6789167505832317108232) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 9002983976757023670310) (lf 15772278987) (lf 15772278987)) (lf 113643749955258445950812216) (lf 136355548954736)) (node (node (lf 1425552) (lf 90167201529868) (lf 1425552) (lf 1425552)) (node (lf 136904298930377) (lf 972880880853516348) (lf 136904298930377) (lf 136904298930377)) (lf 2056439) (lf 9150666047623862812768))) (node (node (node (lf 4899086345) (lf 122606553235492) (lf 4899086345) (lf 4899086345)) (node (lf 9076653868811560468630) (lf 828743702544842772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369543845) (lf 3260747)) (node (node (lf 963870385950048390) (lf 1004423677276291154) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369576645) (lf 7748479277853414228004) (lf 15369576645) (lf 15369576645)) (lf 8255332435) (lf 9298167898639304491024)) (node (node (lf 3691307015) (lf 8117396129536604045320) (lf 3691307015) (lf 3691307015)) (node (lf 1071978770998051014) (lf 9002857878166480322602) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9445854497302812229816) (lf 7600959377255090946100)) (node (node (lf 1089973376486105234) (lf 93465736462348) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 138003407855819) (lf 8658034785) (lf 1004421473286946824))) (node (node (node (lf 909820593553129611) (lf 972882534281707562) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 103916399648939) (lf 1098959680724140052) (lf 103916399648939) (lf 103916399648939)) (lf 16711999689) (lf 3490145)) (node (node (lf 1286173) (lf 846751500762972168) (lf 1286173) (lf 1286173)) (node (lf 1035945575865450695) (lf 945846087204864036) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 13724936103172250566708) (lf 113261912113206)) (node (node (lf 1400875) (lf 891787500258377736) (lf 1400875) (lf 1400875)) (node (lf 1522266157846519826) (lf 945853785531105330) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 68727732084845) (lf 113262180548666)) (node (node (lf 31339638464533) (lf 103359462211596) (lf 31339638464533) (lf 31339638464533)) (lf 15101304989) (lf 3260675) (lf 105015977410572))))) (node (node (node (node (node (lf 155655) (lf 115461539381260) (lf 155655) (lf 155655)) (node (lf 64325524299797) (lf 107759387836428) (lf 64325524299797) (lf 64325524299797)) (lf 778331) (lf 3350935)) (node (node (lf 9731956871) (lf 1004406082942500914) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393243) (lf 1098959680724369428) (lf 138001394393243) (lf 138001394393243)) (lf 1117024664420122824) (lf 3309923)) (node (node (lf 121506572230805) (lf 990866690986311688) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 972867686713983012) (lf 1646665) (lf 1646665)) (lf 139104933028021) (lf 1523770)) (node (node (lf 129205167055019) (lf 7969939270536971042824) (lf 129205167055019) (lf 129205167055019)) (node (lf 133055538446547) (lf 7305757431078695960632) (lf 133055538446547) (lf 133055538446547)) (lf 114852675792889672658288700) (lf 9298167921729048674362))) (node (node (node (lf 2483134469) (lf 1004411578487455764) (lf 2483134469) (lf 2483134469)) (node (lf 134702591025301) (lf 7305649324896429572116) (lf 134702591025301) (lf 134702591025301)) (lf 1013431976714764448) (lf 3277107)) (node (node (lf 5570453523) (lf 122607895412792) (lf 5570453523) (lf 5570453523)) (node (lf 8389107765) (lf 7305676355290286866468) (lf 8389107765) (lf 8389107765)) (lf 8389501035) (lf 3391869)) (node (node (lf 1269911) (lf 738665111048454152) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 828753598149492774) (lf 13490512009) (lf 13490512009)) (lf 16712130775) (lf 1835104)) (node (node (lf 1351112876378849292) (lf 1098959680723648524) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 9076798002144061472918) (lf 9002956965054864048184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056891) (lf 136353804124246))) (node (node (node (lf 9597689991) (lf 1004406082002976804) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669491) (lf 7231925398996240449556) (lf 135802102669491) (lf 135802102669491)) (lf 7852630117) (lf 3260741)) (node (node (lf 1243022086335799300) (lf 1004423676470984774) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 175925887434784) (lf 7305739405685070168100) (lf 175925887434784) (lf 175925887434784)) (lf 1974385) (lf 7600869285471334072336)) (node (node (lf 15100813457) (lf 6789203534629336137736) (lf 15100813457) (lf 15100813457)) (node (lf 1053962173398212746) (lf 9002812842170206535722) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16712130777) (lf 117658213859356)) (node (node (lf 11289920813158069854226) (lf 846767993437601804) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 136354476007624) (lf 972885277557784644) (lf 136354476007624) (lf 136354476007624)) (lf 2023647) (lf 1004392885984198664))) (node (node (node (lf 109960357789828) (lf 860290894061338662) (lf 109960357789828) (lf 109960357789828)) (node (lf 466997) (lf 846758099175309332) (lf 466997) (lf 466997)) (lf 1958119) (lf 3244369)) (node (node (lf 6107389979) (lf 122610042896472) (lf 6107389979) (lf 6107389979)) (node (lf 56629748359175) (lf 7305793448880598712356) (lf 56629748359175) (lf 56629748359175)) (lf 16443662515) (lf 138548935098396)) (node (node (lf 127005875364007) (lf 7748479262460251439112) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434569) (lf 972870985248866346) (lf 62127843434569) (lf 62127843434569)) (lf 16980599027) (lf 113261777895476)) (node (node (lf 31339638579221) (lf 945853783786012684) (lf 31339638579221) (lf 31339638579221)) (lf 9224371956382669815962) (lf 17249050873) (lf 122605478772748)))) (node (node (node (node (lf 1138821) (lf 122610311200780) (lf 1138821) (lf 1138821)) (node (lf 101716973740181) (lf 115454224498700) (lf 101716973740181) (lf 101716973740181)) (lf 1827031) (lf 3326221)) (node (node (lf 13892706443) (lf 1004418177570586674) (lf 13892706443) (lf 13892706443)) (node (lf 138001260044443) (lf 6936723459416915230756) (lf 138001260044443) (lf 138001260044443)) (lf 136355549855944) (lf 3457393)) (node (node (lf 121508719763613) (lf 6936642379230459625480) (lf 121508719763613) (lf 121508719763613)) (node (lf 48933703852103) (lf 6789167522324991524902) (lf 48933703852103) (lf 48933703852103)) (lf 9298276040563618513076) (lf 119860189937736)) (node (node (lf 128655344099466) (lf 1098953083654602760) (lf 128655344099466) (lf 128655344099466)) (node (lf 1089990970954113170) (lf 9002857885863061717048) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 139105067245757) (lf 117661166649416))) (node (node (node (lf 4630814725) (lf 972882532805312532) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 9002749779680795328532) (lf 134702322458773) (lf 134702322458773)) (lf 876647) (lf 3391803)) (node (node (lf 14161191059) (lf 1004421476776607804) (lf 14161191059) (lf 14161191059)) (node (lf 8389107741) (lf 765702103854563364) (lf 8389107741) (lf 8389107741)) (lf 1957999) (lf 85771570872336)) (node (node (lf 1237135) (lf 738665112927502344) (lf 1237135) (lf 1237135)) (node (lf 14564270217) (lf 882796791798988838) (lf 14564270217) (lf 14564270217)) (lf 16577781975) (lf 123159664394326)) (node (node (lf 16040452267) (lf 828752495148040204) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 882808886426894396) (lf 66526963769431) (lf 66526963769431)) (lf 974959) (lf 136354072559706))) (node (node (node (lf 11208351879) (lf 1004413778584485924) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 801722104780570644) (lf 100617327796375) (lf 100617327796375)) (lf 7852564517) (lf 3211591)) (node (node (lf 98966516703364) (lf 972888583004946506) (lf 98966516703364) (lf 98966516703364)) (node (lf 175930450837536) (lf 7969822192339821985828) (lf 175930450837536) (lf 175930450837536)) (lf 1657395039200723024) (lf 8043708236831480463376)) (node (node (lf 12080947332) (lf 9002812823478508863496) (lf 12080947332) (lf 12080947332)) (node (lf 1654980) (lf 7748461266753439596586) (lf 1654980) (lf 1654980)) (lf 16712114393) (lf 138548935098396)) (node (node (lf 133602945179827) (lf 91266713174028) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 972886377069412422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445859000902036996286) (lf 1004406080123928584))) (node (node (node (lf 2885787659) (lf 105014501408806) (lf 2885787659) (lf 2885787659)) (node (lf 136351858475188) (lf 9002857866071852417044) (lf 136351858475188) (lf 136351858475188)) (lf 16040911047) (lf 3293523)) (node (node (lf 14698127515) (lf 1099000919389798492) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 9002893903664964468772) (lf 118211393167559) (lf 118211393167559)) (lf 16846315699) (lf 109963242962996)) (node (node (lf 126456052375686) (lf 7305793433487435923464) (lf 126456052375686) (lf 126456052375686)) (node (lf 62128917192777) (lf 9002839868166017318962) (lf 62128917192777) (lf 62128917192777)) (lf 16846315739) (lf 123157382692916)) (node (node (lf 64325524299827) (lf 882806686598234124) (lf 64325524299827) (lf 64325524299827)) (lf 68725718605853) (lf 17249018081) (lf 122606686879756)))) (node (node (node (node (lf 1204363) (lf 134155384815628) (lf 1204363) (lf 1204363)) (node (lf 134702859460787) (lf 118754504278028) (lf 134702859460787) (lf 134702859460787)) (lf 70925010280529) (lf 3326229)) (node (node (lf 1187857) (lf 1099000916571226162) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 7969741127546529169444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 3277173)) (node (node (lf 990895282853224602) (lf 9002677715489687502856) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 44535120437257) (lf 7969795171841569341478) (lf 44535120437257) (lf 44535120437257)) (lf 1135043461982748852) (lf 138551887888456)) (node (node (lf 7315218469) (lf 801722100888010764) (lf 7315218469) (lf 7315218469)) (node (lf 119311441748167) (lf 882806689282687032) (lf 119311441748167) (lf 119311441748167)) (lf 141304224522429) (lf 9298167929425630068808))) (node (node (node (lf 11074183301) (lf 1099000914557960212) (lf 11074183301) (lf 11074183301)) (node (lf 9002839869819446395028) (lf 7969741118750436147220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1892581) (lf 3440961)) (node (node (lf 14161240211) (lf 107764958199876) (lf 14161240211) (lf 14161240211)) (node (lf 103916332548252) (lf 7231925407792333471780) (lf 103916332548252) (lf 103916332548252)) (lf 16175194319) (lf 113259361976336)) (node (node (lf 1826959) (lf 7969741112153366380552) (lf 1826959) (lf 1826959)) (node (lf 1486246156383641610) (lf 91266713518118) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 2039929) (lf 131956428636256)) (node (node (lf 131403384938639) (lf 90165322481676) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509769) (lf 972880879511273532) (lf 123709622509769) (lf 123709622509769)) (lf 2105583) (lf 138555109113976))) (node (node (node (lf 13356032135) (lf 1004421475165995044) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 7453313349478921994260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876133) (lf 3162443)) (node (node (lf 12282159239) (lf 122610042732624) (lf 12282159239) (lf 12282159239)) (node (lf 1459221259681832964) (lf 7305757420083579682852) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 1990771) (lf 136349106503696)) (node (node (lf 125356406513796) (lf 7453313342881852227592) (lf 125356406513796) (lf 125356406513796)) (node (lf 1695823) (lf 846770193803214890) (lf 1695823) (lf 1695823)) (lf 17249018041) (lf 136351119769646)) (node (node (lf 837769598330101906) (lf 891806189405683724) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003542139083) (lf 1098997064119713880) (lf 138003542139083) (lf 138003542139083)) (lf 8658067553) (lf 122604673957896))) (node (node (node (lf 11476885643) (lf 1004400584847409194) (lf 11476885643) (lf 11476885643)) (node (lf 1531963) (lf 9002902902068126203924) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 3490139)) (node (node (lf 14698111115) (lf 747672307484426248) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 9002902910864219226148) (lf 118210990497927) (lf 118210990497927)) (lf 13724936103172250681396) (lf 131953475846196)) (node (node (lf 3825508361) (lf 891787498379329544) (lf 3825508361) (lf 3825508361)) (node (lf 12396716465226540187664) (lf 9002893911361545863218) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16846119099) (lf 102266795671606)) (node (node (lf 33538930286629) (lf 101162317971468) (lf 33538930286629) (lf 33538930286629)) (lf 16980353243) (lf 3187075) (lf 122607492284428)))) (node (node (node (node (lf 1409359877) (lf 1004400583371014164) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447573) (lf 6567779561946705330196) (lf 103916265447573) (lf 103916265447573)) (lf 106390194929471083827036192) (lf 3457321)) (node (node (lf 87970662170760) (lf 122607895183416) (lf 87970662170760) (lf 87970662170760)) (node (lf 8389107771) (lf 6567806592340562624548) (lf 8389107771) (lf 8389107771)) (lf 16846250155) (lf 3449251)) (node (node (lf 1319063) (lf 6936714436824497684488) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 7231952430489609371686) (lf 13490512069) (lf 13490512069)) (lf 8121147479) (lf 131955220676686)) (node (node (lf 4093943821) (lf 891794094777597964) (lf 4093943821) (lf 4093943821)) (node (lf 118211661586583) (lf 972878680488017976) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345000124) (lf 8265123242996786741326))) (node (node (node (lf 1105927) (lf 1004396186398179364) (lf 1105927) (lf 1105927)) (node (lf 31339772796967) (lf 6936741465019331723284) (lf 31339772796967) (lf 31339772796967)) (lf 1990887) (lf 3547567)) (node (node (lf 1243008891726479364) (lf 122608834707526) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 138551150149788) (lf 801730900873592868) (lf 138551150149788) (lf 138551150149788)) (lf 16040911055) (lf 131951059927056)) (node (node (lf 270353) (lf 6936741458422261956616) (lf 270353) (lf 270353)) (node (lf 13893197963) (lf 1098969576329019430) (lf 13893197963) (lf 13893197963)) (lf 13872496543863466033208) (lf 7379535384781250838556)) (node (node (lf 1966254) (lf 1098968476816801804) (lf 1966254) (lf 1966254)) (node (lf 123159866687688) (lf 1098981670956924988) (lf 123159866687688) (lf 123159866687688)) (lf 2056431) (lf 118760074371160))) (node (node (node (lf 9740205138888510980100) (lf 1099000915631702052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515577) (lf 9002839851673342902292) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3293515)) (node (node (lf 1269787) (lf 122609640243282) (lf 1269787) (lf 1269787)) (node (lf 13490495621) (lf 7969840206738331500580) (lf 13490495621) (lf 13490495621)) (lf 7718199347) (lf 98966515908636)) (node (node (lf 6912663591) (lf 828737105475076104) (lf 6912663591) (lf 6912663591)) (node (lf 999912930287337614) (lf 882798990822244394) (lf 999912930287337614) (lf 999912930287337614)) (lf 2056315) (lf 109963242962996)) (node (node (lf 1089973376620322962) (lf 1098971775351734284) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 120410684874907) (lf 1056889) (lf 1004423672310235144))) (node (node (node (lf 1946263563) (lf 105014769844266) (lf 1946263563) (lf 1946263563)) (node (lf 103916399648923) (lf 945837292856688660) (lf 103916399648923) (lf 103916399648923)) (lf 16712081637) (lf 3514795)) (node (node (lf 33537050976269) (lf 882780298318807048) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583378350214) (lf 972867685371740196) (lf 963883583378350214) (lf 963883583378350214)) (lf 139104933028083) (lf 1490998)) (node (node (lf 3959808043) (lf 909801898767892488) (lf 3959808043) (lf 3959808043)) (node (lf 1522279351986053138) (lf 972875383295377458) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 68727329366109) (lf 123157785346106)) (node (node (lf 64325255864357) (lf 972880879511109644) (lf 64325255864357) (lf 64325255864357)) (lf 139103322218653) (lf 3285391) (lf 107764957872140))))))
set_option maxRecDepth 524288 in
private def p21054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33062f88428997f11641704cbd8d0e18d21e6c631079932ee2f583fb0e0532e628b825a872b14840688394899b30242664cb78346276265ac0e70aca09ea659c9db03462d9a658c0e7079d32be2368cad809605b2655c46d02d90b362ec82cc995311dc1814ca78252027a652c0e307de15841e745ab86761692268c2ef06c617141d344cb89a216ac2654c998276178c16643ff87fe1ab260bc5e50599302e229848c981318f43494bfd88121902381c14708511ab60a284288d5711b463046a988d61232353c5ff0c8d1a9634285fa8d4705145f4469f806e2dba023c047009204e22fec5fd0c011a6e25b83628d2f113464c46918d0a10d2347c03316dd06de16281b68d1b007c061467f888e2ff233cc569181519de1348702880f101c60b441d805a3022202c405083918fe01682d4879f101c1e7463d8c7e18f230cc67f0c3118c633f8676801718c4005460f8c62183a306c6310c1917f633c85fc8cdf19e433746898d221a3a30fc6910c3d19c634f86708d0f1aa435346758d5219d2317c6a90c5d188e35486228c5b1aac31646858d1a1a5a339c68d0ce5199e34d86668cb71a6c32d46658d4a1992341c6a30d05102635184088cd31a8c33445b18d5a16c221ac68508691a0e34184348c0b1a2421a46018d0e10d2005c605001517f6300800a8bf717f400545f58bf6002a204c5f500150f3620383cc872b10241ca441b8282106a067c40d019d10ae205842a98b30b0462c4c118bca3042616c4f118592f7e22a8bde97bb0b045ee414f806e053a0dcc2c503710d7e208835e86bb10441ae436388220d8a12bc2c304ad096e161825a84bb0b0c12e429985820a62149c2c105250a4616082908753103c1d443a7881e0e9a1d2c40f07490956161825484b30b0c12c43a1881e0e821d1c40f07450f9e20683e687c710341f143e5881a0f92213c40b084d109620584248853102c2144bcd88b62f325f7c40f17dd2fde1618bf69867028c0e38c330189328e088806a994311b40b74c9f882a2b2a611c4771845327663980c4993710fc287461d8d3e1872315c69f0c55325664a84f8993313e464bc2d9192b192434c4c93814631d2648c1ad191f01cc0c64c8d8c2a1a620dbc5cf036e04e2645c05708ee0c12046c091011a006220dc4050bca106a644c46d16ea00340b74c6f828231ba20fc405083d321e01a82e0896b11b424644b3896a12cc221469d8d3e1a72642c46d0911320e0258c818062019263fc1ab031531f62218489183a302a63dc1b309a606fa621c45d188531e6312864098ef16d42de859a98eb00b40618c73988a0b62638c4f118e10bd6207852f05ea0e9a638c0b9071531be20285e50836304c1664c6d8942110a14ac2c1052931ae019804b00c91c0e130870298d302bc1c64c6798ba3182632c01500c9318e207840b07813186025816e98bf1034207838698bb11d423885ce98b702bc1c54c598ada0a52605c5e918151bee13086fa98af00c40334c5588da05aa14bc2c1052d314e250807b031d314626084bd08850ed61c983b4885717c42154c4f8582138c2738298989b00a4625c44905b5192633c864882ab117401d81548c2b19e430a4c4989aa134c2e74c478b3209ba622c64b0c2f18c430b4c438076054a620c43d087e15e2288c4770a2130fe2e185bf0b7a059c12e812f03710d86205808b06c130f6348868f099d30ee2eb814118730aac1664bcd845e2f3216bc44905ad30de26d80a3186b030c0e38c338c4a1842618cc1d0bce173a617c5490aae173a312c6a30c492f3601b8154963f022c04f4a91963e05dc0ba8a90963f2c7c0b98ac4889730bc227844b179930be576844715dd30b605c838e9857008c16b8c2980be18263048642984f008c16b4c2580a202541824c2380ae30860d9816c983f048c09a809e983b15a42b38442983705cc5804c1988a615442444c1781c60f3a2d2c411012a169260ac4050282304420e8c138c7619f633f867c982305041674c0f8aca039c13c4c0d858215d4605c4b30b9d046e20682c10aee173a08cc119023a046a604c1f501460312603c465008a0bb2602c077087a0644601c0f10031182635286089803115c5fccba917f227d25ffc56d0b9d2ff62bf84fa8d171a6c3454bfb8b0213ea5fcc1a3159d2fde29980db04b1195e32b86a30c812fd600782e097e7113401682da97e302940624bef8a66036c1d246138d1a184a5f6c5450a9a173a5f5c32f00d1033e2b583e28197115c0a8406b819e0044065406980d600340344be9881610aa5f3c5470aaa173a5f2c46d04922f8e029816e97c314e43604bdf86520b825eec575052519b6001865e815302ac05481388b4b130c1b045a38b4616cc2d2465f89b6071a30dc41106c1181e303861a8c9b1a8c32b45f78bee1932327c21f04e917fe2ff866c8c4f17fc31345f98bf2193a0a7c223029d180e301865e97b7115c22a89b296eb115c0a94991932226c410f89ae96df115c0ab4b6981aa036400c451781ae034c00c451180ae05ba137c517087614420f2c24304dd078e0f18b6917b62b940f28b7483c72dbc0fd81e303ee2b025edc1e903fe2ad25b4cb6916df2dbc0f7820515652dbe56a81eb16dd2da65618b6903e62e3a013cbdb004e00740108990804f2f6c485802711e52f6e00f8025005623d25ecc1410595) (ReplayFast.packedGroup 6 0x54233fc04d05fd19be167866d8c6e1a742a043eb8e9e0fac3a446618aee03e414b465d889a1a5434c86250c9219b416c462780ae32a230ac2b318b1181e2f48bfe8c070474653460184ee063a2fdc55b0919113e2368606886b06544a242e788d60c02172c03b006a0b9449881a3131d0b963fa84d9014a00d401d801b00220b9421f845f05ce24bc2238755123e113c2fd837f0bfe19a434a867f125a0d244928495086917ee26c80a505be00d401d801b001a0e4430086950d32193430a8bf1020224b41a485fa8c030e4416f80350076006c006867f018624b430883490c9a17ee49389250eb20d5c1ac82ff1245113e0f081f51236077413e819d12310b9e0d18209087a029401a801b001e0dec300846708da11ac49d897d032a01144a285fb00e225fc1a4866e85cb1fd426c80a505be115401a803b0036003c006837b05ce24bc104844f033e06544b5894509161234269853713061fe427c83490d2a25fc334807106fe10241c8830312fa0d741ac82e50f111806052861301850b9e3fe803b0036111c3fa8755006a068c48f82df001e00340ce8919102a0d24493892505ce19743ac835706b20c0449142e7924a01c449384470eaa247c26c80a50c4e17fc1bf83910606248c1ac87590cc2180c48581890b4a1e2400582e70c01242e13b827d123607d40e4481585be1154007800d06f61fe61a884a10ff231b23fec03b0036111c3fa8755006a068c48f82df08aa003c006837b0926125c24a8443123224941a487f9831e0634142827d035e13cc337852b06051fd601c80350076242c0d189148cdf32440c7836304f20d1a314c66f0c511fc629784428fd306ac0b647e5801e06323bbc1f314951d660388495066d1d561038bfb01fe1a6430a8bf08c0f090c0b746058c0e18123a9c39107851d4630b80c28307142c2ce418180f201ec14b417f8a6633da0aec22d0582044469b415b8ffe1ff43f487e5100e1fd40ad87f11a320d3a0adc1f102b605fc3fc822102ba20520bfc0a1047e05fa0adc0a105860b143ac815b0ea105760518451005e028416082c509b605fc0ae815f02b61d540c081830bf905fe16082c3058a1ddc0bf87529023029c4084d378b320aea408c4df07011ff640887fc9a6b114c28a48118fd2068440846a18c7a1a8229ec5df0a7a1a8431e82ce9a67177c1674d31815e0322696c2c1057934ae21c84410a19343e229850c986b028c0168c34900f34ac3f48d0f1a62084c4088ce91a5a218c3ff87e503c2201c3fe8bfb0d3219245f94d31902a34be16082c309ce086c0ec4ce985820b0c10c8ce89a5b34b422687fe9a5b34ac40a82c10586139c0ec821b0fd134ae6958171014134ae3fc82c105860b1440881a1032e1ff43f8820b0312005c0eb4bfb89b22fea694c43b087e1232693c00d05c1349605280c2917b0c3418b88bc9a4704440644d21815a077a68fc3d1070d347600680150199346616082c510e7128403d8190814321cc0504c8786fe2f7e2ff86528d67098c359487385860b1462a43218642321a437c04d00cd21ae026830290730ca424740a1814220e2433c4e50a19218e16082c310c302e427881de903700e45ef47ed88b6054a050c7ed0142219c114881b004a08ac439821310c2346443181e104ca02841158873089a21aa433c7ed10de219a68dc03716e921be0d2886e9a33028410e8225041a088c433887310c2206c3f68d1910d7310c4354d1981fe10743098647189a21ba132c4db014630d41328d178186345664684f89a2711646434d11872e0c8c685c46b0605341626f80a706fd02860508839907221bc0d187ec81433364687886102aa21ac68588730d3e206c050802d1a0a136c61a4d0f85820b0c0ec81d7087600440ab4d059a0a07d44304d09865a3422685c2c304da342a686c4db09f1028616082c30142028c0eb88609a1709844314d0988aa321a683c4e518d1341616082c303b2075c674843b09ce004440d815710e6082441c4d0385860b140258168870b10fc1808385075113ae27784ea8ac7158c2c44d018be21c0a67fc1470855182603a834e87c7182416a427981f215dc1f14085810a021c00c40e181c2158c13c4cfd8a62097267dc14717d133e628b8019039a09621f7c3ef0f6933d639c871107621cba677ccef0e551cce3998cf48b1712ac2c54cf781b60ea267ac70d075e1c52399c3b3075a1cca679c43d031d03a6074811299e302dc059813899df0ecc3854cd781da0ac40894c17858203b409c46d7812612dc66b45e181de0d041f245658f360db436b45618bc212ac2b083eb0b110906261809506c50346068824084f700e406640e782fe0a742b280e7182e09ec317c62f0c6932c60a08c1689231594658448f891e10dc2484ced893e063a675c5610b1133a605681d68a43036c1d342418a420902673c33b0b6616dc1f281290c35183e307864a99cb2ff416c4ce38b5a1622660c1451981338605480cc998f0b046634cdf8062011c00c4cdd8062033266dc4390882144a66cc45b02a1335e1798362899712ac2654cd588a6144a33dc6750cf5334e0a283fd19810ffe2f583fe99a3189c2fd4ccf81d203ac00c4ccd8272093c0dc4ccb8b6a16f42d04cc98a56173a663c571052a13ae27585ce998b15d414b42cd855a0b32661c5c50371175e1f885d70809)) (q (ReplayFast.packedGroup 6 0x5c449a48f9836606fa37ec8f9032e23d2131c2630df927060cb89c0886b242421a892e9967065c6594e258b6e171470a4e07875231a47038e1e9c4700b434b44f187ee387c278838c9c4313c47034d3d8b7e16dc69e4e1f8462166411b4e1d8892112a706c5bf0b6e16740c18e0c95732ae43854df18b7e16dc6f84a4b8b7e16dc525473f85520a7439f4a0194022d6c0ca8ae29c37284c5dc819916c914fe2ef853f059d386667883889ad317142378dcb1bf533be0a087108e0335a43804cb199de1c9a609c5e3059d107e0a085e5083e304c6584e178bc6132270ac5070ab937be6f787269c271a143054e11823e04bc04f46e3828204ec3714e0f979e077a706c50318a11cf62e685cb0936064439e807302711b1e36383650d891a861fd83548a7f1a8429f42f585ea110a53ec20314f9382e0a0841e9c132f3c00c4e0781720e32702c3f50b351ace35986c09c07047421446d186ca1b42700c92b06222bca6f3ce011bce1c42700c36f06ce1c725e7c5cd0b9602c46dc473d80ee2f3a398c73d0e6e0ebc39842cb8bbe0b2a5e2cbc513152ae655c872a979f126c0c84bc792f626045e3830d179d37fe2908732890f114c2434dfd802e07726fdc46f05f933d621b8dfa8e671ccc67a4dfb887213126fcc415125937de02883009beb126c0c64df380ee04e26f8c59b045616826f7c3af0e4518560e58615024e09626f6c0db1b9209726f5c129053137a600983009bcf0dac3844d9f856207446cf4de5839e035a6f1c46709150e0e1c184f29bc3047c1d240d784b2095c06b816c9bbf0ef467d4ddd8b7e16dc15a859c9bb7084c2ce4dd988ce1222243c467090d35ce25f8d729baf074414a4dd587fa1c0a6e9c5cd0b9602a40644dd1844a16726e7c40306a5373610f859c9b970e941d080d90601372627884429b8f073c12c45a983ea2af22a1cb69074d144e27285128a7f150c2d4853e94930e9c52483a09b8b09f40c54dc3876e10aa6e0c0db04b91dde3bb8b03145207d455d4dbf8a4209ca20dc3f1055a106a524c0d50719289e5248a268d231a4427d4dbd87ea0f926ddc02f05b536e605a81389b6f03e4078838c9b6b036c12d46758cea18d25e2cdb5178a0c4c5e54db5861a0c645e84db38ab6123a6d8c27d046d060e2df85b7030530d613e82bc95ef08fc26d8c3495730ec43914a2795ee289c0fa8ab8809301241d44daf87ee166a575caeb1b5b36b418d8315124136b65748319124d2bae4958aff062e2baa6d5c0f9053119b602b816c859719b4165439d80aa0e741814da9831a369e007801300cd3696025804904b92b9e6d28ae712420c2c4914ae786260c645734da592562bac1868af28837106c6098bd89b4733c41c74da1864e01341734d9f81da0a526cec1430225366e0168d9989b61a5a6cbc04d06013656629834e9b27028c32f4d0380260632132c20104c91d5622387548b1717542c54c679a06319a61bc1f5186d181e160860687df0fb41f74d8d88a23632151c2a91931038615180e08bc30fe42f042cd82760b322ebc13d0bad2f662f28bd89b2300cc5ba4d8f81161a6a6c6c02f05b1362e15c8d89857e03b414c4c57889a0c6416c47e9867e023c1af479f809a0c9462b45218a6614823cac46708d2173a3c5c4e70422144a367c46d0fd11b2e36787950d960db43c546db828a109a367c6cf06e20da43cf46cf8db60d943674bc380aa0bfa4bdc97b062e0c445e1497b92f60c244b94d87824e047c08a4385802a03541c24d8589320d1a6c1c3f90719360623783009aff014409c4d7d8286021c09c4b79920629de4c181a3124d1dde3bb81f104122dea3bbc77714f9292652481f303e229da524ca4904122de26bdc4eb03b935e6208808b027135de23b8c1c9aeb04ec09f86ae9ae712ec2214ce787e60cec6738429023a04841f285bf0c3530562f28c149ae3139c2864d6f8b6e16fc2cd4d6d8ada072c1598295024e09526b5c143163d35a613187388d031a0431e8c109107234c65e88829acf08240fa88409acb0e4c682450f89ce143a1f5c3eb0e95358e22d822b02a1358611082749abf357c4208203110d357e0f881ed108d357600882e09ab7044c2014d598b3a100a6abc017068d34ee20784111a75355618e88c68c0300cc0a941c98c4a1a0c0e484930c01354e13583c09aa3103c208889d191621926a7c55318c5353612181d8900b1fcc65e880491a323441e588de9a97005c00780c89a930fc43d54d4789b213e26a2c1e100d522060d181951101350e0f080cc9a830d6468c4d3f8726227269ec22f04521672653c111081610346534b6f806e08a45b74d3b9076322c4264d39828217941678c13083534de3d787b307da1d32463c40b081e0efa436c86d1916231a68cc04508ca0baa335c65b0eb1000624a866b0bfe196c32383390002312a67bc441071d1d463a8864a997b10342088ca980f612841a34ca78b32100a62cc09906b21ada61ec40b08221c9c5ffc71906d61ca24bfc40b081a25fa5fdc40f081a30b25f8c0ad0199030e0618c8d09f5292e2d082210b3525fe392872707da1b822fec0a509b217f2485c90b059d25162f182c8921730f431c4587997a161a40ac40f081a135c26c8809015e0e3a3fec24304d91fd6207840d0fe91fe62728c5e8feb02bc1c44789901230b43fb4749843a) (q (ReplayFast.packedGroup 6 0x377623e84831839376e2f3859a9ba30bbc1204dc79b22027a190c35508aa0c8243fc19510fd36f60a1809e873f0e7c02a83029b6b149c1d34db388aa0b826cfc43d08820e3400a83009a7b0bf46fd8ce588e6173a22ec45d05c1333662981b88db7330c12e42ff87fa1b6a028c05105fd1d6e152829d0eb51d9615282ab0ec9325e17e830300a2186a29fc2690a7d133e2588367099d31f623d84811839315e23f8479183913362f78be8818f178c26682c88183031c00180c0984311ac193848a8eab00943aa4bdb8ad636f25e7c52d1b8d0e162958384969b008c62b4b1f8bde377a544c5711b3d1c162998db48cdb11dc33645e18ae61782278c2c51999089e2df85b708ce1c142ce4049809a01220c1c4f1044e17342df85cb0b8a060c7128c49091d292e6c289df898612dc0df41839976060a374ca891741060e0c1809d013613c411385cd0b96369c47c84671b22134c247848b037e10ec2618d810dd2049c66f89df01b60efa382c50b0e09277e21d850b047608dc1598e0e89e3060c19684f093a709a439544f18306089c4ef84f10cee01842e289d317b6308412b49d38b8a089c0c189df09e219dc2e685cb08ce274c64b8183044e277c278867700c20c9c29080630b8a33e430a85b719f612041a7833f18a630243948def1382374c39c49d39bb231f425c8de489e316dc64b8cfb0306089c4ef806300c217145ba809b013a0d541a783e90802339470f8bcf1c1213c419f807b09a60c9c1d089d29403068c55049df865e389247cc011002a019a113ce39044d187e6f7872a890f26ac50042279c52187c11384868c3f06fc0c18227013a02242608a4b0c3e123c245826b087623e24e0cb4d163e284c0ca8b0091f316fc2db859d1bba369c1598d810b9a172c47c8067002a270402348f9802200342df85b70b3a377415985cd0b9623e406e813913830fdc07d48f98b8a0fdc524461f9b66089e7148183065a16dc64b8cfb03060c1c1138dd104be016c2338c1911f214dc4e085bf0b6e167414d8ddd0af634f437181e1154a277c0bd861f0c720b1a4efc1970346265460d89de954b376c0d1819d1549376e4ea8197136534f637184af1a7923e62df85b708ce30642ce88f9192e33ec52583e91ba2097c2e28e271382274e71e8ddb181126ae4e981a5033606844d549d39c0e26c40cb89d29c0f068c7224ded9bda2fba6c0c04d1b0137c60e5873e9bb71cc43938dd386d61c62262c4670989373617785209a7b28b43944ce58062374a65bc46f06b6365a64bc32f030532360ca8b5682c701140b14c1b889a00b464b84fc9813306c71742278b7e16dc1138dcc8307134c0c14b6584d21ce258fcb4d16c92c760a38b1e88e311c40b54a2d9812304a1c4cb1d12a205cc561418383060e2450ec46708ae122a374c5b70b7e141c2cd85c50dd1060e0c188f913821c3e50e893a8dd30fdc3744183945a060c4e0855b191a0e240c18a2d0a0e16fc2db859d138206fc260848b08aa087c105825f0e1d323637e8c1b06362d3659f8197196d2cfe4db819d155128b61c4848e830716fc2db88f91382060c29b85070b3a082c10f8a2c92eb084412e438992ea39040df8e0d045637c45ed85bf0b8a115c5ba898f18a2004471283bb09e60fdc1c44a8993e206745a6497592ea390447c89c1143b28745448b3f1232067447a4b3f82e223de0d188f6951305d40bb8a89033a26a250eca1d166724740d188fa943b28740b98b0f033a271250ecaa1033a26ba4bac9c112e9263e22b8dd892eb28747208d3d17b606fc706822b0b8a23e4621830703c23234703826909062dd4628801b09ae2ccc0ba89750d2e263a599cb330d2e2cfa646c9f712be2d445938b9714ba2db45d6806f803a01bc02080a3089a33925edc5bf0b6e086c6ed4a1d943a27060d781be927724ec56989c1125d24ee5ed89c102e224ea5edc95f02e62c9a50ece4111f210d44c889c182ee05d454d499195a627dc0ca8b508e1f009c2df85b70b3a0a6c70e84670af6078404b86fd11f2323429b8489138226440ce8aa50e1e28724c8c1e117b61c3c4c849c1834627026e8c5bf0b6e08746e84e45833a06945514e4184be15ec2df85b711f2060c29b85070b3a06fc14d821d0416087c0d78a2d191a1bf672086fc991b0784722819d03462a7c50e8c8d156139160f089c1132226fc64689ac938305cc4e04cb3920a068c4954c1b99662ab40ce89ba945b15ec0f08a2c966f2cdc60d8982945b10d47238e45145a2afc5858c8d8146136c6464e47939e05cc4de4e4582e6065458a4e4393162cec0b98b069c8306740d189189c5f2d9c50b8195160d060e47c85c51c5e060c6ec4e2f9c22082c7174c099812385a703ce111c0d38fe6f387129c7b30543934c8d8d1a323427b4e3b93fe2b7c0ca8b589c7317342df85cb0b8a3122549c04100862a4a71bc0a518e938d60118d989c6708ec12182389c6311c40b64c2188e23082408c0230d2d000600088109c0f096c33b470f85b2192c306805f000e31d2382c50709191ba62ad8e07077d039e38887050dd2039c3874e2f84ba09ca716ccb1180138ae4ad8acf02e62c8a243c507090d38a626181be966b142c28184b29303260457f817316692c8659089359c5224d44934e2982ea05dc54a4b2196422b2c0b989589c4f09cc1058dc0926b) (ReplayFast.packedGroup 6 0x36ba6bfc63119492afe293855c953f2a7c0ce8abe99cb067458543bd8bde186c1ae812117d20ef41dc8302819f033c1a340ef87f203bc672405580aa35fa736c48308fa110a735cccf022933960a18114879f024c00c413d8cda169418040e381c604f41e7446f88de3392734c33b0115399e191848a97fb21540148bfc962b2c540ca89ce9ccb39941a74db98cbe09ca32bc02905a918be0958db88ac70a842b14405855618ba1f6c3ed0809173622486568b9717342e541618bb605820e9c0f103a531ce1358c7282bb024c0ae4849881621220e6c0d3039937861dc8de09ccb0d541fc83468117022c30d4e6382ea2a5a485c65f0781229645282b6895f12bc4854e619a120d5272fc65f078539761f983469c4b0ca41a74e15938a26bc0b988fa9c1704bc0dc4c8d991a27f22b1c5d50ac537ce25e81b89bdb315c62441d383a60a6232ec3970c4d13e626d865d09f112c60a0836b0962242a5e3c1ab037d25de37b84ab0df1161e2ec8587059125be5e3858992de162418a830b12ed2f062b88575144925be2c4896f061e25c22c4c31306360c645e043f187e216226f2cd75058d242e2f1890a9baf180c0894dc7958e2b241ac8aca8dfb113416c46818bca1a0221ac6fd08693716294825a8d031a047054dc184d2106a202c67d0c621012317c5d90591038631780e09b7304b42e74db183462b7a697c52904ad195e184835910aa195c3ac4d2d8b7a16cc2ae4d178bce38522d3c30d1411101620385a7080933a6125816e8ac712ac2b14cc9896e0d72639c1cb101d302e294825708da035a577cdb104752a0e6c18114949b0044007810901f5281e2e783dd079927e637783b30de923a66f2837691cb072c13a48e3850e15e23bac4730a4e21aa2e9c3650ee911de23b85d291b7051c26648cf8a6637b2461c4e50a2922c65418a2b03e62932456c3d108052246250834e90fb197c05c8bee90e717bc351450589ca0e3227fc4ff0a0a110a431c4730a4e0c1242ac02905b120be29383a4901717ac1fd8424900f022c7284405827a0fb420247db980212223dfc5ef077233ea060cc730181197e2998dc08ba722c457745c385de393a2d8cbad140e27e22bec22504362fda231c47f0a49118603d84a103190f36274838c8763139419cc3d10719058628f83b10a81057625b82fb06c5039621c84410a29000640588e502ba000462181348003239416880e511d200044488d2f100e05760d1885480030004605887c8003000445681a51015000616282c110e6039447482d1000234b42cc83528003039447482c5058221cc4058001024604ac08a859903460ae411588548003233c07288e90b8604ac0ae83e511c6341c46d83cb0001039622482c105860b14605887d10e6233c24a880b0052313403886410c96191c32686170d0a0ce43ac835701ca20bc0b081e103ea081c44888ad03b211046e24161892a02840b0889110c6349446d41618c4a136c05186830812058432f40e581421efc0d18855006e33a444884db0d0611942318461118636843ed80410016029c0728cc909f213ec2e9857d0afe0f342d84cc988ae07840ab4c0b833a202a5b0c40f19912d4e27581de95db13640528d16954b06c40b6467b8a5a096c12e81cf04e90f3e202867b079d29ce2b88dd6940f06745a949dd831201cc6f945cb8b7e172c2db8795183123be710817e91db10fc21d8488916f083c13a48b5814e3892307c9bd03262772041c60f010522c60a5847716ee07c4539489381b619da436c43d0872122242cc5210cda1c12424c2c50be212e42e748338586034c6dc880f8a5209620e6c1cd04a91ffe22a846b063e12322c2caa516c22bb40ca8a06826b04d442487ff034622da09ac13502460b146e381bc88bb153c60540c59126216422b886d116a203c01488b10c96185c5ba8151006e0784419858508ba01fc06248b190da22d4476880e90db224c62188588fbf0204615445d83c2161422e88ef0ea22fca22ec58503c2224c42c822b116203fc0628611081221b46c887de807700ec22e4e39802638e2476cc4d11d921b620784110082010c43648dd865212d2449c8ed0346203a2c2c0a50146224c5fd88dc818f17642558585018d0e0605284d9070105160a2842a8983149c1d040f7858a13042e740f381ee03ca72dc2e1001a0b9a72cc21b0529109e0a384269c07380c1b14e5781f215dc14a40f381e6006272acd7306b9394e1d183a1025e17141b14de1899a149c6f04e03825e0ea25edc4b71bc50fd62f583f51c062f6a2b7c56f0ae6110a728c4b70c35393e04583629c9b00e41704e4b88d60bf2724c46b10d5391e0d5866c8ccf199c3284bf184322fc2722c52b0fe121be019886e9c83199432c4e3d802a032271cc00f00c938be02586ce9c5323e406442f58066019a16ec2dd05e9389e2f884249c4b137c0e34ced858614a42e74a47829a12ac569430180ae0c02512c47f08f2110a23bca25041207cc523430188ee0c02358c05d0d6114be29783a6956f0a146764a25944a07d455b4e1f887a10e42464e0f89d60762274c4ed09d2173a706c52b0b9e13b41d44e09843a032a6f2c6670c89377e27184e10b9d311e1108551188d18a626d80a70cbe18a41bf48a58ada0a62451c8a5114604e2292c5250a46110a2c2c5ad0b0933362618ccd0b49)))) (q (q (ReplayFast.packedGroup 6 0x208413d88a3078220843fa88a10042002c29b854f1cfe206c454889d11361364186869684f7045c062803f108a16e4205840f0b8e0eac30f855d194e22640cf87fa81c7113464940bf826e04cc2dc840b081e049409685c70aba3a2205ec213019500fe05e80e313a600fc05f85c70b721574205840f077e055e2428137024a39da07fc01116e9038e05f803f0016102c207840d0f9a22a407183bf07820c1c29b83291136008c07f88211c46135c26c8387114103fe00582190eda1a5a071c0bf007e04dc09985b90816103c092812d0b8e157430f88a2817f02f405f822f103e20c43ee822b115e049409b812d0226203404f88d701fe1aba05fc117018a102c2078125025a103430f8bcd017a08ac2838d5a817b002c378403f81960874112814f022e03142e085b908160494096840d02263562005c15704f6382441188eb001600fc426840b081e358405e8850807f225c00588eb0816103c01f8d61066a02f630f8485187900fe42388270412232a005c84704f6078408b80c50016328c416400b91d617543eb827b03c2045c0628ca3001623ac28a85d5017a038c1c9884702ae12fc1be833506fe0d64174803f008602fa1bfc117018a0dfc104834910510dfe4238117018a0d24469437d908e22ec1048824866b219441540e387260b8c20782d106160cc43c740bf889e1f22005c27b03c2045c0628ca30ca619cc2ff86550c1a185c4758393017a175442381170816103c20884bf0f8620dc3f180a5003e02fc021831300160dfc1be872f0e36017c1da833509ba0db42ee80e28f87055c0f082090f8605cc3fe881c817b23ac28a884704f6078408b80c510be36ec4298393017a194c2ff837f014a328c40c40bd91d617543e383130a2a214c05e884102ae078474187fd107523ae42b88e7034620322eac5d51165225e6a2827a8bab09ec0f08117018a328c2ea8831108e104441683931b42209a2eac515108e10442ea88971b4222cc1c988cb04122132459c40f0e4521964238864912f211c475820910ad219646c820910a109ee13d88479d1a055c05e855108a605343c5884084f73a3413d885f1166067c40b482382ae1f3e2ad8c6284f709ec05e88871d1a211c1048823015a078466e827b1d1a211c05e888702ae219412187ce90cb055c0f0826c84f73a34102827b109602f4420815712fe311c32085f710ca20ec227800d112d311e2268411169a1f1c6d0884d061621543f548659d1a0814103897f10ca09ec40c8897075600340188e87109a2b9c741497f82ae102c2078e7510ad225e7468205040e206405e8841015a350a13dc205040e206405e8841015a078413d48659d1a145442988e1040a22aa28ac37b0ff21fd441641ed97f6225a0abc26703c2055c45481ed1132081410388450d3e20820f6c26702ae22a474688450412351441041eb802e063a0abc267017a221422984e703c2045c06285150b320a9444c40bd84ce078405e81ef03da07ac432815712fe2082432ce81106d055e2a88c6301961544205840f18bd02f60e181e11a9e02f40658d5e817b353c0f881f50386099c0f081370266049409685c7017a0964454884508b6207c4518c4710ca055c6504c4784ce078434787cd0ff2228462386bb1139311e0f0845b1d0e055e00681568d770c4c5ef40bd9a9e382405e81c3022e311c06243af8d7a1aec1d786c09a9f070c1338117018a353c6a288211c12311e62384be9d0322a40a7885e9a8b045c06281111a89353e13388991046353c740814f108d353e13388991a9e22bc205840f0aa2187a746c1e1019534ee42983931a753a2e205840f0c3d3a2639988a2992707d464946af81321aba64ac0a319293a1e20784111d0d1d4601687510c7d3a1e235830497bf0e4c7418bdf1a093a0674088b303d6225a742c46d09151f5e189830f0fad33de67b83469ac3103c2088e4a818300b4060486991be3a0c46447d98aa235823e7c86902e61f3a3e4c7dd0f921f64741c393180d3a060f98205110d20b6206840f097e30b42ea882c9cff103c20883231c9536ee26c84db1b76214a445c40f081a222c61688cc912b103c2068895185a237a6ddcbfb108132565f9802d0ea1317e30f885692ff2f344224117822e25fa447c187056d045e1f48125025a045c08a4815889a32546dd476d89ae136426d8c5f111d045e08b85b90816103c2e38b6f0eda078410f822d102a39fc2ae861f10ae068c4734e7f87d239f640d8354902b102c20787eb102e205473e881b07820efc4008537060e00bc34b4e7d8b72102c20785c7101a39ee2ae861e900b318c406476d822e2dbc3fa88050ed939e60078017019939de04f81c08edb045c5b78e77081a1db41f4814d06aa214440d841510ad39de205840d0f561fd44024e758ab60f026b3c55b04e9045e1f48125025a045a40fc40b081e153c1e04805900a207c65e888110ba23460ce883e903f23440d1881e900b204c3f58809032e0f2c402481f909e0f2c42945d591c2082442944bf897e20dc40c81f3103d12fe6b3889703e2217a25dc5c50b6e12fc25d83f18a121572157c5d5055e12ac1f84e5984563962284c5090a02110a467c8cf0e3b19b429047098e3a1c242428e738e420ebc38d4e7184022bb2737c0a506fd143e22985510a1d286e0cb8a1a948708245214daf8ad6) (q (ReplayFast.packedGroup 6 0x106e36186d508361b62400c57508850e0e2b783828ffb0f4465445978b2e045a3fdc24119511fe6456834e8fef14c429684428feb127408b47f3830e110a06ec01701b915662a58559022d1fbe27785788fd730743e947e789d208d23f1c951170a0c645c547e180da072237ec99b13f6280c4f18d9318f21bf23eec5e918fa16723ebc47519d11f4e28385e70b391f3e22488e9184d1d3e15582a90e9d1f0e3338376866f2b643e18071066d1f3606e803e84132e3c1048a508cbb19745dd47c98a4a04e23e3c67b04e51f0e56c835915ad1f061008ae48f4f333c01f445988b2230a3d0c129025e02ea3cacc1d0b351e3e2b786dc8f130afc61a82368be70b0415982850be6102a3b6c9f90ee51dae0c181388ec702c406e472f8aa2123413a827308d225d2364c5391a8d16ee2e485bb0ab91b1e2938dca8cd71b1c364465d8412299a2e9c37d03b50d9e32e866b06ce174a335c65d0ed60dbc3b441958cd61cbc506819516c51cbe0cb81a313ad1c6e2698de28dbb12741a343e187c218ba368c6d10f420da436e46d186e21b421f2c56f07c906461478190801715bc00546bd85822f0408b46af8726029426c8c871d050e3e0d08085833e285a03ec08500320e3c079834300f919e6458820903e22e02339c9c902e227c2335c9b515ea0674553465d8ec61d741b5876081eb03d460140d381a602ea20fc29d083d19566c482928ca7050c19a46519c8a150a314cc6d069d185e18e865c8c2702340dc460b83561182303c053009e00fa2ffc36b0d79177626c8e6e8bab1c1463845cf83ea364a20ec41d188a1bf22e3c0950d35015603b803e800b001402a446f800a11ba2e0c0051bd916e60028e0e8a2b001450343cd800a0f3227cc00519c113c60028be689d700144ee44e9800a2d4a07bc00501ed13760028832897f001470c444f800a3832219c0051af510c600284e8885f00146ef4411800a34f2207c00519d910360028d7c881700143ca43b5800a31221bfc0050c0d0df600284ea866b001460b42db800a33c214fc00519bd09ee00284f0847f00146634047800a011a0dbc005036d08be00286788433001462e41ed800a319a0abc005185d04e60028c30826f00145f64133800a3032054c0050151045e00285ce807f001409c400b800a13a46d140098a4a1572002c411007e045c0ab80091b4204cc0028335109a17344278cbd11a100160998411007e36842dc85c7000a1fd400588e711be232442e83930d1e053c11788a70aba23c429c8136838f10bc19b4005800a20d2099c005001204cc0d18834826700240d1800b0266239c08b8009034600a422882db0c8217dc44087f5082200fc6d088691c5e21c2099c411007e36840ab811706120c54462400b807e102c207832f077d00260028157022e00fc00581330b8e10443f387f5101200243f5814f0d1e36843fd8bcd0432200c40b82590fee0c2422686ab0fde08fc31484f9072614dc40240099026045c168819706fa1fca002c00b022e00b4002829f05aa192c30b8d24800b104401f8da1053e045c01681570016071c22482d70c8219341bf80050ff223044668359092a0cdc0048c74800b0dfc08b802d053e071c16b864104f6234c470800503d90dfe0e3827b06660dfc441819d102d0dfe65e81c70ff221ec0ce8808838f09ec1da88f0800b028c0ab827b082200fc6d088cb06b20a7c00585f70c4a19346a0800510ea0dfc0e343b58ff2237a002c433086200121bfc23d0d5509ee1bf827b076a225213dc40f081a09ec1bf83b50f11001619b800505d50df665e834e84f7068c0ce83b506fa0dfc13d437d822e113414f802d05b2191c342803f00160df427d427b882200fc6d08157022e160413d844f197a222c2e68d911099113e01f883f10ee084c34743b5822e0a7c071437f822e113414f800b1c6d0df66c88dba866b364401f429f822e00b40ab803f0016103c2068411060e0c2418a867f118a207c4658bf3192a192c4448617185a34944604157853e235c0ab829f118e235a14fc29f11660e4c46a829f022e0c2c3fc87f517f6236444680e310550a7e01f84111b4222fa09bc40f0f4d045e08b8137069d055e197803e826f200445c8cbd033a21e2092c43f0876122a08bcd09007d02fe6a083590cd6194201fc0bf0f8202fc01f81a30fc102fe01f8177017d0316396829f0e0d00fe01f87c7018a215c05f825f081e0df40ba8d3b0e45031601f87c7022e031409b81250822318c0ab83351aaa0d2442687eb013e213c62c8850866b14dc005884b1cfe153c426885f061a36ec711415798c614dc01f87c70016206473f854f1036213442f884b1b760c34408412d813230aa05fc0bf0f9e04b401f88ea825b04b4205840f0c3e0cd40ab870a866b0c1c6b087d70fa50ba6198846b091104b609681571d1509ee4558bfb110d04b6385830706260c6c6b088be817f04dc0998125025a1f3405f8307118e228c1898d61113902fe0928133026e103c096827b118e228c05f87f90e1a22846b08d3e84f709ec3e6803f108a008400581370266049409682e911360cd430586130652228c1be8d2511410df62dc840b081e171c3fc8e7a866b00840b98d510086017c44f80990ff50ba600584511c6e22843fc8bfb1152038c442427b807e21143e681370266102c2078125025a) (ReplayFast.packedGroup 6 0x1bc230880700fe11fc23c8485110a384460f808719fe36d4256866718aa1bec5fc8709111a371a333c40f093e229a256c4ad0c96199c5e8831b12f9199e18788348c9722545d044ad895a19140d1864b14160c6c480464b861e0c4465946459c020c6c1878922895b225c2568313124e068c48144ad95e2068c504408788fe11e42a384f10fe2127c0c5407f88f2121442782fd0a4e1af2037c4d50376131c33380871886032c6c8845716ea07847088603001a006c01b8cab0c9608f42568e09041a08941488d9d04ba33f42de848d0b3a0c1c14e86fd00fe2d6c4b58bb3165a29b45b9806f177d01fe406819d147e2c445aa8b4316ba010422480a3083a01fc5fe44ad96ea00dc00d8d910c06384422b80cb1886096c12a85bd0a621fdc10d82130396167424684931b3a0c1c256829d171a25ac0ba8b2c853b0aa414e44ad8ea6214c25689fb03362752256c44905ae191434584ad055627b44068175138d214e0ce81a516222d5449f8041089204b23a9c753034a066c4ec480d927e067447e475393fa06745ab464b8376021c5ba800d195600dc00d8d911886199c04b867704e60f14374863f062e183231fcb9713de06745a5460d878a183452e8b270c7e0104614460d85ae192c306880d033a1d4c4e2480d961e1d4e020805e878b24f44af819d11f50de639988370919021e43f880d1136307c26a84d30376021c23d848106460ca46c783c506f232ac1258013022e1cfe2b786dd069d0de61e28667113610d44068087065216140118323090211ec183887f1382135426984c7012e1cfc20983790cca190c16b8c271b1a113455789bd161606643ec84868e7f307c1e0853302fe197c4298dc8878b199c44d880d010e120423d887f0c06307c26a84d303761c3c65588a70c0e051c26a84d31c4a1274451408790fe2034333889b086a180c70889c10376021c3ff846b0cda161418b83c50a661c1432f88190e7e09d21e2c3c5163a0bf2043ce1f10fe2034333889b086a180c70889c10376131c0ca8311010e115440d848d096a1fdc67e825b103209d42438d9d1be1021e4e08435032a025c2c283c70826051c04f80871956008c18883790cc619942fb864305ae1d4c42d487f8cce221a42dcc0710fe2a6a406c6671136221c4e0843518120c6c67f8603183e384426a84d30376203423d848110b61ffc454487f82e62c5242dcc09066219b433d844310a614cc30f4853822e20f624e834e901b30243998853101a14cc13a866d1032097439fc1cb090e083c39f415b82b620f443f885a907b06740d1883c9137226c1978e1f1a52199c44382c3037632bc26a84d3078e340465d83f3078614cc382865f022e09d40e585789137199c4438cff1812226c19388a98a42187a453c2c308861fdc1be80d6913732c460448878cee09cc42846678376199c230887198860d3a333c8870cce06ec23088711c4a226a451c1170a660f0244fc4db1605226e0dd84610cce221c438848108f63844161823d09aa134c67f889b04ea227c451867b0886127c08b82470c3e390c0f08cb3114e2bec4dd8abd152e01c40d2801d00822b7c3ec821f161228ac0518cd11b25229e0d181731399228e240847b09aa134c367824b00261fc40c448a182e6272244fc2c30a66233c24f8116913733fc0dd84610cce221c4388307098e025c42c834f0ffe187c5fc8897113622764c58177160d226e659817715f626ec579889986b21d647208376810b2ef40428b06912f2bfc5e981a3142122564c18177160121c670884611c3e062c0c680130d9e387c44a8275039621c412e489584b621c63fb8455069d199e4438871060e06ec62a8461098e025c33b827310ee0d3c3ff888d1b8e2a3456383770cce3462446c88b127605cc0d189c490f721ec4d781a51585222e47d8889923a068c4af48878376221623088839a120d3a440c19f13ed21ee0d081a313d921e60d18b9690ef2b2c4f8887583462e82438c1bb08c2387c64788711c22027c0a3867704e60d3c22a848d078e20dc3998bf890e306ec70f8da890d301dc00c44eb831203742754865858209f409b8157046d217e29980db04b6083432f485d90ba06940cc8b5090bb2e3442bc19d1691214e60488590e6521464c88851033a2802428c9af032e274212cc213043a096229ac4690a691d0600982e6853b0a7415587408e7f367439f484f8316062421e8de8909b17a42ce477b85560a743bd484b885e0df411c484789de08ca422c7f704b121061aa83f3195120fe3fb825c8947128c2214833857e20cc15e45758aea15c473645db88f21af409c82bc8a83176c2a04451889a114470e8b0a90030a642b888009077072c15e400b8016045a2dbc5c50b6e157241bc46b0a5d1fc61608117026704cc3f845c98b9204c41d348358622262a1edc28707b62932419c20b053120c652c8b9d17462e4c353cbf30d4e1772416c5771b5520ae06d803e90530d3c1aa83410805037600980dc904f10c41c5482585320af22cbc33f0c35001600283028b2316442cb48238fee045a410c5bd0502096240fc04f02dd207656a8ab303ea288240cc25b04ba082c13a48178bce103a409c4b9058a17b42928116901b0eac6ff4809843205ba402c11704321fdc0b748038496045a3f8c571088519e65b087f08b5322c433c85a91611))) (q (ReplayFast.packedGroup 6 0xfa473c36d1ce522b609388ac91cb043c084803e91c3163c20548af8a52209221bc43719351fd60168c9c816302c4457432597de0c940bf45a984fe042415d447788ee16a224cc499093a055c436477189fe100a3b7c4990fe91c7e36e8d85081d0d9671f8de70e3e0d9439b476784ce1bba35fc7670ede0dac3b846b7881e20222ffc6bf0bfe1ada39ec35f06ba0904090812f0e79237e2928d168b3f179c2cf45c98b9219e2411c2c310452366524861e91af14a467c48cd887a10e42454731919a1cc246ac8ed1a1d14c629885330fee0cf4182483b847620ec11b48a9893e2adc454818e91a7236c3fcc7f906a92346230834e8ffb0d3c3fe8354919f22e41aa46d59a721b52091c123022523361b58e72919735cc1b148c983960a542de870c9033047c40c48c797de388438e48c58022319245bce390062019465c88b71b4922b608f81128d7b17b435e412d862e04b2453c327114d1076016841c899f178c26744ef8ae222b20ecc4ef03b1143e108850e91870c9c72448c1842609f421d84391bfa063a10cc1590431031e15580c68407080c1028a5e917f1fe42798829088522ee5eb8b7f01c62a0245cce5d069d176e2ed834e916709a439048b188620e923e4c7c909fe16ea457c0b5007d22b60e8829287e311e42f6846307e122ae13086fe90d721ac5c9830b17311e0e675878291530a2c11c44a38966128a426cc571099229e65787051c9119e633c8116914b315c0ab45a18bd2168201bc03717e1228e25c847088ef289c1858476913708dc15981de83b30a040ec48978c0e05b244ac4810885194e15f865305710cd615f82b91b16091419a488d885e33523d3c1430136018403187a6910f349c6554843908605dc0ba8a8e9087247c0b889328f97100415b47c5914a0afa050c0a10f9605d40b887c48f9702843e5817310852216548895281eb333c07a487f806238a2435c315061e2e4242dc17702e224da10cc0a10431214e2f684d30a921af238ec71d0cbd213e03c80188e2b09a438a4835828e027a416cb8b159e067c4fa465799a60f02041c0290106195a412c2c30a2e006401f80b504b9208671d882113b6064c4dd48218332067c55640f180f203c400c47cd808e1f320eac0db17ee110c5e781d505711dd615f82bd10421dd2406c42f0a191dce13382690ee503c666780f10579201e29286bc8fd725b44b1890f1b3625223f2c4ff0b391f3e5a48ac3032e2e3222dc45b0a1205423e1c3170f9d1e7e21b843d0fca054a3bdc2bd057e1dd60e582988e1b096c472825c8e131c2448c819b123d1c260cb81a1127d183e1098824890f121c3078199033e2aba345ca131602067c5dc438f93760e3c4ff40f581ea0af2333c9b7034227f2322c9d1033627b2306c437087e14322edc34707b20d522c3c01f1ce112b63228af115fe0c4c493418b96d2062a0ddc51704e5062e28b853482b735041ac87c281cf0afc15e820b105901fe0cd8ac280eb2d440c98b8c80df06ec26984d500de11e423f815b1c22307c03a80cb16ea00340078011006e32ac073807f0a9e151c2ad84f10fe2096c3c784e91ad6176c11a407f80fe01d46218b75001a006c01b80cb037632ac03784850b0e056c3018c1f1c2211fc23c84d3012e33fc0c58e0902ae1fac6ce856f081b100c1aa418b9b8a1bec306863e81cf21c403ac06f090a161c03f847f08f2135426981bb01ce12b4073868b00de056c60f807f08fe11e4269807481cf01bc242858702b6180c60f8e1100fe06ec07385470ab6062c428840d0df632ac6e240e780de121423f815b0b0e307c23c84d509a606ec67f86670a92055c3f8856f19de039a333c68b0cce01bc0ad8e111b6a01fc6048cff032a10d44e084850b0e11fc23c84d509a606ec42886fb0e121c34294840f01ae0d640bb83930ade30b457c468b80de12142c3815b183e01fc6b5818b0a52152437d88508ccf01bc242815b0c06307c708807f08f20b9c17e840d0a4e062a03ac54902ae062c3c7814300ea027a256c4ad10a1161e0ad8c1f1c2201bc23f847909aa134c0dd85871886032c5ba800d001e004401b8cab0cce153c2a3855b09e21fc412d84e9046a176c6b5873e8ccf11fc23c848509aa134c4b782e70606201c293882f022e1fc42e084ed07ba12742bc458782b601fc03781bb138210d4188831b032a3024336855b0e1d062e23f847909aa134c3f885c10bb60a74243415b9a1201bc333868b1b42201c0c5807f037611fc30085850ab6097c242847909a613543ba87f1009a21ac29b8067003600c40ad81570b82157c24e877b144a233c1aa84d704da0fa439681e10d2e161a345c06f090a062c23f860100fe11e426a84d31b1e342433385490fe20d3c6d3878f081e045c136815b043e121c3f5877a8ccf34240378485031601fc23f8601037611e426a84d310a20d3c256c6fb081e1274453418b80fe01bc23f8601138206ec657809b013a1354269818b095a156c60483151a121612256c48508f221ac3ba847f0e0a12b42a7879f073a1fc46d388f91a12056c08b803f09d215bc07d823706aa04243ad8486895b1dd4604855d062a344c2c2418b80fe01bc23f86011382065468480878612161203fc1bb08c221c40dd84d309aa01bc230847f08f201fc2a487f10316127c08b8883183d01fe0dd84d309aa) (q (ReplayFast.packedGroup 6 0x34b46ed814d15aa24745688ad30afe1c5c165c31b15950a0e05a82ce840b398c49540b59a5a376c05a81bd0112078e7088652816b02d40f182051c5a0542102c1e3016a08143b6882c840b078c05a8cb10409078e3b980b58596032c19580b50506076e358875e816b032c69685bb0b6e078c0e081bd0bda11fc409840f06fa16e40ed8187016a0a5a195c2cb059f0b3c2f681c0859f16dc696840f11550b2e03782cb091d08261048ac285970b2c696859f0196021414382830eca0c6c33342cb80de34b42cf80cb090e0b2c5e3897712750b2e065806f06aa1154245846d054a210a102cacf171608145d541dd81620772143c9ed1586068c5c64283923a25440cf88fa809b3644026427998260b3c2ef87bc84932d5c5dc819d13f9013602681ed858a06f647581bc80db314c2d2404d9a120134036806900de123a0dfc0db02fe00fc1c683d507be0d32026c551009903c61aa834f07ae1b72026c06d00d20b2c03688f903da09b4034806f037e026c6d380f10506013413c88170ace15a42b5856d071a07740c78c3f03720c0c124855b105d0a0e12085e71b5e1c7c1a740f180da23e40f68cdd04da01a403781bf013a026c6d380f104f20a0c1dd8355069e314c25082870b56100c0768d9c850f19fc2ed882a850709b40dc82490ca6121a078ccdd04820a0c1aa834f0ffa32a40bf83f9077e03c2141c4870ca623c419a427993be36020f6c06d00d201bc0df809d013623e46d3826b065609e446d85ef0772152c38187cd0f06042415e8287050607b419d834e84f30cac1c7806d00d2060c03781bf0136369c1dd826b04f10eee55b8156871f0cac1c7806d00d201bc0df8da70776039c206438f843e09ac036806900de06fc04e809b19ae105c2888ccd1b4e365c679838e882f01b4034806f037e369c120838f07772adc0d78156871f01a404d8da71246399219dc1b901ce292a195c06d00d2027447c8da7065608e414f887f020e0d52195c06d00d201bc0df8da7041e22a424342cb8ab6236a164c46f060503c646d835511a6100c5f783d906761c2c01f867f0de2091423b406d9a120c9c03680f100de06f42a882c909721354217832505950216042868b071d0c964058d0e859709cc164852108f6120430f862918110b260378bea82cf39943fc40f180da070407881671a1209cc5e3806300c2027404d886d08a61fdc412807b069d0b1e420834e82cf070404d806d037e059c2e581b882cf01b40788273037e059c60c40f18aa201b603680f104e90a661028a7c8107197456d406d810603c4139806d064e2fac290408380da020c0de41d38e0e1244392408d8f6e1d3465287ae8107020c26984d5090211ec197832d01e209cc036808d17d2109408f812103a619ec31481b8811b0cb41aa8083064e090426984d5090211ec197832d01e209cc0368e3903a609fc14c88b7011a14b4314429987d2097c14c83b50a32091c126823905360b1c30f82b50dc60b2c69c8738858f0af447281ad0c3e302214cc48108f61cfa13fc1cb0fe216f43fb81871bd637ca0e9c24b036209246418e330fe2164447282bc811b231471c80311906083c28b808d0db506160468df281e31214041c1c100db01bc04d809d00c2018c434878100da09d41368b1f030a0c9c04180f1065a1f2c1aa418580f62f1c45740f184be03c2041c27f010503c604d809d00c613e4199829b00c201bc15d87a71cd60fe428b83e90e52251431d863101e21fa43be836b182903c63bf84910f55020e2ba829903a6213a036c78100c6018404e809b00da09cc04180db064a00fc16d884e810701bc0df806d04e621a4105806300c2027404d808306560d54078818519760f02078c3fd0781020e434878100da01bc0df808300c6018404d80f10566060c62981b90fae164473040f180de06fc139820b013a026c0c282b118a63022041c20b075601bc0df827300c6018404e809b0e620614405861e80db21a410f81e10f020a6c0318061013a026c0378097064e0c1c12f8537163e06fc12080f10776149c2608db50a860b6c093806d00f61e1c3c280fd056239ac1f483d115060d2426b8c091382161402d80830e4e106420b82c9058e18dc30e817b102a286a3c3c5270306179c6ee81168f0b0af42ba883281e301bc0df824104d6087c0318061013a026c07882b10f4e39ac1fc8c5301ba1e123c1c1830b2103c603781bf04d62c7c0318061013a026c07882b30306314c13cc6ab037103c6120826b041603c415e803f0f9a037416d878304f232a43c2c923068d1e0e1a4848308fa15242ba88be8efb1df424887988f030cb41a7473187560bfc30f418592320af407a8185037600fa2b1c4130e610b2616486330c6a18b434387810f0e158c3c28cb50f71158e25585630f051e1e3c38cb50f751e0631a86870c6618b447487ad196a1e02474c36b0efa158c3ce48a9835e22a40ab486980c6018404e809b090e23a413a826d0a5221a449b803f1266145a49bc12704ba06ac6028cac91d3121c0318061013a026c4748019126701ec441468b834a36c2333c68b0cce068c0d28ada913f227c55d44879356121a2cec5e71bba1672491c43d18c237ca48cc2bd01ea0a6401f88f18b7e09240dc48eb80de06fa13fc24504fe00fa474c0a9016208e2237cc4108dd21a612280b110d2) (ReplayFast.packedGroup 6 0x3062db845500fe2f1c11b803905c200e403f847d063e0d3407b80c106920d72063c07f018e08ac69685b705d20b2e6448529102e09641a681270ef5031e18280a103da01fc387846d018e085c2a2854d0a0e142416581170ede0d342b98dce818f161421a831902ee14dc0f0817b169a191c0638685042a10b42bd834d107622aa182c72700fe310c22a870f08da122c18f89c10e520dac1b98719082e1ae2174c1bd038202240dc42cb88ce171438781b301ae3152014c1e1178e24ec14482cb11ea2484498891b00523662165c17515222a2c71a8a9c851305c40bb88f6818f05ec2c2881109b62a7c063417b937e339455840f7926a105407b892d02e224e207bc17702ea2a62068c02300bd031e4df89b31c6a26b2060c30517fe24d2053c19b03422a82050c0d10e4e01fc053845301822dd410d800f045a028443688ed0912063c234846b1cae2362050c50709ea1cb40508728814f0344053807f0476310c1d9822d16ea003c22b814b046a1c9c165848f119a122c69684d70a4a063c0c680f7051217440e08d9d0dc6304431b861d02f60c6438980c70e2d0b2e06880a700fe08ec22b8c4305960ba21d9c9ef170a06945cb42cb80fe034426b82cb0e4d0346053872700fe07840608c4316ea115c1158213001e006c1d980d110da11dc24440d18e4e0304621807f03c2029c115821316ea006c1d9800d08ae034416543b38c7e16c416e83d50766038c52e8a3d033a26621eac4db089a343434b8699063219244af8c4d11f50b765b68b41033a2782165c34d07a90306053807f03c221445e3893b1c2a068c48e8a21151a0104165888508920c643ef80c0859738540d1891d014e009c39381ed00fe1154165848f10da23b43ff8c911642232c2b1809905ba38442ff42cb89c6141c28082cb1cda13de24d849f026d138e29b8a2103c208dc5778ad5088e2bb456685d510c10f5639687290bca1b8c063422d90ba19144fb40a79a360a1c03f822d1a36029c3938851178e24ec70a81a3123a2b54546844700820f54442812d16410f5643684550ffe00e430f83d50ca204446a540a79a36029c143407580ea2b4a143c87b050e220456944d78fa616f468b40ab89561c4a053cd1b014e01fc1168d2d042a14dc0f08851178e24ec70a8d2f0346247456a8ab3003a136c165830701561a5c44242cb85961c4c2558716814f01fc11682150a6e15ec1598d170a46149c62d81e110a22f1c629893b1c2a068c48e8ad515662b245668a8d003a10b403880a700821a92068c07f0566345c46f81c118a6148c46680d110c60cc2265c60f037a04a40dc43e7807236ca055c0390e4e214425e83d5069a100c1a48d31019202ac1f344bd835631521eacb21082a0f5456844bb9886124622b82e888ef17cc0c7447583560362237c1ab10a10c166a580c9002a235c0b74057838206f40688089066206e402b8304885b13f421684f688b3257c5d68b4d172d031e15580c6883318e434484ca882f12ec727440d973e11ec26383570dae1f0c0b68b95063e090205ac36d0e4101fe03f8773016a032c20c840d0de2053420b891c881b1034565441980de1ae220bc099135d02d63788729016a01fc3b940b58196053420b80b5083206f43938acb1bde37446e9441980fe1caa20bcc0102a22b3a1a6c1c1059f06f40448dbc854b06bc6fa40c7982218e434486350d0e12ac2658a2d082a338a03fc07f059e031c130c26704c21bb2063c52900fe032c05a82cf040a11f42428483000207045e38c7b018e04e409b8575113a0ae43848177155a066c56f40c78b6e34b440b8205037a2f1c0d880c71041081642d820481a335cc04540c79b16093c329407f8de2099c03f86f08143304431a86870556031c20a858a80ff02d4242814d01a2336405080b508fa120c66c81bd03c616fc0d784bd18a22a8427f84e715a6362c03f41e38a9a15141a640d1838205340658ad5016a11f424185bb0b6e34b40de8089082e327c56881e30272205c29382a517b22b0c31b8ca30c5628840fa86ff01a21c8a0f1c1e31442328c1528ac283c7081c0f18ac2882f05342db8d2d0e6e0a944a28ac30c6e18740bc81590372291c39d87c91bb610044474335811206f205ac0b50ee60cd405ac6f104ce02d21ddc33b0c4d02d605a82ce871f01bc36240b58e1602d41f4838f1a5a16dc2dd80cb0596053437a83bb0a4e045c2f686f706de30521c7c38f0e1510360a686f086772fbc28883a1074611d45f140b5867602d46948cd487ab25740b98b2486770cec385432b86562b421e5c1a31c290cee05a833b071f33645fc8cd90de20534165434d827210bc69a433b816a0cec66c838f06990cee3b3833b0de10e3e1c784e318ae34d21ddc3ad0de50e3e2a280a107690cee05a85450a9a114c66c80a1029a0cec23c838f026e10bc09c856f144a1dbc57583d508b22c8418d83bb125a249449483cb0e690f5609e84ac87770c6c6fc438f88a612cc5ed84e51ad212b21a6c38f069a216a1c7c92b02ea2a5c1a6c4531d090cee229848b08d612b2141c4e3076902d605a8283066b32c419a40d990b205a4336816b01b214ba19acc0102a212d4715432b9596105438842cb85962472141c773016b0a0c05a82cf81962fe205ac283019634b46ed80b5059e1bbc358896112ba257c2bf86f8859f))))) (q (q (q (ReplayFast.packedGroup 6 0x116422382d3158a068c4f74145885639da06cc301076503260648001037a022441a40c9800203240a281c08193032400083fb0505032600080d91a3607040de85f117d2047408f806b1a96121c14381ab0cee0734464825b0cf603240c78469007210e431442839c4e070206cc1c101b2032c3b9828681b300042f884d303da0a0c11d8b75002208ec62181e1000210940f683f3079a1d3c4e987e301b10a0e229850d11da1384141434d947e266c0ce8a6c8657035424342f7888614d43b7405985ee0162165c3f10bda11fc23c846303c61572060c0c1050d0016235800484cb2aac4dc819d160908ae4428e1503462a341a6891c840b09040de418586c6024c655407f834627c2000c00118860612014c40b0885000603f820501aa0de4000802918120f2c1158d2d0b6e0b2a102c3790a6e0004014807f081a0cac1028b751a36115c115821300360f54183848b08d609945e243d587aa099620b817512e6244c4c682651299105e5988a37167a2c5c132c44904c9081603f802900020de429b8205081b07844ad8ba9172a112420689f517f206946138b8b0c8e08ac1098685175634345b5440d98020c1c186848b08d62e6a1d9c70505fa2f0c239825a86f3000424784bb03090cae1958379034a262c0ba8b3a86f325a40ba8b2a865724140ba89cc860b130c16a4001860a17b4014800100fe121423f83f109a60dcc1958c431812021427b849f1c9a103c43282371aba13a21b9c0d518120f2c644822b1a5a103a195c30500fe00a4195837907e2110423f84790c510c160c28c43005200045ba8457001e0dcc06a8c89096a0ecc1e58331060a0a6c645840d16ca0d541f48c6e881b2e7c4fa8ba9013210321b9c029030a310c22b8373091a11ac4b7871506550dce014818518860cac1b9837986f205d41d943d591762f2a1e5c3cb07aa2d9c0cc8bbc87ab06940ce8b588797276c50b819b13fd0ece4c58905033a250a1bccb13167606744e6437380fe00a40c28c43065611ec22b84d309aa06f433b827f1b290cae4ad8b23173e27d45d48b950082112409641858052061406a8c0885ab02540dc4185805208145fc40b5998a110a014c0b516ea003c6218185005207b416a8c890c3e0c1622b84b50a66373407883b485ab061430f802909a613540f680b516ea006c008800f1886061403f83910e0a0c14658833105de19dc16a80f116c10b5665883070c7e08b416a821306aa0d3c32082dd067219a468289f3174a06745a7430589a613545ba800f08ae310c1828629088214ac3f8818e860b13540f68b75001e310c235840b0f3e090407840d987662e345c48a51089238da05ac185016a187a06ac1ab037902d601484d5016a07b4269842f08a6061406a847b088620341b98417045d035601480b508a606142638e1f07aa12d42468379164224ec7228b33079611ac06a831b0656077c1d883a0816b00a4182818507aa187c22d806f086a2704387817701b205ec6e8853917c202d45b243d5830a1ccc1ea845b88ea10b63828676882f14cc33b43d5886a270418d8714875f120423d8443075e31f42b882bc875f134c26a88230ced0c1601484d309aa07b40c2806f10a221dc658861f090211ec1b983050cf2110c3f884ed18a60e8418f834e86e732c423d8481060e187c42881ed098e1104250849f076a14cc25e81df063e18a21a6c04102590c164288e450fee0ebc25e8e1512760264159c1a31239077e70a8b211276068c48e8ac9158e026444c4185805201fc1f881850a8a077c62182898bda086e0f6876f069d077e014807f030a0fc424281ed09ee10d44e0831b0e15061601485ed0b6e34b420788ab0309070e28884bd032a270418786fa830b00a403f81ed030a070c11583f109ee08b20e1cc430bda1574242847916ea149c006830310d61c2a0c2c02900fe06140f683f109ee21420c2c287005212142f6855d0a4e148c2db8d2d081e01fc1f8847f08f216ec144821b046e0acc03f802905121cb4590823703860a6c03781bd030a10141818633048218b418282b10bc2077c3658011181e0b844358778860b0af45778850856717b42078479030a202210dc48508fe11e410d428980de0ad41598149043608dc44d80150162328438781ad09d5086e4288c6d03a339341a74185801a00540c282b103bd061615e80f7037a061c0c240f782d6061c42840c7801a38f2050c1df0e0a187a014c0a10052274a055c6cf0356340a02bcdc503bd00a60508029018e01fc02b80f7043602aa07bc02900ae16dc17480a1018e346c03f823516ea003c22b8c4301ee11f41a78c6d03a2314a07bc8cd031e072c4554057814200a40638b75001a115c621807f03da11b464486cf1956122c0d980f70a02116c2be8137093a015a07bc0a10052031c22b846d1a363224621807f09ae08d40e78443069a20a2063c487178e030649d88430512069447a8175135100a6014807f0426031c0508bc7015734bc4554007800e1d42014c0c701421c9c0f6807f178e24ec14480c10052141c28084f70a1239b4235872d15ce02aa014c7270142031c03f8bc712760a2406085371b5a00a413e8d94818307b403f80c10a9a140407b81370816126c28440f788aa127c55b8e6d17e9030622a80c104fa03dc4668bf5031d03de13e8c53178e0c7c49a873d17fd) (ReplayFast.packedGroup 6 0x12f404e809b015200c41028d09069e124c2708da70bb60a7a270c0311a120d3c5ba80610032135e03d848689970cec66183a0897b00c404e809b015234246918354892701bc466834500c20062070c0e10599021e4e08087032911de26087cc86cb01bc1b2447580d20232239c117048e16e2231c4010231023e094808e88b72624172890688b3092c0b5435398a60d4a0c6c49f031911462bf8792889f050c6eb444b96062f540d18a1482730df409c8116888b153c0c8c8ed19a901de03b862f093e0642036c06d053110e64778bf6885b1144225441799ea378a209c1a5123d0f8e0d98802866b2f7419a40d19a1625ba011c02307c60342206c19518120c2c2c243df8c4e06e41828dfa816f02dc03c83df19ed0fc60ab848e866b13bc221409f866a027a02fce1300bd023e09780bb011d08ae3f8822a87ab13543b743cf8ea6386a0ebc1d70ba50ece17289868613391418485c885e712e471842f184e6000214ac1b90f42184a104c2f11195081e18e8e5a83f711fc0fd42038bb230e20dac49b036907f6229872e83f717b440341f98bce1f920ccc2f3052904361528116812b130c04a810c832706640c98c8c836b06d46474193833e064c4ec4199936e2aa40cc8ada81af10fc29680d683ef07f40fb81f90f82288a0fcc1fb03f228ba0fec20904062b541038a2083ef07f40fb81ff14dd0ebe6128c8b03710c2627683a08583091c1408116852b023c1b141d78582075a12ec019011e165a09ac13504ba0c2418b87d084bb04d445e87d483bb15d414a40cd9cf2033428b80ad04b904360ee862f007d023e04783ce820f0434083803e8737397c139428d8a22308c41141dd807e0a340ee43859362026456d43798862316a1bac27306e72fbc30f42938cc23884149829109da36da17cc90b04e50a661208511060904065708a23020226c2041c08305322c0c1038a2885ef09a437241eb893e0a2c0f584e885b3151c15e82d589a61af2165c8e108b90a5e0168023121d096e235845c80ab01cc02a40b5847e02d2115c0ad0865077e00988ce8003077c046854703da0ed426986bd037a00041a78c53093a0b5416541df93a60a5c22b815300220234000835507e617c426981ed037a0f340ef8e1f0786096c16541df88ae17c435084d303da054c1aa81bd001e023421180cb069e334c23d832304820b1c45c80f10456132c13f829d03bd0a5e0008355011a108c1a784d303da06f414b8e1f07860b2c16a8241012a0be4629839d073600fc147884885970d5416388b90c1206e214bc1bd06460904142c2c710a10a0e1cc851484b7391470182f9076e123212ac8d110a108ae2f8843d0882387c6e182f6828b1e34366836d0f2d04e6145814480030004046854709a617b40f68117037a04e46978dc506fa049c08f812f144a127c13d4139800211fc23c84d3011a151c0f681390d7a08ac13080cb05720a1a115c001011a17b4269854f0a8e1af40f68117045606f412a8b75001e2adc16a80f084ab151c23f84d308f207b409c86bd0bda153c08b822b057a06f426985470d7a153c24285ed06aa0d3c0888c530ede0efc11b82d5144a0e14274422b81822dd468d80110fcd030642380c0839b23446044001839a0f1c0004181869e06042ed829683bf2e3442b89ec839b0734046842d078107360f6808d0646120423d84d509a60c1c0e68b7502a2346c008801b03c20f040de85c704aa358c109822b037204bc2278443092616c431f82dd089a136c16c86410c8e1894341868503be15ec27d41df86aa0d3c414833901fa077c20e815f146108ae26a84d3045509560f6848108f61354269822d0457029c1a741df8b9e22d452d41cd811a0c8c240847b060e06f42e3808d078207b442884d509a6131c0ef80a7894201ec3c7867880eb01d405387ce838734bc13041a7906e110c72288b0830f10c41c3417d885e343a07bc2690d8103061198d21047502360c38c4302fa000404685ef11b6133443981bd023e048407b8487035603020c3c001011a236c0e084d3030e032c5ba800d0399061e046800111b61334090811f10e6069c0be85ef01ef202c0e0847909a606f415f82bd07e231cc0c38df306e6070c07b41a7811a069c065800116ea00340be84570e3607360de81ed0bde236c266834f038204841f8849d09421adc6f941a783da023400088db0382134c243834f09420b2a0bec08d090a000458f81c0828b127c2bc40c98432225a046c001037a02340e0814701120512046c001037a07b406485f109a62fa4090808d02fa2dd422b800f096a12340dc8ab7081505f604680010be22fa408f811d0d4606f40f680c910160afc15e817d10a21dd433b417d9a52202c7138d0f07e617c45f4811f035609f4577828504aa31a41da840b0cee14d41d1848d10ee1ffc222822b1275023623d8481000217c45f4811d0d46134c03781bd01920a6c40582bf057a1fc42de808d0296183c0be8187075e1ae46f286350c46069c04086e0811b120400085f109a611ec35180c910160af43f885bd17d20474046877b0cee2142046c481000217c426981bd08f61a8c064880b057a1fc428c81ed101a389c1f9830700de131c14d81ab030e0ebc5fc8de50c6e18ec34e8631011a1ffc1a481de811b21dc20982c7069e0d5c1998375011a19942ef86430a76)) (q (ReplayFast.packedGroup 6 0x2a9217ac32710dd06fe16181be84ff12e413f4279982209e20f1c45303c50a0e14188268597165416542eb8a9e05f20ccc00d0331085e21f821685d311ac64b41eb8b7e07aa16acd6b0642393a169c4b711190b16221834109450a962b58e04853f1d843ae836706da0e3a147c84307110a1e089808c805712ac3ce4021804200ac4884269988608da12ac329011909165438245122e0a1c52f8175147609541344287950e091448b8287147605cc5178457134e1d240d28a6e850f06f40d58a4104aa2a1a13dc3d5093109a606a8a4084cb13c40ab808c848b09146c88a2e848b09145434255833a269a122c1a3134d08661dc8db4842f14ac1c141f98cd60da41b88768822b04a40908114838f19342fb804306b2071c17540518c4e0c1402883de83af180400041cd838206f425c81b88387051c0dac019013d06561ae81b506bd064e2a382d4831b06bc262418b889a13ea0c0c181034606844e340f381e60e320c0cb2d033e273a06ec4df174d015606e805482f716f42da821908b105c62da824703ad059e2ef82690cdd04de283884c8263123c25a8000824b0c9c034410982122b044f581a31705048e2ad8838822700640e0410d84d6203a084c10918862dda084c10913d636444a78b83089204b45bd41099b22253c4f58b8300822c6c0ce80d5168d03ae00c8bea8047310c0004007800e008a074c3290075039622b846b064617ea059c01900d102c63038ca08153114c2a780291a1d02860958122813b164c2c685070816122204dcddd0fa500a62c9858d085e00a204ac84502de000203ec06f096a01de034800080db141c1e140679a0e31a42b3859a80c7154c3c540618a92229435e82b880af01bc03440498a9e11d2018c18d022d0066026805700320c9c6d088c305f6019c018806f091e308422982f5072211ac684809b03da018455f85e7037a1444037830500da2bbc1308c0100c60e7c418872d00ee0c540248ac480ef1e44523875e80c7194c143406180320c9c0378d09069e32dc288848f08d6368404e839d00c201bc00c8327091e1554235839d1a120d3c65b8da11186149c04e8d7900ee0ba2030c2c5060a01b4278828f1af1015e00c83271b42230c17d8067006201bc610845305ea123c293812511f2342404e82c3114e1c1406d8bf709861b3c6bc835500ae1554278809507b608ea02bcbf717de2afc6c185e7107616a4243404990f227ba019cab702190066037820500320cbc247854f0aaa00cc684834f1b5e0392019c01900de0cbc2478547119a369c1028d0901e2233c0b383bf00920ea417a813109e2105c0d7836513810066684834f0066398402b81ed040a0274072801900c2133423e80630b3a100a031c7710a8a15343b74061840a00cc65480e5003202840308cbb0c3e0f2a030c205006632a40728019014201bc476806300c221b41a3801700fa398402b80a91a12100c6878cfb009a274c2d98181053a2e245c58b8f14a22e1c5c283930d4d006610280331952364400c804d008f274c4284019808e3644102803301ca398402b81ed013a026c03784cd090611f400c8017068a01e473685250ee200fc3e68483080612fc2c88ddd09e609140744019813a081401980e500c2018c65481ed1a12026c6c283470dba00640ab813709ba0b6c05886ab1246073412a826702e1011e102803301ca398402b81ed013a011c266847d090636d426080b30762149c290806f080616443b5826d01d10396037829e8143011c6da84c1016602742668e610066015c031848308fa124c22184030ace07e2023c205006601bc476886d068e005c1c68205006632a404d84cb037900ce730803311060d0c1e884c10746011c1d040339a1200cc1a7404780de123c47680e4806707b404e809b1cc20f6401f80470066364405083f707e6015c054804d057e06f4075810908a604dc2808c50821308dc41d876281d701346c8806f11da187c6878789181100ce6c8804d0066028473083f303da02a4684809d01360d3c1a183d9007e03ac2438287054a099c09b823b0de103ae037848f0c3e018c5b440e580c6062a019c1ed013a026c7308d09069e0f6402383410686039472b80b1003200cc04240e59b22063c41040a19cc234241eb834e80af0bfc05481ed040a342404e809b00de013402b868f0142012c35586cf08da14840728355080203ac456824f0572195469687730c3e1f6a075c06f11ca07dc35f819281cb32bc0d9846d00de114c0f18c8481430284089846301d604240728e64821307dc37840ef83861dca050c0ef037a02841aa834f0b32042465482b9189e34d2050c0ef014103a62db8dd8814301bc1a78ca9037217142db88ed0ee6376446c8c0080af01340548d09013a335c0de8d9100ae36546044057815207b46c882ff1a12027404d805700961aac367846d036614842438355021209ec30f82370a1220f409b4057840a02a40f68d91013a335c17f80ef1a12026c02b8355056a04246ca81b91be6399400b80e9046e16dc03788ed014103a604e809b00de141410b88d51a5e11da02bccd701d222b4231823b0462114c6b884e700ad02a60f680a882e30d3c2168461081a06542c282d30c82191c334868502f605c41328d651672068c4e5426593862c640ce8b0c82f705ec3648264853f369c46683468153) (q (ReplayFast.packedGroup 6 0x65e0f68804832b35dc14641859a52343a0afc3eb07de35243d84155892e181209ac1ed04c904ce2de8132816b12e411f848108f61fcc05a4129843e09d40f6821f01aa15242ab8033001e0336066826c824b32cc4c540e58a06142c22140e18472000c11a404b848211840ca4045896e09040c2402f933629b401781a3144500be0af8a6d01c2243c017804b0d9e04a2017c0e1121e364451980e514c611940228135144600bc32085f705da0e445338d4114ca049407080eb121d04965358e8314d231c45368197039228fa017c02f05ae29b2072c0e1121e0394092413581c2243c18380b281c329b407080d5033500c60f686cf0356004c0bd8030825707b44464129947e06744cd40e988aa11ac18f848a81cb29b400c890f00de266c0ce8a3f178e03865198173144605d402f8a5080fb1be415686de80cf07b42de85bf0ad2159c2c784530886153c44684b508d60f0c0fe83a900fa3884033803b046101b60f6880b0be20fd42b58daf068201b42858b350cf1035e25b82e919910316131872081870e5c72540a1896612e406b88a28137006464040978006055203dc0030d1d017e00180ca804b0e442ee4007803e030a001c0030076028422b846b00061234135800700de214c1a78c530a2206f40e682991bed000e0018d9101420c7c012834f03c2088c112820d043a0c1c072805f038e001c3ee848500de131c235845704e608f437e8097112231b43fb807b06ae0bbc1ad809b0c3e25a45db8bb1177a02643e1409b8be21fc4629409783c2009437e8335012e00943968707186e038204bc24901d2026435c405f81420c7c1128007043a11ac0728457041a1f741aa834f00be395c19a8c6d14e62a2408e842b0805017e3ee80c4805b136c6194025804a00b2003c0a108d6115c6c88003043a0834112822303c21224245853704d6026c183831f0a22070404b844f0c06001c0ee829c800f071c3f581bf003e001c5b88b291a1a010402f407b869e01ec3fe80f109e503ee1d3861e8143310c22b8d91043a083407d8129041207141838e1f1a52123405086a10be20d541a7813507e6102c0958578805b007c01688fe838b0a4413b8225041a08746c884570252082410b86a106aa0d3c1f9870b06660eac12f83b702761cac0b381c50a3e18ec3d18d7f0f51085e07e8355069e0f1c3ee847b0806085c1e0429184ee0eac6c88129041201bc0508cd30e860edc3a687471aea147c0b340a184ee088c112820d043a364422b812904120f1c3ee847b07820d541a7821708060284139817f0a660a4427683b48523115c13d8442842f0d0410b844284ef36444b783310e1508262ad896f090a1c2a094c45702a6003c0f68d910252156c0e08209066203c450e83f08413393c1988bda825304a42478457190a3644139885f078212420e3c109176a028c3a841bf888e11345d9412b83920a42094c0fb08ae364410e820d025221b44768489131e3214247833106aa1a8421083f304e620fc411812f1882082416382908253156c46d81c081f703ec03c834e81ff1ca438c84b10e4d03ee09484571b2203ec21f84410bb60d8c25b8bdb0912156c19840fb9b22115c0958355069e0f6409488cb1b0a03c40ab85db087a12341988499043a32a41068bdd04e603fc094811d01f606fc32b41c5827634ca032c01900c903a64b68963083a2522001c0e9000608941118245041a07845408a4f09b6071414b8a7104ee14dc0e380b3122909de111800304ee29d422b81c5096a28e4022848d08be03a4540829714e20c2c1128245089a269442a86410bee0bb41c88ab8852f071401d4277838a089411182450006083452784db01d22a0422b81e108d60bd424689150a6e071c01d8a70838f0c6440841c5844a088c1228003041a293c26d821d14da03a454081e104ee12140e38a750ffe0bd45388915169a190432386250d0a062c14b823d0542071214bc48504e5071e1718225043a09dc3ee8003044629b40748245038e01340748330838f0c1c684891514f6131c54081c7150a389c14b41c78692269453c809900e20d640e3866306ed09de183822504460914001820d149e136c0f082770a6e013448a8811188629c214bc583082a1ed213bc3070446000c10680e91502115c1128245043a07844768c85091228e422f846b14ea09dc48a8d0914e229ec226829710aa269214bc307149e2f7c53f8045048a136c53686410c8e17dc3428d4105da13ec53c83910b06347c542427781d2016c25d40e98446000c13b80e914e109de1118003044a03944d280eb048a113448a8a7514f6010c09641c998a6118472b87fa82bf310c5304003844a088c122821d041a078418a81c9148a03546218a3314c236445ba890f052e003c448818f04ee299c26d8447062e0b5c3208625038a057c34184a70005072611181a5188626740d282250446091410681c909b6265a0e4c223034a08344cb8b75001e088c0d2831501aa264c0e48225048a160422381e109f6000c34c84650c92267c5a680e5134507260d282231b2223ca001c44709f61a5434c81c90c92000c6254315844608740cdc34d033606944ca4021804228a400f892685ff23d4209892e85870b0c299822e8187028c26d80c2831b126c0c641eb8b6607aa103c455040d0a962f582a482e317140b842fb809e) (ReplayFast.packedGroup 6 0x2882043ca5d0346266203bc46b1ccd01a61b680c480a301bc240845500ed00ae01589d2809302341948000805713542698479026e1af423f802b0196045c2b78049013e0ae42434049822e027c12f8139093e31fc077402b84be027c03784d509a611fc09b8479022e15bc024802b00a2121423a854f00d2093c11a8d1b046501a6242825f00de11d42a78479013e1354269847f026e045c2b780490056014417d8bcf144a127409e843910e208ec1df81070d5901466978dc5027204bc0e6402b809211e423f84d309aa04dc08b856f013e097c0de802b1a5e371409c8e0a8057121412f806f08ea012423c847f09a6135409b8117013e0144034822900560962028c0d505f606f426a8e51008a09940ea805080d3121403784750a9e11e423f856f09aa036421c8069101e08dc08f811108520efa034c47905f6073c1278a2504ee12741a8404988fe121437d804901aa32846448511001a0b84043404989a601bc09b825f0092121423a854f08fe135403480010046206c6ae81c2809301bc242804909a61af426a811708fe03046218c8903ad04de037848500d2134c2de8134813f274c04f8137045e14a41304137856a04da04fc09f0381099e31380448127186c04983bc84af315c111424d9b2202320b1c46502c5089e2ad80008057361c1ce83fd0055080e1018903061e2402101c31b062628220d0c90911ea068447e41f9841636e20f2cdcb074a04bc72841dd88820c220e9c3c90701070e11b82b1043906de141828d044a0f941cc83e0836b07e414f412b825609ba0c4c1ad031106461d58372819306dc0644183858209ca0b3c4530412110a0b2c46b0d8e392a0b0c1dd0919051e10682a118d20e641e981168053387c6948d0f08a6335411380288287094c126800080570fe40154141875a1c8a09fc4530a9e122209dc1e50366055a08dc19104dd03fe0d4800481db0c8c1948045065e0002045c13f02cd00ae21c83be800b070c393800501da03fc04582a9005606f431a86870e5a15842d58724805703b4045800501fe18e434486350d0e18ec33e802b0bae1cb2015c36b00561e7415785ad1c2d03fe61d872c8117027c370400581da03fc08d836b0116001400c8ddd026a1bac26187188237070c39340ff8116001400c80ff1bba04d207fc0ed0386022c07f811b095d03fe12f826711561c9c09d86f0813f050c0da408b80320b3c4e9806f000a03b40e1811b04f218e434486370d3a15ec00c809f0282022c1d5808d04e6373407f408b80de001400c80ed038615ec4e9811b04f218dc34e86390d12027c0a0808b0a7e13d46b785c301fd05064e9811b0bc637bc1e0853f0a8202342d7851b0a3a09d426481e109521294348409f93a6001407681c300321d5c3d9809f0782187c0468d390d0209d469b836b030639a43cd409f8f663744258879a8117274c00280ed038600641f4809f1c2206f4090808b0f6634e460a83ab0c3e13446e9408b87d2274c037811b04f218dc34e808b1ba203fa045cdef1a72150428f87a480b3059402c400580de1ca4002811b0116097c13388ab13a61bc4393870b06de04ec3968419040504ee2948d170c2a0eac20f870682370504393408b800a304c31d86390d121c9c375870b02360dbc2618c1507d239a404582d50e4a0ccc1f686e0800b06f40a3806f000a097c13388ab13a61bc429485ef0e5204ec0b0863b0c7218c4344811b09860d843df840f0666090421483d70c4e01441f481d31ada04e412b416184060a8c39683ff0dc104ee4e985ef027637543704005800a03b40b0813b02361b8434983ff0c7a10143964161982618e4344811b8e16133c38c40ed80de1ca2002c06f0e520904261836106660a640288c5305c6051c3858723000a1b841548c990c6e18ec338869d0c62058439585ef11b610a41d583e9072a1bfc294840f0236157c2038724800b03b4002429980de1efc24741ed8aca1eca0f5c6c30e8a0db43a54191832204ae2f4812a819f0724243406d84fa0b22033c3fb0bd60b4c2f583fb059610a408f811d03d6109422a8cbf06a2003c2a780cf00da019c14c85a0819f07b42898cdb019d07ce54089a3034628aa0f5c1f307f60adc22a8cbb0bd60b2c2cd8795084a10a462b846d103604841398c43039a07ac11b42d3865210920f9c45505960fec2f585a30b3631dc3ca842908da315c40c41f1903a07cc12281f1021107ce0f98a42859732ec0e042b787f617ac1ff82cb056e15b42cd42cb87f6168a0f6c1ed05a501560f6805484f707b413d402983da00a2054c1ed015102760f6809c80c307b403040b183da02c2019c1ed00650b260f68472827307b409c42c183da0f8a156c1ed058108ae0f6822a854307b41bc410783da041a141c1ed0505069e0f681a6830f07b40c3429983da0b2a0bec1ed02f90a5e0f682ea814f07b405341eb83da07aa064c1ed01910a460f682c883c707b40f1428d83da209a002c1ed000909de0f688e484cb07b43b7426383da2292124c1ed109508fe0f68590801707b4005423983da2022118c1ed0ab108be0f685c0844b07b41e6422383da13c210ec1ed09d1085e0f68432841b07b4218420983da10ba0fec1ed082107760f6840a838f07b41da41c583da0df20dfc1ed05b5066e0f6822e82af07b40ab411783da045a01fc1ed007d)))) (q (q (ReplayFast.packedGroup 6 0x227c051801f0a6e3454346401f84162aec051809d136e07845808b03088e249c3ff8af10086067455480d5152a119409586110d19005e04e8b0308aa249c5808a2906f6005c00f87ff15e202f404f820b157626dc0ce8aa901aa06bc0448a9509aa1aec57f8329039e03ba05ecb03017a2b6a04fc927013a2c0c13a801f9602111c29b801e802f027458184d914522c0422381a903c21ddc041813b152a09b411e824701d212e426a809f00c20ab400b87ff0572063c5788aa908ca05540b140e9952a048c074898115e212b435740e5837a0434072406d838a082c13e816900d904ae05184db0fc21022072cb37034622845bc40898ffe1154091848903822604234808901c904360d589c0813f134c26a809e81f72444514817314690396708883501f502f65148afd0eaa26da003ca29000e2aea00cc01915d22f240d18a048033017c5c98019165e05d46c88970803302f409880e50032384406581e7021a322205ec0bd025504c607281c0825728145e481a5175d039602f8bc9140a06745af80d51b22008a03dc0e500f6310c001814f12e2260c66c8151122206940ce898512ca2504460894b022707d464a40e5809a29da061c31d01850276072811300c600a4229806f09aa134c104812b02ce02740468327064a04bc1a784a103d2214433b80f716ca148460488e71381027604e812b80de018c01484748227018c014813701cb00a40318286815302cc046409d80c60442047c08f0d35018e2a880750fb2018c014808480eb000c13a40638aa2114c04e846d190a09cc12580630972154422980750322219c60e81c680eb00a440585f102f9018e2a8807504e60844014871d0c3e202c031409d80ea08442a88029013a34ac4058db90c3d02762a8806300ea154401480e5101611ac6df861e80eb15440148cd504de1394405819104e1018e229860d1a56059424440298226027403a847b005211040b2402980ea11ec089802901d6153c2298c6d069614341fd80d50092018c17c407581d6114c2a78113026211740148e1f091e119c69480a900ea10dc110850f04b607241a5407588ce11a41bf8352805300a403b8075027e07bc234823080eb03ac014812b0002153c26984d502fa11ec0b2819b0a3215a403a82c304a2050c1e08cd3036601dc6ba854f075613d429e872a80eb03ac000854f047200343f6867700ea16641aa412b8a9e134c26a817d08f605940cd856908a604ac3c5822119960fec0bd82f88053153c0c2802906a908c60e08c7d038d04f6046813d02260d5209ec08d04621354269854f027a0a5c0888028846302342a78839013b02741aa413d811a04f404e4183802603c2005c02b001503e6235806f037a03e40e640298b3200a20bdc1170462060c0bd424380ee070210bc28307ba355a0ffc45508da349c0b7416589aa05920b4c2171a9a005c55b81cc826f0624046405d8e16017435c404f82d2013c09b4063813a114c031800083e321d456541bf89a62f0409a409d88a6111404e81ee81e7152435e403f807e06fc07941ef8a9e183409f41d98c3e00b20c5c4db03de16040c5413b8486076409d41a185f603fc035410983e204240ff81a0849b073c3874245859a19d4652422b8cee09cc01640ad841e02b40b8822a829b05340da4235888214d41324229896e0972099c5b30265062624280b280e701cc0c441e980be09320f3c4571909066600a819880cf019c35041e387560dd200fc01f15d9075601a845a81a30c1c06840698d6601a438041a183d2080450f4109848a04240f381f080b3036c02c418f835e063c2b48116833f068417f81a3033e25aa0e7cbf5156d070e19780488367274c40788aa831b126c24f815682cf11ec44a416589a6059a0adc31f02c904f6000895312be25641e2860b1c8e255c4aa85cd11f501e63048079007d04e60088224826f19b4238836280cb00d4032412f867a395208dc46b072e0c8c68882fd002a0e2c21d84ed1a522f6c11141138a9e0ca422e860d00ce0f1a085c46b0225041622b86a88033006463540f9860a37da06ec439027a1c12029c3c7196200b61268bf88037115446e400b8236042c0298be5025e047c093846d026e32ac0b784b9047a036c129824f01f2041422b80cb16ea006c36784d5038e20040058c1d052e012c07082bd01fa0b74619802d01b903e60298be5049a03e209bcbe5050e11b40898053020a115c5ba8c43190a32ac0078241036603c4111410580a61b3c082412d9a36214208dc05317ca346c07c411386460e72088cd0904a9042e236805302de093c65581e117ca06cc088810b019607c2088c46d03c6046a085c053195606ac0f0869f020b2f9442840ff820a042c01f40f988de32aa002c005038103be111816081b301bc07440d3857a121a062c24301a503060bf8d52813f045c1408216810f07d4016407781fe06f2025ca591332297404f804b1886294a025ca5d018a243418b8449184e19042fb80c1098e0b440438a2116ea115c126800d001e266403b819d14aa28f4367804b031a28c460382c701e20e4409a83c0818b03042638112818326640608a3d033a2972060c0c1010e2882060c0c1121a026418b82d108ae0354046815114620004020807714aa012c0ad8a5718a632a407c85771cb20914226812c8183364452e809f8346) (q (ReplayFast.packedGroup 6 0xb6016806d09aa016a016c08f005a12dc1aa819900ca0232016c4b7090a023c240808d064e332426a8039010200b472981dd067100b630f89d30059023e02a80ec80db135425b8047090a066403684b71a36011c240847b090a066404d808d015a023c3ff80cf1991023e25b848108f6011c0cc809b011a346c2428331037a09cc2d284b70a621fc4629848680db193c04d808c80b712dc02f805b041a07142208481090a066403681bd0b8e16943ff8327067e00f411481bb017603d40ca87c680db12dc02f805b090a092413a405b890212140b3812f067a1ffc1a740558052120423d855b008e016c6b3806d078201541cc80e11c4201e62b781c680db359c02d8029008e0edc63880e100ab016c269806d00aa06f2036c029065217c41db8cd3041a0e1c0b382a51122039a02ac4d30ab609cc6b3820b00b60ca4240847b07820be41cc80db038e15bc0d8805506a9016e2ad827509a6156c1398047000603ac194803d064600a406085f100f2082c047848108f606f42f8806719a60b1c15e829504961fc2021c06d00b60914021407980060384124824702ce045c24f8486808f206c0358323008e053c6b3821f041e033c1a7404789aa01ac23d848101d6206c00080a1008e01e401583230156028a050c0a1096502ae0578147036d028e0bf816b035604b203cc4850cad011e03580eb1036000423d8485018e05b40d58d1b008d01ae0358d67041e156c13983c3078e0e6c06d846d05f601e40838cc080f301ac6b3820f0ab60e6c0a7821f018e1b3c243406b80f211fc2aa854701d6206c000846d005239f41a78265144a028412b86bd038a0bec68d80a300d60af411940a1914612e4050824f179e34740b640a38016041a03cc0eb103600041e183c700f2334c035407980f211b410a8bf719422f8c40f80ff018d01e6236848d08ae387c055848680ef0d3c13280790f1e176c06440338fea028c019404180ee0102044c077011101fe03b807e81cb01dc0ed40e380ee0532034c07700d1036603b81b4818701dc0f640bf80ee07aa02ec07700b902f603b8d74814f01dc0e640a580ee03da040c077118901ee03b86d480e301dc20d406f80ee0522036c0770d85016e03b86d8808701dc3694033814a2df45a2819d13cd00be18281bc804b0094021891f013a00cc06540258086247c01b809d00b600bc1a7896b12c625b45f986410cd2010c48f81e908ae054c006802511fa067449f82050ffa32a40e98966804b11ac1918d11060600944b3405b8086310c48f40438296067a020c1ed01161b5200ecae3003a2b7c684891f00da02740208d09123e016c021838501b21ad202dc04115ca016c570406d86362b6a02dc5a308a10106183831f00822b84021cadb1a12247c4d8838506922b5c56c8899017e131c5478bc71c0d010656d801d15be342448f8415070a01041f484f50afe168c36c84270f69010604e8ae4803b26c40148ae510362b8c00e834915c2046408085a30afe1b9a00ec02915ca2b8c223881b005e11541948d09123e007456c804100e2125456e8043091a005c3ff845f152617f2021c02915ca14dc2ad8587158501065718ad9092a26c4020875906ae030c19b8ada808301044d88ad900e2007432c865b0bf217d40518ab518e20e441cb8ad7065236cc0068043151e301c1888ada80872b8c4d886cf033a2a8a020c04100862a3c30b8ad680af015c02d847b065a12041938d91005606f42e384d509a62144053834e80b7015c0c48039065e00ac0ec40498e4e0504385403980ae012401c805b1b220a1202dc32d00ad012624289d2807303b4193842b02421a6a00cc18d144900160de80bd000a016c26a809d01ca12e403780391382199c22581ab035a0124094806d00320c1c07d8b3701c6068c55d405b81ca121401c805b00f602040f840e581d20394002c2d1000903a626a80e900ae270433381ab000211540e7816081d301bc01c805d00f503960c481bf1b2a2702066cc0b18a902f602f80bd090a115c62181d701aa00e4374808180de00ac07b808105ed02f602f84571886075c2368c8901aa032c0f4848d0326151c11783cf04b2002c15e4039837a00e44db80bd009a043433940bd807202f4481403980be3644481803901aa027450a80cd141e001468d89a108ae054c0f48151001a3444504830d01c6279410983ce807300e400289f11a3626844e480e513ca080407489030d1e0bd41098a0913fa03ac50885390616306c2c08a1281d305d44f840e584022bda066c9f11a3626841008005089a161c71b8537060e04142d340bd936e27040b980d5139102e61f98350813f01142474089855601fa041c3c103b101fe3688144809f09040274055847e09dc2014039813a2852019cd1b01c1008602a8032803f049c12782370f89005e22a84b4800f115424640058032001400b8007003e193c2a4821f0072033200fc00717ca11b410f81a0802f001400c8007012e199a003cd0910360232002c0191886006468481bd000a001c3258b7902ee01fa003cb210c9606ac59f4005837a0064072801f000e06a400284b900c209d2003c01715fa007c56d875b0526249c00b8afd003e2c0404e8b0315b616040418447000e06bc0d580b9051605c40e381570111007e51480210cce0784580809d1606111c493820b1576) (ReplayFast.packedGroup 6 0x3e0de80d504fd0036000847b090200b4006400b800212140468275041609cc001806f08f6120401685e90016187c006c52101b6197c299831f00ed002e000847b013a17a4240879507d2121463e8005005a01a40e385190081001e0018001090a09cc12f8005005a036c30f807080070004001811100063424000831f090a0ca4031809719a603f4002827304ea08f4290861f010a049410f820b004e07cc00380991432021c4f440078002000c194848519a60c7c13985210c3e025c13a808505623024629835107d2097c03d4003800e00040018055066212141a7835507f209cc26a8001005a32a4269800108f6120401681bd075e14cc06d827b034d001e02680038002015c046848500b6195a000c00d00ba002c02680030002001c00783c70249003e00080071961002e005800d8002001c040400b800209d2004c1730301000626980090002002c09b8157001a09ac00781831941003e0048001001604dc006800302ae003c07880150c12029a007c0090022000423c86c7026e0034135800308fe055c2b7826301e615242f6821f001d0036005800103120024046805f026a018407884d7069d002e0008009007604dc005800d090e005623c847f02ae15bc2f6801919520744124400d801200042f6803b026e002c135847908fe055c2b7826301e6152400886c7043e0034007c007037a0af4007810f00420124604400f86a2045465481b8801b000409b800b04d607fa005c0090002001c002803b026e098c079807f01b20a9c07182b9003900060c4847f0012095c2ad82230016001c002800100460224126828e8017151c35e855b04ae11fc00588870356310c006802b10a1003662180d2801711e423f82230ade151c35e855b0052095c0068189001200543f780cd035603c41a7806b001e004c5ba80951942033c005801e802b151c14440118bda08345128011002a151c10d4011802a17b41068a2508fe11e4111849f1b6600440324015826e11fc2f6820d001a11e42a4855b02ae15bc5248386801b11fc23c80090bda0b9c72580150a4e045c2b782250602392c0c484790d8e01e411340098bda12dc23c847f0012055c2b7801700fa081400480170ab6152423c84b7001a0794174400d88f211fc25b81570ade098c2ad8853013a0d242f6800707ce36cc0068291105e01746c3815f03a9005e10284b70bda0d3c19e8a25041a00244298c530ab60eec07c4009831211fc23c84b70012095c11181930ade005c1a78001067a011402787ef0216203a00bc5ed08f211fc25b8009044615bc03e8016801317b404e847f157e002419e806c802f17b46d98011007611e423f84b7044615bc0c9854700d6095c04e8189000e0efc701810b002e203c06e833d0fdd005e10e8269021209840728036800f17c400384b7002e11e4049833d144a07ec1068c531bc2099c0174017802e009400b80b30be2001c67384b713a601740c38225006e09cc03a88c710fa06ac21a40178166001c00d801713a6017455c803700ea049200dc0071c3e00d400d83c2806b17c4003806b016634a470f8ce7096e019c1aa89d300ba0f0c01b815d04e601d413a80830a6600f40fc81170452238c06240258be2001c67384b7044a00446d98e210166046c04f839b0001006e25b801b0ffe014470140179ca61ffc0484007811e1c2c0598025011600142f8822b002e16f4234853303fa001c4bd40178be22fa408f8e2707e60094045822b0e1602cc6948e1f000a019c0e380350af225ec00b870c811f00941e180a10136224c04740a1804a387c234853300a2001c0ef8ca0813700941e180b3011e036c139805d006d01462998e4504e60142047c4d3004a387c2f881c7006a0ea410b834f017201f609c8db2806b1ffc0c182e6804b0094009800d006a17c42a38db3069e09944674025806a009403e8cd300ce0b6203ec55b0a8e11fc03580290166019c2f8823b01c200ec1a78355000209941f982f3032e064c3f74025806a156c035802900fa032c012407d99a6019c0c982ba804b02cc669806703ee039403e8024806b023c006805d0069023e38580b3011600140478e4b1b6625ea01ac0b3011624143858e2707e617c404784d3013a03440c380351b6502465f7833b05e1022e385808b000a0c3c18d83ab1c4e0fcc05985f1011e392c2c4820309a602746d9818705ca25e2047c5f117d2047c71383f3043237841738d9f001a004c6d988ce811717c41d58be9023e02cc55c8e1f106e001c2c48741119d01c606180bf00e2022c28f87a91b821e92041ce1f1a52018c13a827301c2072c12381c707e615e2034c0a516ca0db4459405380a6016c041406580ca0e3201bc8fb111200dc6218952806f257c47d82b3011e01a44b088fb189a191c3428037128e062c5b78024811f0b44047888b0096254c04d80250122044c4a382131182054204dc1a511f5024647d819d1279023e034896081030f1c0544079840e056a02cc09100b101b601680d680d3018c09e4035806a0eca032c56f0589013e288804e80b711ec02d8329065e0004032806902d605bc00681ab16ea2142034c323090211ec034406580b60edc191848108f61214016806500d310e4299807880cb01a4002405b8902121401680050222023401c832709aa134c29081dd02ce01a40f4889110a1))) (q (ReplayFast.packedGroup 3 0x16c40bc863f0c42010c22680330c320264081400980020d3c242802d194202c411a80130bb5001e003800900720232004c00108f61204001800700ce002415e8133057e10ac08e85f1090a09cc419800108f6120400740098002001c215811d00ce17c40f48003005a121c16384d3037a34240888031016a067c14e80090039001e0008005005a1214034809d00161f740298007037a1354026827504e6000c03781e908f612041958085090e1f1c13f81e30c3e01cc3fe805905be00fa005c001000a00b4242806900160134029400b89aa000c00582bd000212140468275041609cc03781e908f61204006861f1812) (q (ReplayFast.packedGroup 2 0xc034805280070004003832900aa121401682c70006274c11640038002001c194834f076e00b403382c708f6120400182bd026601540e185f106aa108c004877b016e037c02382bf013a20ec0a581cb03c20a6c0ac832f017a12144e98037000200b4163835507e6019c1f4834f0666000c00283070096) (ReplayFast.packedGroup 0 0x1218001090a0014016800700aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21054 : (runProg 6 (evenMask 217) (s21054,get4 s21054 0) p21054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h38 h42 h70 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4093 u12 12) u42 42) u76 76) u106 106)
  have u81 := (R (R (R (R Z4094 u12 12) u42 42) u76 76) u106 106)
  have u33 := (R (R (R (R Z4095 u12 12) u42 42) u76 76) u106 106)
  have u97 := (R (R (R (R Z4096 u12 12) u42 42) u76 76) u106 106)
  have u20 := (R (R (R (R (R Z4930 u12 12) u42 42) u76 76) u84 84) u106 106)
  have u32 := (R (R (R (R (R Z5005 u12 12) u42 42) u76 76) u96 96) u106 106)
  have u102 := (R (R (R (R (R Z5022 u12 12) u38 38) u42 42) u76 76) u106 106)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s21054 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6064 u70 70),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1304,(R (R Z6990 u70 70) u118 118),Z1304,Z1304⟩,(R u102 Z2394 102),Z3325⟩,⟨⟨(R u22 Z261 22),(R Z6344 u118 118),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1480,(R Z7165 u118 118),Z1480,Z1480⟩,(R u116 Z2685 116),Z3764⟩,⟨⟨Z689,(R Z6722 u70 70),Z689,Z689⟩,⟨(R Z1814 u97 97),(R (R Z7276 u104 104) u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2995,(R (R Z4987 u12 12) u76 76)⟩,⟨⟨(R u22 Z1031 22),(R Z6864 u104 104),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R Z2108 u33 33) u42 42),Z7626,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3195,(R (R Z5690 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6124,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1327,Z7041,Z1327,Z1327⟩,Z2492,Z3514⟩,⟨⟨Z406,Z6472,Z406,Z406⟩,⟨(R u22 Z1509 22),Z7190,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2745 113),Z3864⟩,⟨⟨(R u79 Z744 79),Z6754,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R Z7336 u104 104),Z1848,Z1848⟩,(R u63 Z3037 63),(R (R Z5034 u12 12) u76 76)⟩,⟨⟨(R u22 Z1094 22),(R (R Z6894 u70 70) u104 104),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2236,(R (R Z7671 u104 104) u118 118),Z2236,Z2236⟩,(R Z3227 u118 118),Z5834⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6184,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1364 u31 31),Z7081,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2534 113),Z3632⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z6580,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7226,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2850 127),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z6786 u104 104),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 Z1905 102),Z7411,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R Z3096 u52 52),Z5137⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z6917 u70 70),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z7734 u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u127 Z3255 127),(R Z5956 u70 70)⟩⟩,⟨⟨⟨Z174,Z6242,Z174,Z174⟩,⟨(R u32 (R u20 Z1399 20) 32),Z7118,(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,(R u49 Z2607 49),Z3670⟩,⟨⟨(R u15 Z621 15),Z6672,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1762 u97 97) u106 106),Z7244,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2940 113),(R (R (R (R Z4914 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨Z937,Z6828,Z937,Z937⟩,⟨(R Z2027 u104 104),(R Z7451 u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3127 63),Z5547⟩,⟨⟨Z1288,(R Z6959 u70 70),Z1288,Z1288⟩,Z2340,(R u63 Z3272 63),(R Z6024 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6080 u70 70),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1308,(R (R Z7002 u70 70) u104 104),Z1308,Z1308⟩,(R u63 (R u15 Z2420 15) 63),Z3352⟩,⟨⟨(R u79 Z334 79),Z6416,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1490,Z7173,Z1490,Z1490⟩,(R u116 (R Z2695 u84 84) 116),Z3774⟩,⟨⟨Z707,(R (R Z6729 u70 70) u118 118),Z707,Z707⟩,⟨Z1819,Z7286,Z1819,Z1819⟩,Z3006,(R (R Z5013 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6870,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R Z2131 u97 97) u106 106),Z7637,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3201,(R (R Z5761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1331,(R Z7046 u104 104),Z1331,Z1331⟩,(R Z2504 u104 104),Z3560⟩,⟨⟨(R u65 Z434 65),Z6492,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 (R u22 Z1514 22) 32),(R Z7195 u104 104),(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,(R u22 Z2766 22),Z3875⟩,⟨⟨(R u79 Z748 79),Z6758,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1858 116),Z7343,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u127 Z3051 127),(R (R (R (R Z5039 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨Z1129,(R Z6901 u70 70),Z1129,Z1129⟩,⟨Z2241,(R Z7680 u118 118),Z2241,Z2241⟩,(R u63 Z3233 63),(R (R Z5842 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6194,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1375,Z7098,Z1375,Z1375⟩,(R u49 Z2547 49),Z3639⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6596 u118 118),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z7230,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,(R (R Z2881 u24 24) u52 52),Z4822⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6807,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1955 102),Z7423,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u116 Z3106 116),(R (R Z5173 u42 42) u106 106)⟩,⟨⟨(R Z1260 u17 17),(R (R Z6925 u70 70) u104 104),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2295,(R (R Z7752 u104 104) u118 118),Z2295,Z2295⟩,(R u127 Z3259 127),Z5968⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z6252,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u32 (R u20 Z1412 20) 32),Z7122,(R u32 (R u20 Z1412 20) 32),(R u32 (R u20 Z1412 20) 32)⟩,(R u116 (R u113 Z2622 113) 116),Z3697⟩,⟨⟨(R u79 Z645 79),Z6686,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1787 u33 33),(R Z7250 u104 104),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2952 113),(R (R Z4956 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6834,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2037,Z7567,Z2037,Z2037⟩,(R u127 Z3152 127),Z5562⟩,⟨⟨Z1292,(R Z6966 u70 70),Z1292,Z1292⟩,Z2348,(R u127 Z3292 127),(R Z6034 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6094 u70 70) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1318,(R (R Z7017 u70 70) u104 104),Z1318,Z1318⟩,(R u127 (R u79 Z2447 79) 127),Z3412⟩,⟨⟨(R u79 Z343 79),Z6430,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1494,Z7178,Z1494,Z1494⟩,(R u116 (R Z2699 u84 84) 116),Z3830⟩,⟨⟨Z716,(R Z6741 u104 104),Z716,Z716⟩,⟨Z1825,Z7296,Z1825,Z1825⟩,(R Z3014 u106 106),(R (R Z5017 u12 12) u76 76)⟩,⟨⟨(R Z1075 u81 81),(R Z6884 u70 70),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2189,Z7643,Z2189,Z2189⟩,Z3213,(R (R Z5771 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6152,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1335,Z7056,Z1335,Z1335⟩,(R u49 Z2515 49),Z3613⟩,⟨⟨(R u65 Z446 65),Z6520,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1532,Z7201,Z1532,Z1532⟩,(R u63 Z2814 63),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u79 Z752 79),Z6763,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1866 u104 104),Z7357,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u127 Z3062 127),(R (R Z5044 u12 12) u76 76)⟩,⟨⟨(R u88 Z1161 88),(R Z6906 u70 70),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2250,Z7692,Z2250,Z2250⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z5846 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6208 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1382,Z7107,Z1382,Z1382⟩,(R u49 Z2551 49),Z3645⟩,⟨⟨(R u15 Z531 15),(R Z6624 u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z7234,Z1712,Z1712⟩,(R (R Z2885 u24 24) u52 52),Z4882⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),Z6818,(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R Z7432 u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,(R u116 Z3112 116),(R (R Z5424 u42 42) u106 106)⟩,⟨⟨Z1268,(R Z6934 u70 70),Z1268,Z1268⟩,⟨Z2326,(R Z7789 u118 118),Z2326,Z2326⟩,Z3264,Z5994⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6288 u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7135 u118 118),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u113 Z2633 113),Z3719⟩,⟨⟨(R u79 Z656 79),(R Z6712 u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,(R Z7258 u104 104),Z1797,Z1797⟩,(R u113 Z2958 113),(R (R (R (R Z4972 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u20 Z972 20),(R Z6841 u104 104),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2048,Z7578,Z2048,Z2048⟩,(R u127 Z3163 127),(R (R Z5569 u42 42) u106 106)⟩,⟨⟨Z1296,(R (R Z6975 u70 70) u104 104),Z1296,Z1296⟩,Z2364,(R u127 Z3298 127),(R Z6042 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6104,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1322,(R Z7030 u70 70),Z1322,Z1322⟩,Z2472,Z3456⟩,⟨⟨Z366,Z6452,Z366,Z366⟩,⟨Z1499,Z7184,Z1499,Z1499⟩,(R u113 Z2738 113),Z3848⟩,⟨⟨(R Z722 u70 70),Z6749,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1833,(R Z7330 u118 118),Z1833,Z1833⟩,Z3018,(R (R (R (R Z5029 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u22 Z1084 22),(R Z6889 u70 70),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2218,(R Z7653 u104 104),Z2218,Z2218⟩,Z3222,(R (R Z5818 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6170,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1339,(R Z7066 u118 118),Z1339,Z1339⟩,(R u113 Z2526 113),Z3617⟩,⟨⟨(R u65 Z452 65),(R Z6564 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1548 u86 86) u96 96),Z7218,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u127 Z2841 127),(R (R (R (R Z4744 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z757 79),Z6775,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7386 u118 118),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,Z3087,(R (R Z5052 u12 12) u76 76)⟩,⟨⟨Z1181,(R Z6911 u70 70),Z1181,Z1181⟩,⟨Z2274,(R (R Z7716 u104 104) u118 118),Z2274,Z2274⟩,(R u127 Z3251 127),Z5863⟩⟩,⟨⟨⟨Z139,Z6220,Z139,Z139⟩,⟨Z1390,(R Z7111 u104 104),Z1390,Z1390⟩,(R u113 Z2575 113),Z3663⟩,⟨⟨(R u79 Z556 79),(R Z6652 u104 104),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1736 u33 33) u42 42),Z7240,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 Z2920 49),(R (R Z4888 u42 42) u106 106)⟩,⟨⟨Z917,(R Z6822 u104 104),Z917,Z917⟩,⟨Z1978,Z7439,Z1978,Z1978⟩,Z3116,(R (R Z5514 u42 42) u106 106)⟩,⟨⟨(R Z1283 u81 81),(R (R Z6939 u70 70) u104 104),(R Z1283 u81 81),(R Z1283 u81 81)⟩,Z2330,(R u63 (R u32 Z3268 32) 63),Z6008⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6312,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1470 u31 31),(R Z7150 u118 118),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u116 Z2678 116),Z3756⟩,⟨⟨(R u79 Z660 79),(R Z6716 u70 70),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z7266,Z1808,Z1808⟩,(R Z2989 u42 42),(R (R Z4978 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z6850,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R Z2056 u38 38),Z7604,(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3175,(R (R Z5665 u42 42) u106 106)⟩,⟨⟨Z1300,(R Z6981 u70 70),Z1300,Z1300⟩,(R u102 Z2383 102),Z3320,(R Z6054 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6068 u70 70),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1305,(R Z6991 u70 70),Z1305,Z1305⟩,(R Z2397 u106 106),Z3326⟩,⟨⟨(R Z269 u38 38),Z6348,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1481,Z7166,Z1481,Z1481⟩,(R u116 Z2687 116),Z3765⟩,⟨⟨Z695,(R (R Z6724 u70 70) u104 104),Z695,Z695⟩,⟨(R Z1815 u97 97),(R Z7277 u104 104),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2998,(R (R Z4989 u12 12) u76 76)⟩,⟨⟨(R u22 Z1032 22),(R (R Z6867 u104 104) u118 118),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2121,(R Z7632 u118 118),Z2121,Z2121⟩,Z3196,Z5698⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6128,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1328,Z7042,Z1328,Z1328⟩,Z2493,Z3528⟩,⟨⟨(R u1 Z414 1),Z6474,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,Z7191,Z1510,Z1510⟩,(R Z2750 u118 118),Z3866⟩,⟨⟨(R u79 Z745 79),Z6755,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u116 Z1852 116),Z7338,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u127 Z3045 127),(R (R (R (R Z5036 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u22 Z1095 22),(R Z6896 u70 70),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2237,(R Z7672 u104 104),Z2237,Z2237⟩,(R Z3228 u118 118),(R (R Z5838 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6186,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1369,Z7095,Z1369,Z1369⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3633⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z6582,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7227,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2852 127),(R (R Z4761 u42 42) u106 106)⟩,⟨⟨(R u79 Z786 79),Z6788,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),Z7412,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R Z3097 u52 52),(R (R Z5150 u42 42) u106 106)⟩,⟨⟨Z1235,(R Z6919 u70 70),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u106 106),Z7736,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3256 127),Z5960⟩⟩,⟨⟨⟨Z180,Z6246,Z180,Z180⟩,⟨(R u32 Z1401 32),Z7119,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u49 Z2609 49),Z3689⟩,⟨⟨(R u15 Z622 15),Z6674,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z7246 u118 118),Z1765,Z1765⟩,(R u113 Z2943 113),(R (R Z4917 u12 12) u76 76)⟩,⟨⟨(R Z943 u17 17),Z6829,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2028 u104 104),(R Z7459 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3128 63),Z5548⟩,⟨⟨Z1289,(R Z6960 u70 70),Z1289,Z1289⟩,Z2344,(R u63 (R u32 Z3273 32) 63),Z6028⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6082 u70 70),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1315,(R Z7004 u70 70),Z1315,Z1315⟩,(R u127 (R u79 Z2437 79) 127),Z3355⟩,⟨⟨(R u79 Z335 79),Z6420,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1491,Z7175,Z1491,Z1491⟩,(R u116 (R Z2696 u84 84) 116),Z3813⟩,⟨⟨Z709,Z6731,Z709,Z709⟩,⟨Z1820,(R Z7292 u118 118),Z1820,Z1820⟩,Z3009,(R (R (R (R Z5014 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6876 u118 118),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7638,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3203,Z5763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6144 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1332,Z7048,Z1332,Z1332⟩,(R Z2505 u104 104),Z3575⟩,⟨⟨(R u65 Z437 65),Z6512,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z7196,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,(R u22 Z2768 22),Z3881⟩,⟨⟨(R u79 Z749 79),Z6759,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1859,Z7348,Z1859,Z1859⟩,(R u127 Z3056 127),(R (R (R (R Z5040 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u88 Z1156 88),(R Z6902 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2242,Z7681,Z2242,Z2242⟩,(R u63 Z3234 63),(R (R Z5843 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6196,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1376,(R Z7100 u104 104),Z1376,Z1376⟩,(R u49 Z2548 49),Z3641⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6600,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z7231 u104 104),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R (R Z2882 u24 24) u52 52),Z4863⟩,⟨⟨Z864,(R Z6811 u104 104),Z864,Z864⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7424,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,Z3107,(R (R Z5174 u42 42) u106 106)⟩,⟨⟨Z1262,(R Z6926 u70 70),Z1262,Z1262⟩,⟨Z2300,(R Z7761 u118 118),Z2300,Z2300⟩,(R u127 Z3260 127),Z5982⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z6254,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1424,Z7123,Z1424,Z1424⟩,(R u116 (R u113 Z2623 113) 116),Z3701⟩,⟨⟨(R u79 Z646 79),Z6688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1788 u33 33),Z7252,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u113 Z2953 113),(R (R (R (R Z4959 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z6837 u118 118),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2038,Z7573,Z2038,Z2038⟩,(R u127 Z3153 127),Z5563⟩,⟨⟨Z1293,(R Z6970 u70 70),Z1293,Z1293⟩,Z2351,(R u127 Z3293 127),(R Z6036 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6096 u70 70) u118 118),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1319,(R (R (R Z7020 u70 70) u104 104) u118 118),Z1319,Z1319⟩,Z2454,Z3417⟩,⟨⟨(R u79 Z344 79),Z6436,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1495,Z7179,Z1495,Z1495⟩,Z2700,Z3832⟩,⟨⟨(R Z718 u70 70),Z6743,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1827,Z7302,Z1827,Z1827⟩,(R Z3015 u106 106),(R (R Z5018 u12 12) u76 76)⟩,⟨⟨(R u22 Z1081 22),(R Z6885 u70 70),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2191,(R Z7645 u104 104),Z2191,Z2191⟩,Z3215,(R (R Z5773 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6156,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1336,Z7057,Z1336,Z1336⟩,(R u49 Z2518 49),Z3614⟩,⟨⟨(R u65 Z447 65),Z6532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1533,Z7215,Z1533,Z1533⟩,(R u127 Z2834 127),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u79 Z753 79),Z6768,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,(R Z7360 u118 118),Z1871,Z1871⟩,(R u127 Z3063 127),(R (R Z5045 u12 12) u76 76)⟩,⟨⟨(R u88 Z1162 88),(R Z6907 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2259,(R Z7695 u118 118),Z2259,Z2259⟩,(R u127 Z3248 127),(R (R Z5848 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6212,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1387,Z7108,Z1387,Z1387⟩,(R u116 (R u113 Z2569 113) 116),Z3647⟩,⟨⟨(R u79 Z550 79),Z6628,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),(R Z7236 u118 118),(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,(R u116 (R u88 Z2892 88) 116),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),Z6819,(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z7433,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,Z3113,(R (R Z5436 u42 42) u106 106)⟩,⟨⟨Z1273,(R Z6935 u70 70),Z1273,Z1273⟩,⟨Z2327,(R (R Z7825 u104 104) u118 118),Z2327,Z2327⟩,(R u63 Z3265 63),Z5996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6290,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z7136,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u113 Z2634 113),Z3729⟩,⟨⟨(R u79 Z657 79),(R Z6713 u70 70),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,Z7260,Z1798,Z1798⟩,Z2961,(R (R Z4973 u12 12) u76 76)⟩,⟨⟨(R u20 Z973 20),Z6843,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2050,(R Z7586 u118 118),Z2050,Z2050⟩,(R u127 Z3164 127),(R (R Z5570 u42 42) u106 106)⟩,⟨⟨Z1297,(R Z6976 u70 70),Z1297,Z1297⟩,(R u102 Z2376 102),(R Z3316 u96 96),(R Z6044 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6106,Z35,Z35⟩,⟨Z1323,(R (R Z7036 u70 70) u118 118),Z1323,Z1323⟩,Z2477,Z3506⟩,⟨⟨(R u88 Z385 88),Z6456,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1500,(R Z7186 u118 118),Z1500,Z1500⟩,(R u113 Z2739 113),Z3854⟩,⟨⟨(R Z723 u70 70),Z6751,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1836,Z7331,Z1836,Z1836⟩,(R u63 Z3019 63),(R (R Z5030 u12 12) u76 76)⟩,⟨⟨(R u22 Z1085 22),(R Z6890 u70 70),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2223,Z7655,Z2223,Z2223⟩,(R Z3224 u118 118),(R (R Z5821 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6172,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1340,Z7067,Z1340,Z1340⟩,(R u113 Z2527 113),Z3618⟩,⟨⟨Z455,Z6568,Z455,Z455⟩,⟨(R Z1549 u96 96),(R Z7220 u104 104),(R Z1549 u96 96),(R Z1549 u96 96)⟩,(R u127 Z2846 127),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6777 u118 118),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 Z1899 102),(R Z7390 u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z3093 u52 52),(R (R Z5053 u12 12) u76 76)⟩,⟨⟨(R u88 Z1218 88),(R Z6912 u70 70),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2276,(R Z7717 u104 104),Z2276,Z2276⟩,(R u127 Z3252 127),Z5865⟩⟩,⟨⟨⟨Z141,(R Z6226 u118 118),Z141,Z141⟩,⟨Z1392,Z7112,Z1392,Z1392⟩,(R u113 Z2576 113),Z3665⟩,⟨⟨(R u79 Z557 79),Z6654,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R Z7241 u104 104),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u49 Z2921 49),Z4894⟩,⟨⟨(R u20 Z922 20),Z6824,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2015,(R Z7442 u118 118),Z2015,Z2015⟩,(R u116 Z3117 116),(R (R Z5525 u42 42) u106 106)⟩,⟨⟨(R Z1285 u81 81),(R Z6941 u70 70),(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2331,(R u63 Z3269 63),Z6010⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6328,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1471 u31 31),(R (R Z7156 u104 104) u118 118),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u116 Z2679 116),Z3759⟩,⟨⟨Z669,(R Z6719 u70 70),Z669,Z669⟩,⟨Z1809,Z7267,Z1809,Z1809⟩,(R Z2990 u42 42),(R (R Z4981 u12 12) u76 76)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z6851,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z2083,(R Z7617 u104 104),Z2083,Z2083⟩,Z3177,Z5671⟩,⟨⟨Z1301,(R Z6982 u70 70),Z1301,Z1301⟩,(R u102 Z2388 102),Z3321,(R Z6056 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6072 u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1306,(R (R Z6994 u70 70) u104 104),Z1306,Z1306⟩,(R u63 (R u15 Z2411 15) 63),Z3327⟩,⟨⟨(R u79 Z328 79),Z6404,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1482,(R Z7168 u118 118),Z1482,Z1482⟩,(R u116 Z2690 116),Z3771⟩,⟨⟨Z703,(R Z6726 u70 70),Z703,Z703⟩,⟨(R Z1817 u97 97),(R Z7281 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z3002,(R (R Z4992 u12 12) u76 76)⟩,⟨⟨Z1063,(R Z6868 u104 104),Z1063,Z1063⟩,⟨Z2125,Z7633,Z2125,Z2125⟩,Z3199,Z5702⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1329,Z7043,Z1329,Z1329⟩,(R Z2501 u104 104),Z3553⟩,⟨⟨(R u1 Z415 1),Z6476,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z7192,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,(R u22 Z2757 22),Z3868⟩,⟨⟨(R u79 Z746 79),Z6756,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1853,Z7339,Z1853,Z1853⟩,(R u127 Z3049 127),(R (R (R (R Z5037 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u22 Z1096 22),(R (R Z6899 u70 70) u118 118),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2238,(R Z7676 u118 118),Z2238,Z2238⟩,(R Z3229 u118 118),(R (R Z5839 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6188,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1370,Z7096,Z1370,Z1370⟩,Z2541,Z3635⟩,⟨⟨(R Z484 u42 42),Z6584,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7228,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2855,Z4816⟩,⟨⟨(R u79 Z788 79),(R Z6791 u118 118),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1907 102),Z7417,(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u116 Z3099 116),(R (R Z5165 u42 42) u106 106)⟩,⟨⟨(R Z1257 u17 17),(R Z6920 u70 70),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2293 u76 76),(R Z7739 u118 118),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u127 Z3257 127),Z5962⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6248,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1403 20),Z7120,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u49 Z2610 49),Z3690⟩,⟨⟨(R u15 Z631 15),(R Z6682 u118 118),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1774,Z7247,Z1774,Z1774⟩,(R u113 Z2946 113),(R (R Z4919 u12 12) u76 76)⟩,⟨⟨Z960,(R Z6832 u104 104),Z960,Z960⟩,⟨Z2035,(R (R Z7472 u104 104) u118 118),Z2035,Z2035⟩,(R u63 Z3140 63),Z5550⟩,⟨⟨Z1290,(R (R Z6964 u70 70) u104 104),Z1290,Z1290⟩,Z2345,(R u63 (R u32 Z3274 32) 63),(R Z6030 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6084 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,(R (R Z7007 u70 70) u118 118),Z1316,Z1316⟩,(R u127 (R u79 Z2443 79) 127),Z3359⟩,⟨⟨(R u79 Z340 79),(R Z6424 u104 104),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1492,Z7176,Z1492,Z1492⟩,(R u116 (R Z2697 u84 84) 116),Z3823⟩,⟨⟨Z710,Z6736,Z710,Z710⟩,⟨Z1822,Z7294,Z1822,Z1822⟩,(R Z3012 u106 106),(R (R Z5015 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6877,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7641 u118 118),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,Z3209,Z5767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6148,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1333,(R Z7051 u118 118),Z1333,Z1333⟩,(R u49 Z2511 49),Z3589⟩,⟨⟨(R u65 Z440 65),Z6514,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1516 32),Z7197,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R Z2774 u38 38),Z3885⟩,⟨⟨(R u79 Z750 79),Z6760,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 Z1860 116),(R Z7351 u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u127 Z3057 127),(R (R (R (R Z5041 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u88 Z1158 88),(R Z6904 u70 70),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2247,(R Z7687 u118 118),Z2247,Z2247⟩,(R u63 Z3238 63),(R (R Z5844 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6200,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1377,Z7102,Z1377,Z1377⟩,(R u49 Z2549 49),Z3642⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6608,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z7232,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,(R Z2883 u24 24),Z4867⟩,⟨⟨(R u22 (R u20 Z875 20) 22),Z6813,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R Z7427 u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,(R u116 Z3108 116),(R (R Z5176 u42 42) u106 106)⟩,⟨⟨Z1264,(R Z6927 u70 70),Z1264,Z1264⟩,⟨Z2318,(R Z7768 u118 118),Z2318,Z2318⟩,(R u127 Z3261 127),Z5984⟩⟩,⟨⟨⟨Z194,Z6280,Z194,Z194⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z7126 u118 118),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R u116 (R u113 Z2624 113) 116),Z3703⟩,⟨⟨(R u79 Z647 79),(R Z6696 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1789 u33 33),(R Z7255 u118 118),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2955 113),(R (R Z4966 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6838,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2039,(R Z7576 u118 118),Z2039,Z2039⟩,(R u127 Z3154 127),(R (R Z5567 u42 42) u106 106)⟩,⟨⟨Z1294,(R Z6971 u70 70),Z1294,Z1294⟩,Z2352,(R u127 Z3295 127),(R Z6038 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6098 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1320,(R (R Z7021 u70 70) u104 104),Z1320,Z1320⟩,Z2465,Z3418⟩,⟨⟨(R u79 Z346 79),(R Z6444 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1496,(R Z7181 u104 104),Z1496,Z1496⟩,(R u49 Z2706 49),Z3842⟩,⟨⟨(R Z719 u70 70),(R Z6746 u118 118),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1829,(R Z7305 u118 118),Z1829,Z1829⟩,(R Z3016 u106 106),(R (R Z5019 u12 12) u76 76)⟩,⟨⟨(R u22 Z1082 22),(R Z6886 u70 70),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2214,Z7647,Z2214,Z2214⟩,Z3216,Z5779⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6164 u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1337,(R Z7061 u104 104),Z1337,Z1337⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3615⟩,⟨⟨(R u65 Z449 65),Z6556,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1545,Z7216,Z1545,Z1545⟩,(R u127 Z2837 127),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z6772 u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R Z7378 u104 104),Z1886,Z1886⟩,Z3068,(R (R Z5047 u12 12) u76 76)⟩,⟨⟨Z1171,(R Z6908 u70 70),Z1171,Z1171⟩,⟨(R (R Z2266 u12 12) u42 42),Z7696,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R u127 Z3249 127),(R (R Z5849 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6214,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1388,Z7109,Z1388,Z1388⟩,(R u116 (R u113 Z2570 113) 116),Z3651⟩,⟨⟨(R u79 Z551 79),(R Z6632 u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z7237,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,(R u116 (R u88 Z2903 88) 116),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨(R (R Z914 u81 81) u84 84),Z6820,(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),Z7434,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118)⟩,(R u116 Z3114 116),(R (R Z5447 u42 42) u106 106)⟩,⟨⟨Z1274,(R Z6936 u70 70),Z1274,Z1274⟩,⟨Z2328,(R (R Z7832 u104 104) u118 118),Z2328,Z2328⟩,(R u63 Z3266 63),(R Z6002 u104 104)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6292,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z7143 u118 118),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u113 Z2635 113),Z3735⟩,⟨⟨(R u79 Z658 79),(R Z6714 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,(R Z7263 u118 118),Z1799,Z1799⟩,Z2965,(R (R Z4975 u12 12) u76 76)⟩,⟨⟨(R u20 Z978 20),(R Z6846 u118 118),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2051 u38 38),Z7587,(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u127 Z3165 127),Z5581⟩,⟨⟨Z1298,(R Z6977 u70 70),Z1298,Z1298⟩,Z2377,Z3317,(R Z6050 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6108,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1325,Z7038,Z1325,Z1325⟩,Z2478,Z3510⟩,⟨⟨(R u88 Z396 88),Z6460,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z7187,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,(R u113 Z2743 113),Z3860⟩,⟨⟨(R u79 Z742 79),Z6752,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1846,Z7332,Z1846,Z1846⟩,(R u63 Z3023 63),(R (R Z5032 u12 12) u76 76)⟩,⟨⟨(R u22 Z1086 22),(R Z6891 u70 70),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2224,(R Z7667 u104 104),Z2224,Z2224⟩,(R Z3225 u118 118),(R (R Z5822 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z6174,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1341,Z7070,Z1341,Z1341⟩,(R u113 Z2530 113),Z3619⟩,⟨⟨Z459,(R Z6574 u104 104),Z459,Z459⟩,⟨(R (R Z1550 u86 86) u96 96),Z7222,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u127 Z2847 127),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R u15 Z762 15),Z6781,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z7391,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3094,(R (R Z5054 u12 12) u76 76)⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z6915 u70 70) u118 118),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2285,(R Z7725 u118 118),Z2285,Z2285⟩,(R u127 Z3253 127),Z5869⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6228 u118 118),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1393,(R Z7116 u118 118),Z1393,Z1393⟩,(R u113 Z2577 113),Z3666⟩,⟨⟨(R Z562 u76 76),Z6660,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1750 102),Z7242,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u49 Z2929 49),Z4900⟩,⟨⟨(R u20 Z925 20),Z6825,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z2024 u104 104),Z7443,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3120,Z5543⟩,⟨⟨(R Z1286 u81 81),(R (R Z6944 u70 70) u118 118),(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2338,(R u63 Z3270 63),Z6012⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6330,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1478,(R Z7157 u104 104),Z1478,Z1478⟩,(R u116 Z2681 116),Z3762⟩,⟨⟨Z671,(R Z6720 u70 70),Z671,Z671⟩,⟨(R Z1812 u97 97),(R Z7272 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2991 u42 42),(R (R Z4983 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z6854 u118 118),Z1023,Z1023⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z7621 u118 118),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3182,(R (R Z5680 u42 42) u106 106)⟩,⟨⟨Z1302,(R (R Z6985 u70 70) u104 104),Z1302,Z1302⟩,(R u102 Z2389 102),Z3323,(R Z6058 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6078 u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,(R (R Z6999 u70 70) u118 118),Z1307,Z1307⟩,(R u63 (R u15 Z2417 15) 63),Z3328⟩,⟨⟨(R u79 Z331 79),Z6408,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1483,(R Z7172 u118 118),Z1483,Z1483⟩,(R u116 Z2694 116),Z3773⟩,⟨⟨Z704,(R Z6727 u70 70),Z704,Z704⟩,⟨Z1818,(R Z7285 u118 118),Z1818,Z1818⟩,Z3004,(R (R (R (R Z4995 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨Z1064,Z6869,Z1064,Z1064⟩,⟨(R (R Z2130 u97 97) u106 106),Z7634,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3200,Z5704⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,Z7044,Z1330,Z1330⟩,(R Z2502 u104 104),Z3559⟩,⟨⟨(R u1 Z426 1),(R Z6488 u118 118),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1513 32),Z7193,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u22 Z2762 22),Z3874⟩,⟨⟨(R u79 Z747 79),(R Z6757 u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 Z1854 116),(R Z7341 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u127 Z3050 127),(R (R (R (R Z5038 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R (R u22 Z1097 22) u24 24),(R Z6900 u70 70),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2240,Z7677,Z2240,Z2240⟩,(R u63 Z3232 63),(R (R Z5841 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6192,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1371,Z7097,Z1371,Z1371⟩,(R u49 Z2546 49),Z3637⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z6588,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z7229,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,Z2859,Z4818⟩,⟨⟨(R u79 Z793 79),Z6806,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1923 u97 97),Z7422,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u116 Z3105 116),(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R Z1259 u17 17),(R Z6921 u70 70),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z7749 u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3258 127),Z5964⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6250,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u32 (R u20 Z1405 20) 32),(R Z7121 u104 104),(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,(R u116 (R u113 Z2621 113) 116),Z3691⟩,⟨⟨(R u15 Z634 15),(R Z6684 u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1775,Z7248,Z1775,Z1775⟩,(R u113 Z2947 113),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z961,Z6833,Z961,Z961⟩,⟨Z2036,(R Z7481 u118 118),Z2036,Z2036⟩,(R u127 Z3151 127),(R (R Z5559 u42 42) u106 106)⟩,⟨⟨Z1291,(R Z6965 u70 70),Z1291,Z1291⟩,Z2347,(R u127 Z3291 127),(R Z6032 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6088 u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,(R (R Z7016 u70 70) u104 104),Z1317,Z1317⟩,(R u127 (R u79 Z2446 79) 127),Z3380⟩,⟨⟨(R u79 Z341 79),Z6428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1493,Z7177,Z1493,Z1493⟩,(R u116 (R Z2698 u84 84) 116),Z3829⟩,⟨⟨Z713,Z6737,Z713,Z713⟩,⟨Z1823,Z7295,Z1823,Z1823⟩,Z3013,(R (R Z5016 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6883 u118 118),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2135 u97 97),Z7642,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3210,(R (R Z5768 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6150,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1334,Z7052,Z1334,Z1334⟩,(R u49 Z2514 49),Z3591⟩,⟨⟨(R u65 Z441 65),Z6516,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u22 Z1520 22),(R Z7200 u118 118),(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2806,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6762 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 Z1864 116),(R Z7355 u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u127 Z3061 127),(R (R Z5043 u12 12) u76 76)⟩,⟨⟨(R u88 Z1159 88),(R Z6905 u70 70),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2248,(R Z7690 u104 104),Z2248,Z2248⟩,(R u63 Z3241 63),(R (R Z5845 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,(R Z7105 u118 118),Z1381,Z1381⟩,(R u49 Z2550 49),Z3644⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6610,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z7233,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R (R Z2884 u24 24) u52 52),Z4878⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),Z6817,(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),Z7428,(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118)⟩,(R u116 Z3111 116),(R (R Z5177 u42 42) u106 106)⟩,⟨⟨Z1265,(R (R Z6930 u70 70) u118 118),Z1265,Z1265⟩,⟨Z2319,(R Z7777 u104 104),Z2319,Z2319⟩,(R u127 Z3263 127),Z5988⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6286 u118 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1443 u76 76) u96 96),Z7127,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u113 Z2632 113),Z3704⟩,⟨⟨(R u79 Z648 79),Z6700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z7256,Z1796,Z1796⟩,(R u113 Z2956 113),(R (R Z4969 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z6839,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2047,Z7577,Z2047,Z2047⟩,(R u127 Z3162 127),(R (R Z5568 u42 42) u106 106)⟩,⟨⟨Z1295,(R Z6972 u70 70),Z1295,Z1295⟩,Z2358,(R u127 Z3296 127),(R Z6040 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6100 u70 70),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1321,(R (R Z7029 u70 70) u118 118),Z1321,Z1321⟩,Z2471,Z3420⟩,⟨⟨Z353,Z6448,Z353,Z353⟩,⟨Z1497,Z7183,Z1497,Z1497⟩,(R u49 Z2707 49),Z3847⟩,⟨⟨(R Z721 u70 70),Z6747,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1831,Z7327,Z1831,Z1831⟩,(R Z3017 u106 106),(R (R Z5020 u12 12) u76 76)⟩,⟨⟨(R u22 Z1083 22),(R Z6888 u70 70),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2217,(R Z7650 u118 118),Z2217,Z2217⟩,Z3219,Z5785⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6168,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1338,Z7063,Z1338,Z1338⟩,(R u113 Z2525 113),Z3616⟩,⟨⟨(R u65 Z450 65),(R Z6562 u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1547 u86 86) u96 96),Z7217,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u127 Z2840 127),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u79 Z755 79),Z6774,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z7381 u104 104) u118 118),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,Z3071,(R (R Z5051 u12 12) u76 76)⟩,⟨⟨Z1174,(R (R Z6910 u70 70) u104 104),Z1174,Z1174⟩,⟨Z2273,(R Z7713 u104 104),Z2273,Z2273⟩,(R u127 Z3250 127),(R (R Z5852 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6216,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,Z7110,Z1389,Z1389⟩,(R u116 (R u113 Z2571 113) 116),Z3661⟩,⟨⟨(R u79 Z555 79),(R Z6636 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1735 u33 33) u38 38),Z7239,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,Z2912,(R (R Z4887 u42 42) u106 106)⟩,⟨⟨(R (R Z915 u81 81) u86 86),Z6821,(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z1977,(R Z7437 u104 104),Z1977,Z1977⟩,(R u116 Z3115 116),(R (R Z5492 u42 42) u106 106)⟩,⟨⟨(R Z1282 u81 81),(R Z6937 u70 70),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2329,(R Z7848 u118 118),Z2329,Z2329⟩,(R u63 Z3267 63),(R Z6004 u104 104)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6300,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1447,Z7144,Z1447,Z1447⟩,(R u113 Z2636 113),Z3739⟩,⟨⟨(R u79 Z659 79),(R Z6715 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,Z7264,Z1800,Z1800⟩,(R Z2988 u42 42),(R (R Z4976 u12 12) u76 76)⟩,⟨⟨(R u20 Z984 20),(R Z6849 u104 104),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2053 u38 38),Z7596,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u127 Z3166 127),(R (R Z5591 u42 42) u106 106)⟩,⟨⟨Z1299,(R (R Z6980 u70 70) u118 118),Z1299,Z1299⟩,(R u102 Z2382 102),Z3318,(R Z6052 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6120,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1326,Z7040,Z1326,Z1326⟩,Z2479,Z3512⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z6468 u104 104),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u32 Z1504 32),Z7189,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u113 Z2744 113),Z3861⟩,⟨⟨(R u79 Z743 79),Z6753,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u116 Z1847 116),Z7333,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u63 Z3024 63),(R (R Z5033 u12 12) u76 76)⟩,⟨⟨(R u22 Z1093 22),(R Z6892 u70 70),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2230,(R Z7668 u104 104),Z2230,Z2230⟩,Z3226,Z5828⟩⟩,⟨⟨⟨Z88,Z6176,Z88,Z88⟩,⟨Z1343,Z7071,Z1343,Z1343⟩,(R u113 Z2531 113),Z3620⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6576 u104 104),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z7225 u118 118),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u127 Z2849 127),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6782,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u102 Z1901 102),(R Z7397 u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R Z3095 u52 52),Z5128⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z6916 u70 70),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z7732 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u127 Z3254 127),Z5935⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6232,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1394,Z7117,Z1394,Z1394⟩,Z2594,Z3668⟩,⟨⟨Z618,(R Z6668 u118 118),Z618,Z618⟩,⟨(R u102 Z1751 102),Z7243,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u49 Z2932 49),(R (R Z4907 u12 12) u76 76)⟩,⟨⟨(R u20 Z926 20),(R Z6827 u118 118),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2025 u104 104),(R Z7446 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3124,(R (R Z5544 u42 42) u106 106)⟩,⟨⟨(R Z1287 u81 81),(R Z6945 u70 70),(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2339,(R u63 (R u32 Z3271 32) 63),Z6016⟩⟩,⟨⟨⟨(R u22 Z255 22),(R Z6342 u118 118),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1479,(R Z7161 u118 118),Z1479,Z1479⟩,(R u116 Z2684 116),Z3763⟩,⟨⟨Z688,(R Z6721 u70 70),Z688,Z688⟩,⟨(R Z1813 u97 97),(R Z7273 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2992,(R (R (R (R Z4984 u12 12) u42 42) u76 76) u106 106)⟩,⟨⟨(R u22 Z1025 22),(R Z6861 u118 118),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z7625 u118 118),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3194,(R (R Z5689 u42 42) u106 106)⟩,⟨⟨Z1303,(R Z6987 u70 70),Z1303,Z1303⟩,Z2390,Z3324,(R Z6062 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21054 ok21054)
