import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s11151 : Store4 := (node (node (node (node (node (lf 90119) (lf 99740291179273090748661770) (lf 7516717080) (lf 801722105317441556)) (node (lf 48930482233353) (lf 138003542139091) (lf 7516717096) (lf 972868786225610790)) (node (lf 33538124849165) (lf 8389566517) (lf 112155286896704) (lf 33538124849165)) (node (lf 31339638497305) (lf 3326245) (lf 765686708812726280) (lf 31339638497305))) (node (node (lf 11208302727) (lf 51132727140365) (lf 85769423487004) (lf 846767993437601828)) (node (lf 121506572230805) (lf 139103322218715) (lf 138546787516456) (lf 103366441533496)) (node (lf 31339638579237) (lf 8255135803) (lf 138553498501192) (lf 31339638579237)) (node (lf 1126003273486385306) (lf 3359063) (lf 747678904554258444) (lf 1126003273486385306))) (node (node (lf 9887797121270128132100) (lf 119861130453138) (lf 85769423683612) (lf 846777889042399268)) (node (lf 1318945) (lf 778319) (lf 138546787123244) (lf 13556645962)) (node (lf 64325524299797) (lf 1056887) (lf 11946156082) (lf 64325524299797)) (node (lf 68723839311901) (lf 3187075) (lf 93463857414156) (lf 68723839311901))) (node (node (lf 810733704834072708) (lf 119311441649815) (lf 4295327784) (lf 120952453726244)) (node (lf 31338833174565) (lf 68727060930605) (lf 837768491032854580) (lf 950380)) (node (lf 135802102669479) (lf 2105569) (lf 74772159496200) (lf 135802102669479)) (node (lf 96718788228421268288241696) (lf 100059182366744) (lf 120952453726220) (lf 96718788228421268288241696)))) (node (node (node (lf 1204357) (lf 119860593524939) (lf 123158993141784) (lf 846758099175309332)) (node (lf 84628054252200188107210760) (lf 138003542139035) (lf 15032975400) (lf 11409162282)) (node (lf 1400999) (lf 2023607) (lf 112157702848576) (lf 1400999)) (node (lf 1531963) (lf 3350935) (lf 828737103596027912) (lf 1531963))) (node (node (lf 13356032135) (lf 1802445) (lf 85766202294300) (lf 828755793682972708)) (node (lf 121508719730837) (lf 139103322218701) (lf 123157382332460) (lf 115461069619256)) (node (lf 64325524299827) (lf 138555311210682) (lf 123158993436748) (lf 64325524299827)) (node (lf 35738222026797) (lf 3318163) (lf 294924) (lf 35738222026797))) (node (node (lf 10403094675) (lf 5973368853) (lf 123155771883548) (lf 101162854842404)) (node (lf 1319069) (lf 1827023) (lf 927853678659469356) (lf 14496235600)) (node (lf 103915996995733) (lf 2105595) (lf 655423) (lf 103915996995733)) (node (lf 68723570745373) (lf 3359103) (lf 12348489740) (lf 68723570745373))) (node (node (lf 98966516703364) (lf 9076798002144061472918) (lf 7516553256) (lf 7785512996)) (node (lf 1333096278779002888) (lf 1957999) (lf 918833285130944564) (lf 1333096278779002888)) (node (lf 1107986675685277846) (lf 3178765) (lf 81372987424776) (lf 1107986675685277846)) (node (lf 614467) (lf 15032746008) (lf 801722100888141844) (lf 614467)))) (node (node (node (lf 80273610948740) (lf 119860593516682) (lf 123159664312344) (lf 118757188632596)) (node (lf 6107389979) (lf 138003407790235) (lf 112157702848552) (lf 972870985248866346)) (node (lf 92487031319406406334308386) (lf 16577667257) (lf 117655261069376) (lf 92487031319406406334308386)) (node (lf 103916399583387) (lf 3506497) (lf 9127460872) (lf 103916399583387))) (node (node (lf 9740205152082650513412) (lf 44535523156041) (lf 85769423519772) (lf 972870983906312228)) (node (lf 990895282853224602) (lf 1135030266232520908) (lf 123157516566572) (lf 12348981304)) (node (lf 33538930286629) (lf 68727329366077) (lf 138553498501232) (lf 33538930286629)) (node (lf 33539064504349) (lf 3285391) (lf 7784923148) (lf 33539064504349))) (node (node (lf 14161207443) (lf 7852499033) (lf 918820093407363100) (lf 103361341259812)) (node (lf 352291) (lf 942187) (lf 113257214492716) (lf 118761349382226)) (node (lf 101167217918100) (lf 2056431) (lf 14496292952) (lf 101167217918100)) (node (lf 103916332548252) (lf 2953117720) (lf 972880879511109644) (lf 103916332548252))) (node (node (lf 5838921751) (lf 5973401625) (lf 123157382332456) (lf 101166210285606)) (node (lf 12550758539) (lf 1958095) (lf 123157382823988) (lf 12550758539)) (node (lf 35737953558581) (lf 3424537) (lf 846751500763168776) (lf 35737953558581)) (node (lf 98531217821735768159698950) (lf 918833285130780696) (lf 81369229459476) (lf 98531217821735768159698950)))) (node (node (node (lf 2483200005) (lf 59929625469003) (lf 85766202261532) (lf 7748542319452104507412)) (node (lf 8043618171440365453450) (lf 68725718605901) (lf 117655261069352) (lf 846774594265645106)) (node (lf 102266662445202) (lf 140753998905528) (lf 123158993141832) (lf 102266662445202)) (node (lf 138001260109995) (lf 3162443) (lf 972852292208951304) (lf 138001260109995))) (node (node (lf 5033517067) (lf 1513254010252525640) (lf 9297969746852769595420) (lf 846774590507466788)) (node (lf 1319063) (lf 1135030266232406172) (lf 102262098051116) (lf 12617416764)) (node (lf 64325255864357) (lf 141304224522429) (lf 14966489108) (lf 64325255864357)) (node (lf 35738221977629) (lf 3539313) (lf 91267250044940) (lf 35738221977629))) (node (node (lf 1220629) (lf 1531287651155116114) (lf 123155772211228) (lf 14496235556)) (node (lf 10773132748219717271556) (lf 7315742795) (lf 15033303084) (lf 14496399448)) (node (lf 101717107957927) (lf 8658067521) (lf 1826932) (lf 101717107957927)) (node (lf 138551150149788) (lf 112155286634520) (lf 14496235532) (lf 138551150149788))) (node (node (lf 963870385950048390) (lf 15034163414) (lf 100063074762792) (lf 115459861659686)) (node (lf 59926403964965) (lf 7986913395) (lf 1008919578443104310) (lf 59926403964965)) (node (lf 35737953558553) (lf 3195173) (lf 6936723444023752441864) (lf 35737953558553)) (node (lf 14362927238) (lf 123157516566552) (lf 91269397528596) (lf 14362927238))))) (node (node (node (node (lf 155659) (lf 99740291233316286277107722) (lf 112155286896664) (lf 6936804515414115024916)) (node (lf 48932092846089) (lf 121510733439131) (lf 138546787123240) (lf 828755797172748330)) (node (lf 59927477723173) (lf 1675407238955417652) (lf 15032975424) (lf 59927477723173)) (node (lf 35737953443865) (lf 3424553) (lf 765686710691774472) (lf 35737953443865))) (node (node (lf 13355786375) (lf 59928820162573) (lf 1134992876326158364) (lf 11140382756)) (node (lf 121508719730843) (lf 123709890977949) (lf 837768490630152236) (lf 846777892263657528)) (node (lf 64325255864371) (lf 16980599003) (lf 1008919579919499340) (lf 64325255864371)) (node (lf 1126002723126591642) (lf 3424599) (lf 93461307228172) (lf 1126002723126591642))) (node (node (lf 1319049) (lf 14363025554) (lf 1134992876326354972) (lf 12348489764)) (node (lf 2214830105) (lf 1843423) (lf 112155286896684) (lf 120959835799626)) (node (lf 64324987297813) (lf 1007735) (lf 12348809272) (lf 64324987297813)) (node (lf 33538661785629) (lf 3219847) (lf 972870983906312204) (lf 33538661785629))) (node (node (lf 85771907383428) (lf 118211661586583) (lf 4832198696) (lf 7248412708)) (node (lf 22542605918217) (lf 62129722466349) (lf 918833285130879028) (lf 990902974870585418)) (node (lf 100617327796375) (lf 3187075) (lf 972852292208394248) (lf 100617327796375)) (node (lf 11806492703664705601568) (lf 4295327768) (lf 7248412684) (lf 11806492703664705601568)))) (node (node (node (lf 1138823) (lf 981897982156300426) (lf 112157702848536) (lf 846758101591228436)) (node (lf 84628054252200188107194376) (lf 138003407855819) (lf 7516782632) (lf 11409391658)) (node (lf 1958059) (lf 16577650871) (lf 123159127375936) (lf 1958059)) (node (lf 103916399648939) (lf 3408193) (lf 828737105475076104) (lf 103916399648939))) (node (node (lf 1122313) (lf 131405532717255) (lf 85766739165212) (lf 846770192460890148)) (node (lf 846764701413228692) (lf 123709890863261) (lf 98963563118636) (lf 118759604551736)) (node (lf 29140480991253) (lf 68727732084845) (lf 123159127654478) (lf 29140480991253)) (node (lf 35738222026781) (lf 3514795) (lf 5369004044) (lf 35738222026781))) (node (node (lf 12013707411) (lf 7852499027) (lf 85769423749148) (lf 12616957988)) (node (lf 15100813469) (lf 141302345474265) (lf 123158993141804) (lf 14764703824)) (node (lf 103916265447573) (lf 2105591) (lf 778320) (lf 103916265447573)) (node (lf 103916399665309) (lf 3383707) (lf 101160438923276) (lf 103916399665309))) (node (node (lf 1237015) (lf 9076798001593970114710) (lf 819754091852234792) (lf 765703203366191142)) (node (lf 10994736881380184383522) (lf 7584211051) (lf 123157382496308) (lf 10994736881380184383522)) (node (lf 1107986675685179542) (lf 3293453) (lf 666607518889443336) (lf 1107986675685179542)) (node (lf 680003) (lf 7516553240) (lf 828743699055018004) (lf 680003)))) (node (node (node (lf 872488965) (lf 1679437) (lf 15033303064) (lf 120956211920916)) (node (lf 12550643867) (lf 9224371956933029675162) (lf 123159127375912) (lf 6936804531906789441586)) (node (lf 102816619602099) (lf 2105561) (lf 119854284357696) (lf 102816619602099)) (node (lf 138001394393259) (lf 3522881) (lf 118756383326216) (lf 138001394393259))) (node (node (lf 9195012228) (lf 62127843434573) (lf 1134992876326191132) (lf 93465736462372)) (node (lf 270359) (lf 1008927827197264028) (lf 100063074762796) (lf 101162318168120)) (node (lf 33538930286613) (lf 114852675792889672658288700) (lf 9127583752) (lf 33538930286613)) (node (lf 33539064438813) (lf 3375473) (lf 765703198936973324) (lf 33539064438813))) (node (node (lf 12013756563) (lf 6241853461) (lf 1008919576698273820) (lf 103361878130724)) (node (lf 417827) (lf 13060808272824844697634) (lf 123159664312364) (lf 120960372670546)) (node (lf 103366241173652) (lf 2023663) (lf 14967046232) (lf 103366241173652)) (node (lf 138551150198964) (lf 98959536488472) (lf 103361341259788) (lf 138551150198964))) (node (node (lf 14429642899) (lf 48934106505241) (lf 100059853537320) (lf 828753596270444582)) (node (lf 12483649674) (lf 1657395039200723052) (lf 918834384642506806) (lf 12483649674)) (node (lf 31339772813353) (lf 3490073) (lf 9127100424) (lf 31339772813353)) (node (lf 118211393151111) (lf 123157382332440) (lf 81371108507668) (lf 118211393151111)))) (node (node (node (lf 10000343173) (lf 51132458688525) (lf 85766739132444) (lf 990873288056635412)) (node (lf 1286173) (lf 8389369933) (lf 119854284357672) (lf 11946033202)) (node (lf 102266796662930) (lf 2056315) (lf 112157702848584) (lf 102266796662930)) (node (lf 138001260109979) (lf 3342673) (lf 74774039101448) (lf 138001260109979))) (node (node (lf 11476885643) (lf 6107619411) (lf 837755296893321244) (lf 11945787428)) (node (lf 1269911) (lf 1826911) (lf 112155286831148) (lf 103361341423676)) (node (lf 64325255864341) (lf 140754468946140) (lf 778276) (lf 64325255864341)) (node (lf 68723839311925) (lf 3277173) (lf 828755793682972684) (lf 68723839311925))) (node (node (lf 29139004497941) (lf 103367511432038939215151126) (lf 1135030261869674524) (lf 884772)) (node (lf 10773132750418740527108) (lf 7315742763) (lf 138553498501164) (lf 14496464984)) (node (lf 101717107957911) (lf 8657969217) (lf 74769206706184) (lf 101717107957911)) (node (lf 532543) (lf 15032713240) (lf 14764703756) (lf 532543))) (node (node (lf 31337759285257) (lf 1794139) (lf 4832362536) (lf 118758396592166)) (node (lf 33538124898317) (lf 7852679251) (lf 123157517041718) (lf 33538124898317)) (node (lf 31339772715033) (lf 3227941) (lf 91268592222216) (lf 31339772715033)) (node (lf 44535120453641) (lf 918836583665713176) (lf 6936777493816350752788) (lf 44535120453641))))) (node (node (node (node (lf 1106053) (lf 120410416455883) (lf 15032975384) (lf 101165002326036)) (node (lf 84628054252200188107210772) (lf 138003542139083) (lf 112155286896680) (lf 7969840210036866383914)) (node (lf 59926403915789) (lf 7986667575) (lf 927853678659469376) (lf 59926403915789)) (node (lf 12416639157) (lf 3162411) (lf 6936804508817045258248) (lf 12416639157))) (node (node (lf 11208417415) (lf 59929625468941) (lf 810733698323677212) (lf 91264834125860)) (node (lf 121506840682645) (lf 139103053766861) (lf 98960341893164) (lf 846777892800528440)) (node (lf 33538661834789) (lf 16980598971) (lf 1008923977966075980) (lf 33538661834789)) (node (lf 1548349) (lf 3359067) (lf 101158828146700) (lf 1548349))) (node (node (lf 1310856) (lf 14631461010) (lf 918820090991411228) (lf 101160438923300)) (node (lf 4362346525) (lf 1827035) (lf 15032975404) (lf 13556875338)) (node (lf 103916265447603) (lf 1007727) (lf 12617244732) (lf 103916265447603)) (node (lf 68723570810925) (lf 3391869) (lf 93465736462348) (lf 68723570810925))) (node (node (lf 98966516703378) (lf 9076798002144061571270) (lf 112155286667304) (lf 7785283620)) (node (lf 31338833174537) (lf 68726792233005) (lf 123157382430772) (lf 120954064437328)) (node (lf 828762948696850582) (lf 3211529) (lf 74774038544392) (lf 828762948696850582)) (node (lf 11806492703664705568800) (lf 112155286667288) (lf 118754504278028) (lf 11806492703664705568800)))) (node (node (node (lf 1204359) (lf 113263389532298) (lf 123159127375896) (lf 9932767252)) (node (lf 3959660571) (lf 120410684874907) (lf 927853678659469352) (lf 990885382684540970)) (node (lf 1958055) (lf 2023641) (lf 113257214492736) (lf 1958055)) (node (lf 103916399648923) (lf 3440961) (lf 103363220307976) (lf 103916399648923))) (node (node (lf 40134926082057) (lf 130856783569098) (lf 963856087935975452) (lf 11408850980)) (node (lf 990879889489084564) (lf 139103322218653) (lf 1135006070465789996) (lf 120958627840056)) (node (lf 64324987412517) (lf 70926889558125) (lf 1135030265225117774) (lf 64324987412517)) (node (lf 68723839311931) (lf 3162467) (lf 118753161674764) (lf 68723839311931))) (node (node (lf 14161191059) (lf 6241804309) (lf 7600977378459460927516) (lf 103359462211620)) (node (lf 1843361) (lf 1153045214564941984) (lf 112157702848556) (lf 884816)) (node (lf 103366442524850) (lf 2105583) (lf 14093639762) (lf 103366442524850)) (node (lf 139100906021045) (lf 85764859985944) (lf 101162317971468) (lf 139100906021045))) (node (node (lf 3691192343) (lf 1777753) (lf 98960341893160) (lf 765703203903062054)) (node (lf 10994736873683535806474) (lf 7584211047) (lf 1008918478797242420) (lf 10994736873683535806474)) (node (lf 1107986125593821334) (lf 3326221) (lf 765686706262540296) (lf 1107986125593821334)) (node (lf 1630279) (lf 819754091852234776) (lf 846758097832935444) (lf 1630279)))) (node (node (node (lf 2483101701) (lf 59928820162635) (lf 138553498501144) (lf 9932996628)) (node (lf 14698127515) (lf 1810525) (lf 113257214492712) (lf 828760195756130354)) (node (lf 102266796671155) (lf 2105529) (lf 15033303104) (lf 102266796671155)) (node (lf 138001394393243) (lf 3547567) (lf 9127690248) (lf 138001394393243))) (node (node (lf 2885787659) (lf 62127843434569) (lf 6862999529118679597084) (lf 93466273333284)) (node (lf 221207) (lf 1135030266232520860) (lf 102258876825644) (lf 101162855268408)) (node (lf 64325524332597) (lf 114852675792889672121417788) (lf 778252) (lf 64325524332597)) (node (lf 68723570860077) (lf 3457393) (lf 972868784883023884) (lf 68723570860077))) (node (node (lf 14161240211) (lf 7852466197) (lf 927827292662120476) (lf 655396)) (node (lf 29140078370853) (lf 7986798631) (lf 117655261069356) (lf 14093811794)) (node (lf 103366442524820) (lf 1958111) (lf 884831) (lf 103366442524820)) (node (lf 1135011022429913244) (lf 100059182333976) (lf 13556596748) (lf 1135011022429913244))) (node (node (lf 14429642887) (lf 5973286937) (lf 918834384642424872) (lf 828753598149492774)) (node (lf 33538124898341) (lf 13577380161132323242064) (lf 123157516648502) (lf 33538124898341)) (node (lf 31339772813337) (lf 3490077) (lf 74772159692808) (lf 31339772813337)) (node (lf 117661570228358) (lf 100059853537304) (lf 81371645378580) (lf 117661570228358)))) (node (node (node (lf 2617319431) (lf 59928551710733) (lf 918820090991149084) (lf 81371645739028)) (node (lf 85837127663781805736280084) (lf 8389369885) (lf 15033303080) (lf 11946328114)) (node (lf 1482805) (lf 8389615707) (lf 123159127375944) (lf 1482805)) (node (lf 138001260044443) (lf 3162451) (lf 972852293551194120) (lf 138001260044443))) (node (node (lf 13624369291) (lf 102158438020456222074355730) (lf 1008908581581832220) (lf 97861903990820)) (node (lf 1826971) (lf 778331) (lf 15032909868) (lf 103361878294588)) (node (lf 33538661720085) (lf 140754468946108) (lf 11140849702) (lf 33538661720085)) (node (lf 35738221912093) (lf 3252619) (lf 846770192460890124) (lf 35738221912093))) (node (node (lf 1946361877) (lf 103367511432038939215052822) (lf 98959536521256) (lf 950308)) (node (lf 1368103) (lf 7181262891) (lf 138546787516460) (lf 14764834908)) (node (lf 135802102669491) (lf 2105597) (lf 765686706262343688) (lf 135802102669491)) (node (lf 11806208975238779568160) (lf 7516520472) (lf 884748) (lf 11806208975238779568160))) (node (node (lf 48929945329673) (lf 104576584825608357357961242) (lf 112155286831144) (lf 11141021734)) (node (lf 59927477723179) (lf 7852679219) (lf 123157785083962) (lf 59927477723179)) (node (lf 35737953542185) (lf 3260709) (lf 747672310303211528) (lf 35737953542185)) (node (lf 48933703852041) (lf 112155286831128) (lf 97866467393556) (lf 48933703852041))))) (node (node (node (node (lf 1138821) (lf 120410282221707) (lf 927853678659469336) (lf 828743703081713684)) (node (lf 84628054252196339615170568) (lf 121510733373595) (lf 113254932742184) (lf 846770195682263082)) (node (lf 59927477723149) (lf 2023639) (lf 123158993141824) (lf 59927477723149)) (node (lf 12416630964) (lf 3162419) (lf 101164197019656) (lf 12416630964))) (node (node (lf 13355901063) (lf 1679562) (lf 837755296490553372) (lf 91266713174052)) (node (lf 121508719763613) (lf 121510733389981) (lf 98960878764076) (lf 12348686392)) (node (lf 33538661834773) (lf 16846119099) (lf 1008926176989364300) (lf 33538661834773)) (node (lf 35738222026805) (lf 3490139) (lf 103358119837708) (lf 35738222026805))) (node (node (lf 10134659219) (lf 7852466259) (lf 927827290380369948) (lf 101162317971492)) (node (lf 4362346521) (lf 1827031) (lf 7516782636) (lf 14093533264)) (node (lf 101716973740181) (lf 115457138689183988937637950) (lf 13288333382) (lf 101716973740181)) (node (lf 68723570810909) (lf 3416479) (lf 846777889042399244) (lf 68723570810909))) (node (node (lf 98966046916740) (lf 9076798002144061571222) (lf 15032746024) (lf 118754504278052)) (node (lf 31338833158153) (lf 13429788191944845393964) (lf 1135006070465888308) (lf 31338833158153)) (node (lf 1107986675685277862) (lf 3293449) (lf 666607514057605128) (lf 1107986675685277862)) (node (lf 581699) (lf 113254932512792) (lf 765693303332306964) (lf 581699)))) (node (node (node (lf 1204363) (lf 119860459298954) (lf 113257214492696) (lf 115458653700116)) (node (lf 6107144219) (lf 138003407855771) (lf 123158993141800) (lf 93465736773674)) (node (lf 15973302438) (lf 2023609) (lf 123159664312384) (lf 15973302438)) (node (lf 138001394393267) (lf 3473729) (lf 846751503984590856) (lf 138001394393267))) (node (node (lf 9740061028098481635332) (lf 130856783569094) (lf 123155771654172) (lf 93463857414180)) (node (lf 8117414157133615939732) (lf 139103053652125) (lf 100059853537324) (lf 12348915768)) (node (lf 64324987412501) (lf 68727329366109) (lf 123159664525398) (lf 64324987412501)) (node (lf 33539064504365) (lf 3244397) (lf 7248052236) (lf 33539064504365))) (node (node (lf 12013723795) (lf 7852417045) (lf 1008918477186629660) (lf 972880879511109668)) (node (lf 303139) (lf 1153045214564909216) (lf 123159127375916) (lf 950352)) (node (lf 846777897163571348) (lf 2056439) (lf 14966997074) (lf 846777897163571348)) (node (lf 139100905971869) (lf 123155771523096) (lf 103359462211596) (lf 139100905971869))) (node (node (lf 5838675991) (lf 5973401673) (lf 918833285130780712) (lf 6936804525309719674918)) (node (lf 90068884532266470469812234) (lf 7584211023) (lf 1008919578308886580) (lf 90068884532266470469812234)) (node (lf 1515577) (lf 3375385) (lf 828737101985251336) (lf 1515577)) (node (lf 47834058006599) (lf 98960341893144) (lf 9932406804) (lf 47834058006599)))) (node (node (node (lf 2483134469) (lf 44535388921869) (lf 85764860084252) (lf 9933062164)) (node (lf 14698373275) (lf 6241869853) (lf 123159664312360) (lf 103366038880306)) (node (lf 100067639189650) (lf 1777849) (lf 138553498501184) (lf 100067639189650)) (node (lf 102816351084699) (lf 3162439) (lf 9127755784) (lf 102816351084699))) (node (node (lf 5033271307) (lf 62127843418185) (lf 810733699129049116) (lf 828760191729549348)) (node (lf 1319067) (lf 1135028616763637916) (lf 123157785034796) (lf 12617121852)) (node (lf 31339638464533) (lf 139105067049149) (lf 9932890132) (lf 31339638464533)) (node (lf 35738221977645) (lf 3482023) (lf 91266713174028) (lf 35738221977645))) (node (node (lf 14161436819) (lf 7852498965) (lf 1008923974744850460) (lf 14093533220)) (node (lf 10773096719422698307588) (lf 6912794663) (lf 119854284357676) (lf 120960775323736)) (node (lf 31339772796967) (lf 1153058960071049438) (lf 950367) (lf 31339772796967)) (node (lf 138551150198940) (lf 4295295000) (lf 655372) (lf 138551150198940))) (node (node (lf 14429905047) (lf 15101272279) (lf 123157516566568) (lf 11140726822)) (node (lf 24741897609229) (lf 1657395039200723024) (lf 123157516714038) (lf 24741897609229)) (node (lf 35737953558569) (lf 3178789) (lf 74774038741000) (lf 35737953558569)) (node (lf 13826056326) (lf 918834384642424856) (lf 6272640663966070390804) (lf 13826056326)))) (node (node (node (lf 10134560903) (lf 59929625501773) (lf 123155771621404) (lf 972858890620960788)) (node (lf 85837127663781805736280076) (lf 123709890977997) (lf 138553498501160) (lf 97864320155698)) (node (lf 33538930286643) (lf 8389615675) (lf 15033303112) (lf 33538930286643)) (node (lf 1126003273486450842) (lf 3424597) (lf 81366276538380) (lf 1126003273486450842))) (node (node (lf 13624500363) (lf 14631485651) (lf 123155771818012) (lf 97864319909924)) (node (lf 122056529363094) (lf 778327) (lf 7516717100) (lf 972880880853516348)) (node (lf 64325524299813) (lf 1153060609606779068) (lf 11409285162) (lf 64325524299813)) (node (lf 68723839311917) (lf 3449251) (lf 11408850956) (lf 68723839311917))) (node (node (lf 3556974613) (lf 119311441748167) (lf 100059182366760) (lf 118753162035236)) (node (lf 12215181446) (lf 68727060930637) (lf 819754092523339828) (lf 14764900444)) (node (lf 101717107859607) (lf 17249050849) (lf 828737101985054728) (lf 101717107859607)) (node (lf 11806492703664705601592) (lf 98959536521240) (lf 950284) (lf 11806492703664705601592))) (node (node (lf 48932092846101) (lf 121510733439179) (lf 15032909864) (lf 972868784883367974)) (node (lf 59926403964941) (lf 8389566579) (lf 1008923976758116410) (lf 59926403964941)) (node (lf 35737953542169) (lf 3309861) (lf 747672312182259720) (lf 35737953542169)) (node (lf 50033081294923) (lf 15032909848) (lf 801722102901522452) (lf 50033081294923))))))
set_option maxRecDepth 524288 in
private def p11151 : Prog := (q (q (ReplayFast.packedGroup 6 0xf3a10ac4a30235015610c8055042a089436243c7853a0f1a2c0c0570489142e20282350819128e1aa804f0e5101862c08060884f0ffc061843e867f145428582330a0d0ab6118873083b70ab40e7833e813b017406381c1053a076c1c6839106e20dd404e41a7834e10940d584a2834f06e40d384268e630174306409d813a021231ec351069a073c19e43218862070426e427d86aa011c03141c7838e10a2134c14b06790246190809104f901d603a8268871709a41c5826487cf0f9c11883e4899f131426782310995096e0e0842e80e301c412d4111822219942f8812f0c791cbe11d825a8e5b0324164438b80e609121b9c3730e350c760ed838b06391cae11a850a8e53014c05f4723846a133a17fc07702d502d6029872281670bfc169408b83160542043c08b0166021a04ec0b5013911e61ee848102f211e2376c0c70dd91c9e152833a8e4b196432a81fd0ae51c7e04b81a2804b009438f4261804e09840fc4723831a0462005c007001600ca390c17f08c11c7e0af80de8907064407940ab819202aa0fbc02303ed106624181c9083111ae00b846a8bff033c2ff403581fe00d238ec1bd07890efe06583be8d2703143494019819e0062076c1d303b2024c0d14035806a0b6c076470784fe083a34fc30b0e0d187615382448b37148413a84148b03032405f45618b0215842cd82010ae90446088812b02861a7a088c1110c390b2616480be8e37031c0424719869a0d4419d471781920112378c2550ab10236062808c83e3033c00c86f103e1153e1198492858f003c003806285870b0c1638278809b01342a7432f81fe0cba38ac03f04210e3e17b80ea86670d6c0ef42f785ee0e3a162c38b0665013616382c5009a09020fac02303e90686193809703411c4e02882428e2302dc02246c386c20eca2ffc1050031160e07b858285630ac404a82b8843b062c08c4111825a17fa01bc03705b20442077c2db01fe03ba088c21d02210d2e1a7834b067911b618586c288d7041406b432f85b60cba1afc35f08d50b7601a80408407008c0fc403980720b7410143d386fa0eb4181435f86be05dc0bd83ee86bf0f4c0bc846c8527025c193829285530d7c154470f819a0b3a361c07704d5015610c82150d85014602a8051017d1c3604981cb01551c2e04980be8e130bc4117433580f202fa18ec31d06691c1e03b82688e0b008c1db470380360e5400846fd86e20e3407540678036019a154c2a905990eae1ba8390813f0d7c1d5408d811a06ac04f469383821a4a37ac35902460ec619a838b87620e2a373c35b0dcd1bce1af82a907651bb60f0837301111b9e1e283bb05e9170608285c08b87170c08286908d270d6409144f3820a18dc173c69305cd0f2e102822c8557032c15582cc878f017404e43c5818a0f061ad8122877f0a8c16643ab855a0eaa1ddc39307710ece06682cc8757032c166437386e60e421d4c23b04f90e9e1148227040a0ad21cac01f017d08f633d86fc843713cc3654215843a086a0edc1db0de9080608286f283e30b74376401381fe004a00cc0190765079610a86e681d7076c0f240d181a203aa076c0d101d904460f4820081b3033c06c40db819e036a069c0d3022107860ed81e083bf076c0ef41dd83b607720f3c1e703e107ae0f5823c87270e541c9437587560dd21c4c3ab074d0dce1d5837287030e241c0436d87120db21b5c3a906d50e7e1df839e87470efc1d143b1878e0f121d2c3cb07490e861e583a0875b0ec41dd42d387820b4a1cec3c107390b4e1d682d28d2b033c34a427d857a09f212dc2bf04b5097615f825c8a4708dc291420383d2080a117c2c9045d09ae163826a84d30b1c1344267858e099a132c2c704c90a4e1628292859b0b0c1664069858e01a2380c0a900c90dc61df83708bf317e433e4383877e0e0a33cc6790cf91b46192811a8cf719ec12382550c1d19ee368824f0c2117e633d82550bf119e633c824f0bf11bfe06281ab011a0272369c24f0da51446288823b0a251bf630b86db04921b5237dc05704851be602682448043008406f46f7864a067a1b3c3a906cd0ede00d8032876b00fc07940ef81a200d407742198bb6177410c85d486d30e141b4421b84361b7217bc3b7076a0bda37ac35903c1004e01a80128de70b6c06880350c6e03b4378c38506ed1bbe187831506ad1bb601c80ec870f0f041c346718ce2188e07380e50c4519c633880e30c851bae0ac81e28dd31b3436086e7843a175a116c2c9045913ce36682250bad0f0e162832706ad0de602b811686cb060c0bd84f2806300c41bc83c306c91a5609f810301b51a4e1d7837a865f0cbc11282e68027004c11180408c6f033c00b810501b50ef6067813f01ea036a1d7c3bd075d0f26185807702d10ece0a180da80d30c2c03b826680cb01a40048064859f0b0c1674399861a0c4c1ab4049807e0832023c049008e02fa116c2f104590d1e1a382f707920f2c1d9439787820e621b1c363072d0e161e083848b3f167c2d3814b0b4902b606480ac80eb01cc03a801083c700a406f412383b6078a090c1470096045a06bc0cf01ad047e08f86930246194c0908698823f18dc09a811f026218fa091c123027218e2349c6930c6f1a54094813f0c6d1a5632481250d291a4e3208693025a1a92291c2350a45147611b82330a39) (q (ReplayFast.packedGroup 6 0xdb41c0853b020a005c31b85ff05ba1a5408e812d0a6e14fc2a285410096087200fc2fd025a034a000c5550002000e11185348003155429d80030a8e07ec299801f06ee0dfc1b1836b0a6a0b0415f8105002e0b74020853f0002079c16b81090a79007e2aa853b057614d42ff80170c6e14dc34a811d025a006c1db85450a820a0c00f80b500c1018e14180628007097c2a68003049e14da001c25f0a9a155429d87050a6614d400a82fb057a0afc08282b106ee0dfc1ce836b03d6000c02042b18c6e11ac09c812d01c6150c2a086eb0a79097e12f855103fa14cc01182b1076e14da158c25f04aa154212fc25f03f2003412142ad86120d5a01fc03f041d09ae1358143025a17f213ec19301e509ae2f7812f0c75098e19281a283ff0bc40ff822c842f0d04075421586ba0cea013c263004e07e20ffc3b5021d076e1b082ce81830ac405582b880d70c2c17f4005800a01ac228408985e20842035c005018200ac1a88355069a0ba41368043042a1bcc0ed83b3052a0a84085833d04ee0bc40d281cd00160a0c13e84fb041a02640f280bf00d6085c044840703fe01d41f2808d830612ea044c26b0d4e022428482350a09022622280c503ba0e341c8837107060dd404480e907ce0fec2b48105011909ae2018501092e146a10bc2e309220ab420e82f708f908560608043000a0d54005828305e207dc10b80bb0e06085403b8278842f0d441a6833b0c7a0d541a980bf04d60aca10ac15502a2073410a41e58dd2079410b43938d5e1a9c11185c886d304143144283801200340194269866a1002002c2f1069a030408580430e3209a418b870f030a001203ac369088e178c07b8662800b002c0fb8353000a01d4245823c800b0d441a6833d039a069431e835505d200140048283089a01e405f8099054a0a1c1c9444d85d20d4c132838b054a09fc1c9c4cf09b21ba422684ba85070014141863d05d20d4c1c582a5078a0e4c11886cc889b0bdc21743c5878a16fc07c85a885070a0c11e43358a1a113210bc5dd042e1b12141c35500a213ec14183348a1b041c07e81030b45113622685a701f216f2226c1050ac908c629182310a5109f600d827c8463148c118852a845708ac0fb4445889a111224bc35b0dd9112e24e854f091d07c607b81f0806b143401a426986a20d34134444786d21a3a222c447089608cc22244858aba128a23dc4f502f60ffa1dcc66f0b0a038c32042f584e2125a060c51d01820ee423d810d05e215ec17a426b869a0d4419d835304d511ee06083b9021a042c2ba867108f50ee623382f10912103c08583690182042c08684850ad909ae152826a818314742bb8351069a0cf40a581a5018205bc08e810d02160bc418b85130a2215ec1dc855b0ac1144e0608351069a0cf42bb810b062e052c0b78513098915ee262872309b115de0608317069a1c3c085848908ce144623d850d03fa0da61b480f90b810da62d580ff0c5d03061a8834d021a042c02280c1019a0cf40a58369062e14421b4c351069a0cf40d2836887f3060c0bb83f888eb0f6423e817908e915d62bd86470aea15da2bdc57b0aea03842bf457b8b16038c33a4485808a030406684848aeb039c07286268adb15a4323448586a602e40b58351069a0ba419e81a5090915a62e680f70d05144e1a8834d067a0694286847b021a144a2b2c0ff020e18aa2adc11d0ab615942b480130be20954332456581c608042fb82550cd9156e2b280e30b7209542d0447b88f6156a289c51301fe04142b4c5e704aa18d2289c5130acb167c12a85b08a27038c289450d8a1a18c407f85ac8a230d441a6833d034a18f417485650a22086425e83c109b11446288856d0ad217cc12a86688adb16dc07185ae8ad3038c07b866a8acb167434080e30ccd11ee07f81050ad90f1607f81050c5907960f282230ba90da6174847b093900d634885e501ee199a009c01306d200d2112c225078915761dd82f28a3b03340224495805a0222249c5930b2e123612a856889170d54389445588aa1812243c0e10af5121623c847b878211fa231c15502b2054a22ac6b1049e1aa2220c6570bde093c32e441b81c61152135c31704d609e2207c49d046a124a205c4410a310ee62cc865f01c619fa17ac3b905e9101e280818308050ee620383b90ae9101e07280e70c490bd6339864501c61622171c4850916118c17182f483ff07fc11b82350a0a060c20341ff83fe060c2058231081d0ee6070857c855b0ab411b823509190ab6248849507ba0ab421043938a321314281851f089214740de86e685eb11ec2458487090a118c11982f507720e4c38e8489013e106a2adc55d01f2156a289c0f90b6514462b285830aed143607c85c288ab00740184451869a0d4c18c4031802a00c406c442781ea1afa135c26b0df216040a8430385f60c0a1e2c50d087d086610c842685ef0d6c17b83c4889b114411b823508991146228823108a9143627e81b309790ace05d827905660a0c13544018ba61a1c07b865083ff142428685130a2210040ff861889f70d54120c0510481076e1a8834d03b5110628e851e8803100402e8440896f140c395851489470d6c07542f586b60bd221ec4fb02f2104a112c225087a06a421742f386b60bca1e0c35b05e60eec1e04225837a06ac25b40b98172011210cc0c7018a) (ReplayFast.packedGroup 6 0x1e4183831704c90d2618b80028223044427642e586ca08f202dc44700b60a62126c349049a0d4a111c2e905c9087e1b5864c8437086c10f86dd0446176a1ebc00505790f56010810e84b7042c12d42bf80ea132a12dc4230355095e22b8271079d093608382be849710041fd8105020e193207ac33501e904fe367812d0d3504ae1a8815f021d04a609384ec824b04a409f81250d3904a632e81290c75049e093812a83e314941388408814f1784330861b0dc61a340f886e480a7029c05180be809f013c02941d584b6092c12b824c82e30f540b883d6831b063405181d482eb06040ba43f587fa0fd2147c28f00a1113625283df030611721fac3f10306138a1f1c18102fa0f8a0b9c18102fa05cc1fa4449853e1b0a1fec18102fa0ff2043c4b706aa08440568219053206e40ee838d06e2021c223c50b0825021e02d8086846308c428c43d18e420f42222c38f030d110e0e481bd09cd10e61a286f480931c24024440d84ce031201dc0f300760bd4004408d87ca023423243e187c2103221bc3eb030611a212ac6e104aa1852119c233067e060c225443580fe0fe412343e187c212bc0bd83e2873305541cc8150884709f421180f287ef104c138852e86cb000c17243578da20e0219cc3eb04e21352162c0c705890b9615c822885bb089c19c822885770b74114429988920d5c22c41c586ca11d20d4c29905c9069e0d481a6837707140dd41a9836e06a209ec13d027e181a024c2130091094e1fb825305750fde36b86db04ae1842124c60504921aa216ec2dd044d0f9e1f3822686cb0d941fb424d849a1b52029c053017d0fde1fe817707ed034e1ac80d288670f3c13a8448884706640a9425b8dbe1b4c125405180a20912105c1bb0951071e2568423094906ee0dd81c70981074e12d84bc831f00f41054145831e051408c412f83b204bc0e9442784da1a7c18240ed83b2074c076815b06810f860c1817707c110961f482750989108e0e0842484b7096c26d41bb837606e421940e58846039c0728620884715c4070857884c7098c0ec441d8ce2161a20cc0b902d5018e00d8062881b11841e8817908bd0bee06382fa8483090411e440b838a10dc0df8438836706cc21b44078df608f20d4c1a9037a10d2201c1530e1a046a0cac3db08fe05e423b4095832a075c04a832880f30b0c03c42698a4e0a5c22741a3856a08a207dc1d703b2044c0d140f584d203d407d81010c6510062f1866302021aea1a9c5ad06a617421fdc5ab0206173a1f3c211050e08a21e3c4270d210f1612a865c864f07640eb8145064d0eee08285d686931afc1a48666876f157c2b781050b150ec608085cc873b040c08285c68737041435743698c8a172c08286b281ff15b41cd80ff06d10e6e2d280f90b7507160db81c3038a110a01dc03b09050e6608981d685131b642ca81fd0d99001e0ca8289000d0c9e193871e855b01dc05f416982d20ab219bc34f031e05b215ec337057905a61a7818f02d10e560eb800503a10e3e1ae82ac80ff0ffc138850e80f701ec2b5807f0b390ce613f8714857b0ce406242b985720af4113425384aa094c36f40498092079203dc08300f6187a1c0c35d06790dd620c81bd037e108a03cc079017d0dce35281430c050dae1b586bc827704ec329436d809e01e21b5c1430c110d8e11a853086af08d4229435589d613bc11a84f0851f0a3c05e435382060d2608085e4825f03241a0412b825604bc2f64197832e02fa125c6130c1e092c30b407d8692020c03e85ea869315bc03f8566809b01341cc4241809a0902156c04d05590d06026870a80a3013402842f5809a1c0a161c04d072906ae02686ee808f013402340c5809a0d5a05fc04d017d02d606281ab016a1bfa123c2f507b5013602682c30aa501362ac86f1048e013429c433b801e03ca199c3230e4d0c76183831886170d8415540ad854e0254056430587d209c4269419f812e0c9c14986fb033d04be329812f0c710b961ac82e5037e0c720a7c1cb029d0bfe191833c85f7017c0bf827100de0dcc0ee42e985d2089a093c1a5024d022e0c2808a800300042a542f78462102a179c0c3078d0ba611482a70421098e13181d085c70bcc1dd833285bb0a7c10842d786c20b32167c2f104190b1617782ce83bf0d6416281de859f0d6c1c74071860a01c20b5c30902d50b0606384a280e308ec038414f8226053a05ec0bd06ad0afe082864e8177044c0b38165069e02ea135c34f06920c6211cc35d063104ae11c812a8133058406f408b822603da004c08b02a9001e004800701460262093c127027e04aa093c1270bea04a42f44127824e050431f41eb84d607aa0bac17f02ea11ca15ec27f056901ce03980608577185c128861285670d8413b870e83d707ac32e42b184fe1602133c285041d097e1428208847304b409f81430bf504ae11c812b027a1a6211cc60b024a1802119c413081208cc20640bb8176067a10ec21d0bbd088606386fc843f088410f85dc843b1b8411186ce81eb16bc07a85c483f7041c2d241eb84d61a74095861681ef0c240b440cb878a1a2c32d80f70bb902be04a80cb054602ba0f3c097064e067a0f0c30704c9034e1d881e0816b0eac0f04061860e099a001c3610e1d000600080030aa90106054814900c9000629a85550aae000416082390736))) (q (q (ReplayFast.packedGroup 6 0x1f6005830d0626020c0568047062e0e4c07f870900f902b613e811e8077020c02383170086002c141808d00f600ec0654083808e0c5c0058709041a079404181c5011a01ec07a814d022603ca041c05500fb132426683e5098612ec11a82c480f70fd423e83d902fe11ba023c70900f60c4c0238227066605c2023c07b062e002c023870900460aec111827908da01340858455016201d41f0407b844e01ec384817080f708a403d822704fe078203dc227008608a414380bf058601ec15280ad008e00440ec815107320db203dc01100f608a4152829f015a011c15c81e1048e0c1407a80550212050203dc04304521c2402380ad053e0a9411382870586081c15c801100fa06840f381090d92078403d80bb00e60d5203ec01101e601f42338083017902b602380ad0e12010c008817300421a7c1204173815a089c38a8451021d05c600582108107020c1f440478086011c384800b07ce0bd209ac507018e1022058c4b7088e05e421e813509ed028606480a1016104ee09d84c481ab03541c0413b899608dc26c4127864212fa08ec1a7024e04ec08e4087810e03120afc34d06a20cf209fc40702a102f612486aa807b00f409f80bc828319e4070844080c7018c05a413f8522083a099c1bb0266071a09ec287031d04ee25a81b10851049e093811c826f0a4c0794135846a13e2092c3c302ba079a076c12501d904ce221840a826306fc37a4097812e127a095c3f908f504a617582ed05a5049e0e181a7035e10ea08fc10b0189029e05380c4809f0bc4027411d834e13840d984a480e701cc08e811f027617b208fc135026617d2039c073027a19240a085ea823b04dc09881390c15046e09f8654822b08fc11e40a585961032027c04f017a02fa050c0a5014202fa088c6550cee038c2c8410587a6036a07ec1ad03bd03b63258697025a1ae2027c0bf0336013a06ac3250229030632e859701c619f205ac70903c601fa053c1990676046a04bc29d083d024e0e980930a2e072421f4093837e06f422d408980960462040c08107d1021e0cc8328810312f40bc84b080f70db40cb403f8126025c1af4003800601ec01f86ab01020fa2041c1830979020625e818308cd01ee212803f807e042403d8034807f00fc03d808105121c9408285d88103047432c86d9020a158c20d85b480ff0bc4087407d80fa0f1c08180f90d0901f6043866680ab01f402a83b10c8d01f602a839d03f501ee03d80a7082a104c1708717079e072414e83ff043210e41e0407b814e022401f807d0306020c0bd807a80fb029c2cd808900fe0b8403e407f84ea147a03ec58b0d6a00b4040851f0a0609440df807c80f701fc28b851509ea0b841e4811300f6052427e81b50b1d01fe0c1807e814f08e418380a7082209bc20240a7807e08e41848307069e0fdc1a58215039e073414a8433086a01fc1ad805d04e2095c05a84fe81471144117409782ea05c2049c17301260fbc0bb83ec8127060c0bd84de810f18c407e864e80f30d7418c8307060900fe03c803f00ce1aaa03cc425007f01e4238803f00f2025c1ed4079807e021c03c83f2810f00fc0c0817d07fd00fe3558093010e00fa049c093007f122401f84ea80fb12141a280d2807f101406a803f00fa035428181b70e021902049c0a301aa024a051c27507e5025e0bf847e812715bc0fe864481131224043c27507b501e60c184e4807f09ac10a803f017204ba039c3730c8100fe114803e809f013c08c4067889a0f8c1e8403f807e019c21286aa80cf086c04640558b8e190408286a2807f00fc03380f5021201541c983f109d200b42374055849a047c1c981f100d6045c1bc8072807f03d40848419038a015401f83b505260de40f340678ade1614080855e80c70ed411640238452089c142821080230d24141801100ce061c005808700c6008c03c838f06460c9412280f3021e07e40af831700c1018e38480890126018c10681e50462042c15f406386120e3c15e832300c5024e1ae83330422089a044c35d067a0bfc19282110232089c0f28128810f0a0c0088067030e010c005808700f202240ff80930182086c265824b046208b41da803f033e025c15640938452089c1da80a307960ad404980aa814707d41f382ac8113061c08786eb02be04bc07a81270951021e033802b0e12021c02480890462028c097815b0221028e12584ca811308a411382dd0e2a11b4153827905c9021e043812f025603b2043c70901ea109c04380c10436132a043c0f502de089c17480870952082c10f407985e207da031c24503a90046021828300160614008808900060d8413b8311076601e41eb80a303ae025c0c88021056e018c113408980220224002800b03fe06141ea4089802206140058089014e078c0d1822d05e2018c0ffc27d0355068e0fb80a7802202240a5800b0e12081419381a3056a082410d82690462029a044c14b030a010c386808903c607fc0fb408980161c24044820584fa042c0d5408980160ba410681e5099608c403a4063821e0c9c04440118692010c141800b040a054c00d82f500c6004405080230452086c38484cb0462092a102c1850506002c0a38357040a030410d84cb04b603d2102c283008606140a38357080608a411382b5040a07dc0c282830086051c1ab840304520ae411382b5050e) (ReplayFast.packedGroup 6 0x4085803f061e0c54047802705ee054c16380228043061400080070042009428e857a804b0c3c18a802701690086003818501721c440508001011e0084031857a80431bdc2bd83a70275004e01081e3030a001c05c802103c61c4405080010116042428e82250d4203d42338035011218ac32880130b4d0086003851d0002042407a87090af500560008447004200541aa4021808e000200fc35d066600140aa8151061a0af42c081d48023023c233400d8022007c2fc8021062a00340b0810d005d003618a823d01be0434006802f060e090a010c3150212043401280290132078c3758493047a094c062804d050200840188463057a014c38782b4806307ac04380c90056098c19a402f847a094c06282810065007e06e802f01c6007c18b80110b261234060401f81ba007a017c643062e017c32c401f803e188c00384870ae5007e003841c803b09b403c401988ce0b8424f4017839a111200ac17f0c09000632a86cd0776002436686cf0caa00543538139002e1a242a485d7010618dc1bb838700320cc4196832b05be1adc084867701c2007400086c1076a06240c5869b02ae007a000c0cf03d2014409482d5000100763678655002a1a9c09c863706ee0e5c00b86890a920bf417c869b0002062c17783b5006e1b0200cc6cd0d9e195400a86a70272175c31b837d075a020c082830305a20bf436384f30d36015c00c8244802b0c5c36480170d1200e432a81090cee00442c88111002a007406c837f06ce00c413a802e80731b3c00b86890caa050c08d803d0c1900660f2827f0435005e3668017000e164200bc5d70caa005400c801701f203bc1c2837700d2035c31b867701ce1a9c367811b077a012c35b814500c10066306801705b6195407c86cf00320ddc1c280d0802f175c367818900d61834037869b0096005c0a38118802f01bc34d806b0c1a195400b80f90d4e04e406d837706fa0dec1cb83ad075e0cbc36580410d6e0cc418180390d8d01be32a812d040100e615885810d82079401c406b8caa050c100405f878a17ba013c10b014d002e240849d019a0d841ee82cd0016124415582a9053e1084250808d0935002e109805f06c209dc013847906120334166851d0016079416780a4804f033416683dd093209b4063802708420aac04f83bf0922128424d81a908d1017e02f806a804f01bc063805d013a0214250836f05420e841d280270935017e1a4849c80b3078c0874009815613541f58059013612fc02f84ab04e2131c2348183001202740f681ef09ba01d4268405f81520bea02cc4bf086e0fac063801b015a133405584d500de01dc26e835900e203ac26c838d073e0ce414d804f00b2017c25580910972072c05784d704760962048c31f01f901de00d809f09b101c61f580c7003602ac26a806f06b203ac1c6839107460e2426c807706720a541518301009e135c2558059049e024403884b9096606140a7407780ee006a056c4d906161bcc26e801b097e049c056844909ad02b61ac83eb0186048c1c88389071a0e8c055802709a902ae15984d880ef032416b4027804e0d0c03b40a9837206dc00d407784e201da050c0a10155028e0898164811f001c28e408d811e1a4c0e083ab05e5022601a8570810f095436c40838caa005c2eb407f891e10240c18506807309ec01c402b8056129a01ac0e70b19003e0078035023101f61078267051604dc087407b8256065203bc06f0e5d01d6002822e80e70b84098405185b207a406b805101660dda035c00700050006000834680d3005407180d680c304340d5405b8192001c0224009818e01bc004827306de0dc41d0838d042e0972028c2e701ad00f60258147007a0c540858109014e06ac044805102b60cda028c315028e06ac0448325028e012c01e812101120494043404f84421c6a013c297004d013605b828e809303941dc404380861482023c05b06a9010e1b1852c807f01340d58002807b057408b403581e2043a019c38b022900ae01683de804f023c1d440218502014200dc3cd085e10a406382b3085a10c420b818305820e341b8842b001301bc1398494800f004401081f7040607cc019801b00160024003821b03ca087438382670456013433d4007804e002400381c4804f002401082030566190c353807b02750026003802103ee080c0f980330036010c015831d06ba078c03f8063001200fc01a8027047900ee03d8642806b0d0409781330d4100ae01082270456078c0fb804304c201fc031804d033a0b22003c02103ee080c0f9803300360c1c159800b0506010c035807707920bc41168109059200ac114803506260134027800702a900d61e48069063a18741ae8399031a01cc07a84a880570c1c107803d051a0c4c030402180ea004402380430076076c01080a300920da401d80210022011c0d280350086076c015844b026a0cfc0ee838d070603a403dc39b0b9101d602380430076076c010801100aa028c024c4cf0d4d00d601080110725008602380210076010c0ed803503e21a7c0e2403582de00ec0108047038a023403d869f061200d4126810902ce052409f402183ca086c0b7803b008e010c384804904be04f405f81db08a208cc08780750042058c033838f029a054405480fa8077002c023807d00760794106830d0626086c13382f10189)) (q (ReplayFast.packedGroup 4 0x42c0848187088a0d3c0b6800f01e500160018001072a07440a5831700060c3c15e82528003023c0018001064a0e0400b82f10216032c2bd4003800e000c000808f002604ec38b800507c2019c05c80f7011600540a4801f03ad005600980050012019a009c0130212032a009c023000b006c003808f0002001400a803f0636008422380130af612dc06380730a3e00b41db401585e20014003800304da023c0008447096e1c5c04e8298800b007404780010042010c17b84b7004a1c6400282af0e020052012c00700060c3415e8228804300840038003003a0c3400d86ad05e20af2010c00700060074189870904c20bc401f80950e5a075c0c9816900b1007600e86a100b60024099401d800e023c1c083250d421c5c112401b80360a540478001045204ea009c0130911006e14a808f0452086c03f803a8027103c0004009804a0024009810302021772009c65b020e16a2004c0130042009400380b90e22028400d851d07d201740138009000e02e428e83e9044a024c25e80a3003a0d6c258806d009d00960108013000e00940248010804f05ac04040258042004c02a8023800e011406680b902d601ea010c007004203d40c2801301721c4405080230a3a0bc4031822d01e200fc03e8325074d008e003802101ea061405c87110142) (ReplayFast.packedGroup 2 0x70e2e0004001800500120dd40478219001605bc00c847f093e0b8c1a2809701a50026008800580060c5c00280650006052c0044005800605bc0064001800a002400980150002003c047800701ea119c08e858d01da00aa00ac00302b20352009c001000a0024007815f021d003e00380b90006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11151 : (runProg 5 (evenMask 217) (s11151,get4 s11151 0) p11151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2571 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u124 (R u116 (R u114 Z2684 114) 116) 124)
  have u100 := (R u124 (R u116 (R u114 Z2687 114) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96) u120 120)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s11151 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1894,(R (R (R Z5009 u76 76) u96 96) u120 120),(R Z7106 u122 122)⟩,⟨Z583,Z2327,(R (R (R Z5265 u84 84) u96 96) u120 120),(R Z7390 u118 118)⟩,⟨Z1093,(R u42 Z2984 42),(R (R Z5708 u96 96) u100 100),Z1093⟩,⟨Z1408,Z3496,(R Z6786 u104 104),Z1408⟩⟩,⟨⟨(R u65 Z117 65),Z1939,(R (R Z5070 u84 84) u120 120),(R Z7177 u82 82)⟩,⟨Z704,Z2377,(R (R Z5311 u84 84) u120 120),(R (R Z7633 u34 34) u98 98)⟩,⟨Z1290,(R u63 Z3140 63),(R (R Z5785 u48 48) u100 100),Z1290⟩,⟨(R Z1497 u95 95),Z3716,(R Z6885 u70 70),(R Z1497 u95 95)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z2131 u97 97) u106 106),(R (R Z5145 u96 96) u120 120),(R Z7227 u82 82)⟩,⟨Z758,(R u63 (R u15 Z2421 15) 63),(R (R Z5372 u86 86) u96 96),(R (R (R Z7741 u34 34) u98 98) u104 104)⟩,⟨Z1307,(R u63 Z3233 63),(R (R Z6411 u34 34) u98 98),Z1307⟩,⟨Z1516,Z3866,(R (R Z6939 u70 70) u104 104),Z1516⟩⟩,⟨⟨(R Z506 u76 76),Z2224,(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z7274 u82 82) u104 104)⟩,⟨Z972,Z2768,(R Z5521 u96 96),(R (R (R (R Z7768 u34 34) u98 98) u118 118) u122 122)⟩,⟨Z1376,(R u127 (R u124 Z3296 124) 127),(R (R Z6724 u70 70) u104 104),Z1376⟩,⟨Z1629,(R (R Z4939 u76 76) u86 86),(R (R Z7018 u70 70) u104 104),Z1629⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1918 u97 97) u117 117),(R (R Z5025 u48 48) u76 76),(R Z7121 u104 104)⟩,⟨Z590,Z2331,(R (R (R Z5273 u48 48) u84 84) u100 100),(R (R (R Z7446 u34 34) u98 98) u104 104)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R u127 (R u124 Z3051 124) 127),(R (R Z5722 u96 96) u120 120),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z1447,Z3613,(R Z6822 u104 104),Z1447⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R Z5077 u86 86) u96 96),(R Z7190 u82 82)⟩,⟨Z716,Z2388,(R (R Z5336 u48 48) u86 86),(R (R Z7646 u34 34) u98 98)⟩,⟨Z1295,(R (R Z3175 u117 117) u121 121),(R (R Z5811 u48 48) u120 120),Z1295⟩,⟨Z1502,Z3756,(R (R (R (R Z6907 u34 34) u70 70) u82 82) u98 98),Z1502⟩⟩,⟨⟨(R u65 Z437 65),(R u42 Z2140 42),(R (R Z5153 u48 48) u100 100),(R (R Z7237 u82 82) u122 122)⟩,⟨(R u79 (R u72 Z786 72) 79),(R u127 (R u79 Z2447 79) 127),(R Z5382 u86 86),(R (R (R Z7749 u34 34) u98 98) u104 104)⟩,⟨Z1320,(R u127 Z3248 127),(R (R (R Z6541 u34 34) u98 98) u104 104),Z1320⟩,⟨Z1520,Z3880,(R (R (R Z6972 u34 34) u70 70) u98 98),Z1520⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z2240,(R (R (R Z5205 u84 84) u86 86) u120 120),(R (R (R Z7292 u82 82) u118 118) u122 122)⟩,⟨(R (R Z996 u24 24) u52 52),Z2806,(R Z5542 u100 100),(R (R Z996 u24 24) u52 52)⟩,⟨(R Z1390 u95 95),Z3372,(R (R Z6738 u34 34) u98 98),(R Z1390 u95 95)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4948 u48 48) u76 76) u86 86),(R Z7040 u82 82),(R u49 (R u1 Z1678 1) 49)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z1923 u97 97) u117 117),(R (R Z5043 u48 48) u76 76),(R (R Z7132 u34 34) u98 98)⟩,⟨(R u15 Z634 15),Z2341,(R (R Z5282 u84 84) u120 120),(R Z7481 u118 118)⟩,⟨Z1257,(R u124 Z3107 124),(R (R Z5740 u96 96) u120 120),Z1257⟩,⟨Z1481,Z3618,(R (R (R Z6841 u34 34) u98 98) u104 104),Z1481⟩⟩,⟨⟨(R Z164 u8 8),Z2031,(R (R Z5085 u86 86) u120 120),(R Z7197 u82 82)⟩,⟨(R Z721 u70 70),(R Z2395 u106 106),(R (R Z5348 u48 48) u86 86),(R (R (R Z7651 u34 34) u98 98) u122 122)⟩,⟨Z1299,Z3195,(R (R Z5870 u48 48) u120 120),Z1299⟩,⟨Z1506,Z3823,(R (R (R Z6916 u70 70) u82 82) u122 122),Z1506⟩⟩,⟨⟨(R u65 Z447 65),(R u42 Z2148 42),(R Z5162 u120 120),(R (R Z7246 u82 82) u118 118)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2518 49),(R (R Z5394 u86 86) u120 120),(R (R Z7754 u34 34) u98 98)⟩,⟨(R (R Z1338 u82 82) u122 122),(R u127 Z3254 127),(R (R Z6551 u34 34) u98 98),(R (R Z1338 u82 82) u122 122)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z6987 u70 70),(R (R Z1547 u86 86) u96 96)⟩⟩,⟨⟨(R u15 Z531 15),(R u42 Z2246 42),(R (R Z5231 u48 48) u84 84),(R (R Z7333 u34 34) u98 98)⟩,⟨(R u87 Z1063 87),(R u127 (R u87 Z2852 87) 127),(R (R Z5581 u48 48) u120 120),(R u87 Z1063 87)⟩,⟨Z1395,Z3434,(R Z6753 u82 82),Z1395⟩,⟨Z1791,(R Z4970 u76 76),(R (R Z7046 u82 82) u104 104),Z1791⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1932,(R (R Z5062 u84 84) u96 96),Z7146⟩,⟨Z669,Z2356,(R (R Z5300 u84 84) u120 120),(R Z7587 u122 122)⟩,⟨(R (R Z1286 u81 81) u121 121),(R u124 (R Z3120 u122 122) 124),(R (R Z5757 u48 48) u100 100),(R (R Z1286 u81 81) u121 121)⟩,⟨Z1491,Z3661,(R Z6864 u104 104),Z1491⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z2052 u8 8) u48 48),Z5114,(R Z7216 u82 82)⟩,⟨(R u79 Z743 79),(R Z2400 u106 106),(R (R Z5360 u86 86) u120 120),(R (R (R Z7696 u34 34) u98 98) u122 122)⟩,⟨Z1303,Z3219,(R (R Z6132 u34 34) u98 98),Z1303⟩,⟨Z1512,Z3832,(R (R Z6931 u70 70) u122 122),Z1512⟩⟩,⟨⟨Z459,(R u42 (R Z2157 u34 34) 42),(R (R Z5187 u48 48) u120 120),(R (R (R Z7252 u34 34) u82 82) u98 98)⟩,⟨(R Z888 u50 50),(R u49 Z2706 49),(R (R (R Z5412 u48 48) u86 86) u120 120),(R (R (R Z7761 u34 34) u98 98) u118 118)⟩,⟨Z1369,(R u63 Z3268 63),(R (R (R Z6568 u34 34) u98 98) u122 122),Z1369⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z4928 u76 76) u84 84),(R (R (R Z6996 u34 34) u70 70) u98 98),(R (R Z1552 u86 86) u96 96)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z5244 u84 84) u120 120),(R (R Z7356 u34 34) u98 98)⟩,⟨Z1083,(R u49 Z2914 49),(R Z5628 u48 48),Z1083⟩,⟨Z1400,Z3489,Z6768,Z1400⟩,⟨(R (R (R Z1815 u97 97) u100 100) u115 115),(R (R Z4987 u48 48) u76 76),(R (R Z7058 u34 34) u98 98),(R (R (R Z1815 u97 97) u100 100) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1896,(R (R Z5012 u76 76) u100 100),Z7107⟩,⟨Z585,Z2328,(R (R Z5267 u84 84) u96 96),(R Z7432 u118 118)⟩,⟨Z1094,(R (R Z2987 u50 50) u60 60),(R (R (R Z5713 u48 48) u96 96) u100 100),Z1094⟩,⟨Z1411,Z3510,(R Z6791 u118 118),Z1411⟩⟩,⟨⟨(R u65 Z118 65),Z1940,(R Z5072 u84 84),(R (R (R Z7178 u34 34) u82 82) u98 98)⟩,⟨Z707,Z2378,(R Z5328 u86 86),(R Z7641 u118 118)⟩,⟨Z1292,(R u127 Z3153 127),(R Z5792 u48 48),Z1292⟩,⟨(R Z1499 u95 95),Z3719,(R (R Z6902 u70 70) u82 82),(R Z1499 u95 95)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R (R Z2133 u97 97) u106 106) u121 121),(R Z5147 u96 96),(R (R (R Z7228 u34 34) u82 82) u98 98)⟩,⟨(R u15 Z759 15),(R u127 (R u79 Z2437 79) 127),(R (R Z5373 u86 86) u100 100),(R (R Z7744 u34 34) u98 98)⟩,⟨Z1308,(R u63 Z3237 63),(R (R Z6455 u34 34) u98 98),Z1308⟩,⟨Z1517,Z3868,(R Z6941 u70 70),Z1517⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z2230,(R (R (R Z5198 u84 84) u86 86) u100 100),(R (R (R Z7276 u82 82) u104 104) u118 118)⟩,⟨Z973,Z2769,(R Z5533 u96 96),(R Z7799 u104 104)⟩,⟨Z1381,Z3318,(R Z6726 u70 70),Z1381⟩,⟨(R Z1630 u24 24),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R (R Z7020 u70 70) u104 104) u118 118),(R Z1630 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1919 u97 97),(R (R Z5026 u76 76) u120 120),(R Z7127 u122 122)⟩,⟨Z591,Z2338,(R (R (R Z5274 u84 84) u100 100) u120 120),(R (R (R Z7451 u34 34) u98 98) u118 118)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R u127 Z3063 127),(R (R Z5728 u48 48) u96 96),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z1478,Z3615,(R Z6827 u118 118),Z1478⟩⟩,⟨⟨Z141,Z2015,(R (R Z5078 u86 86) u100 100),(R Z7191 u82 82)⟩,⟨(R Z718 u70 70),Z2389,(R (R Z5337 u86 86) u120 120),(R (R Z7647 u34 34) u98 98)⟩,⟨Z1296,Z3182,(R (R Z5832 u48 48) u120 120),Z1296⟩,⟨Z1503,Z3763,(R (R (R Z6910 u70 70) u82 82) u104 104),Z1503⟩⟩,⟨⟨(R u65 Z440 65),(R u42 Z2142 42),(R (R Z5154 u100 100) u120 120),(R (R (R Z7238 u34 34) u82 82) u98 98)⟩,⟨(R u79 Z788 79),Z2492,(R (R Z5386 u48 48) u86 86),(R (R (R Z7750 u34 34) u98 98) u104 104)⟩,⟨Z1326,(R u127 Z3249 127),(R (R (R Z6543 u34 34) u98 98) u104 104),Z1326⟩,⟨Z1532,Z3881,(R (R Z6975 u70 70) u104 104),Z1532⟩⟩,⟨⟨Z512,Z2241,(R Z5222 u84 84),(R Z7305 u118 118)⟩,⟨(R Z1045 u23 23),(R u63 Z2808 63),(R (R Z5547 u48 48) u100 100),(R Z1045 u23 23)⟩,⟨(R Z1392 u95 95),Z3378,(R Z6746 u118 118),(R Z1392 u95 95)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4949 u76 76) u86 86) u120 120),(R Z7041 u82 82),(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1924,(R (R (R Z5051 u48 48) u76 76) u120 120),(R (R Z7133 u34 34) u98 98)⟩,⟨(R u79 Z647 79),Z2344,(R (R Z5288 u48 48) u84 84),Z7567⟩,⟨Z1262,(R u124 (R u116 Z3114 116) 124),(R (R Z5744 u96 96) u120 120),Z1262⟩,⟨Z1482,Z3619,(R (R Z6843 u34 34) u98 98),Z1482⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z2033,(R Z5087 u86 86),(R (R Z7200 u82 82) u118 118)⟩,⟨(R u15 Z727 15),(R Z2396 u106 106),(R (R Z5349 u86 86) u120 120),(R (R Z7671 u104 104) u118 118)⟩,⟨Z1300,Z3200,(R (R Z5991 u34 34) u98 98),Z1300⟩,⟨Z1508,Z3826,(R Z6917 u70 70),Z1508⟩⟩,⟨⟨(R u65 Z449 65),(R u42 Z2149 42),(R Z5168 u48 48),(R (R Z7247 u82 82) u122 122)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R u49 Z2524 49) u50 50),(R (R Z5404 u48 48) u86 86),(R (R Z7755 u34 34) u98 98)⟩,⟨(R (R Z1339 u82 82) u122 122),(R u127 Z3257 127),(R (R Z6552 u34 34) u98 98),(R (R Z1339 u82 82) u122 122)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z4923 u76 76) u84 84),(R (R Z6990 u70 70) u118 118),(R (R Z1548 u86 86) u96 96)⟩⟩,⟨⟨(R u79 Z551 79),Z2251,(R (R Z5236 u84 84) u96 96),(R Z7336 u104 104)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R Z2881 u24 24) u52 52),(R Z5599 u96 96),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨Z1396,Z3437,(R (R (R Z6754 u34 34) u82 82) u98 98),Z1396⟩,⟨Z1809,(R (R Z4975 u48 48) u76 76),(R (R Z7051 u82 82) u118 118),Z1809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1933,(R (R Z5063 u84 84) u100 100),(R Z7154 u104 104)⟩,⟨Z671,(R u42 Z2365 42),(R (R Z5304 u84 84) u120 120),(R (R (R Z7590 u34 34) u98 98) u104 104)⟩,⟨(R (R Z1287 u81 81) u121 121),Z3124,(R (R Z5758 u100 100) u120 120),(R (R Z1287 u81 81) u121 121)⟩,⟨Z1492,Z3696,(R (R Z6867 u104 104) u118 118),Z1492⟩⟩,⟨⟨(R u65 Z237 65),(R u42 Z2084 42),(R Z5127 u96 96),(R (R (R Z7217 u34 34) u82 82) u98 98)⟩,⟨(R u79 Z747 79),Z2401,(R (R Z5364 u86 86) u96 96),(R (R Z7716 u104 104) u118 118)⟩,⟨Z1304,(R (R Z3224 u118 118) u122 122),(R (R (R Z6195 u34 34) u82 82) u98 98),Z1304⟩,⟨Z1513,Z3847,(R Z6934 u70 70),Z1513⟩⟩,⟨⟨Z471,Z2212,(R Z5189 u48 48),(R (R (R (R Z7255 u34 34) u82 82) u98 98) u118 118)⟩,⟨(R Z889 u50 50),(R u49 Z2707 49),(R (R Z5414 u48 48) u86 86),(R (R (R Z7762 u34 34) u98 98) u122 122)⟩,⟨Z1370,(R u63 Z3273 63),(R (R Z6714 u70 70) u82 82),Z1370⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z4933 u48 48) u76 76) u84 84),(R (R (R Z6997 u34 34) u70 70) u98 98),(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨Z579,Z2295,(R (R (R Z5258 u84 84) u96 96) u100 100),(R (R Z7357 u34 34) u98 98)⟩,⟨Z1084,(R u49 Z2920 49),(R (R Z5647 u48 48) u120 120),Z1084⟩,⟨Z1402,Z3491,(R (R Z6769 u34 34) u98 98),Z1402⟩,⟨Z1825,(R Z4993 u76 76),Z7096,Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1899,(R (R (R Z5017 u48 48) u76 76) u100 100),(R (R Z7108 u34 34) u98 98)⟩,⟨Z588,Z2329,(R (R Z5268 u84 84) u100 100),Z7439⟩,⟨Z1095,(R u63 Z3037 63),(R Z5717 u96 96),Z1095⟩,⟨(R u124 Z1424 124),Z3517,Z6818,(R u124 Z1424 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1944,(R Z5074 u86 86),(R (R Z7181 u82 82) u104 104)⟩,⟨Z710,Z2382,(R (R Z5329 u86 86) u96 96),(R Z7642 u122 122)⟩,⟨Z1293,(R u127 Z3154 127),(R Z5803 u48 48),Z1293⟩,⟨Z1500,Z3733,(R (R Z6905 u70 70) u82 82),Z1500⟩⟩,⟨⟨(R (R u72 (R (R Z401 u70 70) u71 71) 72) u104 104),(R (R (R Z2134 u97 97) u106 106) u121 121),(R Z5148 u100 100),(R (R Z7231 u82 82) u104 104)⟩,⟨(R u15 Z761 15),(R u127 (R u79 Z2443 79) 127),(R (R (R Z5378 u48 48) u86 86) u100 100),(R (R (R Z7746 u34 34) u98 98) u118 118)⟩,⟨Z1315,(R u63 Z3238 63),(R (R Z6495 u34 34) u98 98),Z1315⟩,⟨Z1518,Z3874,(R (R Z6944 u70 70) u118 118),Z1518⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z2236,(R (R Z5199 u84 84) u86 86),(R (R (R Z7277 u82 82) u104 104) u122 122)⟩,⟨Z978,Z2773,(R (R Z5538 u48 48) u96 96),(R (R Z7829 u104 104) u122 122)⟩,⟨(R Z1388 u95 95),Z3352,(R (R Z6729 u70 70) u118 118),(R Z1388 u95 95)⟩,⟨(R Z1631 u24 24),(R (R Z4943 u76 76) u86 86),(R (R Z7029 u70 70) u118 118),(R Z1631 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1920 u97 97) u117 117),(R (R Z5032 u48 48) u76 76),(R (R (R Z7130 u34 34) u98 98) u104 104)⟩,⟨(R u15 Z621 15),Z2339,(R Z5277 u84 84),(R Z7470 u104 104)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R u124 (R u116 Z3105 116) 124),(R (R Z5729 u96 96) u120 120),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z1479,Z3616,(R (R Z6829 u34 34) u98 98),Z1479⟩⟩,⟨⟨Z161,(R (R Z2027 u71 71) u104 104),(R Z5082 u86 86),(R (R (R Z7192 u34 34) u82 82) u98 98)⟩,⟨(R Z719 u70 70),Z2390,(R Z5339 u86 86),(R (R Z7648 u34 34) u98 98)⟩,⟨Z1297,Z3188,(R Z5834 u48 48),Z1297⟩,⟨Z1504,Z3765,(R (R Z6912 u70 70) u82 82),Z1504⟩⟩,⟨⟨(R u65 Z441 65),(R u42 Z2143 42),Z5157,(R (R Z7241 u82 82) u104 104)⟩,⟨(R u79 (R u72 Z793 72) 79),(R Z2504 u104 104),(R (R Z5387 u86 86) u120 120),(R (R (R (R Z7752 u34 34) u98 98) u104 104) u118 118)⟩,⟨(R (R Z1336 u82 82) u122 122),(R u127 Z3250 127),(R (R Z6547 u34 34) u98 98),(R (R Z1336 u82 82) u122 122)⟩,⟨Z1533,(R (R Z4905 u76 76) u86 86),(R (R Z6980 u70 70) u118 118),Z1533⟩⟩,⟨⟨(R u15 Z518 15),Z2242,(R (R Z5224 u84 84) u96 96),(R Z7306 u122 122)⟩,⟨(R Z1046 u23 23),(R u63 Z2811 63),(R Z5555 u48 48),(R Z1046 u23 23)⟩,⟨(R Z1393 u95 95),Z3380,(R Z6749 u82 82),(R Z1393 u95 95)⟩,⟨Z1765,(R Z4966 u76 76),(R Z7042 u82 82),Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1927,(R (R Z5053 u48 48) u76 76),(R (R (R Z7135 u34 34) u98 98) u118 118)⟩,⟨(R u79 Z648 79),Z2348,(R (R Z5289 u84 84) u120 120),(R Z7577 u122 122)⟩,⟨(R (R Z1283 u81 81) u121 121),(R u124 (R u116 Z3115 116) 124),(R (R (R Z5747 u48 48) u96 96) u120 120),(R (R Z1283 u81 81) u121 121)⟩,⟨Z1483,Z3620,(R (R (R Z6846 u34 34) u98 98) u118 118),Z1483⟩⟩,⟨⟨(R u1 Z200 1),Z2036,Z5103,(R (R Z7201 u82 82) u122 122)⟩,⟨(R u15 Z731 15),(R Z2397 u106 106),(R (R Z5352 u86 86) u96 96),(R (R Z7687 u118 118) u122 122)⟩,⟨Z1301,Z3201,(R (R (R Z6063 u34 34) u70 70) u98 98),Z1301⟩,⟨Z1509,Z3829,(R Z6927 u70 70),Z1509⟩⟩,⟨⟨(R u65 Z450 65),(R u42 Z2152 42),(R Z5169 u120 120),(R (R (R (R Z7250 u34 34) u82 82) u98 98) u104 104)⟩,⟨Z875,(R u49 Z2609 49),(R (R Z5405 u86 86) u120 120),(R (R (R Z7758 u34 34) u98 98) u122 122)⟩,⟨(R (R Z1340 u82 82) u122 122),(R u127 Z3260 127),(R (R (R Z6563 u34 34) u98 98) u118 118),(R (R Z1340 u82 82) u122 122)⟩,⟨(R Z1549 u96 96),(R (R Z4924 u76 76) u84 84),(R (R (R Z6993 u34 34) u70 70) u98 98),(R Z1549 u96 96)⟩⟩,⟨⟨(R u79 Z556 79),(R u42 Z2257 42),(R Z5238 u84 84),(R Z7341 u118 118)⟩,⟨Z1081,(R Z2883 u24 24),(R (R Z5604 u48 48) u96 96),Z1081⟩,⟨Z1397,Z3456,(R (R Z6757 u82 82) u104 104),Z1397⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z4980 u76 76) u96 96),(R (R Z7052 u82 82) u122 122),(R (R Z1813 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1934,(R Z5064 u84 84),(R (R Z7157 u104 104) u122 122)⟩,⟨Z694,(R u42 Z2367 42),(R (R (R Z5307 u48 48) u84 84) u120 120),(R (R (R Z7596 u34 34) u98 98) u122 122)⟩,⟨Z1288,(R u63 Z3127 63),(R (R Z5764 u48 48) u100 100),Z1288⟩,⟨Z1493,Z3697,(R Z6876 u118 118),Z1493⟩⟩,⟨⟨(R u65 Z238 65),Z2109,(R Z5134 u48 48),(R (R Z7220 u82 82) u104 104)⟩,⟨(R u79 Z750 79),(R u63 (R u15 Z2417 15) 63),(R (R (R Z5369 u48 48) u86 86) u96 96),(R (R Z7717 u104 104) u122 122)⟩,⟨Z1305,(R (R Z3225 u118 118) u122 122),(R (R Z6255 u34 34) u98 98),Z1305⟩,⟨Z1514,Z3854,(R Z6935 u70 70),Z1514⟩⟩,⟨⟨(R u42 Z472 42),Z2214,(R (R Z5194 u84 84) u86 86),(R (R (R (R Z7256 u34 34) u82 82) u98 98) u122 122)⟩,⟨Z917,(R u49 Z2719 49),(R (R Z5416 u86 86) u120 120),(R (R (R Z7764 u34 34) u98 98) u118 118)⟩,⟨Z1371,(R u127 (R u124 Z3291 124) 127),(R Z6716 u70 70),Z1371⟩,⟨(R Z1627 u24 24),(R (R (R Z4934 u76 76) u84 84) u120 120),(R (R (R (R Z6999 u34 34) u70 70) u98 98) u118 118),(R Z1627 u24 24)⟩⟩,⟨⟨Z580,Z2318,(R (R Z5259 u84 84) u96 96),(R (R (R Z7361 u34 34) u98 98) u122 122)⟩,⟨Z1085,(R u49 Z2921 49),(R (R Z5659 u48 48) u96 96),Z1085⟩,⟨Z1405,Z3493,(R Z6772 u104 104),Z1405⟩,⟨Z1836,(R (R Z5003 u76 76) u96 96),(R (R Z7097 u34 34) u98 98),Z1836⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1906,(R Z5021 u76 76),(R Z7117 u122 122)⟩,⟨Z589,Z2330,(R (R Z5269 u84 84) u100 100),(R Z7442 u118 118)⟩,⟨Z1096,(R u127 (R u124 Z3050 124) 127),(R (R Z5721 u48 48) u96 96),Z1096⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z3553,(R (R Z6819 u34 34) u98 98),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z5076 u86 86),(R (R Z7186 u82 82) u118 118)⟩,⟨Z713,Z2383,(R (R Z5330 u86 86) u100 100),(R (R (R Z7645 u34 34) u98 98) u104 104)⟩,⟨Z1294,(R u127 Z3166 127),(R Z5807 u48 48),Z1294⟩,⟨Z1501,Z3739,(R (R Z6906 u70 70) u82 82),Z1501⟩⟩,⟨⟨(R u65 Z434 65),(R u42 Z2139 42),(R Z5149 u100 100),(R (R Z7236 u82 82) u118 118)⟩,⟨(R u15 Z764 15),(R u127 (R u79 Z2446 79) 127),(R (R (R Z5379 u86 86) u100 100) u120 120),(R (R (R Z7748 u34 34) u98 98) u104 104)⟩,⟨Z1317,(R u63 Z3247 63),(R (R Z6535 u34 34) u98 98),Z1317⟩,⟨Z1519,Z3875,(R Z6971 u70 70),Z1519⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z2238,(R (R (R Z5204 u48 48) u84 84) u86 86),(R (R Z7285 u82 82) u118 118)⟩,⟨Z984,(R Z2778 u50 50),(R Z5541 u96 96),Z984⟩,⟨(R Z1389 u95 95),Z3357,(R Z6731 u82 82),(R Z1389 u95 95)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4944 u76 76) u86 86),(R Z7038 u82 82),(R u49 (R u1 Z1675 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1922 u97 97) u117 117),(R (R Z5033 u76 76) u120 120),(R (R Z7131 u34 34) u98 98)⟩,⟨(R u15 Z622 15),Z2340,(R (R Z5281 u48 48) u84 84),(R (R Z7472 u104 104) u118 118)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R u124 (R u116 Z3106 116) 124),(R (R Z5739 u48 48) u96 96),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨Z1480,Z3617,(R Z6837 u118 118),Z1480⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z2028 u71 71) u104 104),(R (R Z5084 u48 48) u86 86),(R (R Z7195 u82 82) u104 104)⟩,⟨Z720,Z2394,(R (R Z5341 u86 86) u96 96),(R (R (R Z7650 u34 34) u98 98) u118 118)⟩,⟨Z1298,Z3194,(R (R Z5857 u48 48) u120 120),Z1298⟩,⟨Z1505,Z3813,(R (R (R Z6915 u70 70) u82 82) u118 118),Z1505⟩⟩,⟨⟨(R u65 Z446 65),(R u42 Z2146 42),(R Z5161 u48 48),(R Z7243 u82 82)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z2505 u104 104),(R (R Z5393 u48 48) u86 86),(R (R (R (R Z7753 u34 34) u98 98) u104 104) u122 122)⟩,⟨(R Z1337 u122 122),(R u127 Z3253 127),(R (R Z6548 u34 34) u98 98),(R Z1337 u122 122)⟩,⟨Z1545,(R (R Z4917 u48 48) u76 76),(R (R Z6985 u70 70) u104 104),Z1545⟩⟩,⟨⟨(R u15 Z519 15),(R u42 Z2244 42),(R Z5226 u84 84),Z7332⟩,⟨Z1048,(R u63 Z2814 63),(R Z5562 u48 48),Z1048⟩,⟨Z1394,Z3432,(R Z6752 u82 82),Z1394⟩,⟨Z1770,(R (R Z4968 u76 76) u96 96),(R (R (R Z7043 u34 34) u82 82) u98 98),Z1770⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1928,(R (R Z5057 u84 84) u86 86),(R (R (R Z7136 u34 34) u98 98) u122 122)⟩,⟨(R u79 Z660 79),(R u42 Z2355 42),(R (R Z5299 u48 48) u84 84),(R (R Z7578 u34 34) u98 98)⟩,⟨(R (R Z1285 u81 81) u121 121),(R u124 (R u116 Z3117 116) 124),(R (R Z5749 u48 48) u96 96),(R (R Z1285 u81 81) u121 121)⟩,⟨Z1490,Z3642,(R (R (R Z6847 u34 34) u98 98) u122 122),Z1490⟩⟩,⟨⟨(R u1 Z201 1),Z2042,(R Z5104 u96 96),(R Z7215 u82 82)⟩,⟨(R u79 Z742 79),(R Z2399 u106 106),(R (R Z5359 u48 48) u86 86),(R (R (R Z7690 u34 34) u98 98) u104 104)⟩,⟨Z1302,Z3213,(R (R Z6131 u34 34) u98 98),Z1302⟩,⟨Z1511,Z3830,(R (R Z6930 u70 70) u118 118),Z1511⟩⟩,⟨⟨(R u65 Z452 65),(R u42 Z2155 42),(R Z5179 u48 48),(R (R (R Z7251 u34 34) u82 82) u98 98)⟩,⟨(R Z887 u50 50),(R u49 Z2610 49),(R (R Z5409 u86 86) u120 120),(R (R Z7759 u34 34) u98 98)⟩,⟨Z1343,(R u127 (R Z3263 u95 95) 127),(R (R (R Z6567 u34 34) u98 98) u122 122),Z1343⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R (R (R Z6994 u34 34) u70 70) u98 98) u104 104),(R (R Z1550 u86 86) u96 96)⟩⟩,⟨⟨(R u79 Z557 79),(R u124 Z2274 124),(R (R Z5243 u48 48) u84 84),(R (R (R Z7355 u34 34) u98 98) u104 104)⟩,⟨Z1082,(R (R Z2884 u24 24) u52 52),(R (R Z5613 u48 48) u100 100),Z1082⟩,⟨Z1399,Z3488,(R (R Z6762 u82 82) u118 118),Z1399⟩,⟨(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z4982 u76 76),Z7053,(R (R (R Z1814 u97 97) u100 100) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1938,(R (R Z5069 u48 48) u84 84),(R Z7165 u118 118)⟩,⟨Z695,Z2376,(R (R Z5309 u48 48) u84 84),(R (R Z7617 u104 104) u122 122)⟩,⟨Z1289,(R u63 Z3128 63),(R (R (R Z5783 u48 48) u100 100) u120 120),Z1289⟩,⟨(R Z1496 u95 95),Z3710,(R (R Z6884 u70 70) u82 82),(R Z1496 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R Z5144 u48 48) u96 96),(R (R Z7226 u82 82) u122 122)⟩,⟨(R (R u79 (R Z757 u71 71) 79) u95 95),(R u63 (R u15 Z2420 15) 63),(R (R (R Z5370 u86 86) u96 96) u120 120),(R Z7725 u118 118)⟩,⟨Z1306,(R Z3227 u118 118),(R (R Z6311 u34 34) u98 98),Z1306⟩,⟨Z1515,Z3861,(R (R (R Z6936 u34 34) u70 70) u98 98),Z1515⟩⟩,⟨⟨(R u42 Z475 42),Z2217,(R (R Z5195 u84 84) u86 86),(R (R Z7273 u82 82) u104 104)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z2767,(R Z5510 u96 96),(R (R (R Z7765 u34 34) u98 98) u122 122)⟩,⟨Z1375,(R u127 Z3293 127),(R Z6719 u70 70),Z1375⟩,⟨(R Z1628 u24 24),(R (R Z4938 u76 76) u86 86),(R (R (R (R Z7000 u34 34) u70 70) u98 98) u122 122),(R Z1628 u24 24)⟩⟩,⟨⟨Z581,Z2326,(R (R (R Z5264 u48 48) u84 84) u96 96),(R Z7378 u104 104)⟩,⟨Z1086,(R u42 Z2971 42),(R Z5694 u48 48),Z1086⟩,⟨Z1406,Z3495,(R Z6777 u118 118),Z1406⟩,⟨Z1873,(R (R (R Z5008 u48 48) u76 76) u96 96),(R Z7100 u104 104),Z1873⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11151 ok11151)
