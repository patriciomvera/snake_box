import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864786796906020910) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 105558753935404) (lf 1400995) (lf 1400995)) (node (lf 5302181903) (lf 111061681037386) (lf 5302181903) (lf 5302181903)) (node (lf 136905775554745) (lf 7969939277134040809492) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731907719) (lf 702640709660016656) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 136352864600116) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 972888576562495562) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 108862657855558) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 13690634264) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 1080969471202066496) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 9002839845076273135624) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 8707746009480191049784) (lf 3227973) (lf 3227973))) (node (node (lf 8043618171440365453450) (lf 85767544537116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 918844288368394372) (lf 860278797419986952) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584210991) (lf 8117459182130410602508) (lf 7584210991) (lf 7584210991)) (lf 3506553))) (node (node (node (lf 1597575) (lf 112163273752630) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1080977167783411756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 882796792805621798) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250203) (lf 846768000417103910) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476787339) (lf 79170474770448) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 1117010363385823284) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 129755190755432) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490073) (lf 129753378816104) (lf 3490073) (lf 3490073))) (node (node (lf 46731190509587) (lf 109964048203800) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064504365) (lf 981897981886939214) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369543845) (lf 1062924286098735112) (lf 15369543845) (lf 15369543845)) (node (lf 3178833) (lf 882808888037507132) (lf 3178833) (lf 3178833))) (node (node (lf 121506572230797) (lf 7896071240443822080028) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 74773770788872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990771) (lf 801730903557947412) (lf 1990771) (lf 1990771)) (lf 878307490117713936))) (node (node (node (lf 11074084997) (lf 13691846691) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 112163609231406) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045651) (lf 882810542271004722) (lf 64327672045651) (lf 64327672045651)) (node (lf 137454792966332) (lf 828760198977355826) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 112709673787525) (lf 927853683088670736) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957911) (lf 963882482657837110) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567303803656110108) (lf 6789068426640514777096) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3309863) (lf 9002893904764476096550) (lf 3309863) (lf 3309863))) (node (node (lf 5838675991) (lf 13690896408) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 119860458373204) (lf 1581247) (lf 1581247)) (node (lf 1621361844068098150) (lf 882795696313892876) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3539287) (lf 1098981670956892220) (lf 3539287) (lf 3539287))) (node (node (lf 221207) (lf 8043708243428550230044) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 972854491702034444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724918087124272316468) (lf 8707610881700160389140) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 13423370264))) (node (node (node (lf 11208302727) (lf 136353133387896) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 112162668757044) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726248130400632852) (lf 945863680263340100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023615) (lf 1098979475154960440) (lf 2023615) (lf 2023615))) (node (node (lf 11745222795) (lf 3490021400) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023607) (lf 112163609378880) (lf 66524816023607) (lf 66524816023607)) (node (lf 1802456) (lf 1098968478159634440) (lf 1802456) (lf 1802456)) (node (lf 3424567) (lf 9002839868166017318962) (lf 3424567) (lf 3424567))) (node (node (lf 84628054252200188107210760) (lf 837755296490553372) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 680003) (lf 1117024657037197396) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 6936804511016068513804) (lf 1941613) (lf 1941613)) (node (lf 3211625) (lf 9003002015344788996178) (lf 3211625) (lf 3211625))) (node (node (lf 2214830097) (lf 131948911951916) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629963) (lf 990873288258060308) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880247) (lf 7231970434992514236436) (lf 16577880247) (lf 16577880247)) (lf 95668450738220)))) (node (node (node (node (lf 90119) (lf 963865988708352046) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1116998268757737516) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 118758262431832) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905708437688) (lf 9002956945263654748180) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 13490069641) (lf 918820095554453520) (lf 13490069641) (lf 13490069641)) (node (lf 92484965266054652776169490) (lf 119860458373172) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 66526426882133) (lf 1062960569982378058) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 1062960573740580938) (lf 3326217) (lf 3326217))) (node (node (lf 5570453523) (lf 131948911951896) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 9150548936441364922432) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 7969840191345168711688) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162439) (lf 8117513249515194957880) (lf 3162439) (lf 3162439))) (node (node (lf 51129237020685) (lf 7084369465202851627036) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 860290892048072712) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 7969939272735994298380) (lf 16175194319) (lf 16175194319)) (lf 3416479))) (node (node (node (lf 1335443) (lf 112163273785402) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 1080981565829988396) (lf 12416508041) (lf 12416508041)) (node (lf 102158438020456222074355730) (lf 1098969576328912934) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332125) (lf 1062940782531280934) (lf 16846332125) (lf 16846332125))) (node (node (lf 13624500363) (lf 819734302656217104) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299827) (lf 837769591886659638) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 1099008059235991647) (lf 138003542139091) (lf 138003542139091)) (node (lf 3391773) (lf 9002812839971183280166) (lf 3391773) (lf 3391773))) (node (node (lf 46732801187861) (lf 963875879145439256) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977629) (lf 131954818023508) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 6789068428839538032652) (lf 7047274535) (lf 7047274535)) (node (lf 3293521) (lf 8707755018878469062716) (lf 3293521) (lf 3293521))) (node (node (lf 121506840682637) (lf 927851484870721564) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 666609717040283660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 891802896105521172) (lf 16577896691) (lf 16577896691)) (lf 927831143100301328))) (node (node (node (lf 13221601413) (lf 13423370324) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 963865983540953134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 882810542673657912) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056879) (lf 97867541577778) (lf 1056879) (lf 1056879))) (node (node (lf 918813498284261508) (lf 1117004867438575632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 1116992771199762486) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853149) (lf 7969660047360073564168) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 9003074048749571244070) (lf 3457325) (lf 3457325))) (node (node (lf 12282159239) (lf 136353133035544) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1117010369023246422) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 990882087370981388) (lf 7315742763) (lf 7315742763)) (node (lf 3277145) (lf 9002956971651933814852) (lf 3277145) (lf 3277145))) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 1062926485121916940) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114405) (lf 765693307493105684) (lf 16712114405) (lf 16712114405)) (lf 85764860043292))) (node (node (node (lf 11208417415) (lf 1117005968225271886) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 112163071459380) (lf 131403384971431) (lf 131403384971431)) (node (lf 103366625961301253300994070) (lf 107759119622212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658034753) (lf 972880884611612732) (lf 8658034753) (lf 8658034753))) (node (node (lf 7600842263877932630150) (lf 13690568728) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119897) (lf 1117002671636545600) (lf 66524279119897) (lf 66524279119897)) (node (lf 1769632) (lf 6789167505832317108232) (lf 1769632) (lf 1769632)) (node (lf 3473723) (lf 1098976173398753330) (lf 3473723) (lf 3473723))) (node (node (lf 3959644171) (lf 927827290380140572) (lf 3959644171) (lf 3959644171)) (node (lf 1728707) (lf 9150666044325327929434) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750572) (lf 8117396131735627300876) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3178861) (lf 9003074076237361938520) (lf 3178861) (lf 3178861))) (node (node (lf 4362346513) (lf 109963377033260) (lf 4362346513) (lf 4362346513)) (node (lf 121509793800333) (lf 1098959680724262932) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150697582724241866934) (lf 8707709960891962720276) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603180)))) (node (node (node (node (lf 1106053) (lf 102265520603188) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 136352864600108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130855776862350) (lf 11006705759) (lf 130855776862350) (lf 130855776862350)) (node (lf 2056315) (lf 9002983966861419020308) (lf 2056315) (lf 2056315))) (node (node (lf 5033271307) (lf 109960826814480) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 963883575726948404) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248486510676) (lf 115455701016658) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3326221) (lf 115459727622226) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 109963377033240) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 113263389507662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 9002857859474782650376) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 8707836081472738623544) (lf 3293511) (lf 3293511))) (node (node (lf 85837127537679366701088780) (lf 7084387479601361141788) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504384708614) (lf 891787499385962504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911055) (lf 972854492306014220) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 872488965) (lf 112163072270400) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 837765192095268910) (lf 101166211170440) (lf 101166211170440)) (node (lf 1089988771729391762) (lf 909832139498405930) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846135485) (lf 846770199440359466) (lf 16846135485) (lf 16846135485))) (node (node (lf 24740152582149) (lf 864770298930003984) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864341) (lf 7600923349557583544374) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020867820241098) (lf 6567671468958578475016) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3408159) (lf 7969822193439333613606) (lf 3408159) (lf 3408159))) (node (node (lf 85771907383428) (lf 13691846680) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685107357) (lf 1117010368754810966) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 8117234002149041668108) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 8117513251714218213436) (lf 3227987) (lf 3227987))) (node (node (lf 121508719730829) (lf 1117002669220626460) (lf 121508719730829) (lf 121508719730829)) (node (lf 119310502109321) (lf 747674510333100044) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880275) (lf 990882087907852308) (lf 16577880275) (lf 16577880275)) (lf 1080953530431176720))) (node (node (node (lf 7231862348606289805445) (lf 113263389204558) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723149) (lf 864791188308672564) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610181) (lf 1098979471933562936) (lf 64327403610181) (lf 64327403610181)) (node (lf 1007679) (lf 882806693040783416) (lf 1007679) (lf 1007679))) (node (node (lf 1171471) (lf 85764859985944) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 864793388674187322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810637) (lf 765702105733611528) (lf 1810637) (lf 1810637)) (node (lf 3506479) (lf 7231952432688632627242) (lf 3506479) (lf 3506479))) (node (node (lf 31337759301653) (lf 1117005965339246616) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705601568) (lf 963883575726997582) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 6789149493632830849036) (lf 15906726091) (lf 15906726091)) (node (lf 3244381) (lf 9002983993249698086980) (lf 3244381) (lf 3244381))) (node (node (lf 1269903) (lf 109962840096812) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 860278798225293332) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147447) (lf 7231952420594004721684) (lf 8121147447) (lf 8121147447)) (lf 89620667072540))) (node (node (node (lf 1122313) (lf 702640708586242064) (lf 1122313) (lf 1122313)) (node (lf 1581231) (lf 981890277923356724) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 909835982755938374) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195139) (lf 1098981674178215996) (lf 3195139) (lf 3195139))) (node (node (lf 10035172900632860393480) (lf 819750793317302296) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 981896881838440512) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 9002812823478508863496) (lf 942183) (lf 942183)) (node (lf 3408193) (lf 8117414170323392626744) (lf 3408193) (lf 3408193))) (node (node (lf 10537361547) (lf 1116978477548273692) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259480481796) (lf 12818645087) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726093) (lf 7231970430594467725324) (lf 15906726093) (lf 15906726093)) (lf 3285391)) (node (node (lf 12953329809) (lf 1116992771199516716) (lf 12953329809) (lf 12953329809)) (node (lf 990904631520952460) (lf 105015307173938) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528305946681) (lf 7969876226739257507860) (lf 66528305946681) (lf 66528305946681)) (lf 10939433004)))) (node (node (node (node (lf 1597573) (lf 136352529055796) (lf 1597573) (lf 1597573)) (node (lf 11745419399) (lf 119860458373164) (lf 11745419399) (lf 11745419399)) (node (lf 22549217296) (lf 134151425392735) (lf 22549217296) (lf 22549217296)) (node (lf 2056411) (lf 1098959680724336660) (lf 2056411) (lf 2056411))) (node (node (lf 9597722763) (lf 783705505637187600) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 131948912214068) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136903762043081) (lf 1062968266563772504) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326229) (lf 1062968270321975384) (lf 3326229) (lf 3326229))) (node (node (lf 14161240211) (lf 1080963973643681816) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 131955087179888) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 8117513223126915891208) (lf 15906676933) (lf 15906676933)) (node (lf 3244363) (lf 7453367414664683094076) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736230924) (lf 9150422815860589019164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 972882532000006152) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 1062926485121990668) (lf 1974385) (lf 1974385)) (lf 89619861766160))) (node (node (node (lf 4630618117) (lf 105564055699520) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488267) (lf 6863008546213539004462) (lf 32438747488267) (lf 32438747488267)) (node (lf 48933972369477) (lf 1062954526829281322) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906611389) (lf 990885387516477482) (lf 15906611389) (lf 15906611389))) (node (node (lf 9887652997285959254020) (lf 963880281084444688) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772796967) (lf 112163609296950) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020317460381850) (lf 630578721601978376) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522847) (lf 8707709970787567370278) (lf 3522847) (lf 3522847))) (node (node (lf 85771907383428) (lf 119860189937688) (lf 85771907383428) (lf 85771907383428)) (node (lf 532543) (lf 113263388557390) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 765702106002046988) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359063) (lf 972880880585080892) (lf 3359063) (lf 3359063))) (node (node (lf 8117414155484147122316) (lf 1080976071224852508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118760746303624) (lf 882782499154460684) (lf 118760746303624) (lf 118760746303624)) (node (lf 16309182643) (lf 6789149498030877360148) (lf 16309182643) (lf 16309182643)) (lf 95668450738200))) (node (node (node (lf 4764803079) (lf 117661435977814) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 963870381587218484) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 891820484734795844) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 972878685588357176) (lf 2056439) (lf 2056439))) (node (node (lf 9731956875) (lf 109961631989784) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558581) (lf 963882482926272570) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 882795696045457416) (lf 778331) (lf 778331)) (node (lf 3391797) (lf 846770195413827626) (lf 3391797) (lf 3391797))) (node (node (lf 48932092846101) (lf 1117024657037197336) (lf 48932092846101) (lf 48932092846101)) (node (lf 869299194305118368) (lf 9150566958536455831630) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846250187) (lf 6789167508031340363788) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 9003074065242245660740) (lf 3162467) (lf 3162467))) (node (node (lf 1564815) (lf 13422198828) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 882786897200971796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 8117396136133673811988) (lf 16712130791) (lf 16712130791)) (lf 112160655302684))) (node (node (node (lf 1188959098322862084) (lf 864770297587499024) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1581201) (lf 113263120072756) (lf 1581201) (lf 1581201)) (node (lf 135804250415255) (lf 108858631249990) (lf 135804250415255) (lf 135804250415255)) (node (lf 3285391) (lf 990899681167638596) (lf 3285391) (lf 3285391))) (node (node (lf 10805715085) (lf 100059182432280) (lf 10805715085) (lf 10805715085)) (node (lf 33539064487979) (lf 7896134310629814681664) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 7969822176946659196936) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 7748515317645549535288) (lf 3522881) (lf 3522881))) (node (node (lf 14698111123) (lf 837755296490618908) (lf 14698111123) (lf 14698111123)) (node (lf 112713432342661) (lf 860268901815189512) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676941) (lf 7748515293456293724172) (lf 15906676941) (lf 15906676941)) (lf 3252619)) (node (node (lf 352291) (lf 102260219002924) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 107763146154052) (lf 1695823) (lf 1695823)) (node (lf 113643491687329514818043960) (lf 9002893894868871446548) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 136352529055788))))) (node (node (node (node (node (lf 90117) (lf 112161864310830) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 963875879145439276) (lf 1466531) (lf 1466531)) (node (lf 100949364644899552838074382) (lf 115461540053074) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775325369) (lf 8117513229723985657876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 13490004103) (lf 702640710196887568) (lf 13490004103) (lf 13490004103)) (node (lf 32439284441139) (lf 113263388508212) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108004270018969750) (lf 990902975072010314) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3211529) (lf 1062958374717325382) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 113254932578328) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393267) (lf 1116998268757901376) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 9002893914660080746552) (lf 3260741) (lf 3260741))) (node (node (lf 1286173) (lf 963856087936040988) (lf 1286173) (lf 1286173)) (node (lf 8412634141899923931268) (lf 860280996443275272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449731119) (lf 891789699013197836) (lf 7449731119) (lf 7449731119)) (lf 3539321))) (node (node (node (lf 1204363) (lf 1080963977066709046) (lf 1204363) (lf 1204363)) (node (lf 1368229) (lf 119852807913516) (lf 1368229) (lf 1368229)) (node (lf 50033483997203) (lf 1062954526560845862) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846250171) (lf 882796797436133414) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624270987) (lf 963849490866274320) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 1117012562409111604) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072629275) (lf 129749620686943) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522841) (lf 134151425392744) (lf 3522841) (lf 3522841))) (node (node (lf 29139004497941) (lf 112163071459352) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 1117005970708299854) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820014244) (lf 9003074032256896827400) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211601) (lf 8707746011679214305340) (lf 3211601) (lf 3211601))) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 1062954524547579912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679251) (lf 828752501322219540) (lf 7852679251) (lf 7852679251)) (lf 109962102702096))) (node (node (node (lf 13221568645) (lf 13691846819) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422562) (lf 109962840408110) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995624981) (lf 105015306682418) (lf 51132995624981) (lf 51132995624981)) (node (lf 134156258083004) (lf 846774597486870578) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 112710479126669) (lf 112159850397712) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802102669491) (lf 1117004869988712502) (lf 135802102669491) (lf 135802102669491)) (node (lf 191321265045532) (lf 6936642379230459625480) (lf 191321265045532) (lf 191321265045532)) (node (lf 3326247) (lf 8117459196424061763622) (lf 3326247) (lf 3326247))) (node (node (lf 5838921751) (lf 117661435084824) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 131955086458964) (lf 1564859) (lf 1564859)) (node (lf 1621361844068098148) (lf 891802895568650252) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3178841) (lf 7969939303522319876164) (lf 3178841) (lf 3178841))) (node (node (lf 778263) (lf 981870486714220572) (lf 778263) (lf 778263)) (node (lf 12175328513094792527882) (lf 990868890211549196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 112434528969722038816768052) (lf 9002758786880050085908) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 13691543576))) (node (node (node (lf 13355786375) (lf 136353133650040) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 102260219002932) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 972885278027612228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958079) (lf 882808892064038972) (lf 1958079) (lf 1958079))) (node (node (lf 13892706443) (lf 100059182366744) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 927851487286640704) (lf 66524279136281) (lf 66524279136281)) (node (lf 14765719712) (lf 6789149491433807593480) (lf 14765719712) (lf 14765719712)) (node (lf 3359035) (lf 846774593460338738) (lf 3359035) (lf 3359035))) (node (node (lf 1269787) (lf 864776894657429532) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 8855419057754612645974) (lf 1614019) (lf 1614019)) (node (lf 62129722712109) (lf 7231952416195958210572) (lf 62129722712109) (lf 62129722712109)) (node (lf 3228009) (lf 1098993765584797778) (lf 3228009) (lf 3228009))) (node (node (lf 4362346525) (lf 136347495333932) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849485) (lf 105013293416468) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 7969840197942238478356) (lf 16577781975) (lf 16577781975)) (lf 10939170860)))) (node (node (node (node (lf 155655) (lf 981880387217866798) (lf 155655) (lf 155655)) (node (lf 30239724199943) (lf 13691846700) (lf 30239724199943) (lf 30239724199943)) (node (lf 130855776895174) (lf 120959098191964) (lf 130855776895174) (lf 130855776895174)) (node (lf 1121531563521802424) (lf 8117540251321749930004) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 900799099506311300) (lf 702640712344371216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319406406334308386) (lf 131955086458932) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48934106603545) (lf 1098989367538212938) (lf 48934106603545) (lf 48934106603545)) (node (lf 3457291) (lf 1098989370759610442) (lf 3457291) (lf 3457291))) (node (node (lf 10134659219) (lf 136347495333912) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 8855419045659984740416) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 8117414143935113560072) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 9002956965054864048184) (lf 3211591) (lf 3211591))) (node (node (lf 51131384569877) (lf 918834390011133980) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504854511682) (lf 882810539452432392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194287) (lf 8117513225325939146764) (lf 16175194287) (lf 16175194287)) (lf 3383707))) (node (node (node (lf 1597587) (lf 981886984287633466) (lf 1597587) (lf 1597587)) (node (lf 1515685) (lf 1080983764853276716) (lf 1515685) (lf 1515685)) (node (lf 133605361377491) (lf 860288695306485802) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332093) (lf 1098969579550310438) (lf 16846332093) (lf 16846332093))) (node (node (lf 7453250302387237781643) (lf 9150404794865009737744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 9150422830154240180278) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 5460866824533992112136) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440925) (lf 6936804525309719674918) (lf 3440925) (lf 3440925))) (node (node (lf 83418980732527781374738436) (lf 981890277923356696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221912093) (lf 136352864600148) (lf 35738221912093) (lf 35738221912093)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (node (lf 3342673) (lf 9002902924058358759484) (lf 3342673) (lf 3342673))) (node (node (lf 103914386137229) (lf 109961632448540) (lf 103914386137229) (lf 103914386137229)) (node (lf 119310502125765) (lf 105014367453196) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846332147) (lf 909817294615035924) (lf 16846332147) (lf 16846332147)) (lf 89619862028304))) (node (node (node (lf 11074183301) (lf 117661167542358) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 981880382318870574) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076869) (lf 891817741928415288) (lf 51133264076869) (lf 51133264076869)) (node (lf 1056863) (lf 1062947379601047602) (lf 1056863) (lf 1056863))) (node (node (lf 918820095555379338) (lf 927820693713305616) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968320663) (lf 9150666024534118629430) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 8117233999950018412552) (lf 14832853197) (lf 14832853197)) (node (lf 3359023) (lf 6789203553321033809962) (lf 3359023) (lf 3359023))) (node (node (lf 14429642887) (lf 113255335444504) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 1080983771027472474) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7181262891) (lf 90169349570572) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 8117540277710028996676) (lf 3359067) (lf 3359067))) (node (node (lf 1319055) (lf 9150666010240467468316) (lf 1319055) (lf 1319055)) (node (lf 113813212455051) (lf 1098955282677751820) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355885498596) (lf 6789203541226405904404) (lf 136355885498596) (lf 136355885498596)) (lf 89620667007004))) (node (node (node (lf 13355901063) (lf 981902379597906006) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971407) (lf 927847081589604404) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 1062957271447494724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8657969217) (lf 990895283121127484) (lf 8657969217) (lf 8657969217))) (node (node (lf 1187857) (lf 5637505048) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 927853686309896256) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 7231970454783723536440) (lf 3506491) (lf 3506491))) (node (node (lf 6107389979) (lf 85767544471580) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 105013293342740) (lf 1613893) (lf 1613893)) (node (lf 1639371844329701420) (lf 828739304229896204) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3195245) (lf 1098999263142936668) (lf 3195245) (lf 3195245))) (node (node (lf 10805813393) (lf 112162400288812) (lf 10805813393) (lf 10805813393)) (node (lf 130305886822541) (lf 105014501867558) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 9002857866071852417044) (lf 2039929) (lf 2039929)) (lf 105564055535660)))) (node (node (node (node (lf 1138821) (lf 105564055535668) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 113263388508204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071970524325265550) (lf 129755191214188) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8255135803) (lf 990873288862040084) (lf 8255135803) (lf 8255135803))) (node (node (lf 2885902347) (lf 112159850070032) (lf 2885902347) (lf 2885902347)) (node (lf 133603213631667) (lf 1117005965339246644) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248486510616) (lf 1062964968028889170) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3490065) (lf 1062964971787092050) (lf 3490065) (lf 3490065))) (node (node (lf 12013723795) (lf 112162400288792) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 13691846740) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 7748515291257270468616) (lf 7315693637) (lf 7315693637)) (node (lf 3342663) (lf 9002983986652628320312) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736280084) (lf 900822190524940316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 909801897895477256) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911023) (lf 8707836057283482812428) (lf 16040911023) (lf 16040911023)) (lf 89619861536784))) (node (node (node (lf 1409359877) (lf 112163273834560) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 109962840145966) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 972870984376451114) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443613405) (lf 882798996459388970) (lf 16443613405) (lf 16443613405))) (node (node (lf 24740957921293) (lf 9150449830861283524624) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325524299797) (lf 864791189650931766) (lf 64325524299797) (lf 64325524299797)) (node (lf 990912328639266970) (lf 6789032397843495747592) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440927) (lf 828753597881057318) (lf 3440927) (lf 3440927))) (node (node (lf 85771907383428) (lf 113263120072728) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 1080983770759037018) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 666609717644263436) (lf 16577781927) (lf 16577781927)) (node (lf 3277139) (lf 945859282820808764) (lf 3277139) (lf 3277139))) (node (node (lf 6936696433977169445004) (lf 927853683893977116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118760746303684) (lf 765688908842614796) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880243) (lf 90169886441492) (lf 16577880243) (lf 16577880243)) (lf 1116982327450206224))) (node (node (node (lf 1105927) (lf 113263389466702) (lf 1105927) (lf 1105927)) (node (lf 1351139265865949226) (lf 109963377033268) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48933972254741) (lf 882810542942093372) (lf 48933972254741) (lf 48933972254741)) (node (lf 974959) (lf 891813892295540792) (lf 974959) (lf 974959))) (node (node (lf 3154255887) (lf 85765396856856) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 801730902752641032) (lf 14832738461) (lf 14832738461)) (node (lf 3162419) (lf 7969822195638356869162) (lf 3162419) (lf 3162419))) (node (node (lf 31338296188949) (lf 131948912214040) (lf 31338296188949) (lf 31338296188949)) (node (lf 11806492703664705568800) (lf 981897974504915022) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726059) (lf 747674510937079820) (lf 15906726059) (lf 15906726059)) (node (lf 3277149) (lf 990899677141106756) (lf 3277149) (lf 3277149))) (node (node (lf 1564827) (lf 100059182432300) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 860285395295158292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798679) (lf 7453313349478921994260) (lf 7986798679) (lf 7986798679)) (lf 819744752848519196))) (node (node (node (lf 13745036271623) (lf 79167790186512) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433745) (lf 1080969471201902644) (lf 1433745) (lf 1433745)) (node (lf 119311441748119) (lf 945864786217418822) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 891820489365307460) (lf 3219847) (lf 3219847))) (node (node (lf 9731956877) (lf 837765192095219736) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 1080976073640771648) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 6936804508817045258248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440961) (lf 846777891995222072) (lf 3440961) (lf 3440961))) (node (node (lf 12550643867) (lf 900815593455075356) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 134153237332063) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177957) (lf 7305757406889440149516) (lf 16175177957) (lf 16175177957)) (lf 3482023)) (node (node (lf 1319057) (lf 864793387331960876) (lf 1319057) (lf 1319057)) (node (lf 1062962225558880396) (lf 105015709827128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500640313) (lf 8117450179329202356244) (lf 66527500640313) (lf 66527500640313)) (lf 117658683621420)))) (node (node (node (node (lf 1138823) (lf 837769597188259894) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 131955086458924) (lf 15503581351) (lf 15503581351)) (node (lf 184725470298128) (lf 860285396503117862) (lf 184725470298128) (lf 184725470298128)) (node (lf 2056379) (lf 9003074038853966594068) (lf 2056379) (lf 2056379))) (node (node (lf 10403029131) (lf 864770297587728400) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 136347495596084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885001) (lf 1098997064119607384) (lf 16711885001) (lf 16711885001)) (node (lf 3375385) (lf 1098997067341004888) (lf 3375385) (lf 3375385))) (node (node (lf 14161436819) (lf 1116992771199516696) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 136353133691000) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676901) (lf 9002956938666584981512) (lf 15906676901) (lf 15906676901)) (node (lf 3260747) (lf 7748515319844572790844) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 900825489059872796) (lf 86322065875085) (lf 86322065875085)) (node (lf 118210990497927) (lf 972852292678778888) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584194665) (lf 1098955282677825548) (lf 7584194665) (lf 7584194665)) (lf 819744752043212816))) (node (node (node (lf 4630683653) (lf 963875884313002048) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 7084369475098456277038) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610195) (lf 1062942977796333610) (lf 64327403610195) (lf 64327403610195)) (node (lf 137455329968348) (lf 93469495066666) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 86321394720907) (lf 981894679593959440) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796951) (lf 963880283634581558) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 8707493781512778776584) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 9002857875967457067046) (lf 3162407) (lf 3162407))) (node (node (lf 10470203524) (lf 131954818023448) (lf 10470203524) (lf 10470203524)) (node (lf 516155) (lf 981897982155374670) (lf 516155) (lf 516155)) (node (lf 13282196226605860044900) (lf 801730903021076492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408215) (lf 9002983988851651575868) (lf 3408215) (lf 3408215))) (node (node (lf 8117414157133615890572) (lf 1117004868243882012) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118760746287240) (lf 891789698409218060) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007157) (lf 6936723450620822208532) (lf 2007157) (lf 2007157)) (lf 100066497314840))) (node (node (node (lf 4765048839) (lf 119860459233370) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 1116992771199516724) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045589) (lf 909834889686761540) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 990893084097871928) (lf 2056431) (lf 2056431))) (node (node (lf 9731956871) (lf 112160655245336) (lf 9731956871) (lf 9731956871)) (node (lf 31339772813337) (lf 1117004870257147962) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 945846090828759048) (lf 778327) (lf 778327)) (node (lf 3424565) (lf 8707709972986590625834) (lf 3424565) (lf 3424565))) (node (node (lf 48932092846089) (lf 783712100156801052) (lf 48932092846089) (lf 48932092846089)) (node (lf 565315) (lf 981902372551442516) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 6936741460621285212172) (lf 16846250155) (lf 16846250155)) (node (lf 3195235) (lf 8117540285406610391122) (lf 3195235) (lf 3195235))) (node (node (lf 855771900466610318) (lf 13690634284) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 121509793849541) (lf 909808494965243924) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130775) (lf 828743702276407316) (lf 16712130775) (lf 16712130775)) (lf 112161126055964))) (node (node (node (lf 1188963496369373188) (lf 112159849906192) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1974465) (lf 13422460980) (lf 1974465) (lf 1974465)) (node (lf 135804116164807) (lf 1062958370959122502) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 107763146227780) (lf 3293443) (lf 3293443))) (node (node (lf 10805715081) (lf 102258474123288) (lf 10805715081) (lf 10805715081)) (node (lf 94905178124558541550665754) (lf 8043708263219759530048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 8117396129536604045320) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 7969876246530466807864) (lf 3547567) (lf 3547567))) (node (node (lf 12550627467) (lf 864776894657495068) (lf 12550627467) (lf 12550627467)) (node (lf 125907571875973) (lf 666607518017028104) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080994218402152652) (lf 7969876222341210996748) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3375481)) (node (node (lf 417827) (lf 1116994970222805036) (lf 417827) (lf 417827)) (node (lf 5302214727) (lf 108864470286406) (lf 5302214727) (lf 5302214727)) (node (lf 113643749955258445145505848) (lf 7748524305053594992660) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 95668450787374))))) (node (node (node (node (node (lf 155653) (lf 112163273687086) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 981890277923356716) (lf 15369281669) (lf 15369281669)) (node (lf 131405532717255) (lf 115459727548498) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641107641) (lf 945837292588253204) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731907717) (lf 7084252365015470014480) (lf 9731907717) (lf 9731907717)) (node (lf 32439150206995) (lf 13690896436) (lf 32439150206995) (lf 32439150206995)) (node (lf 1108003719927611542) (lf 111057654505546) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227913) (lf 1098987171736354886) (lf 3227913) (lf 3227913))) (node (node (lf 3422724115) (lf 5637570584) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 8043744292016778559552) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 7305757404690416893960) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 7969903268128231079992) (lf 3293509) (lf 3293509))) (node (node (lf 18143888187405) (lf 1080949679992504348) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 860285394489851912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194347) (lf 8117477196528920117260) (lf 16175194347) (lf 16175194347)) (lf 3187075))) (node (node (node (lf 1335435) (lf 864793393975787578) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 131948912214060) (lf 1515687) (lf 1515687)) (node (lf 102158438020456222141603906) (lf 1062940778773078054) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846119099) (lf 891803996690890790) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476885643) (lf 1116971880478572560) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 1117024657037197364) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 134153237332072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244315) (lf 1099008062457282668) (lf 3244315) (lf 3244315))) (node (node (lf 46731190542357) (lf 927847081589604376) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064438813) (lf 117661166649428) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 738671712144621580) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 9002893916859104002108) (lf 3244369) (lf 3244369))) (node (node (lf 121506840682645) (lf 9150449837458353291292) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 1062924286098661384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679219) (lf 846766899831734292) (lf 7852679219) (lf 7852679219)) (lf 112161125957648))) (node (node (node (lf 10000375941) (lf 13691846851) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 927853685101936686) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158341) (lf 1062954527366152242) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056891) (lf 882803394505900082) (lf 1056891) (lf 1056891))) (node (node (lf 702640716170477700) (lf 963882480107700240) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 9150512902146787754038) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 7231790284410349322248) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 9002956955159259398182) (lf 3375405) (lf 3375405))) (node (node (lf 12282159251) (lf 119860458373144) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 136353133035604) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 945846091097194508) (lf 1925227) (lf 1925227)) (node (lf 3211609) (lf 8117513256112264724548) (lf 3211609) (lf 3211609))) (node (node (lf 86441664369572614215221262) (lf 1080949679992766492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 105012756545548) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724904574675183108148) (lf 6567806583544469602324) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 13691805720))) (node (node (node (lf 11208351879) (lf 113260637093966) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 1116994970222805044) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 990899676537126980) (lf 1761367) (lf 1761367)) (node (lf 137455464202430) (lf 891816091318796348) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 13892706439) (lf 105557411594264) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 109964048367680) (lf 35737953542169) (lf 35737953542169)) (node (lf 14765719712) (lf 6936723444023752441864) (lf 14765719712) (lf 14765719712)) (node (lf 3391803) (lf 9002857882564526833714) (lf 3391803) (lf 3391803))) (node (node (lf 3959660571) (lf 109961632120860) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 1639371844329750628) (lf 7748461250260765179916) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309929) (lf 9003002018643323879512) (lf 3309929) (lf 3309929))) (node (node (lf 2214797329) (lf 837769590141796396) (lf 2214797329) (lf 2214797329)) (node (lf 130305886871693) (lf 81370840555540) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781943) (lf 8117414150532183326740) (lf 16577781943) (lf 16577781943)) (lf 100066497314860)))) (node (node (node (node (lf 155659) (lf 1116988376039227438) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 13422460972) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813011087502) (lf 120957285687388) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905708208312) (lf 972858890352525332) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1138699) (lf 819734300642869264) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 136353133035572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882073) (lf 972892974609006674) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 972892979239518290) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 837769590141796376) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109979) (lf 9150566950839874437184) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 846751503716155400) (lf 7315726437) (lf 7315726437)) (node (lf 3227975) (lf 8117540271112959230008) (lf 3227975) (lf 3227975))) (node (node (lf 51131384569869) (lf 819740899725983772) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027664488512300269574) (lf 882780300131205128) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943823) (lf 9002956940865608237068) (lf 16040943823) (lf 16040943823)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 1116994973108994106) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351817) (lf 1117012562409111596) (lf 1351817) (lf 1351817)) (node (lf 1089990970954113218) (lf 882810541734133802) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846266589) (lf 801734203166572586) (lf 16846266589) (lf 16846266589))) (node (node (lf 1155085) (lf 837748701165731856) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 900825490804703286) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855819) (lf 738667313829609480) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 83418980840614172431630340) (lf 1080969471201902616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661785629) (lf 981902379933450326) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911047) (lf 7748299120674179547148) (lf 16040911047) (lf 16040911047)) (node (lf 3162451) (lf 909830485801779260) (lf 3162451) (lf 3162451))) (node (node (lf 121506572181645) (lf 981894680399265820) (lf 121506572181645) (lf 121506572181645)) (node (lf 110514274869385) (lf 90169349496844) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443662547) (lf 945846091634065428) (lf 16443662547) (lf 16443662547)) (lf 963859940119330832))) (node (node (node (lf 13221666949) (lf 119860190535770) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 1116988373153251374) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672078421) (lf 105015709335608) (lf 64327672078421) (lf 64327672078421)) (node (lf 1007735) (lf 1098976176620077106) (lf 1007735) (lf 1007735))) (node (node (lf 918820095354028164) (lf 7896134284241535614992) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010591510958326464662) (lf 900825491073138746) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 8707529810309797806088) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408175) (lf 6936777505910978658346) (lf 3408175) (lf 3408175))) (node (node (lf 14429905047) (lf 963883575726948376) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 1117012568046501978) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040960235) (lf 1062939681409040396) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 972885278631592004) (lf 3391835) (lf 3391835))) (node (node (lf 1564833) (lf 819750793317302316) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 105014367518740) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023543) (lf 6936777493816350752788) (lf 2023543) (lf 2023543)) (lf 85766403620892))) (node (node (node (lf 13356032135) (lf 1117012565295038554) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 105558753935412) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215052822) (lf 1098986074036666436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 103365099716668) (lf 3162371) (lf 3162371))) (node (node (lf 1140973577) (lf 131948911886360) (lf 1140973577) (lf 1140973577)) (node (lf 12953526455) (lf 112163071623232) (lf 12953526455) (lf 12953526455)) (node (lf 876645) (lf 6936777487219280986120) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 7748479288848530505784) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957988797898440714) (lf 963856087935975452) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1459221260487139394) (lf 12819136607) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175177963) (lf 8707691942095406694412) (lf 16175177963) (lf 16175177963)) (node (lf 3244397) (lf 1099008059235991656) (lf 3244397) (lf 3244397))) (node (node (lf 12953329821) (lf 963870381587218476) (lf 12953329821) (lf 12953329821)) (node (lf 130306960629901) (lf 105014770303018) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528306077785) (lf 7305793440084505690132) (lf 66528306077785) (lf 66528306077785)) (lf 13691543596)))) (node (node (node (node (lf 1204357) (lf 13691543604) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 13690896428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7583948817) (lf 129753378816095) (lf 7583948817) (lf 7583948817)) (node (lf 2056435) (lf 9003001981259928535060) (lf 2056435) (lf 2056435))) (node (node (lf 5033517067) (lf 1080943082922672144) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 117653516222516) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384969) (lf 990910671653404760) (lf 14564384969) (lf 14564384969)) (node (lf 3178773) (lf 1098993768806121554) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 927841584031383576) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 117661436018774) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 9002893888271801679880) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 9003002001051137835064) (lf 3162443) (lf 3162443))) (node (node (lf 85837127663781805736280076) (lf 918836589034422300) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 945860934235734024) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040714415) (lf 9002983962463372509196) (lf 16040714415) (lf 16040714415)) (lf 734172510832263184))) (node (node (node (lf 4630585349) (lf 927847087293972544) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 112161863401518) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 990885382885965866) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443613373) (lf 891806195714146346) (lf 16443613373) (lf 16443613373))) (node (node (lf 9887580933094851559428) (lf 112163608985616) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93091568025198314593337364) (lf 8855301946572114755638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020867820241050) (lf 6936606350433440595976) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3473695) (lf 8707691956389057855526) (lf 3473695) (lf 3473695))) (node (node (lf 10470203538) (lf 13422460952) (lf 10470203538) (lf 10470203538)) (node (lf 105565801365660) (lf 1117012567778066522) (lf 105565801365660) (lf 105565801365660)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 9002956967253887303740) (lf 3391829) (lf 3391829))) (node (node (lf 8117288054694580748428) (lf 112160655704092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 110514207752328) (lf 860288693293219852) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315731) (lf 1062939681945911316) (lf 16846315731) (lf 16846315731)) (lf 10939105304))) (node (node (node (lf 1543577607) (lf 13691543636) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 112162400288820) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610133) (lf 882808887433527356) (lf 64327403610133) (lf 64327403610133)) (node (lf 974943) (lf 909828290805055544) (lf 974943) (lf 974943))) (node (node (lf 5301739535) (lf 819740897712504856) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 112163609329722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 828752500516913160) (lf 1810589) (lf 1810589)) (node (lf 3277107) (lf 828755796904312874) (lf 3277107) (lf 3277107))) (node (node (lf 31337759285257) (lf 136347495596056) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559225) (lf 8043744299713359953998) (lf 12953559225) (lf 12953559225)) (node (lf 16040943819) (lf 9002758782482003574796) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 9003002007648207601732) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 102258474123308) (lf 1237135) (lf 1237135)) (node (lf 8634004080183119200394) (lf 860288693830090772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986667575) (lf 7748461254658811691028) (lf 7986667575) (lf 7986667575)) (lf 837759151358033948))) (node (node (node (lf 13745036271621) (lf 79168327057424) (lf 13745036271621) (lf 13745036271621)) (node (lf 1974447) (lf 1116998268757737524) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 972886377539240006) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 909834887874822212) (lf 3227907) (lf 3227907))) (node (node (lf 9731956873) (lf 112161863352344) (lf 9731956873) (lf 9731956873)) (node (lf 136352328261814) (lf 1117004870659801152) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 7231952413996934955016) (lf 1892581) (lf 1892581)) (node (lf 3473729) (lf 8707709980683172020280) (lf 3473729) (lf 3473729))) (node (node (lf 14698127515) (lf 918829991964557340) (lf 14698127515) (lf 14698127515)) (node (lf 11953940565910645915652) (lf 860264503768612872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057823949) (lf 7969840193544191967244) (lf 132507057823949) (lf 132507057823949)) (lf 3277173)) (node (node (lf 1581217) (lf 109963645501484) (lf 1581217) (lf 1581217)) (node (lf 1062970472097464460) (lf 105015978262588) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 113643749955258445950943320) (lf 882786897804951572) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 119857706909740)))) (node (node (node (node (lf 1204359) (lf 837769590745808950) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 136353133035564) (lf 12282290311) (lf 12282290311)) (node (lf 22549495824) (lf 860288695038050342) (lf 22549495824) (lf 22549495824)) (node (lf 16846315739) (lf 765703207124287526) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476770955) (lf 109960826880016) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 981902372551442484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 136354006221000) (lf 120953259155548) (lf 136354006221000) (lf 136354006221000)) (node (lf 3408153) (lf 120957285761116) (lf 3408153) (lf 3408153))) (node (node (lf 7748434236364146507923) (lf 112162668757016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026797) (lf 113263120121934) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547845) (lf 8117540244724680163336) (lf 16443547845) (lf 16443547845)) (node (lf 3293515) (lf 7969876248729490063420) (lf 3293515) (lf 3293515))) (node (node (lf 121506572230805) (lf 918839887569354780) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 990866691188293640) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194349) (lf 747687708029403156) (lf 16175194349) (lf 16175194349)) (lf 837759150552727568))) (node (node (node (lf 9463472261) (lf 981890282822516800) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 7084387489496965791790) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972369429) (lf 860288695843356722) (lf 48933972369429) (lf 48933972369429)) (node (lf 137455329968316) (lf 1062942981554536490) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 112709673787531) (lf 1080973871396290576) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855638) (lf 1080973873946427446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 9002641686692668473352) (lf 51133398294557) (lf 51133398294557)) (node (lf 3211559) (lf 7305793449980110340134) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 136352864600088) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1117005970976735310) (lf 516151) (lf 516151)) (node (lf 1621357445551800420) (lf 828752500785348620) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424599) (lf 990895279094595644) (lf 3424599) (lf 3424599))) (node (node (lf 270363) (lf 927827290783072284) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 909804096918732812) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 7231871355800711905300) (lf 66528305913909) (lf 66528305913909)) (lf 102265520603160))) (node (node (node (lf 9597689991) (lf 131955086876784) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 864793387331960884) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 909834883244310596) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056383) (lf 101166076461112) (lf 2056383) (lf 2056383))) (node (node (lf 11745239183) (lf 1080949679992307736) (lf 11745239183) (lf 11745239183)) (node (lf 66524279136309) (lf 981886979388637242) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 90169081135112) (lf 778319) (lf 778319)) (node (lf 3506485) (lf 1062942977796407338) (lf 3506485) (lf 3506485))) (node (node (lf 84628054144109948558278664) (lf 85765396987932) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 581699) (lf 1080981565829988436) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 6789203536828359393292) (lf 15772246187) (lf 15772246187)) (node (lf 3309923) (lf 9002984000946279481426) (lf 3309923) (lf 3309923))) (node (node (lf 1318945) (lf 5637570604) (lf 1318945) (lf 1318945)) (node (lf 130305886871749) (lf 945837291984273428) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130743) (lf 8707691946493453205524) (lf 16712130743) (lf 16712130743)) (lf 112160655564828))) (node (node (node (lf 1188963496839159814) (lf 79170474541072) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1974417) (lf 119860189937716) (lf 1974417) (lf 1974417)) (node (lf 1108004270019068102) (lf 1098987168514957382) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3318163) (lf 1062957275205697604) (lf 3318163) (lf 3318163))) (node (node (lf 720655664502898824) (lf 105557411659800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 94905178124558541550600218) (lf 9150512907644345892928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 828737105206640648) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 8117450199120411656248) (lf 3178821) (lf 3178821))) (node (node (lf 14698111115) (lf 109961632186396) (lf 14698111115) (lf 14698111115)) (node (lf 125907840311429) (lf 105014367420424) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 1351843) (lf 109964048203820) (lf 1351843) (lf 1351843)) (node (lf 7449731147) (lf 108862657781830) (lf 7449731147) (lf 7449731147)) (node (lf 113643749955257345633878072) (lf 7748542319452104507412) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819750800632234030))))) (node (node (node (node (node (lf 548869) (lf 95668451049518) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 1080969471201902636) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813078204559) (lf 118760074936408) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905708437720) (lf 8707809040083765051412) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 13490004101) (lf 900805697044971536) (lf 13490004101) (lf 13490004101)) (node (lf 63225878437907) (lf 117661435084852) (lf 63225878437907) (lf 63225878437907)) (node (lf 1777753) (lf 1062960575552520266) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 111061681111114) (lf 3293449) (lf 3293449))) (node (node (lf 5570207763) (lf 117653515960344) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 8855401031261475225664) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 7748479262460251439112) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 7969939296925250109496) (lf 3342661) (lf 3342661))) (node (node (lf 33537050976269) (lf 1116978477548339228) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026932878448541828) (lf 860288693024784392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194343) (lf 909804097522712588) (lf 16175194343) (lf 16175194343)) (lf 3219847))) (node (node (node (lf 1597579) (lf 112162669617210) (lf 1597579) (lf 1597579)) (node (lf 1368201) (lf 136347495596076) (lf 1368201) (lf 1368201)) (node (lf 102158438020455122562727954) (lf 1098983323579875366) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332141) (lf 91270471811110) (lf 16846332141) (lf 16846332141))) (node (node (lf 13624369291) (lf 7084369458605781860368) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 7084387493895012302902) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 134148204068959) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375389) (lf 6789167522324991524902) (lf 3375389) (lf 3375389))) (node (node (lf 46732801155093) (lf 105558753935384) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977645) (lf 119860189937748) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274567) (lf 6124985642184786214924) (lf 7047274567) (lf 7047274567)) (node (lf 3260753) (lf 891816087292264508) (lf 3260753) (lf 3260753))) (node (node (lf 103914654638221) (lf 112163609083932) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 1098953083654496264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 882795696850763796) (lf 7718199347) (lf 7718199347)) (lf 112163273441296))) (node (node (node (lf 11074117765) (lf 113263120769102) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578863022218) (lf 112161863663662) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 860290895269298232) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056887) (lf 891810593760657458) (lf 1056887) (lf 1056887))) (node (node (lf 7526974222789667537028) (lf 981896878617214992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418983) (lf 1080963973643927606) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810651) (lf 7748299118475156291592) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 1062940778773151782) (lf 3391789) (lf 3391789))) (node (node (lf 14429642899) (lf 131955086458904) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 981902380201885782) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 972867688861466636) (lf 7315742795) (lf 7315742795)) (node (lf 3227993) (lf 945863680867319876) (lf 3227993) (lf 3227993))) (node (node (lf 1319067) (lf 1116978477548601372) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 76972794044428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114419) (lf 6789167512429386874900) (lf 16712114419) (lf 16712114419)) (lf 113260637044760))) (node (node (node (lf 13355835527) (lf 963883580894396494) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 109964048203828) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587207) (lf 107764958167108) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658034801) (lf 909830489828311100) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892968591) (lf 13422133272) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 1080973874617516096) (lf 66524816023605) (lf 66524816023605)) (node (lf 1802400) (lf 8707610875103090622472) (lf 1802400) (lf 1802400)) (node (lf 3440955) (lf 9002893911361545863218) (lf 3440955) (lf 3440955))) (node (node (lf 6107144219) (lf 112160655376412) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 9150666042126304673878) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 7969822179145682452492) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342697) (lf 1098997064119681112) (lf 3342697) (lf 3342697))) (node (node (lf 4362346521) (lf 864791188308672556) (lf 4362346521) (lf 4362346521)) (node (lf 130306960629957) (lf 1062930883168428052) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577650871) (lf 846758100785922068) (lf 16577650871) (lf 16577650871)) (lf 100060054863916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497314868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 131954818023468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130855776895118) (lf 12819136616) (lf 130855776895118) (lf 130855776895118)) (node (lf 136905573990584) (lf 8707836061681529323540) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2885787659) (lf 864770297587662864) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 113255335444532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426865689) (lf 990907373118521426) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 990907377749033042) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 864791188308672536) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 9150666030031676768320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 8707709954294892953608) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 972878681561825336) (lf 3260743) (lf 3260743))) (node (node (lf 85835946946058649289785356) (lf 9150404801462079504412) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027736546106338197510) (lf 891817738707189768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943791) (lf 8117540246923703418892) (lf 16040943791) (lf 16040943791)) (lf 3506559))) (node (node (node (lf 1089541) (lf 109964049014848) (lf 1089541) (lf 1089541)) (node (lf 1515657) (lf 1117024657037197356) (lf 1515657) (lf 1515657)) (node (lf 981902380672499858) (lf 882798991828877354) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846266557) (lf 828755800930844714) (lf 16846266557) (lf 16846266557))) (node (node (lf 24740152582155) (lf 918839886764048400) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325524332597) (lf 918839889314185270) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410684874907) (lf 6124949611188743929864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359007) (lf 7305739406784581795878) (lf 3359007) (lf 3359007))) (node (node (lf 83418980840616371454885892) (lf 1116998268757737496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953559227) (lf 1080981571735781462) (lf 12953559227) (lf 12953559227)) (node (lf 16040911015) (lf 7969660049559096819724) (lf 16040911015) (lf 16040911015)) (node (lf 3195219) (lf 9002920938456868274236) (lf 3195219) (lf 3195219))) (node (node (lf 121508719730837) (lf 1080973872201596956) (lf 121508719730837) (lf 121508719730837)) (node (lf 119310502125705) (lf 860278797688422412) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662515) (lf 972867689398337556) (lf 16443662515) (lf 16443662515)) (lf 981874338628845584))) (node (node (node (lf 13221798021) (lf 131954818441328) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 837769590141796404) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076821) (lf 1062954527768805432) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007727) (lf 846777896021753912) (lf 1007727) (lf 1007727))) (node (node (lf 918820095555379332) (lf 1080943082922999824) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653869361651925158) (lf 918839889582620730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 9002677715489687502856) (lf 14832853149) (lf 14832853149)) (node (lf 3457327) (lf 6936804527508742930474) (lf 3457327) (lf 3457327))) (node (node (lf 963870385950048390) (lf 981897974504865816) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 1117024662674407536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 1098968478428069900) (lf 16846266603) (lf 16846266603)) (node (lf 3490139) (lf 8707836088069808390212) (lf 3490139) (lf 3490139))) (node (node (lf 1269911) (lf 864786790262095916) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 90169886367764) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147479) (lf 6936804515414115024916) (lf 8121147479) (lf 8121147479)) (lf 783715955829489692))) (node (node (node (lf 7305658333200028598407) (lf 1117024659922944112) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 963875879145439284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 1098986069003329604) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 1062952877159186492) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 136347495268376) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 963882483328925760) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 8707664918298619166728) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 7969840217733447778360) (lf 3375425) (lf 3375425))) (node (node (lf 10537361555) (lf 1080949679992438812) (lf 10537361555) (lf 10537361555)) (node (lf 1459212463387459588) (lf 107764958093380) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132507057873101) (lf 9002839847275296391180) (lf 132507057873101) (lf 132507057873101)) (lf 3309933)) (node (node (lf 1319069) (lf 1080963973643681836) (lf 1319069) (lf 1319069)) (node (lf 1062970472097464516) (lf 93469494992938) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528306077753) (lf 7748515297854340235284) (lf 66528306077753) (lf 66528306077753)) (lf 13691805740)))) (node (node (node (node (lf 1335429) (lf 131952334995508) (lf 1335429) (lf 1335429)) (node (lf 12282355879) (lf 117661435084844) (lf 12282355879) (lf 12282355879)) (node (lf 22549495886) (lf 134153237725300) (lf 22549495886) (lf 22549495886)) (node (lf 2056427) (lf 1062930883168501780) (lf 2056427) (lf 2056427))) (node (node (lf 80396297311661228071944203) (lf 918829991159250960) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 837769598262853778) (lf 119852807913524) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885015) (lf 118754235899992) (lf 16711885015) (lf 16711885015)) (node (lf 3293461) (lf 118758262505560) (lf 3293461) (lf 3293461))) (node (node (lf 12013756563) (lf 100061195714584) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 119860459274330) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 7969939270536971042824) (lf 16443613413) (lf 16443613413)) (node (lf 3195211) (lf 1062950674377801784) (lf 3195211) (lf 3195211))) (node (node (lf 85837127663780156267462668) (lf 837755298235498524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 945830694914506760) (lf 113812943986823) (lf 113812943986823)) (node (lf 8855513644349823500462) (lf 9003001976861882023948) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 89619861700624))) (node (node (node (lf 1409392645) (lf 927848738507571264) (lf 1409392645) (lf 1409392645)) (node (lf 25841543503883) (lf 1116988373152989230) (lf 25841543503883) (lf 25841543503883)) (node (lf 51133264076883) (lf 105014769811498) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443482301) (lf 972870989006962730) (lf 16443482301) (lf 16443482301))) (node (node (lf 9887652990688889487364) (lf 109960827142160) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 8117197971152999383048) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3490079) (lf 846767996390572070) (lf 3490079) (lf 3490079))) (node (node (lf 10000416900) (lf 117661166649368) (lf 10000416900) (lf 10000416900)) (node (lf 1564735) (lf 1117024662405972080) (lf 1564735) (lf 1564735)) (node (lf 1108016365720617126) (lf 747687707492532236) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 8117540273311982485564) (lf 3424597) (lf 3424597))) (node (node (lf 8117414157133615939724) (lf 963882480913006620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 972888033719779464) (lf 882810539720867852) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846315699) (lf 1098968478964940820) (lf 16846315699) (lf 16846315699)) (lf 13086588952))) (node (node (node (lf 2617319431) (lf 13691805780) (lf 2617319431) (lf 2617319431)) (node (lf 1351139265865949196) (lf 100061195714612) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 64327672045637) (lf 105015977771068) (lf 64327672045637) (lf 64327672045637)) (node (lf 115457138689183988937637950) (lf 945857087824085048) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 864776894657298456) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 112162668970042) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 846766899026427912) (lf 14832738461) (lf 14832738461)) (node (lf 3326259) (lf 8707691958588081111082) (lf 3326259) (lf 3326259))) (node (node (lf 48929945329673) (lf 981902372551442456) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559201) (lf 9150548944137946316878) (lf 12953559201) (lf 12953559201)) (node (lf 16040943787) (lf 6567806579146423091212) (lf 16040943787) (lf 16040943787)) (node (lf 3514795) (lf 1098986069003403332) (lf 3514795) (lf 3514795))) (node (node (lf 1564823) (lf 105557411659820) (lf 1564823) (lf 1564823)) (node (lf 8634058123378647646346) (lf 882810540257738772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130803) (lf 7969822183543728963604) (lf 16712130803) (lf 16712130803)) (lf 864780749122306076))) (node (node (node (lf 9739988966106397196292) (lf 819734300642705424) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16174669969) (lf 13691846708) (lf 16174669969) (lf 16174669969)) (node (lf 119311441649815) (lf 990900776048754758) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 945863684893851716) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 95663149137944) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 927847081992372288) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 7748461248061741924360) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 9002857885863061717048) (lf 3506497) (lf 3506497))) (node (node (lf 12550627475) (lf 819740897712701468) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 630578720997998600) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177933) (lf 846753702739410956) (lf 16175177933) (lf 16175177933)) (lf 3309941)) (node (node (lf 319523) (lf 112162668757036) (lf 319523) (lf 319523)) (node (lf 1062970472097415308) (lf 107764958658628) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 113643749955258445950812216) (lf 8707745989688981749780) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 136350381572140)))) (node (node (node (node (lf 1335431) (lf 864791194952532022) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 113255335444524) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 860290894061338662) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 828753601907589158) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624254603) (lf 112159850135568) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1080981565829988404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 1062970465587028060) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 1098999266364260444) (lf 3424537) (lf 3424537))) (node (node (lf 1220629) (lf 102260219002904) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 963883583377424462) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 9003001974662858768392) (lf 16443547813) (lf 16443547813)) (node (lf 3490127) (lf 8117450201319434911804) (lf 3490127) (lf 3490127))) (node (node (lf 103914386186381) (lf 864776895999770652) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 105012488110088) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175186156) (lf 765702106538917908) (lf 16175186156) (lf 16175186156)) (lf 864780748316999696))) (node (node (node (lf 10000343173) (lf 1080971125838446656) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 864786791604420654) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995625029) (lf 846774592856358962) (lf 51132995625029) (lf 51132995625029)) (node (lf 137455329837244) (lf 1098971778573565994) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 86321394720901) (lf 1117002668415320080) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 1117002670965456950) (lf 101717107957927) (lf 101717107957927)) (node (lf 191321265094740) (lf 738671711876186120) (lf 191321265094740) (lf 191321265094740)) (node (lf 3260711) (lf 7748515307749944885286) (lf 3260711) (lf 3260711))) (node (node (lf 3691192343) (lf 113263388508184) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 117661435084884) (lf 516143) (lf 516143)) (node (lf 1621361843598311524) (lf 846766899294863372) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490135) (lf 1062952873401057340) (lf 3490135) (lf 3490135))) (node (node (lf 778273) (lf 7896134290838605381660) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 945832893937762316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724918087124272316500) (lf 7748380189865518874644) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 105564055535640))) (node (node (node (lf 10134560903) (lf 131955087138928) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 109963645501492) (lf 11745452199) (lf 11745452199)) (node (lf 102762089264516544363790356) (lf 945863686705791044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023663) (lf 1062950678135930936) (lf 2023663) (lf 2023663))) (node (node (lf 13892722831) (lf 1116978477548142616) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558553) (lf 9150566947541339553850) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832836769) (lf 1062939681140604936) (lf 14832836769) (lf 14832836769)) (node (lf 3408183) (lf 6936804531906789441586) (lf 3408183) (lf 3408183))) (node (node (lf 84628054252200188107210772) (lf 819740897712635932) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 614467) (lf 1080983764853276756) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 9002812825677532119052) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178857) (lf 990907373722501202) (lf 3178857) (lf 3178857))) (node (node (lf 2214830105) (lf 119852807651372) (lf 2214830105) (lf 2214830105)) (node (lf 112713566560397) (lf 972858889748545556) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880279) (lf 9002839851673342902292) (lf 16577880279) (lf 16577880279)) (lf 112163273539612))) (node (node (node (lf 1188963496839159812) (lf 1116971880478343184) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 131954281660560) (lf 131954818023476) (lf 131954281660560) (lf 131954281660560)) (node (lf 972895731106496662) (lf 945866978798223434) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3350935) (lf 1098986072224727108) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 13422198808) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 963875879145603136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 8707691939896383438856) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 882806689014251576) (lf 3195205) (lf 3195205))) (node (node (lf 14698373275) (lf 112160655441948) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649893058) (lf 90169081061384) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7584211023) (lf 9002893890470824935436) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 1368227) (lf 112163071459372) (lf 1368227) (lf 1368227)) (node (lf 5302214671) (lf 111063493541962) (lf 5302214671) (lf 5302214671)) (node (lf 136905775554777) (lf 7969903248337021779988) (lf 136905775554777) (lf 136905775554777)) (lf 837765199141748782))))))
set_option maxRecDepth 524288 in
private def p26871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40f6100903c9f370d8c7cd5025868640921c2c36307093eee1b18fba870f0d8c1c34ad384022b4a68cc3431a31406e1b4901a9fdb16e47f64fe186ce3f827dec35b1f793f7e19d8fde8edb0d743b64fb586c63ed27d8c3431f612ade2678ab684df0d1c137424184020902122c2010489090e100824287070d8c1c1437f86c60dfa1ecc36707b10f4e1b383d287a30d9c1e842cf868a0b3a169c34505a50b561a282d4885b0da4216431786860c5a188c34306210c3e1a1830e844307fc11042478402091a042c20101090a5e10182968537080c14d443586d210d2217c369085d0e9e1b283a6859b0d1416642d1868a0b4214fc203053d0a661018298853b080c14e4249840209221d4c36507510e961b283a487430d941d043a386ca0e8a1eac36707a90f5e1b383d688670da4219435986820d6281ac3652069403e100900e9f87080c7e14fc1868a3f02820c04d1f2140fe0d781348d3f1dfc34f46b18d62071239fc7570e7d1b863bf86e09d83170c1b987050eed36f66de8ec0a07b09840508244a07714cc3044f9b8a323e6a81cc56d0ae6142281bc17d02750186030806d076d09b6332826d03b540d6036853507510dce1ad8372a067342c2cf4ebf9d7e10ec22a84511bdd3afe75f8449088a37c275fce0108ba3d0a6dfc619099e18fa218c369086136f66de8dbf08ba3afa6dec449088a36f2818c1e3063e40be0b28192a05b11247a2502b88ba11247a3502982fa03640ed502782d6184c21084a4a04b186c1885023847a0c421c2c0430709342e2c385850a111df63bf877c96172c045838421161532de6858cb7031606346554cb79996061c65b4d0b998632d40c48d0aa04337e47a8843d1e91407e70a8f55088e3d82801c6590c7527ee1ad803b025a400c1b944318b7210c24ccc9fb134a266418e89709d8b178c1cc84829d83370c76284471d813cd66f58f35088e3c92218c11b086140767e490190a112b4e1b3855d0a1127ee5698a09063e27ea7ddc0491f750c4e1a18312870f013c1c3501b822210ca80cc5330a5e1992146c1fb05192b4e192832b15a53cc61b48111086134762238f309a33186c1894d179a2e346421e8d1c9a2f113c2218d16a02f0da421850158eca1a1e3aa8686a027034c12e431586860c52808c3430c360c52807c55d0152091a103c1fd0a3e081a806c5110a7d402e2c9858f0a110dbe1ad836e94b722d44d380b31415243e288837291f3243c47c900b14a20bac52d500b85be0b8c53a48f9921e242c47c82e111f9402632c860ca00f0d0c2d585af062d40160fe900486eb144c1ba47058eaa1c1234bc7550d2d40160238206a0071c1c34cc6ed0d31400626984e69a3f347c22d84431a35347e68c84491a3d3ffe09481929ffb037c2074ffb868207d41ac4ff98b020cfc069825a9fef0d6c28983709feb023c7eb4ff3819e1992369c7850da53fc60fa84e89fdf037c07e4fed823610d215ec33d05791a0e34186fe9fd700d41b84fe986ca019c07383a89fcf052c016816f03b53f9637786cb8f161b2a7f1c1cd03b203f2354c7890d51033e30b86150a11032e0658013019d3e060738f809fc3027c1eb4fdf8c2605ac17d4fdd8686188c7e4c5850cc93f0e2dc811b053506ee2d485090bb2172a0dcc1b9038e06ea097c2ab08ba0414097476d8a56016c1c846838f0e1a0a3b0c10f0ec119ce3398f0e8ec301140d581308cef186c33246739f7e33e433980351f9119ce339835b1f9119ce7e4850b1f861bfc38086730cee1d843b68e590a363c442cd8faf9f5e15927edc7390f161a6a7ecc04b02713f5e01880ef016d3f5633786fc9fa708b42914fd18b36151c2b34fcf807a03dc0644305860a076a7e6c7011f971de43b641a7834e067c0ed4fc99df6148472c4fc78a4e3f162cd853c9f87142c1b846798cf21dd42e24fc18bce053416847158e2a1e1437e4fbf845a39627dec515007611741ba4fbb87d20e1a7dcc449020e04ba7dbc5e7029a12027dac04907053ece35087570f0104ee30c84b4826b04ec00a81348ad70274062456986ce3eca276c56b09da15a27d9c55d01520f527d8c62306213ebe277853c9f5b027412f82449f4b043408581da9f2f14fc35dcfa50d753e062ca840e87030d8c1c046c384063e02003c00700063e5a33fc67f0d853eae36087118eaa1c427d4c7850e291c261b183868cdf19bc3844fa78e123e963c2875e9f230d8c7c84fa3804604e27d0c70b0e2d1cce33c87329f3f001c0008f9d8a4e0e3a7cdc3e7070d3e6633987608dab19e436a470b8ce61c2a7cbc54707853e5638c87790e613e4e1b183848d7b1e1c35e4f918a3a0e1a38ec10f027119f633e871c9f1f199c2fb4f8d8f0a1aea7c5c1fd040d3e26294853e9f0f044409c414b828e052c0164f85829205140164ab78c3224be0ba84b486a30ce41a8408581420984124408181020214016491b816603c2487c91b125e0ba416e890e925f246c55b82db125d246e17382d905ca246a7c1c32115a13e0608785af053506960ce81a503b53dfe22b843f1e153dee15f82f49ef307fc27f829304413dde7bb8f791ef639c27bbcf77055e0a847264f7d884221627bdc2a51c853de67278f779cc20aa47204f7580ca01a40ed4f73808a04e27b8c4390896380a7b7cf6f1ee200c46924f71997e3dbe01980371959) (q (ReplayFast.packedGroup 6 0xb7c53350bf8cc2182283ec5a50b851a5624690be8b6f16dc83e412d8cda1a5409650d3839e12e2868c0a301320fca0dbc0c303d606da867c389076943360bf86250969432e06c80db005943263bc901da03a0d4a863c1f509cd43162f282d4a18707bc27250c183e613a285fc1410b9e11aa372c6e10dcd1ae637286b8a17b062c0c68d2ea177053424250b98b9e17da4f6c13f028227b208ac119022a076a85bc34302e6076a85ac173062942ce10b826e903309142c68818a163165407384109fdb050c7f650af809a04da844c09d0de92a6e54d83708deb154c12246c986624222362c235063a095436286c90d961bd412d864906a142b60b98d18a15716bc2e54fff82ce12f47ff4f1d8c263c72854c03d0189428e8518179052d429e02b8212a1473f0c8518298a14b156c123505da0ba0662851c5b70969428601f808aa13f0514166509b85063f7a848c28305f541fe0878296a09305342414f1d846a3fe478e82fc9fdb175415e43cd879a05f425b4feb8d5a1baa78ec6e50d99379634f868a954b01140624aa382ce1292550c0b70d221c1a54dc53f15273e6437f4a8d83de139a1bbd05106ed2a060248f9a94eb0d0c83f4a658726102a4f1cf3b1bc6117478e498780860e021bbc377213629d44c38a8113c63faa452c69f0de60d4a40cc55d081d0dde84d909f151a229453a837710322a94485c577212120664c38377103210545408a9309ce13840e3849512162a6c09a8aa1024a412455184bd08423794701831f1fda346453250498c32412284fc4d1151942762bb859ea1372a3484cc1f50b65425e01f8136a12b13dc28185caa127146c7c550918c82423e32d859e8b6713442734191824a06420cac351032a05c635686f682df16cc2f4408182de05c40404fe7817e3f9a846c16f02e200b20b0c13f02c1278e19589e2a11716b4798508982e64042843c51d0b95421632c8640a107186c32050818bbe199283fc61f062641f62d98664a0f7160c12d507980963e2a83bc619098e190283ac1d1202141ce32f826ea0e3154c121505b8a3a3e4a51bc23505f90dde546900106ed1e160ba904886ef2a344c3905b154a09ec53a81e3066a186c1a1827d114a09d451b8319103215dc26884e109ce0724838834b05ae23e43c88a81092a167c32f82d305a2089c81a8293076a0ddc3c250719216121c53a81e30de61bbc34f86cb150212542cf8a9b1542197c2be812502821d6c0af820905ae0b4c47c505b930e0c6482d88a51fd62a0282dc9870632078420a8a81151a2a4c26884e709c207d42438495121629d454d8aa1204604940a086f30dee1a7c356815d01de063c0b381651546299430c905aa0df3e643b5506d80920e02835c4d1208d41a67c282d2a0cf189425c5065824a057a831c5d5028611b2830c4f90535417e30f8177052a0c5a82ec6ab0d3e057a3a5c74b0d4d416e1e4817f096d416614882cca0af14641bf5055a03a0d42829c14102c141460f784d509cd40060f79000a09f05d425b504d8a6a0e9a825c1d101f941261e484b6a08f07cc273504582fe189425b50278726104432f8482a047078c810c66b06a13fae0f9890f1fd6242a80ec6930ded095e1a882570d921bd2809c09f01993fd633686fc9fd7077c0f984e909ce121c24a84c715362a8455181250282059c21081930d561a9c39e874b08d619342524fc98d421bda12ec58304b93eb639987029f3b0284054840e9237017402f81da921f12ec27347918b12167a3c7c39309051e3665f844919c11e2e08d85b905391e2636382528f0f004400e81388f0b07fc80e426d868e09b23bfcebf20411de60f0891a8eeb13648134773868e408a3b8c035121d1d7630b8fc88eb70cfc809437586b60dd23abc35b1fd51d561278ff48e9f0d747ce412f807604ba37dc2011f590a260fd828886a70ce41a9425b867e096a1e3c35f078d0e2e1ae838a87230d741c8421383ee084a108c1f70421083e0fb820e842b07dc10a425d867e09721e1c35f07850a3e0fd828e851707ec145434f86720d3a1a6c33906990d2e19c834a86e30d6c1b8436d86b60db21c6c35d07190e3e1ae838e884b0d84212442986c210a2352c6fb0d491be637d86f88d471bec35141c58eae0712356c7570d591c7e3ab871e8ddb1d5c3a746938eae1a4a350c7570d411a4637686908d131bb434446d78dda1b5a007c755001d1ca63aa87288d1f1d5434740978ee6025a367c7730d9d1b263b986c88e6f1dfc39b46db8efe1b6a39ec77f0e791d363c4874c8e6b1e2439a46e58f121b9236cc7890db11b1e3c486c68cf71e2c33d474b8f161d2a39cc78b0e711b8e3c586e28eb31dc43ba47538ee21d4a3a4c7710e9105b63bc816c8ea31de43a847258ef21c9238cc7790e311a363bc868c8e8b1e1c3a247238f0e1c8a35ac7850d6919b63c2866c8e5b1e1439646578f22195a35cc78d0cad1ade3c7865689e71d6c27946b58eb213ca359c75d09e5071635b81c48d5f1ad40e246a58d720712345c6b3038919ee35781c482db1a940b640978d16025a007c67b001d19d633a800e8ce319c4007466d8cda003a821c04d0e110bee19d82fa85fb0cec17e44a589b21292235c4db08d511a626d846888db136c236440389ba100a1e0c35f07810f161af83c4877f0d7c1df442786c2109a7b8c4531ee1) (ReplayFast.packedGroup 6 0x2f34223803b0b422fd4159865d0c7a18fc2e283ed0eee033434b81831f71450e1a18345052e0a648a0c01509f23e2a652c6fd1f1a084261ccc390a1e14546334c39987214446524c39850230e2652d12f194944fe00a8023019144f601e808b2277006c0645139802a008c0635137802a008c066513585c60bac559513180ae4482897c343068a43e2896c05702aa01da888c345068641fa86ac20900e208c27d0c3e5221530c61a183470aa630c21dbc059076d3e7e29380590b362e6603c90150a792e0635287410d290ede1fd838e86bb2e04113835d076e44bc5be803117550d76897835c800f0fec0038fa11f3d0d7686a83b700020d745c09111181e2fec8938bf7225a44c235ac6b5006a00c45db46b5971600e45ba43b797321ad41ae8b8122220edc8978c0f17f62fdc5f6822716fa01648964b999702088c5cc51338a4e14f25cccb991756304c6078b8122222fec8998bed049e15248375133876e2e02837c50d0a4e166c29e906f0acd2e665c08b99225e44c61db8beca25f088c5c04b999702088c35a835d170244446078bfb17ee2eac1ee808f17fe0fec2a583c30e2e1c2c3a78059173144b61ef83eb17fe304c2a383fb012a1d3c895cfa107851ad65c086b50446303a35ac5111702444411383710dfe3e6438386890dfa19bc1118bfb16fa016429386b4a25316b480b488d85be2232893c03516f9449655682e315d1448e0478091185a12e462d5121806a0dcc341807886bb2e04111835c97ab04145ea511f806a1c1c37f86891f3201ec171900ca21b0b8c17589e6876f0d0c1a2834704864434120435d86ba0edc875cc0f0a222fda1dbc35d076e2e02345c6e10d1543561138b80a11713d427e857a972b050485c85bf9f66057a233c4a708590ede5ca85bf17ee422c875911121aa08a4233860516fa2f3460383b702ae23fa86acb950b7e44441138bf3076a4352875c345068223e4875508b981e0d141a08c1721160ddc2f790eb85ea2fca845c661044a1822643c5ef06ed16fe5fb8c87068a0d045f8911f17e608a45be80352116305c2d282a917ea18e4605845706e61c0c3ac90eb0b7d422e6438bf1223e2fcc2338bcd054e4472233d11117f608a45be8059006a303c29381d70cc243d42418c070c66302c22583730dfa19bc1c884672116300a88fc2a50542305c88ec63517e9446e02c815500f5321e1a18345068e0a6414b84ff003a088261cc343068a31b487c8c40972b2e546074c31813a09225cacb951733089c5be4b9580e244443318c130b3e0ed45c7c59b16311ad63a78079082a14f225cc343068e1574054824886bb2e048888345068e12e427a850b09ee13e4290851d0a320884029801b003a305c1a18345053e2fc45fd8c0f06ba16940fd8343068e09242938b950cde1ad45c7874f18720fe42a383d518612e563af853d0b36304a5c7c52706ba19bc35a874f0a9615241fc83d5190d12e65c084b91732198488881d7090e120c1a283470e12004400a804d008608845bc8b8f09fe405c5ca8467087a2cfa5ccc4b917022e641bf83b1070e2df288cc54b07852e661138b9898e72524625d11d15852b060198bcc89732e04888866303b20d141a3841109721c240088013044213f41ea44b9970244440ec866308222b0423280710cba074c1a28347070e1c240088015009208847f184ff202e2eac25c8bff223631cc07788c30842231a560cac100e22e04888866303b20d141a38341070e1c241bf80110026012411084111fc613f41ea8bab17fe446424c822511f2312a88ec2df05c62bd2625c1d90cc61044625911b81de0fec460511981de23125e9c22100221c22560cac1070e301a560cb8106860d141a38ac10e12004400a822109fe0a7a560c3450cc22e0488881d709062b041a18ad91286055c384804d17a60a0c54351178e661c3a88ac4dd01ae0712889c70b0ce121de43b82e110f144461a28347221f14d40368220a21b13f400d8220a21715447f05109875a0e12883c17103250e2e293838aa20b129c7f0510388de440603183a6a1ff14747dd4c2787d61c22611c343068a307e08d85b9053d30760218382983701243844b0f87d60e0a55acb0f05c62ad25f5c343068e43b24f8ca0905be27c25e8c343068e41c25d7c1ab06692e066118bd1175e307c60d8beb06860d04116822b170230740aa88fd11f60c744704baf98462ebc5f58343039a074c1a286610682309c1158c1d066a23e40da90ef8c6e1822613c65d06860d0480283350a3e06c431d4c1b86860d1460d4baf97a22fac1a1834521de307c5d78c1b85660a9c6138c1b21f316bc14c4baf97d643ec5d78bd121de307c0c381cd03a606cc1a090f912f543be87d8343039a074c1a090eea1f32fac87d8343039a074c60f90f9036625e418e895ca1f7146c80250f986860c7c19589d498472fac02590f92126308a87cd0f90cba158431e90fb06860d0419a50fba1f22fac025865d1f16146c61190fb21fb06bc31d50fb8ac2197431e50f997d643de0258206a1eb0d141a090f38c0a0bd2878c1ad1ee543be31c81b5066943b604e8240a1d717ac17a50e98a320f9c1bf50e78a4e01641c850e58a3a0e12871d0d904614386293900ca1bf0d1c1a0827ea1bb11bc79850db822204da86cc51d21af0ec41c250d5868a0d04529ca5311fe))) (q (q (ReplayFast.packedGroup 6 0x1e1626687848ee7188c3b9516b9c56367422e8e22a2d314443ab516780920f7c80951658a2a0dca8b1c4a707ad458602581af0271457e1e580e3081941262f39048a2bb174415e515b89922a328acc06b0745455e2aa83d8a2ab14b41d2515380ce076a8a8c21d05a5453e06b858308053f961a58fe50eb5453622b845d1c2508462948210a29716dc14e514981be076a8a3c1e702bd45160ff83650a6a033a8a1c1e303d2079c43851318ea21cc2495c92b224e29b40918926a24f04a409288fc9257235c4bd8127133d24a649389291256235c88ec421097a380a88dc283056944562c68508a22713141e484e7038e072c25b865b081d442e04e8246a20b196c31d43878a420e1a87ac5a505191dee85c87390ef543ae019911aa17706ac09a4fcb8e0215967e58564a0ff06b409a50619f1a1a02826c045026d412e04e8244a01b154c37d4fd98a2e172a587c51900922c3a7ebc0491f253f461d58f929f8b043c83090789f730b947cac15f1f920d3a760c023002604ca05cc24b031a02e2549ca932019334e13f822504dd30e61fd838e986314347e24c278a4241e2611c5290a79301e2a98246980701047c5438f80b614ac1c74bff809214646134bfb87ce2fc628c904297d702a42ae83d8975f16bc14e4b6d8036031256ec51f20092ade17f83349567043c09b4aa981ae41ea3a2c7450dfd2a5e30986b92135297e0878fd894af16941b986798cf21c0a518c51b20f121062a883d08f1b018c1d144d589aa430a3b8c62502fe0c523b7c06d20991da61b686bd952614f2359c115202d1a3e0e3904a8cfb016c108456399a60aac65f453b8a06091a279c60709db197c2cf449f8bda1242211c61909610df62a9857a86f7097c37a42f78bc61422147c55107a907ee2ae83d680ef0124021804f009a147428c837d06f62c4c3c68011002600bc21180770892353a03bc011002600bc21184491d46041c27b83611d4a282c12782511c7e39c4123824505ee0bfc12c825f1c9a38ac0fd85a70a52015c10886c10d7e1a1c00786d5015e0a3c0938076884736cc65f84f70a1613d469284231b6a36dc27b850b06c2168c6d583d707aa127c276824f04a2295c6cf8da51b3a091c12281f70a52015c17b82ff04b2368410881090d7e3e3435e86d50ebe13cc14785630b7a14ea276c3f90b4613d427687690ede19bc396868f146236a41d384650ee210a2276c59b09d9108e6da8db70b46108c7d4867d0ed2151c1b088410d6614a46ce8fd114af093c6cf825f0489108e2a3809106c2292c1e283f90842108c1d28da90a4e01641c888412225294629480570421293e17f829c949702442a383c29463149c02c838e876f149c1db4a238c3618f23bbc529214d19c635e86708ee300347eb46998bce42ea34bc01b07a917161d083a900c60eea213c4a7203510061d7808a832b078c0ca43758572313a106d1150d6d054e0ab807a82571be43c1409784920d141a08bf117ee2eac04b8bf30256054c5e6820d08ba114c60b90f3180d08365fa82a717ee0d6c1ae8343068a0d1c1a08beb17da0be45188a4f041a08bc8758c0f16fa1dc437f8f9902d30bd42f5853e82a709245fb8bab012e04ac5fa8bf317e20d141a081690552305c87a8c0702a60dd4141831b15650dd65fb8bf50552305c87a8c0702a62fd41a1834115a20c9c4fc4153808a10e4225815282d32eac022824917ee025c0958bf517e62fc41a18beb17da0be40b485a50b4e305c60190f50222301c5318139089606b46054169868604ac5fa824917e22fdc5d5809717e62fac5f682f9068a08bc52f912721d60d041dd90f505ea305c2f58ec1008a05a219bc3e3220908e633485f70f061be41a9412f8cd20d4a095c24917e22fdc04b8bf3025e300c08485a717560cdc1a1834117d60cd45f681ab03622adc5e68c0b0256304c31a84272216305c5ff82ab09422a5a095c65d0ac204ac31d412f975608e45d58337025e1ddc0958c170b4a0aac200412b8076041419b8343068a0d0419a837503061c1c34c812b05ea08bc3028b7d02ae301a097c03b0d2e1c140978c1706eb18d41ba8c12825f0d0c1a0812f03060cd2200c5150b890cde2008439088a301c87a8c16812f2eac04b8bf1066e2fd4150835d05720d0c1a28341149e294418e89d2866f0cdc200cc0306860d042008c0b03620cd2200c45904732f340228238866f111421f8c170c6e302a11cc1ab1f0d085608890f082d3111422b81539806302c0d68f8682a30be4486409797e20d7415c8bab012e144c28a8c13182e30c45f6815105f244720a8c343068a2aa204bcbf106ba0ae45d58345012e2f3452b834306820a845d78bf4812f2fc45d581050546292c4fd82a3007604141ae82b917562db40a9815902a205546038b7d007a05a451183af17f6016c04b416986ba014c0318bfb0a562b7204bc35d0a560d6c0fb833706e61bf43378f8d0da619b41c78215051205a41fd84010472025c3574add86e6084c33f8706849330e48a182491755292e1ae80eb01ee44c45be4a2382aa022c5be442787da0f946058bff012a152c25084271f2a0f12124cc2306860d141a3829720fe0a6400a80230a0616bc1248bed1f72300c5fb8bcd088e19741a1834706820cd40d88ab7181618ec7d08bff09422b74525823514453ee660b8c0317ee) (ReplayFast.packedGroup 6 0x32b41278cd0a50f48ec8fb5119812a446281bd037051d4a161258cd0a50714648fb5281811e062405a527f9d1e36c42248e9ea4fb1454751527b9ba2377c2228dd49e1718f487f86409a37144c2888ea09a2b345422e84471e15345678184491df1344e6898cc5198e11146674d139a2611742238d1a9a2734542248d12a4f3111c74a52779cee369c2248e7ea49f0c7c927527596262c5c58d89a714162b844988669243949362c68fe115952456170891484d309a491546838eae00d434151a984064932566c5b9235127d61fd8e869327264c4cd89fd064a2b324f8c9f111c9264e4c9832b063e27d24c9c965063a264a927c16503292ac61718ab091c727c447188eea41f0b8c907498fa49e263a374c6e90d9e2aa2939c31f065627da095c66902560d4a938c325159d49be331926d822a10ba927c2eb249d491e00b8025019949160f980fc966349149238b2b09162cc2701ce03088a37ca935c66b06a549a617082eb1225499e0ff81fd046149960f98fee8323077c0c852638d5a063a930c0bd01823e12904d0252412346292fc1c903aa03f24c7c98f05be237a7f5c3231fbe3fac7ff525d83820bea2fcc4d107ed04ae09585f8a4b7016c1094f95891a3e520ccc123033149662108e00a17304ac85c488583ce077c442524da49a00b2929d253124146a608d84329167131c31d487fa35221fc45982e910f121fe17282e710fd46a61bb889b05d621d2455d1a909d1229e01e808a90ef22ac43b82eb05c6229a455c8b310fe0b7c4555257838e139a8c5c1df0246462a92ac1c124690e5e1cb806ea4a70ba4533525183920b4a927c8d705c22352926c663232b044c8ca524b8a5a0ea2924c5af05352b2e06f840c92332464170892c956b2b2c55a5247891e12345925245926a24dc244893ca47713d491d5243803e006c008821d1f0a01ba920c2a71dc13b7e77b8dcf05563b7a91fc6d90de12aee0a0813f15753e560a08f94a47b0bac17388fea42719a43358b3683330ca49098171033148ee27b859695bf059c0b28adea473173c52c52378a2645fa91ac1e30652484c0b8818ea46715541ea5231813602640ed522f80920312182c663243e4784182522d80ce0e92915c557048948a61418feca44f02940ed52258022006c066505f805600a482f8d0aa447131c823522185d648728c7c577231d47ee21091faa43f155c121473f8e7e1bda90ec32b024a12f48d3467f8cfe294290dc1410b9e47c624782e923e116fe2df85fa931b048c093898ca4330ec41f752178cb618f41f6863ea42b0ca47ff45c58b8a0eca909c1e306520d3a908c4ff0a06165a8d3c1df069e1bcc37b869f0d5a469a907c13f0ba24762906c2e506ed482e0e4848093ab482c4ae831f13a9482e194831b12c145c61889171062548260bd82449bcb05046f252078cb6197c149920305a9083609f85d10419481624d90c0a407073c18b5201824a47628ffc1ff04060b3a8fec5572095469e8d3815ea3f7123c34a91f988c21cd439d51f78a9a15ea88ac591222947d633591f385ca3e527d9cfb3228d3e560f38f94a3e3049c2de91d89f2b048c1948f9493d327f416f89e8a21b0da41b2847c93e344344f851ef84060da42dc85088f6f1ed43db85088ff31fdc3fc8508a3db068406651eb85663a6a8f4d18111c2479e475812911a117f62d685ca8bf317f432385f8a3cb004411051e381d2076a8dec483237a11f28f0c0a10489433e03890cea3bf1b8415e51dda3ba0bac17388e0a3bb239417489d6a3b704940cb504f899e413a8ecc5bf0bed475e17f8242952f136454b51d58046007407451d3892a13a28e8c14d05a9473e31c90c6930b47448e78984a3a3048c0928a98a39f049c4e251c18cbe47028c0d1cf230225728e7c123024a277254bc33d152d472e6d991cb1d454736091815ea3970aac72451c9865e0a728e3c7110cf94716210846aa3872cdc2478b2895970bac16f8acaa383126c30351bf892a41228dec1470865457609f915c896312dc2588179202d46ee7e49146a373173c23651b7898e12da8dac32d134546ce02c9189226546c6331865f05aa0c240ed4de59bca057a8cac11703b5452606f914893a70b9416f89d2a293026c04f9149232a10328d7c17f02ee10ca8d6c14d05a546ae00e808a8cfb14ac33e51a98392120a8c9c1c909d106f608b9192832f065c0de8198a34f07040c951a592622b841758b1a957b2b9c55e82df1275468e1f48380a3433a146d482ab1c8d467e265863aa33b05fc18b46838d0601fa670c05722fd1aee35d853c8ac7158c670519b89360bd28ccc12b0bf5465e2de8127091e38428cac06b08ee0e9a8c9c3010539463e32d918ea32337d48a68e18a31f134431d4b6d80222db28c3c045230d1c4636087110ed946362469052833f026c0cf80cca2f3004c8bc48e385c2238a8c5c15f0382063a0d8c1b10195462680a8078a30f06ac09891858046031282ec1df20b9460e10b82d2a303049c4b5517f806a01e48bec6830ead45ee1348596a2f3006c04550b5862a42d40bd80cca2ef00d402b8a5120c3418403c517580c60e928b9c6bd06e145c605282449537144454d50c983d243225cac48d17293f960f48fe48173023c05c50a981ee42a233bc3430ced45be01c83729f8f14347e35151829245428b6c32b2045)) (q (ReplayFast.packedGroup 6 0xe46468c5106e21bf437f866f1f521c8c1c584cf082e166c878851b180a2ff46009013181143c66498c7b19123264809c4a708de10b25e7c39f0a162f3c2228bdd884a1ccc381836c979f0e7c020901309f213dc28584dd09b22f7428d83ed180a0cdc6008c8d18122f3c5fe838b19471c3433787190dfa0f040018370979f136c86e846f179e117459f4bdd873e010480984bb09f2142c26e84db19460e2c6468bdd08ba3ef437f8723082e166c6498c9918f611bc21684c5167d323626d84510bda0db43a2c74509212f7627c850b09ba2f741b686ff0e463232651c4f70a16137426c870d0cde1c9438c86fd082e0dc42cd8003078230a25eec4f909ba2f74646c4170b36324c5f38c9921ba31ea5eec4f909ee142c26e84d90e421c8c7d486ff22d20dc400183c117ba32346518c7f21ba31c2651c1ad09ee328a809c4f90a1613745d6851b1792166c20b87210e4619bc37f838b1f7a0db42288fad888a31ba022c045227204ca651c33720262e5a642c21517b52f2e24a8ff0899f137426c8bca80830e7c02084ce97bb2f6c19b8bdc98df2efc5d48bbb21ba2f02267c50b09b22e842678c9d08ae4bb43ab44cf8a1600d46288c9109f2133c80d8be5178f117465344cf89ba13642538c850eae1bf437f8fa90e464bcc1e08419194602440758bc707da133c0654041873e142c63785610a4601047d6845d088a2f9486d8c909f5b0db437e87031f521cb43a992f3084a31f46428c91193a129c653c4dd09b2136c5938b5316b6326e1c98495076532362288457192a32342138c8098fb136425f4c51888a3142637cca30a363042380c70106e131461b98fad084930a664f8bc919120cdc649442589b2136c2d184249833168c26c84db085203fc08390f117b12fa626c84db0b4611045f4913108492fa626c8441097d2e9e04f802c96e709f4064449381de4b9a1cfcca716e62e9c9788c5125d631bc1cf8be909b630641d883ad193631f40ac85f30716124c3a4870e98334bac6378b73174e010c9578c1896e7329c9788c51073e2fa40aa803316e61cac344807b00ae30a41118c18a5e7137426c8547077d2dce9758c6f09ba105c20c859b01de2dca1c5c4dd09b60e2a978c22b18314bb63818fa38ea612fa654c46f1649322e2638b16979702441e0439f994e4bac637839f19163e8c39084dd179632a495ac59b082d2f2e9758c6f073e322c7d1872109ba136426d851917fe2f2c20c809101de0f045d3871722121c2c1c58c7c9f47137426c8fa9077e0f042a3809116e732a45ff8bca873f4bac637839f07b60e1c60c439fa5d631bc26e92ed19520e7c9518ca70b36105c390866f09c2136c1d883ab174e439c63e4b63822200b21cfc39f25d631bc02690011f0e04cc086813a873f13849758c6f07be013426e84d909b60e7c5aa849520023e8c95a439fa5da32a49758c6f194e166c1ef84d909b60f2c1cf879116c50e7e9768ca925d631bc653859b179601341b18b73092a3e4c97884fb174e4bcc203839f005a022c07d8fa4a5e7136496d8b32a5e31364077904711754bbe58c879116214bb69758c6f009a14641ee8708a5d74bac60c47018e021062975d2eb045a2e9a975c22b194e31448b4911f044630a22d3c5a705194ba62f98542a5cf00c403c511f8a52015c37e911f1f1a429a972c04f0a423e2a7cec5891f3a1bd2971c4c7218d4b862e385c922294b7e1a285dd0cc907ee05481faa5af01b496b52dd8bb6182296dc58909ce072c20852d9802e00940644f759eea088296bc5350749429618390a49c8b369c1558e44a5ab16d42d886649cef110473b52d388ae3a3e2228e8ea5a3115c22e8db0a59f14a435d52cd85063faa965c1df03c221ea20ec41d0e031c9438045ab8b5616a433250b983d219a485c8352a593186c18b425d81ae09727edc1250916057c7ed846a8d531aa4378834aa58f17642eb8508a58b154c88545f78282173c33483530de61a7c39e877d228e1a5422485f6a373050424691b8a58712541c983b8a55709fc073859525553f267e4926aa583186430a86590932181c2e491bd0732033a95fc39321614af62e3860680ff176c241407d80fe000403e52bb8936138295cc55107b14ade2988664a56b4acc1ec84f70aa23e4c1fb52b387ea0fc4958c5191f254abe2908f92a55b07fc1374a7994fe227420a8a78a5573e04807826ea0e741cc16a52a9a18e09fa82ac1e906a104ae0f4812a9e8f3d4c2218f469f0707a482a80f094c716b421649f99f06298c4ee831b13f1298e193831d14c53e0e5008f8314d93d8e7b18f56a187134c86152a784de09fa952c24d1cd946668cc8352a54701341c0525d8de61bbc37086e324ba0af2950c22505a94a7e54c88a1082a2a3a8dbc365253d44b6019912ca2f7155c8bd488583ca22128d6c619236d4576171915ca09f186482750ad8bce46b2198c33121594a7e2968508a53b34e47375013807a0f8c809528b9a82093c7194d399a724a2a94dc55507a149ce4ff927312cd34e6128824d1a714a2e9458d3ea2ab018c8aa52998efe3afc22984391c114a5e0218f9aa2eb14b42029174a52b11246bc529395da0cac4da52919a6e092c70e4f639ec6111c70c5279a52249e46db5291888a11746d6528f8cce2e528bdc52f22f54a3609291a6a517093c1288e30a513) (ReplayFast.packedGroup 6 0x439c2128c7b19262eb61d58ca896df284c64c804109b601245b787170e16435c7c98ba50756439c63d4b6f85ee0fa41ef8a131932322464d8c3b09ba13641df854516ab137426c84db2216412c8228f8116432d5424a8b208df7284c64c82f70082137426c84db16de2f2402483df1f2632241d58c7b07161c3438c83bf1936151461d86fb184a412c12c91c696df01045098c9921ae2e9417b839f09ba03bc20c87210cde3ea41c584cf18f632241d583db1f26327c026845b17cd284e17b8041073e13745098bad089a327c1f483db1792322426787170e161c8c1c5841916de31ea5d6c2f7142601041cf84dd09b2127c3a187470cde3ea439287510716106463d80eb16de2f2402483df07d2322464f8c9b098230ec5bfc1830ad52dbe07791091749284e1f583e707ba01041cf84dd142611345e18c83099e1c5c38587230716106463b80ef22122e72509c041073e137424f87430e8e19bc7d487250ea20e2c20c8373099e03bc638910917250dce26c84bf17850bde17b83730082010c384437385ee0dcc5f882f706e6284c5b78b7f20ae0e7c26c84db178e2cfc5d68b46978f137426c839316722cec5d6c4c717c2115464a4b7f873e137426d905716fe2cfc9618b3896ff113422d8bde96e715442844b6f942601041dc837e94270e1c5ff8bad20ae0eac02090d7070e13745bf8bfd01de0e2c20c87250e1910ae077841886e70bdc1c38c1485ef0e7c28784d909b60bdc1b98a13007232342138c5106e232646448c930dfa10ac3378c9f0716129c63d846f168d284e17b8373073e143c5098c51006a2e941168c1494272f242878c93191a32642158c9f256a1174509442b8a1e323426c84bb08ae0db489c8c0908562d02532c3bd1926327c61484a70a06406c5e38be6884f00e4267871506e10f1e2ce866486e701041cf84dd09b60dcc1e38419082e03ac2cc857b23ee1514281855120a2032c21380b314b626cc53289b6884f143c64684dd09b22ef41df87171f521c2c37e838b1f7a3eb41b643c78a1e323426e84d90e421c8c3378fa90dfe0e2c1b887571f7a0db401780030072115c22283c1078e15ec2138b7316de2efa5b9c09f16e52dbe6378bbb16ee13fc5e08727875e440a213cbbd1906321463f43c78a06154463f8c71190243745ed42f798d6109c1e38bb900820e7c7d787210e4e19bc7d48753071631641b28bf9045a2e3407781fd16de136c1b984cf18ba15442bd8fd318aa092c61781fb0ad20bdc7ce827711893f4e26c8a310c722f64632845b097d3ebe7d780ef171a08b45fc4faf89ba106264dc4dd09b2404a1e3c04109ba136464d854509fa15342a8855318ba30bc04a83c70e2e1c2c1c58c5920a2032c9128ffd07523e8624a90c09937137426c84db0af6414406590c1208e12542638b551f4216247fe442798d62fe421390fb17713036828827d01950bde2bd85890c3219942ef82f6884f13648288b172446296a020c0410a16109c3948c0c8ed71c8c38b47298b36137420b87230e521dac3b28fae98eb176c3034c21871631d260cc70d0e4a105a606c5210a323052395c4d90e55284e10a8be6893f136c24f472b889a1302291c4dd25dd101e203922c8923013438e4429875a0e02213c0410a42304219bc3af214101060208c0d066d0dce26e84db142e282c64d8a12866f0dcc020839f09ba31ac21383370e42105c2cd8c68866f13dc7d4872d25e6317419b8c1918c1109e0208bb9084e0fcc2918c6909ba31ac2cd84170e421cac3488f8d09ee08b45c68755185e02a4122825904be29446104427808231ac1cf84dd1fa610643908fa925e6317439387490e561a44396866f06e613e427b84d909b631a4291859b071631642138c6309222e343aa8031185e02a48b18c610b4610942148449001a03fc5ec80b722c2094462a4491875e2c648ba859e884f136c2f6849108aa10ec5ec842718c13f4e02080ef1fa62e321b9c04118d201041b9839ea5db110422d8c6121ba2f62975c7470ea212fa969c38b1f461c3a95ad139092a2c4a878c70b07163162809c09507810dce27c8c6506e631ac606c51b17f12fa6077909717192f761f28bcf813e03221b9c4dd0b362fa420b8c610e421c9c3378753071631f462c845b089a2f6486e8c6280830e7c27c850b00822f3c5ee83730076303422b8c8d06da1bf4604872d0849303627c850b193e2f843a28c8d0e421c8c64a866f0dfe0e2c1b68c77088a4374647437397ba13e42858c5106e60dc4604c6fd0dfe19bc391838b0e8a327c6498c7b08ae3264237842d180b137426d913907de2fbe1e48b508e8b137495a437389b611442f6874506e52f7628d850b09ba136460686fd0cde3ea41c58c05077a0f04046809509ba142c28d8c0d0dfa19bc1c58c8d09ee136426d8c0917fa2f745f7846f048e09148228f8116a930361b684571819301628d8bfd0a16323428d90f1180230248098bdda5a62f7460250138a16146c27c84dd202611bc3ab86ff0e4610640758bad07ca44fc80b513989b62cfa878c50b191a137426d80ad007231441b887030dfe1d4c391841901de44c4878901308de320c1f88457167d43c626c90f1191d44c626c8c9521e3115c25f501388de13e427a84db085a405c00e83a9074e0f241d78b3f08ae2e725e7c041073e13e428584dd179e)))) (q (q (ReplayFast.packedGroup 6 0x2bbc89c8b4912860bac24f845b193912fe26d84dd09362c7a17bc001000601041cf84dd09b60bdc1e484bf099e2d5c24d83bf16a1133e0008003193a0bdc1e484db097e13748638af9090e0e7c5a884db09ba116c4a684c185d6127a25fc2f7079200040018041073e137424a83bf1639127e32a81bf0386192c2df442b85d6466217bc00105ee12540018041073e13641df8b26884b037c20843bf993a115c22d8c6917ca0e360268f9286f74b5421642f789b613648638b05090e000c17b8b6516b6136426d86550386192c8288957139204941758fb30bf50bde26c84db05ed0006268800085ef126c5964001800601041cf83bf05ee129c21584dd09b631e4648837b076231a428a844518a21094000838c86f732442158c7909ba136c1da8ba106f60164212838da22e0e32215c3ab075e2e846348c91006a145462842f7877e0bdc1cf84d909b6023424d8b65082f16f454e43bf85ee136426d8b2d094e0bdc020837f00060e7c26d8c9118d21114592437389b2136c59642f7800601041b984c705ee0efc1eb8013092a0e0c63443bf85ee000c1df42f7898e0dcc26f82f7014e13441eb42f7898e0dcc1cf84dd09b20bdc239841707b20f445a980130146134c22e8f8716d6076a20bc2f708de105c0ec86630821105e17b847306e6076c05184d122c5100624a8b1685ef131c001839f05ee136424a8b26877f0f6c634438b802e00a4099437ba08632442248be486e7131c26885550ab201041b9849506fd0dce001839f09b22dc4634866508e22d0417bc4451921019e391841680070e7c001850f0e51000e1cf850f05ee0dcc0018c6b191a32641bd845708ba111464f8be719260efc2378c7b071619bc03386fd19120dc401c8a64877f044421784a7042a0fca1bdc50f18d6323464c836d0dfa19bc396838b084a31ec649846f011a1314602408d89b2136c5ad400385ee000c1f68373011a0dec63283e518ba0e7c26e84d9080210ac2a28503077e4bb4878871688570dcc17b808d00060dec1cf83ed18ca10042208c6108b62f6408883e518ba13745aa8c2f19361c5c38587230716106462c80eb25da11bc2da842f209e0f34552440185ee0dcc001808d06f60f941f6839f0802319462e84d916aa30bc64d8fa30e3510061f68c6507ca317426e84d90a8a140c2a783bf0e361c5c39987530e161c8c21284c107161064630818318b203ac237842d079a2fe41e0c04701890dee1f283ed073e143c26c837b06da1c0c3a983c1097e320a1e0c4dd073e143c1bd836d0e061d4c37e8fa909b20efc64d854516aa12fc61a437b8a1e115c22e844519062f846478067071631dc86e84ff0a061c9c5aa8b9d186a1d5c38a8c9a80cf137426c8ca2800702341b982f7073e143c26e84d900ce0fc4200842b093e0dec1c5870d0cde1c6437e8371000600e41e08bbc893f0e7c2878445093e11bc1cf850f088a127c22e867f084e133c5d4467f873e11745ed84cf8222132c217449f977e109c63f442b9772317426787170e463eba200c2f706e6019c1f884c7194d0dee5dd842718e1019e046837305ee0e7c28784d907c2019c200836d0dfa1c0c337875307160dec25f8c7686f70e7c287836d0dfa1cb421286ff0e460f84215870f06f6323a215c39f0a1e0db4381875318f910061cf82f706e6023403383e109ba136c5dc8c65093e31642008b8d08561c84396842518c211bc5f78ca6893f1364969440187c2319426c837b18c210943988751098206245ec8a3117f10dee1d784d909b611bc3c683c916b5019e1f0837b18ca1104630845b17b204445dc84dd09b6100420c87210cde0e2c62c846f21ba10bc27f83c90e4e23340f980fd00ce0ea2200c11117d10dee28784dd08ae11745e18be100720dc437e86ff0cde1c8c1c5870f083231dc01f806301d61002046c37305ee0e7c046837b07c219fc24f8c6308ae325224fc50f191a1134632437b8a1e0fc41bd8c8d17723174267871b0e2e1d24391849f0856115421d8b8d17b2318401f84d31f0d023628783ed07ca02346468c65089a1bec0238bf8811b143c26e84d918c6320464a8457194e0db482286fd1f520f0464d808d180e30ca37dc50f09ba323424f8c5d18ca1d0c3a38fa90e4a1d4464d84190e5630bc0758b7e8cff0dcc17b839f0a1e0f8433f8c6306da1c0c3a991308cff0bdc1f08373073e143c26c8c8d093e4bac632437b98c62f042138c8086e70bdc0208a130df60fac1f383dd06e62f0464084cf0e2e1c2c391842b17364424610437380820e7c1b9837b0e4219bc7d48713099e2f0c22d867e8e27435c26d8c831726116c8738bdb18e201347e8437b80820dcc86b839f0e1e116c1bd87170e1619fc2158b7b009a3e4c1d5838b172119fe86b84db16ee2ea4873804d1fa22eea1bdd0d709ba13645b78bbd16ee2ea41e08c9b009a02345d98f9307562eec1c586f506f61c4c12c867f17611c3e5e1842b17390dce020839f21ae1c3c212872f0e621c8c38c875106e62dbe21584cf17251c3e26d8b6f177e2eb45dd838b0e1e1d4c1b94b6fa1ae136c5b784cf18fe2e4c21587210cde439c5d68c7096df435c38d87170ea61c8c2158b97173a435c26c84c1030606245bd804d1f0d10ae26e842a8df72dbc5e486fb14263264020839f09ba136c86b8ba501de1064390866f0e5a) (q (ReplayFast.packedGroup 6 0x2abc16d8a688d6b0fc495c83f68cff094469e45bf8b7e27c232ac5130a2214547b644b98a2249f21c1c43908a236321b0cefb1e0e111c6eb428b85160d845a4848b12910d86244848f12850a2e4a08b3f091a2d12143c20125590a162ee82d0825b4a2c73e4107809e14841c1400f97ee0d740838c41045a08ac6338b8b189214a402b82b904261afc36a812d001e0a2414581050b4a2f5c87b8c6c801f003c1158c49020e31041528add18d904b6007835d18ce14a40838c410456312415c822d1716015c10986bf0daa0a1456e8c6d054a43d2007c35d18ce14a40838c410456312415c822d1716015c10986c1025a07dc1a28bb70d6a448c1b08285001e0d7c3f38c5b046a12e4616428586ba319c0838c41045631241428287020a2f5c87b8c6d0bde143c2c64361976e448c11686b506ba319c2948107188208ac62482b91716015c10986c103ee0d0c1a28661103a003c0828bd721ee31b430485ef1555041e083822b189104b6115835d0cba0d0c1a283470682312432a810718820ae451d89cd063a314c116812d146243dc87e8334825b2e2c6248345068e2f5c0aa88f0820f0d741a18345183e0924897911118be448c6368bd706c2041c2248037056204b41168b8a825b07dc02b8155025919566248343068a0d1c1a08a39147a0b7c479464b85be23b22dfc34911c5163629482b90a7e1d7c7c686d30426002c14641f983f2023c33644e3809e4aba26ecaa10ead12fe3398f131e0e11142248efb2086375a24fc4bd15450bde25e8fff0e961dd20e1c32f1a3106fe3a6873a80070d1c2c986648003127c26d84d900061374590849f000600042dd865509ba06fc0e1864b09b612fc26290c709c6125424d8b5115f22d5c4a682eb05ee456c4df44e389ba000c25f84c5218e2b8c828800309ba16fc271858d135116fe00184dd1265163624f85bf092e000400185bb0caa13740df81c30c96163459145bf8006137426d8b1e897f414426384bf218e000c00085bb0caa13740df81c30c9616fa30ec495202d16fe4d9893f16722bac2c68b3c897f127c0018497097d163617582f689c7000c26e8b1c893f1884270800309ba136424f417d898e04ea0bcc17d02f100f601e8ba685ef049424791d883af08bc1dd407f83e6138a001c00303ae13a40e481cb204e01fc26c8b2722262c4a0ebc49500fe136459391132569000e03f84d909b62d6c001807f83ae41442c681d705ee16fc30e81d709b2136c03f461da18e13640e1864b09b618748898a9d160a47cc4ab461d8386192c26d8a8715de47cc4a145bf89b2136c243848f09c2131c4ab458d89b2136c4e49113136d0dce0bf804108620dca291c17f06e7189418942f783ae136426d82f706e6138403fc4c700fd0666172819886e7136426d849b0cfe2d9217bc1d706e60bda213c1cd09cd0dce88984db16290bde1b981d789b2075c0e5842705ee13a424a8497166910ae319859e8793145c2cf42f783ae072c2748487092a109c00085bb0caa13640df81c30c9624e41e491d9024a26b480082f6884f075c0e583bf898e139a0ebc42700020efc88981d7092a125c8ad84870b7619540df81c30c964b8c8d289a7240224c2213c1d7077e444c24a849716350f3e28e837e877f075c24a81d7090e136424b8b3512720efc1e4c2e914f90efe26c8b35000216ec32a81bf0386192c8ec8125135a400458b419d833a04ca0ebc00103ae0f3c32f83bf0b5a464c24043bf8cbe44342c68001237a0e4c20283bf0a3a3e4c00b91b6877f00041e491150a3e145c21383be879f075c26c8411072613842688b168793136442643bf98d63264229843917ce406c649421586ce145c5b941d7842a103c1e4841107260efc208839d0726103c1e783c906ce000437d88430a1210ac2d481d709010efe000851d0a2e167c2df852318c631a42cd84e1094e24ec1df91c28a47000428e85170b7e148c2cd84e1192e129c21c8c908b7f31ac64c84390896324c2538c9e842b16fc30e82150df7129c270461d800216fc2d6865f221a16342c886fb0a110856000851f042a109e21392f31801109e38b87230e8a304210ac0010a2e14742858c8918d63264229844b084e2f9c64f8215179116fe32f861d0b7d1bee8c9865f0f1e444c421442b8856199420785df079e142233fd1131691000e88991388003000c0008621898e13820bcc1790059187632d840521a612022dfc47f08fa075432f8410898307ac7f743bf89d2176c90540038002136426d800309c201fe2688b468007136426e83bf0006000403f839309c2127e2688b3a80ff3fc426e84d909d207240e581ef090601fc32f841116a62bec5ac894f1382049424784c0882f0e542c88410877f136458b8001073f134427042f789b22c5a046c40b081a197c0ea8484808305fc83340018002133c046849b00820dca046c041073e136426d82f716ca105c04642f78002133a020c39f0082000c24a82f7093e13441df44cf898e495c8d6449f892a0bdc0208003073e136464583be85ef125426c82f7164e1314589442b8c3a188428442f78006121c24a8497218e10aa000c00105ee127c24a84ce88572cac32a81bf0c9624d42158ae4899f0104001839f077e2c4a24fc4db093e2c9424f8001000601041df839e893f000486382f7090e000c1cf84db0936) (ReplayFast.packedGroup 6 0x201c40687b9092a0bac2fb88088f9f121c1cf46df802e00945b246d9827220040f387b88d4f09f42bd41ed8c3218fa09cc7fb100a07b43fe87b90fc2203417186a702721fbc3ff828322ba1b7c19986d90f9e048c88d480583da1ff435387ef0ffe080c0fe87fb0506390a3f0c1ed0ffa1ee43f082db0ff51f860fe82f303da1ff43f787ff04061fec372c2831c8107b617687b9040607fc01481fd002e2d6440681ed0f9e04c43fd812305d2368a09cc1390d4f1fbc3ff87fb06421f8209cc7fb02721f3c2dd833303da36fc40587ef0ffe0bcc176880d0f721ff4141909b0dca457209cc7fb0f7204e44068183005207f400b82e9024604c432683551b4919360fe8da282731fec09c81230f7104e64038017030600a42dd81390ff61fbc3ff8165040607f427d87b90c9a077c0c98457100628e45908f928c9b1a9c37186ab0dc21fec3f787ff02ca060c01480170f7204c440282d705de1ff409f8283057b193415e4805840607fc5ac87fd0ff60b6c14181231b951fbe1018201065e409226bc17f09ad163e2c7826e8fbf0494093897e8f830a4418b47a788de1dba3d0c313061e1dfe2ad904a8eeb0064819470d8bfe1992277c4ef1f951bb61f387088dd311642238f088d6f176429b46999d7e1dfc5968b348aff114421d8f44886f113422584371e91135e10182010c4a0c5a209d14306950da634781b28043079c7e4914680330064010436795f6332a068cf730e310066068801886cb17740464363a512337a19dc65b0c7d034624d8b54811b126c306407b8bba0b4a020c5dd0c1100ae2de82e72171009e01a807a80330d941b48019004212545b14021906e211200cc83720a2023402088530fbe215c0158021004e00643868133024a218a020c837008241443ef8167011a216441f886b06c600ac010802700320d941b384131596103440287a701a20cfc0f0870d02822e02046c8571efa0106046836706d220a4020885a85fb196431f408d907e023213bc1e724d502365b89051106e0234863827709ad0836334820c84ef0d8c33487c100560084013801910ae1f7c38684bd063e0836175928c811b414441b8b7102d6184c1b184bb011a217c3ef8b2510a6083440287ef064a08d437482fc841b414441b87df0f4209dc334831f0f4e06543f7408d906e215c41b90510fbe2dc41b18b730f42199c25d883702d6184c26c833b00560084013801906ca0d9c1b4857f100a1adc376877510b21a64046870d1042214c0ef820c8d6f199c1b283690afe1adc2e785d1164621625b9c31f097620dc0158021004e006481186f70d5a40c4092870c96e3216c41bc4d1208e20da431c36506ce0da46fe83fb1bf50d8e43184d106c60d9c43183f1004e00645b2d05120d60312435c4db09b221aa373d1df0dcd212e21e8f44909310dc6f747c190962d943e0848b10912d962438b5490972d942438b5510952dbe1798ffa96d7441c82a4b65890e0d941b48b63a32611fa305c5dd0c150656059819496b725346bd4b598bba0b3a5abc1cb09d12d561b1836507652d4e88f916896a306ac062457f8b0215fc402841310a501ee8be807a967b14ac92d4b359c22111c7ae4b2b8c1220ce32c863c89af135c835883289af1e8413f802b0042009c1b1801906ce1c3c2bb83f30042006401580270e1e2cac26b80c49657008400c802b004e1c3c2bb8b2a965b121c94c4b2b86c60d9c1f74b2586ca0d9c571483f898e20fa3d0c2730f412c8e34c882083db07b419983588f4309c43d0483f86ce0da421147a184ea1e8241bd001004e0d8c00c8367018a0fc23d0c7a1082620dc20a883e9643126c1cf44138b2a0d941b380e708252c7e7af84471c252c167ad8f4b088a3d9257dc443087e331257cc2eb0bed2b8e2c4840a955709c41224aa384ea0912550cbaf0f16045c09d4a9d8b6a10b2549c49918e929f628b857a94cb186421947458e8a36dc1548da08e8b0a9c1598e4c895b19942568744947b18b433244cb89960f6251dc58922a928e67228e7e8a9b15342a78664942748c48f148dd930a2374094890882371f9c08d8fb693e3132c09d48f3828e23ca4f1c5ad0865273668d8e7d0a1a39ea4e4c5c70b9214224e0ce970bde3a6a4dfc9e3135b26b46f084511bd526b622984551e49255e6fc844d1be5253e4a78e0f08a2386a4a7c45308ba3da24a6c3831b1211146ca493986da14a435e49338a62176c1d4492780720dc2479c5db090123c66fa84551ead238e01d8370919b037c06c83d4914b00e4426c5110a5245ca418ce5d0bda3982393c727124d20762c4924a80ef0e0403b837e8b4b125c860458d8b4a0a942c647e78bce47423e2ca9322d11e3e31183168ecf096433e47518a6a08947e082208e97405429f47498ab212ac1eb4747815215741224745a5aa10ca24fc4210c9e127a345c13f0d1645720b0c2df02c11d0e22b916e853f16dc14f4733829a179c10b82d48e633e9409b472f83e6027c7fe86630b224524860472d956a2562395c03f16c51ca624d8ff08c9b193417d472783ea16cc4a0472584821c8605092268e37177430647199a2a49ea38acacd0d311c4e1d889868e1f20cc418802c8e1b1f143e1802c8e171c2c90689488e170b9c17589008df7079c45245a78bce1272084c1090b4d1b5e36b87668dab15441eb46bf9246))) (q (q (ReplayFast.packedGroup 6 0x9fc1aa8131046a07f4012801702d6031469e832f0ff505ae1998286826307f41008e2e80530a1c18c8139067e080c0ff82010f6216043f680290f66199c09887af09b210d43cd82cf059a173432c81cf062e1e74309816b0f2e1ae451b443582621ebc3d880290f66199c09c8581050e0c6412c85d1152e1e74197827e82631fb401487b309ae1e7406b820303fe1e4c21a82e90f3604c416786590f0a1e92014c7ed10021e6c01484d70f3a10d61418139040608043c982db1d9608d43cb40298fda1934400879b0f3e141c01481fd09f607fc00b879305b61e5424c8231086a1eac09b90d70e311e563f6801f03fa07fc00b87ac8c9b1e7c30741318f2a00a400b87930262048c32647ed850e04e412c87c68fc3382c7b88df28f8f0d5413f47ad811608c23cfc2870f3e04e412c863725511e7e06b82870c6a1e42387c40f0816072c274849b092e0e9a36cc3d7081d035e3cf80d70db2210c4288505004a0f5428382030052007c0fe84fb0a02005c3878ff10936125442a813710c2172c1d485bd0f5a468236cc6d9213220ba3d6c3fb0f591b6680085070052134486384e709c2071c24a86d9202e04ea3d6c1fd1d151ea624a839e81af41441a4879f01ae0a1c10180250402005c19a80c52592071c3d485b30fb51ea6100820306920a1c19a92c9038e07f41c585b310aa1fb409480b31a491e7e143820304021e7c40a9001066a16cc0e392c88f4704ec1ec479f8f461ffa06bc7ab0f4a1e8c3d8857702721ea406b8001040613ec0128201002e4264828839f0b661e7c3ca879303ba071c09292c90f3a05943d68f93018a1f823d6c48702720cfc59084950f661eb41758de48f471f1c3d287a309a20e7c2d98b210f26431c243849503ba1ecc3d5879f15f21eb23e3c41510a2211c268839f0b662c843e390c7090e12540ee886910ca20d457c886690d704fc0a0854280d701ac8a948639ce20aac721485f8c6e16b48d78d1888fb11f482485df05352176037802c90b7197c3044711824e0b94245814123760d2a2a1c711167915062a184eb0a81054e01981528a5b14b495b48599f5619f200cc01913911cae00c872a807b006401e4179803205e242bc0191fcd214e00c908c908b0064960483f80324b1a41ec01920d120ee00c92e0907300648d4483780324982040c019010120b600c92429057006488a48298032432a413c0192015209600c903890430064685481b80323fca0ddc0190375033e00c80ce900f00647c2414b8032052a016c0190059142600c8508857b1bcc37786e10dc60af23fec35b124e00e47fa47f79a6e093c70e47f5896a1ad21b7c03906dd1fce0e986648aff07a41a9444d889a15fa3a8c06d0ea117e633485f8860b098c18247c182ee1f023a1c5150e851fbe2eb92bc8fd7469493a47d7a49a10923eac349131d17e61758f948333079c0cc43058aae0c121cbc5770bf1039607283968f6f078c90a468b8272204411a87e28c9305ac78e4287a0a20a1c1018201204a1f543f7868b0c9204e2345c1fd040238c2324c2350f950a1e32482030402409409c825903fa009400b868b0f6e1e5c14380c5253a09fc2bb87a48f6f1edc83587ec8f6f41ac923868b0406080481281fd09f614143db88250fae1a9c94e47b783fa080469c813909f6141411a83250d4e3b6a345c34904f219241018201204a04e401280170f2e1e7406288068c9304e419f8507040613ec01285050a02005c07580d303c21fbc32483491ff61fac0b280c50fe61ff417987e50fc61fe43db8283187e1a2a3f9c80702711fae3f780eb0406080481281fd004a005c06287e9016634fa324c7ef01d6080c100902503fa009400b881b018a19243f48827253919263fa87eb0fde20840b384d90272078406982030402409419f87f30cf607143fb86ef0da21bac3f2905506963f7c32482b90eb51fce10181ff10561f943f387f28feb206c3fa8828905704fc3da482984060804812882b20ee209e2bb88268feb1fac410881b0fea41dc2bb87ec904303ac0128017018a20823f9c7f302821ed2410c1e10272034c0fe8201016634e436247f78272034c19f820303fe19ec0e286ef0da241541a586490cd20b5c12d8b590fee20b240dc13901d620223f5c0eb0406080481288250272009400b80c50fd6201e11a8806901b139c0e482d48fdf080c10090250fdd202e09c880984b209fa403c20304020c947668d5b01661e7c3fe879b05061e62402c27d10b9200e40d882d1003080c0ff82f116b11fde11a87f68fff09ec40b47fd840607fc17682cd03920d623fdc7d501661e723f7c7ef0ff61fa419687d48ff70c8419187ca8fdf1f8c40883250fa11f86012850509970fcc26583f6863f4b2419a42878f3e1e7418f8794827304e413982868faf1f5c3e5831f0fd11f5e18e832b0fa91b661c585070052405c3eb88390f7e20ec36c883c8f7307a493546df8fce1272143c1390dbe40043dc8271002e009406282870a0e080c01481fd03fe080426885b3073e2c840e381c903961254839901702fa1ad41d887cf85ea08c23dcc28704ea211c3d18415109d1b7e09c82730f4a04e436f827510b91b7e09c8287082a2142143c0e70b2a0a1a36cc125223904e6401813920d609fc36c86df09f6005c2bb8f930bf11b663e786d9027220042688b2109c2) (ReplayFast.packedGroup 6 0x3c2a5bbc6630b3d1aee29486bb0eed2dce27e83a8883b10744934b7199a2093466b4b65a54a38ea5b1d29d1a9a092c71e454b9ab209346b040958a9602525acce1d049a388204ac09507f644ac61c476b87f6106e525876b08352d566a5824f1c752d465a8825104963b5a5a8cef5049e3b3a5a0ce5f1a7a093c7174b359f8223e2596c21f16492afe55f893d12220b844904b258ada15cc0678918957f449416f82eb157d1c3e639870f24d2248a387c70f18952c8e1fb84c517d52bf611e82ff0c47178416a455f8abe142230fc3170c3e188a57dc82f1c2921b67ee886c95f320fc3034acb8bbe1992562d03b0c12177411048578176215a183c55b060d1896312919c958714a42938eae956b48c40664aaf8af215c42f048118036204254bc06b0751177e29683a70bbe2092183c3070485296696a9016949f18bc41448dd930a23744a948619212218454c4a378b56172c27a85e893f740647ba46318c6219924e4c4b10859263e2b685730c5e24662f086648557398472082ab1b45243e1da83bb0932492a483ce5307f63952014cfc30051220e22c86b890e31ae422e901e90df153c436c61f0a1121a684085e30a11219e1cc853690cb006442d46238c461422431c3470a5a3fa2253c4a717d5218635c8d1302aa1c6242ac44708ba3632428cd2b1a6a111469648479ace17b46b5470f8e1e0b8c5574843a1622faa41ac45d08b63d2a417c45308aa113c7aa48298a5a0e922f0c5e50bc2142225bc179096d208e23a90348ab31564332481f929e3d3a40bc6010cc920562f486649027154c28448118046053a407cd7f1a56116c6be480b8cca0c5c2db85e8900718bc33248018c0619923fdc7fb10023d042f88f38900317bc2f98f3a8ec7185428445658aca1d8a36cc6d91de91ffe41f86088ff73bdc77985ed1ddd16362f7850f0b191fe631f86590a6e033a23bc3b508ee0eea3d0c09d0f4209023f8c0a7051d1fb6104835d0b6e0b1c2a685088fd3026c8f646d98db23cfa23fcf191e3e378423f8f1a8fcb08241ae81db100e3dd23f1c6590c1111e60d481a103b50b2e23c82cb029d1f4e01d87b48fa3053c0ed47bf8a4e1ed23dec83f10351eee73383fb1cc91ed628891728d7b144435e89268f67015c2948b988f630ac473847af821e00b23d6c0f901e6076a3d5c7ab0f5a21d409488708f5b049409388828f5721f4450812311151e966a6850d1a951e7e067863a8f3b044c0a7472d956a2464396479b95fa0b7c562479994de241c16f8a588f2f16dc14d43d98ab20f623cacd3d1cb606246d147939a863a0c1278e348f1305ec3c2c17700591c3e16f82eb15851c2e41480fc8dd7218c6d246e584be1d1a36ccde91a1e3ca487586890e0e39bc36c92e51e451b668b48d0e8da3143c7c440fb81f6076a366c60509ea172a35cc6b90d9a382422b8dee8d9b10fc2208df88d73380c70a46a9891e4192345c3d507a6156425a464f8bb61264306464d824a123c90740b783c60ca435487b6801b3e0440c4005801a001405b461383fe189c2b890190a11160624b8c748aeb00cc07792808adf3f5461c45078b5e293a282cfa71871140e82584f7200914060278f9a89b313fc2e542478046091a0acc15913f5135e2ea82d9050649741a744a18e162bd449182e914d111fe2508443168111f628184f90af50cce008913a85770d0c30d852c82d7035483d4147a5223882098c56f0aea142206bc5710af220fa014c47d028e11fa00bc0290f3200a406b8139067e0a1c101802503fe080400b80d30fc605ac409832f06661a2c40887d1018a05940f080b30262355c5d98355038a356409e82bb059a203a0b5c287003e00942828501069205ac3358669102e0ddc2c49051213a0cd438784d707ad05ae1a487e3050e0c64101820120a21f4419a92c902c6071c4878194826304e411a828706321b44375825b0c9e28da014d051050e00a413d83350a0a009406b84d70402080c96481d10f2216242bb86d880530a1c4058333050e0d540b5802903fa009400b80c5065e04c43f487fb1a7904c60988139040607f411a86e50fc90b7630c919e82d70adc014816b027209641438507040613ec28281ff0a02080413f880106aa1fe409882cf059a08d432c81cf062e200a014c16b0052035c14383190272141c10184fb004a14140ff85010402005c16b84d9056e2d6416782cd10de19640e7831710061fe432482dd10da4b643c280c489b305ac14384d905b60b9440f8581065e200a2c0c4d905b61f94411879f050e04e41018201046a0b742c09187054a0ac46e244d989b204e410181fd04021ed43dd8283046a38b216ec029050e0c6409c823505ba3fe42b087890d99136609c825904fe193414342dd840607f410082dd054a34ec716824f1c950b763cf81fd0b020b7421ac24f1d490b763cf82030c26357a0b5c0290272080c0fe8201086a0b5c17382dd05d21efc3da8793054a0ac47168da1046a136435c816b1a7602cc3e94793886a0b5c17487b50f3e04e42c082350d720b7417487ba8d73080c0ff8201059e0b3432c92030f79193619787bc8c271e7c0fe82a31b6e13646a7458183fa080471f44358272096414387c7086905a67c68f990eee0adc0b444d9850e009400b8b50886b13642de84350fe113663cf81fd1cc110d609c828704b2)) (q (ReplayFast.packedGroup 6 0x1ed600a9184814f1ed4053827d002e2bee2b685730ffe2ba65d08633084d20f64aa872705ce24123dac7b504f620f42504aad802a296241ec577014d11de18082cc814f029c432859e814f029c13d84a10f69029e13a827b107a1ed41f9859f0f220fdc2c284cb014e21643c883bb09be11da41ec59f0b0e13b43c887b5107a09ec5568ae112620b9453b4aad95d208c241ec7b504fa0eec24d8495076a0ea4008801b107a09ec118870f20020f023dac7b515f609f42cc8c8504f621ec45a88af0776126c24a8aad11911ed62bb87b495f71ed487d82308f6b2bec3da8b7109da02345e04b718f6a2bec5b88bc184fa16646474b7184f61ed413e85990776125464288af119221ec556caad11852bee3da8c0c9593414406547b59592167c2c28791200209f42cc823115d2132c59187b5190a3b0457d889095d3400413e83c1013e13441f74ac98b3e16143c8900104fa0eec1da8495103a006c5b684ca921713444854aad8bee2312529cac905be2c0a256c471095927a65298bc112420b6c556486584fa005c2c2858710c9223646882df12bd21ce4468872934b1d1c1f8488d911a223a473c9e911cd24f65b88cde90b32ba491e893d06ed1f5642c838e85c702cc3ea898911ae0b8c4d24ae9a4a62ba2647cc8511691ed63da8d6a991b028c1eb4c899f9a0dc2642cc850f6a03bc67a88a519c51ed66598d63006a1ed46a84c8599fa03bc6b547b58a5235ac3da8d6298ff16ac313852d17bd2dde30d833495f732141278c8887a740443b883d288ef0ed45bb827d18fe01ac23b8afb03b50aa615482b31b95322e6878b531d71322676a8ed119063a9a642cf171e023ad4641cb511099320601a884c98ff167c1da806b103913be1b884ef0f6931f674984471b69314672f8c511c9d31ee0d7867e98f300441d34c7781d23e924fbc893142e259c50c8a1513b627dc0f082f694eb2b4c53a900e98eb251c639c87b082a24fa638c9b50166230a637c63909c131b60d680ca87434b5c1d04c6ba32a0a6a1f6c3ed019531a63158a37946e199211fc23f04dd319e7cc8c658b361502631c5e105a50e8685683a122b214c41694c618dea2e6262fc37d23ee09ba62ed11f0ead316e2ca80e704dd316604f83d898ab199429685e898a7178416744359a9e10d471f4c51849a38ba625c5110a263c5a5a8c035007633022a5cb510a9635b2624c1af1d812a967b98ec1021a042c3d68aa48cff19fc72f484b813a033233fc67f1c9d211e4238d6e9093145c23e85ca8aab098c91544af8bb6183206ec0dd23c110268ca829c87ab15541ea84af0812076a3f0c82b08151e16188831304761e12227cf710fc2113c42447e19ee2212c3f04c419be2380421f8e0a8897112c41744ab87ee0fcc25583d8985f3a646178d4696472c8c1f94c3f88863c6a61dd27924ed10ee21d84551b5930d6413826e95d722bc20a8aea98673a346d784491d3530be1288e6896c734e45b14c2d8252049c46d4c29903a167a612c2c10602076a610c59b1cf51d1621d8d788dd71d143754c1f983e35f40c58d2a983f06340c38df2983b189c48c488383f63e02438cbe509cd219e43380ce8d7321c435c845b1105305692485af1703045c0898b81053130462aa83d69803149c35e4bd9a32230045ec4c09926a29ec09189aa8ab348442d545558aaa1562602c3d922ae4b7a5fccbf90e8d30068c8914d08b23daa48cc34512312ff66c781871c152fe6858856897ef3d34706845d1ecd2e4601c8b9097df196430344a787e6129c1fb4be9887e3d725f3c65b08212f667ab845b1ea50b2e28b854d0af501a603482ca8c9b077c32646138af2184a015c4890055299630a8a648bef079c2fb49d583be2f624bcc9d5064e25e241ac45510692f9602491a2828b051482c4131826209f400b4be1810e020c044801700592f7e2b9856d04fa005c2844a2d841228b25b5c1e116d5137601a84dc97b7079c7dc45f7891217da5ecc1411fb506561958194841b123c10642f786460bda57dd0d101d1255e8768747216e06a41f7444b88962bea417cbd9105e255a5eccf4b1ea2116c6f84bd797ae374421e8ef895f7114457d4bd78872114c6ea4bbd8b5e2ef2441c44311063d225e4c5b9235e1e2a41ed1ff10792f1e1748b0297870b9c1728954927b0b9449e4bc194a60b641728910977f05c40cb4a0982961202438d01f10e240b435c48efa3ba23bc9068a08904b15cc41280cf21012cb6104835d03fe2cb2434c8690cc92ef62d6811c977720fc57c86270cc90f4e05383d28e7f1cfc1a94bb98cb619024f6c9ed02bd1aa60ef86a8976f11742248f1a869b19a41a647e980920fa43f44bb38bc214da312d0cd08621892516c35d2031289e5048971144e02dc51644f389e61dd62e487749763167c3c891568e23079c3884bad8a1e1eca0bcc17909652ea66a4824b1c711f4601180a70fa12e9e192897a974b0c74195899492f30c741958978974315cc2b6883f0ffe189c1e34b9d862a05dc3cb831097370d14403802d03b6045c16a4b999cd2351c1258e368d6f0ebc35b4a9780460a3a48dc68f1fc63fbc54b47d192361f425cbc669249d20de41b925e97273e7437a801b07512e4601d8d248bc7178c29b4b8d8a12219e2f188669717146460e4b818686076a5bfc287003218f25bdc59f0cb6) (ReplayFast.packedGroup 6 0x9f44274957a112255a405c34310152bf61008afc8fcb07fc3f247ed84061fb20acc45302b1135e18d84d69a73123c91042478aaa091a5d4c229175213821e6d0450c320f346034d1395663dda5d4c4d102312ac61758ab0831b2ea4735418b93f206340c58d2898d708b41da4ba79a62365c2248d8a974b4a1466b42298232426408c8017045214641f383ab174a466c2b8833b05fa2464067821f0a6d2e9608c822907624b941f38519002e08c413f821b169508a624a8119002e2e948cd84d10b6615c42bc833b05fa07b482881c91232186c30a80cf043e431414e80230f6a08a25d2c119002e13442d98579067607b482881cb039a18fc1bd81350c36033c35c8ba521f60f9410e8d39253d2e961f8900f04fe2e6e10d826e84531ad41ca83b5045214da4c8c32d12f20c844c84b99844a316c13f4aab8aaa19924fccdcf1de206246b049bfa36a281a4d6cf7f1e0526665d29272910727fc4b392730d832874474820d142912fe2a9920920e1091e1238664864b220c62d426d85ea1ccc13f4119823205ee828813482330464136817b06ee04641a090510196422c23e8ffb03ea0bb41388a850736276c19285190af615342f4849517362e62192c117204a276c0f680cb064a2e6424a842d18750c9624789ad11a60c9447d439b8aa641c48f08c6b2411045e14d8299022e40420bdc11902f609b61158ffa82f7046423e86eb043a0bb414d82990046045c808855315550466828847d0ac2046428d8f8b25ca00540bd86c104da23e417a871903da10ca136c56120a20464972817b0d8211f41cd417b8232146c2bd8f8b002a0df4828847d04da08ac28d8f8b002a0df423e822304fe05ec62f9075053909b647c82f505363b7c7d8899913f225e42de8d6c82f7085c16681d518bd0466828908b08fa005c08c85190af60df406787090022004c00a804302f60ddc0f6863f150a10cc4df88f905ea0a6c7d8818104da12fc5cdc48f120109b624a84df046209fc0a785e904d926fe08c85190e1205ec54280430af60d142a685e710ea0b5c6a4487584621a6610b827e82f7146438480150af611f4375821d1a6a0a6a08cd05108fa15840bd86c103da0e6c47c82f50e323f0c219842d0232125468c89bf092725e452e8ba713ad0e6e0f6839b092507b626381ec89270ddc24982d70d3210b411287e68d33032c4288699092a0a421cdc39b0d7218fc30c8acc8737131c1cd46c1930227744508a9914da31c40f0866b0d0f0cac12b44939f8210b4250871887370ddc0658acd10a21a6424a84a10523260c43a820f8166276a0bdcd5909ce4144375821d1ef60bd46ac8d3505860b041a2847d147a35ec6bc86eb098e2b3410e82f505863dec065801720220a440e8817b17c201445cd802d073609fc029825909d2087417a82b70dd63dec06584871742051c10786c10d0e35ac42884931a25356610e82f50dd63dec23e81cb1ab20cec31f861b053a008c60392a69ab31bac26f84c71ab22b347db828a9af70d1413591b1081109ae13591e09af31024133827e8f6317bc368421d843a35e43d88da49af30abc1568db6843b393c73082b31b450396041821d02920392437c51907750c56437831480c301841104c8f991e3b7a6b6c92b1bbd35ae5a18b4512822bb44da8b3f0cce05048f94d5f876a443c1184d499a920dda6acce6923d636ba6abc49b09a9352654389010bee29a25b4cca908192c367f4903504dd2bae5758af296132da42108b66887b2c342108b08887710ec74a843d1b6d351e0ec8663081d34ee1ca8591081534e61ca840a9a6b0d14161854c9a57103c2068591074d34763848a2d23c9342e44389af135310544d4477b891a173c0a0877b08d9260e4c188d30bee25ea36fc6df05e9337e00a91aa981712e473f850f1cf52f36605818917990c0e16183030cc933461a1829694133b047c38a0882df14c40b74cc58ba248e243ac875114132a60e584e6973720b45cd486790ce21a2653c9a7162612f458b4ca3856e0bd24dfc135137d327e3b78fb7221d2b4668e8f1e8fe729b45688323133d0c3616082c3061a1fcc0ed4a97880a0ed236acc9f0cc9038e20880e30da92a565708329134d241681b88408bc70e742f144b1885a405c54b84b09147344c14f87771b791cfe1bb890515322a5453688850cce1cfc8dc487590ea226c2fb88a2993f28b42cb4c9981de2df25a5c0cf0c7d0c360ed830d081126f64e2888b082a26f259dc46f06f52a7630c8a9c960b2cec5a58415118d219e32d88669427284c64c8b048747126c24b83a297d303bc69f4439a5aa3cc221bc43708712c1673b8e7e94273a7c7478e78886f10dc582845714252c1621b8be91ea111363b88acd193d10e6582844d1eaa10e47b04c9f86220c3c2da91ae993b46543cb478b8f162b3264dc3f1080a1ad23c5c7710f15326622b843f1d29325e216921106f532567d58b3c992739fc1598da69913196432f866110d12e065c0829a942711047a141a98352068450945679912159a185c9db143a0ba4474429f9ec640ac70284451be9091e2ad830b048e0a7a42ad08f0c7921464288855252a35fa648c0b3133d2e965d292711339323e64782b1054a3732647cdeb05463b92642c03b006a330a5e0cab915c20b8458d4ba193b628744498a1713fe00ac50a4b719ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x2aaa325ca0704fa192c4f7474b85be0b9452a47458446029a380c3e70675185658c88b5082a2c4211fc23f1049170e4d488868b4f2ca458e8415116d0e0e1c187451afd156e2688579169505de5d28cac80a7014c0bb81eb01e63e9482640c381862a921d1d05102ef04d402940858ab6091202cc059217a2ff202ccde31aea062479b4053a0d6014c02c827304f208ac1d1836905ae09f4860904724464994902919b092a02149438a3d05861bac0bb4085a48a411c25d920506d218f4042861b16c6220a1d1c05900a609cc13c822b04fa43048239265074618b49438a3d1002169c17a43a3a4ca491406d9047097643041b482791ede03ac31e80850c3618545b188830bd60bc41d182990e96276a02cc22b00a609e41398058889749545ed40599ede0b5c860906b208e488c82884870c720164902849502ee09f46b58c2d1b6e16f457a8b4d016e26ea0bbca8506ee05dc4c14059a48a01643f5430585760c1a0bbc9db151229a42258900822b46048f340598bd6037c06d81cb24be03ac86092050c060e8c18280591415014e8288052817b48144384053845603ac3ce87010bd609e4178822504e603cc07c88fb242e02f406087e902ee32746058287022a362c016805314b905de3bf8aba822b1bac08a85c31b16124c0bb87a08b871bac6058e631876170a55dd0890c7923ee89b922501f203cc13e90c1244616049028603029e1eb491881811822186c6958abb0c791c063ce822b04f2089413980f301f20bd447d919505820b0c3d692310e012976731917f19ad1fa61f583e90c851c0613e80eb20d6411c91180cd0fd22f240c0802f1816186c332863d250e0fe46f48a5d0e02324a52ec7011cc523ee860906b05ea1f9c37582d7226e23ec911842f1bd123ee24386eb06ee02b402480cd156a027409e90251b16411c25d8a85130623ec5cb88fd1256417247dc8fb041a29723cec22b184a09e4178833501e603e46ea830117021eb483587ef244a125c3ce4dd5a0d60cd49128dd5005e0cd430d85eb01d6411c2c092050c7237143a58a76984b08ac13c822501e603e419a82f5184a430417a87e71bca0cd26eac19f1ba93796243906b208e488c89b842f1bca37a461d827d1ad537a661d8a849033027440c4de580921fa46eac0cd013a4b224facae5065626aa1d2c9f51d010da60f58368860f0e9424a83a882af33740ab8db2860b0c1c182866480ff0eac03f47b38b361eca5b9ce811c4e38ec04a8e8695774a1c40049f385820c240ed40598f26203c02c83628e9746842b191cb00b3149c02c80790a1e1d2a466c0db01be2dcc46646b392f226444f9849288e711cc3594937a0c21dda488cabb126e050c4884dcd8a52084a6e5c2dd07b218ea2f4c47b0a6216c42f44d91a31214fa5ebc65b0c790d865eb8360929b166c6c84745929a1d126e2c52d074d36fe02b8cf2952b2a5453b40858c7a156c30d80848e2b1c547e04dbd865227726d7c50d0b3615947e34d9780da08c26cac62718a9362e3758d8a987f116461f4d8f83fe01b40164d8ba04a124a1c6c51d07190c561438314861f0c7c1874d899dfa1ba46ec4d358a360df2668cce51a2233cc2c68cec990f146c2bd44d989ea1362184c0a5061214ec2044c1d8a3a42aa5d9cc89090927f65d98965065227f203ed01500f92f6668c899297670c9c196899a96ab0fcc4ed4afd8562321a4f9c9f30646258a33cc5150cf126464c8849295af1dbc118450f8a1e14347524a39a1162d2a451c2511a95203e5aa8ea0901b14641be473f8312130a391c69f0e7a414c86791b8896348fc1a5449982920ed2014d049005110661178290853f15cc2b68bb30bed0a4614882f105e6466c1dd429183ae0a443198517218e172c855919b0b520894406429183ae0a7c16b8017090e12545d4835523360adc1a290510c5e18e419a813509ce071c0e483b5071214b44078c0b044a09fc451847d01961cfc35c8bd9086212c41fc82910ac628e461687570dfa1bfc7c687230eee10640778d268523032c09a83770522126239fcd6b0e7d228e31785710af224642848afd240d20762588904901f0d14296851b200a3e2c40783f1002215c41d484051231203e1be857b1a6a187a2e1c36d0e061bfc3ac8f990b863a8c83e8e488b8714fc27885290b8638aa24cc80f25a2353a14fc01704f616741dd83b5053e12641cc85f705e90a7e2b9856d0b3a08ac1128599002e207445182b7068a30742f08919147a302c54e8a8d026a0a7a40ec5730ada15dc1da859d04ea09ec2b0801711460d142fb85e1147a0aec54684e703ba207457648a3877609ec8cd481d9186291c50a8ad701a631c4362429f9b7a0a7c96788a28f2f33443cb44b38d1612ca0a4c65f0fce0b540a4881c9afb02640744d7ba5aa31526bcc5e5000524968a188d6922b24544924bd388863be2030cbd300c135b600c883f000535660e78d189a9328b41104d3987561032452cef31dd635844528eaa81e307a480e80f098ef2a2c44f8b25882a2a0a558c2270775252e4a58953082a21f23cdcec118ee04ca2fbc345164915a6558879a889719a469c43d3890e112a0cec56907a50436086819c889f121c22745e385d617da11fc5910bc50386070823e8aaf0cbc511426b8aae09aa3d7c2030f5d204e1008812900b201400b484f802e) (q (ReplayFast.packedGroup 6 0x104c458892b1402324469441158de61bc434f86c704a623ac08a89ec823b04d435c886106ee29b44c088a113ba199c059825680df134486380a504fe0e7c26880a5060a0fc41d583790b66072c0e490c7040208ec08e802d043201ba08ec4d1073e0f342d981c9038e125424d857920a22f4409a8295023a098c1bd4295814a0bfc14a85cb04510c168289089013a48bc5b68f81060a0ed24d2c61b258a403c5208c06814b430413980a485933de4284821f0535062e0c589f91ad2061c6ec40f5a12608c2052d0472112154c8f089a514fa091431c84bf014a49141a2808901ea08bc0a682c90c12127253ec553048a008c31c84bf134a080414d84ff0ab611f252ec2450e8e290600992b293a72f442d585af04c612fa4d2c2730c6a145c4d290ab097d269631982010a2e154c3138d6d003228b44d284bf048a004c0118f8b24920bc411849a5a112145c04490e5134a0df24d6d1cf1ff5205624a88148d9335b43ff43218682274c505827b08fa3fec1768a77064207d4138839a8643274c4d6832d0642269c3648ad493a709e450588b506320cbc56a827104f6290458c864925c62c5a4d6c9ad04f22b224d6c47d04f2414452d8d5b1ff609c452082ed022e08d48128ad493532fd404b824b17d9260e6a58e3b049639b2366c4ff0d99031601780c51edd164616f8020873b1644205840f039608bc1ce85311a8e1994304862909cd0e762c8840f039613a42c8840b073a34ec24e44dd8a2213724b8c9711bf236dc1168ccf044608ac70c8dc316a6377a4bcc519009e3e2a26ed17f001213724b8d2e51b6d25be0778ce0847f09f400b823e92db03bc5d647ed9f821fb4856496b837201ca4b4d035059d25967fd827e835b06b44d68f14835b06b478484451df906b67bf84411df106ae87b90fb16e206b40d5864282d31bf40b486fe92c7196432f81ba92c3073409a895f835a139a4aed00106651dde7cb877692b700a421844db8142136a206c40b04d6103212fc25f046123ee11884e3014d16de6df8eaa86b302241dd41f183e20d6213bc5b704ed20962a8882491a3166c72e48ab83be078c472433d867a0ce44f34789843a0dda35bc78920210386284882701c1182e32d86b720110bbe177860a911b024c145488384fa005c44185730c6615b457c4883966213a40e6827d002e15cc2b6862d0b3a21a20d4c3330352032a071c0e310811d8e55687088a9f153c3b148818a3a3f5a438c7510edd20f60c3807290630fa41c347c98f923932416c04300c60eb404548258a320f742bd47cd8a32435a3e5c9d311c11f26774822b1dc208b467892e51dce088c5a98ea88e8b08b43a247a98062143407787b28e8b08ac3a24567870e029a07dc5130acd03d607a80fa8f430f7c7da464b84fa192a0ddc6650e1a42540dd42a9991e0aa49208dde8f3f20f43cf8bc3178d1e7e1bb82eb14d91dce6d18e51088e395a33bc37f070213d463c467189fa13dc84a879e8433086413f4653905a0bd22f9c1fd04fe088c61a45f1904e09fa239c47303b5175695082f48ba7197c331833b05962ee226dd0a504d6199226bc60521550e0e1c18b5a885720c42f985f11d450e4e80b8436861b0e6c4f984be84ef0c345c041c58b36159a081cfc3219a428a049c825072501d62ca827e80e7234403a888104f201ca03ac96500e6079426b87a912da1e8439480750f9625c203ac42b218d01ce4b2896310e21ea44b684d70b761dcc4b8867711021e8424d80730f7225bc21584e080e71ea44b684d70b76258c3b98971093623ec039887103ce0504379869f0e7a414c236807107120ee2039c87104ee256c3d4896d09ae16ec3b989710cee220406981e7067e050426d87cd0f92191c32985d30baa15fc37986f70dde1a7c0e286cb0eb6096c04988ab03ce05048a39053020601cc03a8671214d21c63d4896d09ae16ec3b9897105ae22342ee808d12c91dce0f3848d0b9e0bac11c44d78ee622040f287a912da135c4b8896b0bc6258c13d87cb910625ba3b9c4d712e225ac3d488708cef48144b244d789ae1dcc26b896b0f5225b43d087cb05e6258c4ae8711063225e4511856d0ae620fc33b477385ae1ea44b6896b091605044b782f312c6460401044d792ca126c30743658c12167c2eb85d9026109de3d4896d04e2258c13b85e312d509de1b2896504e609c44b187a912da1f2c4b8849b12d20bc44af895d045e09d44b782770de61b847f6828109ae48a45f7860712c21dcc18c89828ee71dcc31e883f0a320a424c1c71112d5135e138897104ea258c4b7866b0f5225b44b482f112be25740f383470f42205c30884d70c3625824b4c96512e2126c1b287a912da25ac8c0813512cf122c6eb436592ca09c44b182d705d622341b2897091f71ea44b688ab891625aa3d4c7a912cd0e4e24a839316ae10423d4c7a912c91e863d0896490e321c44b647a192d6259c26887a111a2431c2708963092a178c4b647a18cbe1f2c4b887a1093616142c380190c0d1e864b78971240a22043d0841512d11e8641288d10b1225bc4b687a112e222ac440896b10e3178c43848ab83ca220a3d0c5890b2a1e82412c3931049220e333896b24362572438c27912c5209632f849511551e86902872904fd1e762a88a7c810b0214332453b98c230ba14bc2970532008c29d477fa14a) (ReplayFast.packedGroup 6 0x409236bcfd707e905860f381608cbb1964436445384f20bcc176865d08a6295482886d713151bee059832d2315114e828845312020bcc176865d11b61b5e196813509ba198a229c2ed05e61974229837720a21b5c4dd445388a62a2c17682f30cba414436b877688a71d2c37d84528eef1d2c4dc86fb12fd1d2e0f281df20a22222229c89f05da0bcc32e905112fe032c09a8453016608ac69246fb8ba204fc17682f30cba199c8f89051136a1b5e09a832d0246198e1aa835c8cbb286c4f588e9143a276c449813f0ba2199c0f291f11429192e0f189228ad3240416c89128a7f1d2c35f44dd8306114c4a08c2d1201114e091812515091146228845312e111de8878fb72069103685887470819109e1ef8bce8747115c4b84375a1f608721aec35d198608b46d2435d9bce36941ae8de10456088c6e78b531b750d769728da4868b105488c4343801e0e8a1a0c9fd13b2299c195897c855b353c73882511d490806007820085430a841568da085f3463c84e42e183060b940918bbf08250a2658e84151651095e0e78476849331c450a41d38856270472c41c58a521dda0dac1b5226a245c1708726836b294c4aa4151a10e0ed2042c00f04d60212007c35d041206d40e2823102a2003c21384d1130d07362f78970838b0544271800e836b08ac0a8800f038a43940078151071a07340e982491756095c60990e9179a06d47f18c99110d095e1248bab001e05441c68b7d1582303c2868b7d06ba32643d94249801e054444042378df6451a0ecc59b1845071611781c502a2003c587865d17ca18ea0e2cbab182e303c1ae81c516fa08dc609803103b108de0a892b1001d0716007835d005e012402181c50b322eac5be8c1712da303a0ecc59b12d90716007804300923f8c86f41b38ad224544a84151868a0d040e684e9001e0ec427381510a020d74104919b0461054600781cd09d2198c2cf83b102a20734273800f06ba08240ec90df046220c49224151839a13a41a283412335025e12b88851249003e1a18341001e414419a400f836605445e881c5012e003c4d480ef09ba303a0e2c1b317a207140a88bf302a208bc5be41c582a2303c0e2815101d6003c04b835d0a52437c2cc86bc838b05444d481c5068a0d0443941c585ae0d741048345068208c404488e682a306cc007835d06860d141a08bd1045a08ac3a290df01d607140a88b9f17122e1c5c185110a52092c1248b75170a258415082b905f22de4553890d020a0bac14486d70a7d054600781b3045a08ac3a290df01d607145e8835b06ba07dc01a805702a231346158c4722ee092c11b807904922ed43408c3d12c22f543364151801e06cc5e8822b0e8a437c075835d045a07145a98c57186e092c1248bc512c20542126c057006a14442948d9082a30d741a1834518ae054461b41c597a20d741a18345068207141268c57186e31342df90bf21ee44bc0a8cbe31886055415c8150849b210c1ae41c586ba0d0c1a2834117122e1c5c185bf217e44bc5c282b905f227920d9c1cd03a60d141a08857038a08b4115874521be03ac126887917122e1c2df8375217e02b487b81b3107a2de21bac341068a21e45c3864b001e09242cd837490f303ac1ae800f10871444670437586ba14a4288834506822e8c62783750b7e17ac3bb424d801e0d744218249049a2e8c1ba8035068f015c49b424d8a220d741a1834719c22dd45c490ed049a2e0a421c51106ba210c1288ce1171107160e28097182609445fa41c5812e071460948618a22249a0e2c343068e07142a2854904862fb20e2c00f0072215c28881c490af3284607800f06ba08b43a28b9f21be015c075923690870d745d18b53189d0dd61ae837518891b463148a2c8bdb11bc89445df8bbe39f20a9c05702a617b480a86d0906b117428a8a568cf300ec22e86789027011c42547ff976e3cd23c2c82f106a0f4c22c8f648cf319e48b247218a2224e235bc3dd070d148e80787470a46210a330d051134d177e719824d1cc5066e05d819b100e1eb2277c509019e153432044db91e63edc14d40e1850e1ada012c02501c112b60ec84da817b07cc05e40a584fa02921eac65f07a9129628684ee888719842ef438b871628221e6c4ad14b10c361a18b9c83d707ac42b430592c22a9214ac44f18810a46143878484a732541c741bf894a06fc34a4019803218ea11dc61911650806390824480df0e7c5e880a50aa608042bc903d04a618d431389d3047601bc0fa8ffb04e20c3211dc6051ada2592037c06f073e029413f8263093a15e45e88553040208ec434425783be07840f1887884a701bc2688579073e2f442a982010476094c3ff82571001094e1cf806f0af2154c10082531912127212bc2630aa6422452e4253814a1344863806f047609fc5e882630cc908ee26889a480df0e7c052849b00de189c317822880df1344863839f0af24144037823b0aa62f44121820104c606ea11dc3350c7d08665d3821912e2110c6c642198882116c696411d8882331a08ad27f022a36dc2218e94822b110422d8dac80df15e45e8806f07ba1d1c1da852d1026045413192d4822b15e45e8806f07ba0ed42968813014a0a441f280a90b66071c0ee84d1218e0e7c24a849b20a2121c2a98233040215840be8c9b123229d42d58319026a23e435c811d022a))) (q (q (ReplayFast.packedGroup 6 0x600086b08d4b0004357467b800219ea32bc0010d49194e00086568c3f18ac33245b180863e420b4c52902d110b621791410859017e02f90a0896b246441f82f487a70f4c41787850746382a1ebc59d0ae609f400b8551100620fc3178869122a18e413a85b1124a443c1eb925709690f5e2a8827d07ae004c00d870912ca106405383af09c116c640186390aa2187c2d889050822074409d8c8c8c3f09f400b85510ae618bc31c886925b62072309c27d002e24542cf45d98a4e38922ebc13104fa005c2e38774826309f400b813115d204c40d4c6010a9a181428b827d002e171c41088b282632ffc2ce81a902610d961788796835309d413e8225158a0d94199413184fa17644ae85d90bae04c43f182f104ea09f4800913f0b022a340a781a88bb309f42bb80ca8baf09f42ce905107da032c1f28ca9081d04c63a2827d078e175c2ec81310196184c30782311f9e126c8bc46138c06135213bc2770dd517f61d5905a8ad715445ee83e50d4d12a628b85710a5a142221cc83d0872406c23884a90cc9148e01c8ff68983037c0f584c089e717841e34485a16209fa1eed26f23aa10ba10dca4304362c8452343798fde13ca10dc3dd06f2086c44c81e9149a19a429183530de623dc2428a468a470f7452688f705d60de21eec3dd043609fa242ca43149a00641cf8487092a1c8c52443dda132291a1bcc27b147d086e139821a84d7166c252426589ba26d210dd06b148d04762918b62803304744d2906b20a2134410d857709ce071c00c83791642242c3c885fd0ad604ec5f584848033086c08e84d120b6004c2bb888107ea139c0e389a520d6005c84e908f1762161c2c2817d003217f210dc39f023a09ac10d8605093a269426b906b002e4264366896305ea033c33282650fcd09ae08e89a50436135c86c860520d6005c828909906f216cc1d581c70392072c1ee8135212a466c3298bbd0c46085c016915f0ab109a600b827f104e334a10dc21b04d209ac1bc85b3038e15ae08e905121320f74803833484d7047410d862b25ca26948358017213209ac1cf81bb04620996132827e84d726941c24269823a09a486c839e84d3086c1cf826925ca08c2134c11d0ad609ac134917b002602a469c905a8ad704743158a2d0c6a2694835905109a216ac56986d7090b0de42b583f48437086c972811d09a2438c270421b823a2694835801709a2426413f8265043616ac06786130c810f7608e89a520b62c842e542298c862ddc31d411da5ca0be44d2905109a2426408e85b309c2071c86b8495045210c454e863f0c7601bc18f4229a0a208a409a84d10229047617c9051045204d44d2906b002e134484c8fd71f260e1400880150daa186c31f863b0ae20f7403784e109ce133c0e381c903960c7c566811d0f2a197c3bb861f09091dde09a87768f2b24643cb46d5a0a2426419a882c85c716fc17188768a5f34941278d9e8923164c13f4229934a41ac00b905109a2426436a857107ba0fac2bb84e109ce071c0e481cb09222abc3ca8379164234e41d583b1045201bc317833501561f04297885c8f2b1b54835905107ba133c2bb90990f2a216453d8a0d15ca26ac49a8b27116e484c0918167016648d23cac4d109ce072c27089a520d6125c7c985a7002234aa248c4d10daa1384243857707d60f74828909920d6263c248849714f62b944d58935165224448fa4491826a0bd424882f513d24b941558a7a892327a4972849104fe3e043ca8d0a931f134436a84e70396071c27092e50aee414484c906b164212541d8919b045201bc317833504fe08c42c9826510151b56268898e8c3f09fc2c98f81060d14be48c86d50a5e45ec41382930c3d164e2c98b9a905b2694835801709a24264321855b12160cec13f84e70436072c3fc8b9b105a01ba17dcfdf05f605944e1411d9a3e25c408e8cca934b15e4268851d131f18ec30d864320a2426419a4777843203bc3bb498787622e2a40ac889136610544dc400f801e20520cdc00f033513be00784ee92c7003c4b147d1801e1f4211fc00f047d1d8e00787628353003c0d44981801e31a20ddc00f0375030e00780c28eff003c3bf4053801e014a4b2c00f1b89258600789f284ef003c13b4951801e28da184c00f061124e60078c96926f003c6ca4303801e0c0a492c00f1af52456007898e8f37003c3cd4247801e091a1cdc00f073510e600784388dab003c36a490d801e2cea0d2c00f03490f3600783cc90cf003c433437b801e0dea479c00f18fd11e6007847887ab003c1ea48eb801e3152473c00f14b1102600784089177003c60848b9801e46520f5c00f03d5069e00781a68ab3003c2ac42cb801e0b2a401c00f100521a600788689167003c5dd4631801e18c2450c00f156922160078a4e90f3003c5654829801e20a2439c00f13f5205e00788169003003c40047bd801e1ef23d6c00f0f59184e007861280d7003c035452d801e14b21e3c00f078d1c36007870c8a9b003c2a6486d801e28f2398c00f0e611c96007872490af003c9364843801e452a41ec00f25a916ae00785aa9063003c7ba481b801e40a23aec00f0eb91ece007881a8ccb003c33241db801e076a2c8c91116322b8455c8591126111ce0078472852b0a541b081551a2d0e8e22c83a28eef04d43d588b9110e447445d474b822e) (ReplayFast.packedGroup 6 0x109a133c3f3015509066d1824125ca3742120c2411982376c2888da304ce34a407782be84cf376c288826b1bba090466087570dfa3ea47c68da30a36099c02382b50ad60afc6e383451ba50afe1118ce11b710ad61208cc12112403412c8a511b7109ae133859b1bb5099e6ed8241190636e41118da2848308b46d142358c02187c2e385c9104d081e01c8035195907ae103824111b103261ef8049013e01b429a81ff22ce03240f5885301f2233413987e48317062c055420b9f820ea4298896882db05048e24161a5ca1d1208dc1a1017e02ec40387ac816308bc1a140af83be0ba48e640ab815e267446d8267015626dc2f189b4815f099c05589b711b625fc13c888903ca09ec4dc8667243626d2055c9a717963e84133899d228619a446d82eb06a61bcc34f82bf015646fc4c58161091e26d2055cfa11112024c4d980d5133a099c46d82eb0cd20afc07880ad04d6474c0e581c722860d4c37786cb0dee1c7c37c8339092a1f643ee8389056a09d44ba80730b061d6c0b5914f015e02c41048233046a0ef40558be101fe046c4c585d1027e082c329867b0cea128c0b642b5892a09ac8e981c91d8a071c4ce8fa12286099c33488db05d60d4c37786cb0de61b8404989b311121f6c15a42bf892a09ac8e981c91d8a071c4ce8fa12286099c33488db05d60d4c37786cb0de61b8404989b311121f6c03882b584ea0eec4ba80730b061d6c0b58209046608d44ca82b5211e146432e42b584ce0c5c140915d13163edc08d82930c4210ca135cfa104d5099e4dd8267134e1f6c14dc49b09c20de42b685730b3a0a6641f886c84cf26ec1339205134d09ae049881484cf26ec46d89b904d60bc44c5813f1112269c13389b5091626dc04984151365099e16b8267133a236c01087df136909ae4dd89a70936236c133899d0c9e1c6c4db898b05be236c4da81350fbe259a133c729134d098621890ad1f85091e13887468483049409488fe840f0494093897c8323159c118416984c6210c0118241117104ae566885e8207048c194835c80eb09e416b80250b5e16ec117807502d20bd47bd82c10456040c05680f901e61eb409588b9081242dc0b1817f1ee642ac3c5850b0a2e080c03991e911560d741a083bb02a20e24103824706ee277c4eb88e10cd212f41a981710321091e039827d144e0ca44df88e50cce1dec24a8a02840f36f4500420381d6177c49e820318fa448402b8e28840733845ac420196b238a2081c1690b5e3f640b4827302060bd4160909503e60802081c16904e608ac17a82c3045e09f416b8025050216ec5b1820320d64994828923b00e61994455861b0205080e0b490aa820726640814169804a16bc30082f102d101d601285af183a180403a81698536045c0118246825703e407983090f5901d61788c1c804b18dc01284e080a309cc2cb40258c6e411c31a812b004a01d431b862b0b5e0fdc028851f1f1600548e4851f1f16005428380130b5e06f4101822304561d14856827f0be644a44318d792162099c345855e80a318dc8288051218e0cd2028c6350256009431b83f720a20a0417f832f02d2081c18c85bb026a025c0288103045e2d020b4c169040f0cbc31a812b0c6e00941fb80750c5616bc10184a10b921a9c96f41698c6a04ac31b802520a201d42dd83f7065e0bfc18c82810e3a025c0818b41025a0afc1178b911a36203c1b1837102d209ac714410380e623a44ed89ff024612c415a40758c6a16bc14d8015040e040c14c8074820718dc82340758b5e01d43158203020606ec38684f50792003c30a41038b5e009431b829b0256007487c832f05fe040c361862b20a212942cc858b20be35242e48303025a203c5c88260894b16bc012863700ea43e419782ff02061b0c828820304fe209c2e48303102a137417a88f90a5e3772181c5bf00e627fc50c89db016e285203ad0f9065e18dc315820309ce0c0c0e580750c56187c386898108ea1042181c589079206ea14cc12b004a18dc1fb412b804a18dc2d782030a3a04ac14e82991542005401185cb1f2212941fa412b8256005411bc0191f2104ae2d7829b0a3a080c09588210c2504ae2d7832f0a3a080c2f886370b5e0a6c28e862b04064b7c3388918804b18ac82885af0d5e0cbc3da829b018a1a6413f8d7902561474012922e825741443da8b6d019618dc101812b007a0fba095d0510d5e1ed419785af0536031434c82ff04fe316c0658add015a18dc18c828107de027c09584e10b76121c11882d714f208dc2e186a1056a1eac0948415163908de49d89af02461a8415a412b877616bc14d81bd0c6e08c41da83030bda04ec8ab40c58b5e414435787b505362db4065832f05fe2b7405681bd0c6e18ac18c82030b7616642eb84ed0c3e15f42c588210b1214747b983ef013e00f45d880c502761894232812b076a17b41dd412b856e0a04414895b090e21642a1837714f623fc519889d14ce25f40958669024a08dc7f2884d10d637b22a1c5430d420ad4094812312691a8636e86db0d5a1a84379918b082624822a1c887136223644d5899b12e604ac0938fe5109a150c6f646af8b5e41443da829c894b18ac96f883b18090986252884d1c510906130824083d703cc0f5448584fa005c4104425884a121209cc2590272209a131c263243d1a9e413882104fd)) (q (ReplayFast.packedGroup 6 0x1152007c519001e126c1bf400f8a320dfc25f84a5002e1464845854f08fa47dc4c38387218e21d400744bf894a005c28c908b0a9e20940b7847d0fc247dc406845304d220040e58615057e139a252c4a508d212ce1a184b18c66411a252c08917150c3630d89190619128e1588db488d307c482344558d7e14fc2b442ad903e253c6fb84551eb1081e1038cd90062350206bc0d70cc906de28e85af090900de6a080371b4d069626e835c831315441eb857a826f050421091f908d100860a08020823f2c5c17b8b14811705948484081823e12ec0c4896a80bb01741d88043045a08bc00c8f910c1e1fec02f8d1306ed017e30787fb0f11017611790e500ba1f8c0218f9309ee13d49588b7e80bb439402183810fd2138c87280432562017410e837700be0ab433f85ef1cd9017e271821d13b1017609a804307020174269808080bb017c021808b00ba069402183810102337c09b4081850e02040db44938da63e3415c90f500163732239c35d1c9e0a8c72144679cda10e64518ea0884f1a94367825a881342c484c827e803f004400f801d244a1c2a1f6c22513590f263138664876f06e465b80aa875308bc1dc4383870603444f483458c720a1c31683450ae615b427943838c723fea1a2c6391ff607c431c8633068a2ea442c80d0868b18cc02042b38b3a17da0f8c2b310da0aa4860863903e20344319834506eb01044f44345893a179c55f42b38552034431c81f10c66216c42c42a9a40a1344068863903e212820f5c135048204660f58c0881a3134431980d10c1e414408c82a914b60fb44238b1a85530344860411980c20346828834506ea03441c38d3c81a318cc1a283750c720344159831681a30dd41a28d6301a20e0c31c86330552046424a83a8855335bc42d92dd087210c41208d5d055200ec41a437581a20e0c23e91370c3a18e431991371ee60dd45ff871915090ace6b78d611ac6359415985a30cf103468748345070611f431c863303da3fec58980d1152a3582068d137086603421a2c487070618e4319834525ba41441db81f1079207b43f543c9892a0d161e4849b06890f2605683830c7218cc82883a9076f046452d43a98706414484586390c6602940f8849d0112137c347891b20220ed45fd8387043a124c7274383a0a20ea431c86330aee0e0c13e8135048202ac0c38ef71dda11241244383875202b41c1856d0ae618e4143862d078e32242f0859d0c662bec2bb8599107a17a43b18bdf1e620ed4299822d114a10c413d8275097e362a1d4c27d20a20fb469e85010e890e0e2b685730c720a1c31683c719121674319857704fa43a41c1905107da296c6b78d611ac6359422290511ff627d45064383907a0dec23384ce86a704d44958240868b43a431c8ffb0c6607b496e84d1050e183c42d804115f6121c1bd8b131a2a164219cd1e9062f04d41204309826a0c22066c0cd10222282184d1e911de0902171c35d04820a8424942c38bba0b2c020407980f23efc67c40799e1e01e475882231cb101e616182e31e220c2418b807917fe3bec4269169082a1bf47c68fa914a2446412c90891da50c5e01a831680f3015c03c830905c63c44344870722d20c5e5ff8efa8613435416182e31e22015c3398d67006203bc04880790d0a1a243468707016a218477d804f06121bb47864309831228c412042c3841201c41188f0500ae19cc16183091ace00c407780790d121c1c43086b71df50c26023856a85873c142948f1118621ea43b28d670e0a0b0c8b48efa858719cc13582c30f410b8e1048071046214a461887650e0a45a49728efa8587396404492e507750ad66c486e917a509de33485fb0f061be42bf417996be059c0ca4175892e430a099c8f905ea0902087c985021b04d41ae40c78a5e36d204dc10f215d02662a48dae80d302ec40381a680a72a6453989090bc62a7a028c71320a2011482380ca808b026c82884df20da126c02480451f7613dc27a8a811f220e1c0b7805303621f5c450913704fa01a4028863080d301a415a405389ee3f840248b7b17ae102c02980c7013204cc63b405389ee3f845eb80f3026618f430d884b00a607c4249835d0db2393c8f4810d15fa2d92099c277043904367978f411e5634441fd859b021730641db409b8136132491180ca808b04cc086804502161eb204dd06d013601240b78c1b09f213ec0ba826b066644fc30e817882eb05d407980f9017611cc4978be70965026e024924701960334912916701e603e404d84b702f216d4239416f8756415c1d582c302de0b8c0838e9285c70eac03b42c3875611bc33b42b5868608c20b7c3ab020e41b41bf838100ee1c4c27a8011074e11bc6a28cdb1d2203bc2cd8b1904fa22d2030c30915620b8c18483b300c213a40fa822f218213840f783ed039216742cc8c6f045a005c18b856d0c420c0c316857315f621b44338c63056a14b45c9816f058604d46c588a4862f09d4171d0c105c613841cf83030c1e0afa184c061252e1382171c22f00c10b0e171838303690186860886f002e0ee41dd8ff1058613842ce83e710da14c413a856d0bee1ef41c380610f9d0b0e161801925050b0e8608ff104fe0c0c63782c2860718cc27042c3a18220947c0801717522be42c08bef0a5a154c58642bf8c6618e408c42b586f620f45c6426b8092) (ReplayFast.packedGroup 6 0x18bc29692dd0ede0e9c880801101e907c617e81f1106501ae13c88f8803b00740c0806a8807183c1bb43d58cc609020efca1b141e23b40ef8a29164242645178a070bc628920efc8ed03be286c8618495141d077e4f08073144a077c4f782db06720f5450382f5016e125c3108a2a83bf077c18c844d140e0bb47fd41df83be0f5684c8a1a83bf043c0a685e7144a01cc0ef8a07066a0b941a5861b016e1bdc3328a2b0e3e15f4263817f235a43341de83d5112a286c8898a2101aa100c1c491bf141d0f560f9906b10360f520cbc19701550aae1ab827e84ef09dc155428b8816140431c8b6884ef0a2c13b45018a021c0494145018832216c5d444fb9afe32f46cd8d6f18ba3552264c5bd163512fe02883b4895b105457b44938e660bd20d1c1a312bd120e11286de88ef149c2948ec288db1634677446b8f261efc096445f8b1a32c222dc0ef236511567558ef319e61ea477a444d86520c9c0394449a13208a2045c323011505b61528492810302b4040404587d20112050c48b02d902160508084806f2e4401b444383be192a1cbc019072d11062ac85088853017461f8ad0859307fc16443cf86761fe21cac28714710d963c3879a868b14443b4431d8b5624da186c31917b10bbe32c8442858f028c3e8429d850e156a14dc0631b2d06ce43b81b3082a1cb2145c2a50562368213bc9710f920a8c15542218442384c6fa843f1c0908867a38459163d08664688e5e841f16ac10a41a5a2021dbc0534197841e227a0cace070b363812098c1a5015500be49888e90262251c110892320a202ac8b686f70d5a00bc911894512821edc480402f91d208844918131128e4144055916d0dee1ab4379877d0e7a0cac3258219129219ac43d80b318ea223404989431282173c01785f504ee06540cb81c1089211aa13bc45b0882063c0e0846a84ab128403bc0ab026a01da110c13108a623a413c887b128e3fec18c832f04e2247447a864925c6251210cd051240a088448e861b015604c44a3887b0432051c11d863b0aae251425d892311d2059c3358194843302ac480813509ba08641ae832d11d108860a382210476251405592052596126c4808941015630b47f592cd026a25c448982a505de02dc49142218156240409a84dd06460d7410cc6372575069609a81a482ef06ac1ae413184f604c20b5c5db152621143f785c910421992098c92302d62524334827d10f607a4098893f0f22158447489310126414405584bf0d0d04c613e887b124607a40b5894902ee013416b812f0dde1b2c00780d507f219a42cc88e904ea414447a8131045602ac065825d0466203c05990c90f4a082e65186ba82ef09f443d80d507f2248c0b589490cd2166449888e904ea23d482880ab01660cac82a8f830de61bbc038873d0d960eec1da825d090e12541c490351286029c2e7906305ae106413b822b139a1aea0b5c9310f860a6a0a3c49b00c100be07588e912461664639859b126205ac055916d0de21b1c0bb8233028e252424d827f1732316c0178ab0828f1664075814682d703ac2cc89311aae25240a3c809128e166c474893101d631d404989430b9e17ac49188f5216216540738389072a051c10b8345064a4aac119816b09421ee20b5c17f0de61bc439e86c702d604f40bb81db03de02aa0bbc32b016609520b5c28b08d9051e2f5870f124607a409786f30e7a03ac48988f504ea24c463a90b1257e0e244a1888d20c504c643d88f502d624fa026c27b005e003c1c3814700a204c424a83ed009a128433f404d82ee003c0a38131005e09ec24a83ed09da01441c3820b095a1dfc76081ef0099082e2508b4082ef00bc13d90510156128403b413184ea051c3898191026200bc007838106fe0f3c24e801109ea088411d8714828f09ec098802f001e13b427481c909060a2c2508078809b01343984131801e09d4098910f00da05bc3c884770416188456641318322010c214411586c62d040aa80c6805f00bc24d860f208200bc39484d50e3602ac22a807789ba0902017c02f079e121c1b5849700ee18242e685dd022a12ec4988911162a2c4c235873b0e6a117c0938a76822b00bc24b8381002a0dfc27c9017079e041c9518115162500be1e7860e801f00bc0078599100a2bec017800f035200bc0079057152608ac09884c904fa167428c8bf10e12004c00a804311ce09d41b286f50dd6227c4ed8a8502ee03bc0a3402f8992003c82b8219058e09f413a85190e12004c37a8c1b17e20894115822f04f61664402859d0ada219c14e802f09fe0acc17a429d900a0c320a3cd4f1a4a11246a2402f805e00545d0829d02ee260c0a386eb14d2298418e8e7112da34fa163c00f0a3216742d585ca84330e1c007859d043216ac28c870900862f7c3138a2d04610866007827504f6132413e859d0a3215845f887091836087400880130086227c4ed8a69146a2a1437a823101a605dc0f480ef0d8a2984226821910da19646a482c7062113ce2ce83c70a6e153a269c49500c11326007827b0b32201482b84a50a32167448a8709008613240b7806089930e1c118919b077112fe05580b3049221ec45788c90bc62312252c5190c5e167413a89151a390fb64ff8a1d142e28542f188e8801f14641bf800f00c10d167f490b2801f261c25f800f01a20e1c1a2823107da)))) (q (q (q (ReplayFast.packedGroup 6 0x51c07181b900c610241538571076a021c04184d90c6a0a1c31390510c66018c0588509088216a42d785ad026a3e2c14890c709ce1acc17181c908520b440da8e4e81c718cc2709051015618d431386330b76018c058848723ee422c165870d0b9a038c58d8321093a110c57087ed178208e2071c06323ee1e74205800f050e06e41da8ac90106021c25b81b900c60df423e80d5160a134c86384e7097a0fb40e585f30319018e13e801700c6038c2bb859d0222145c00783b3076a089c27986590375044603180e30aee09f400b8573034a003c11384f30cb2021c04183b3047e167405884d301aa03440d6837b25b6044425b423f81c615dc13d814709410696071857700c6003c1da419187061382071c57700c609f482880cb14b6038c0c884c725b50646828827d0196296c07184cf001e09ec031905104fa032c52d80e30b322fe4147917907ae1dc40c889931ae506463b889931aee32d46b880350f7d038e071884100c6329c0c58d811b0a0fec588418b81620e0a071c0630b12038c571413b8a4e14a475e41118fe22104147813b00460f32083c1ad01a9029e1d7866508ea0922031c107016215dc0b781110b12018c0538b2d0781018e08885890ae6041c13e80170162018c1d7887915f6451411f849c8223041c2bb816f04fa005c0588111014e018c1d7913d15f60cdc442882907421e3413d862d0c4e11bc0c586b9036904460838573104645141e3410780c215dc0c8876f016204445c581070461044605881910b3a069427f853110da23cc08880d48323064415982ef045a02c485684af04ea09ec2bb827d016244f4270888322f201e429d85be85df02c447d42b384ea09f400b85350566443a0c8c0610322018c51d827d002e0bbc401419183220f4c2718275032202c41e7823087a709d40c880b1014e0f3e3b783cf193d06462bb83bb016206442bb827d002e12921e7d2d70b1211ec40143c184ea443a1d3c75120690a9e00c800e854311cc1508241054e390204ace811c760254713439b887630ca1c9c7ff06b90d3e5fb845111e10c9e570802f064e2c5406a871114ed0c9e57081f30b4a2c6c06a84e7005e12ec1068660860b04641ae42e785823052170c7df005d0b7e291875719650b6e3fb8e2885b3125461442bda18231b215ad2d71f0221c20cdc1ab008e07f47e2819b14bd0aa627885c0853f15742c74299853225ec46982df12ed0a6614c88d705b2235214cc2e505b62622141c09f078109b615a824084d310840df4265824a0902114d0c70c6e3fea088c393086e04441e941a7834e11e432141e79076187a0bcd09901a9043e8288a99021e254c0bc816505b62b1c2ee808d165105e682881df138a2a641968953021e099446780b301620bcc1788b0105c212ec11490f309c1043e0ef9051138a2a641968b6103ce2c0433482e702f2254c0b285f9021e02c411282f516ba08a401287e682f341444e28265119e12ec263817883cf077c82889c515320cb44a9813511ba079a132d06b01a9059609a88dd048104fe0b282e503c60ca409f8283057a0d3c32286470dce022a0d4c65b080a1a5c41440b184d218e413480b103520aa42ce827d002e1384136856d0ae618bc132426d84d202c42ce827d002e0e9a134d051016215dc13e81a90552296c11580cb04f60d0469f41e587ca032a0d4c299016215b4134826d0a3208942ce827d002e06a40f288b307560f3a14cc0b104f609f400b822504da167403083ab053e0bd2134c62f016214642b6826884db02c42bb905684d302c42ce827b04fa005c25a83c683472db4453411783460c12058c0b120d602c400c82a92132045c28b83030c0a135c136849c822f02c400c82a9022e02c4828857909a208bc2d981c7039601bc0bd826917320aa42d342698d72334c134833b0b720c7a0a8c529153502c60a88517064e414405885190552045c28d82a906820a62193c1510a320aa405883270f8e165430a432782a218e427090510162145c28c82a9022e200c3018135093a11d423884250d72169a058c1510a2e02c20a8c151096202c40a8431580c2126c5d44151a0a20df4845847d073608ac0a882a9064e045c13481d105320c544c943278c660c9a0a8c22f073611f482b806109362ea41d58150873711f41be8639208e0c9e86384e7039609a214cc0cb14b634fa08bc2ed213207d4115827b06aa09c423e839b022e414409a86eb14ed0996434849c8493018c4b241e58ae615b414c412f826a1eac12040d5950a09945a1812f142a2c4c13d802f15da0c9c06a8b451aae4aec055824907a903565898265168609ec576802f05ca285409788c301aa03bc0f2905101550796172832703ca0d2c37b86ad0de61a7c37d82e1090e0bae25d84e084cb04bc4618a151626105459c8093167e41440558249065a099457684bf05d62d1225fd2bb005e0f5625d82e085d702ac2fc802e84cb2c4c3948b45026a00bc13281e785d20f52097ca15162600bc0f38b4520a209e4576929305d604c40978076877312fc1dc41e7a40a2c4a097c089208e18dc1a140d583ce04bc37986f70d3e1a4c8c68b3f23a6024c0f78b39015603543bc44b3892e138220cd1fd0b3d00f601e9218874f15cc2b6883f10050bf63c390a0855310640dcc2fd0552411a0c5c1b903150bf604484b281eb) (ReplayFast.packedGroup 6 0x5fc8228025046a030e3a3831e817741444d78a7f012202c416b810f01762b9c19a80b71666131c11d904502fe009418f87470186411c45e40c3966e2b9c0878a7f0056124c59740bb86aa02460489051135d024653f8091065a077a048c10f14fe04a40c1810c80bb01f41184041808209940fe805d15ba011c07980f904f209cc802850309f22e0404880bb063e41ac0cf40bb834e02ec0a5409180ba011c020905101f201ae83580cc80bb07cc02e40698b361504286856480bb01f407e82790456036c7f7804104ca07f4972805d20a201ac19a861b00d227a41dd83b5121e06ec04840698a3e02441da89e8808309e4115822301862b7402080f303fa011c034807d066a095c3d6883704a9030e13280f70396088c97280c300b903de03e9244818701f492f90ad05a601ec2f2891b076a216205ac07d0169017603e822300ba3c0405acd6319ea3ab43d48efe812324cc304405d80fa312c06182df0dfe3e6402e8cfd03b2338a02ecc4b018603ac6708eb31aa2166c20e4035845601f4139822300ba06e405a80910a2200d406182510b3632cc6408d50818701f40758cff19c23ad2048c36b00fa03ac0488d211d8e3664670824b0caa3b7487b874706d2385c0c38266812301f4075851304a2354c6708cb8806b08ac03e822300ba06e405a8035012232bc1288ce6812308ac03e8273044601740dc80b5006a030c87b80911f8a03dc2368d2281ef14441b5807d04a2117c27d40c386d601f41b480c304a201fc01d8caa818701f46668cbb0496061c675874704cd00d60758035018609341a385eb056e01aa061c51106d603ac3ab86830e0605543ac80f721ee030c15785ef05521f1207bcdc104a2349a061c07d1d92094427d40b586d603ac12480b50a2203dc5a98683018605542f7835d21ee3aea07bc07d1a1e339465a80e1807201fa061c51116a61d5c75c8c670dfd017603e822304560dac92f827d017e092428880c310b2017403d8abd0b36322a02ec07d10b207f402e89e8818701f46798d6112de3aaa05fd051068102d603e8d6104461152052c07d1abe27a2048c04b00fa497c55982cc811322ac039408180fa07cc07e80db1fde497c93383b507760c1c27a84fd0a6a318a03fc59b109901f68359051011209e41a0832680bf0a1c02f9005008e43ec27b8273209601f408d864280fb1acc0f8915101c1017e92f81f105a5017613e82c3106e01ea02bc0bf00d100c607b81a2801f00c402f80550a1a003c734805d19ae2fa42cd80571c9e056c03e92e880af015402f8d3f00ba335c3d4805680bf017c00784e080bf003c87f83e9057a39c402a800f1cd2017466b835d00be054c02bc2251c41003e0078d3f00a20fac73783df0092017466b805500ae17f43f440578b36399c73287bb0215003e0078031854e39ba007c00f00aa02b402e8cd70ac21ea4710803106ba015c73383db1cd61b9403f405780aa017466b87a91c42166c0568be90ed639941d592d707f2106a018c05500ba335c3d48e210b3602b45f4800f00620f6c733876b1cca0eac04d82b48063015402e8cd70f5238842b080ad17d2003c1fa80571cca14d41d58407248a00c202bc0ad00aa017466b859b0a1a2fa402b403180aa166c2b088bd071a2152007c16f00ba003c0568cd717d2015473280311cde14347cf407f96c6020202bc031236501567368027a5ca088c0138f3f045a3434790822b00aa43ec6bb40559d6e015c77980ef12de4b9c27585150d021a247a08f8d0e0e43dc109836f06ba0ae42238ee304c23cca013c22d1e4208ac77982231a1a144c02a8eb700ae25bc0138d7702aa05da02ac2491cda015403f84e280ab39b402a8d77049201746868051005e3ce40ad823e80ff092473680551aee017468680eb07be0fa4796822b1de6088c0618eb706ba44b4340866f187201fc79340559cda092402e822b1de6343401880eb051e0d741278ed90446029475b82731e7e07dc02b912d0e8e1a043428f2d1f521a341af8547149602441e280b500aa19b41fe83ff02ce061409081a50435093e127802f04920174147835d04563bcc68680eb04463adc89686850d1a1d542ba8f3f07ce3cf2147cc270491093e124805d04563bcc2908d0d02aa41e41ae42498492093c686424984920996058846884933cfc7368f210a2603ac1118248849f08b4736424999c23ada11fc22b1de506d66e48d33049e385a0b4c2ff02d106b6031859e807b018c847402384fa018c011803d22f2337c2cf822d0aaa425c1208119200244f45a08a0a807b008c13d80630b3e219442c4023804606d413d806309da02342504023820206b403180830b3e0e7c2c28023072e09f400b806309a200f20dac1b5020206b413e801700c6020c2cf8585073e008c11f803d07ed08fe26881b480474004031827d00461ed426541b581aa04040d6827b00c609f413a808702c213b42cf808d0b0e16140da849507da08fc8ad81ef151a0f743b9806304fa31b463d423f81aa00bc031827d019602ac5a0812515463b0412041b581aa00bc26a85c501560e2c13241ad80320132080c0630f21015602a81010cd906a60d480a6834b0cfc2134111842e318a071c1110606038c2b88635050e189c31980630162411c95486c9093a21a42738139039216b45d9418d826a04641a0835c8223)) (q (ReplayFast.packedGroup 6 0x6f600682828377003418a41b9801a2b22097c00d025d06ce00681b28363003414541ab802e083a0d3c00d05f9068e00682aa81af005c06b416b802e05aa0d0c00d04d5065e0068196833f00344a5419b801a0afa0c7c00d1af9063600b8378830f005c2544185801a31d204bc00d012d05fe00b84ee82ef005c3114175801a18520b9c01712c5059600681aa82b3005c0dd4155801a169a0a9c01718a505460068cde829b0034575414b801a26f2090c00d0f69046e0068332822f00344fb410b802e2462084c01710d1041600b8aae81e700343d540eb801a104a074c0170e55037e00b821481bb005c41f40db801a4b2a06cc00d2555033e006887e819b005c41540cb801a06c2064c00d22f1030600b87b2817b005c06740b5801a032a052c00d01d10246006827e810b003443e4081801a226a016c017005901f6006888e80f7005c2844075801a225a036c00d116901ae00688ca80cb0034445405f801a22a202ec00d1161015e00688ac809300344604045801a232201ac00d113d009e00688ae803f0034449401d801a231a00bc017001b4144835807d001a1a3c8238027068609e403a86371a321acc098400da446411c83590c103e6009c03e8051068618a401a852d001a007c183801b0039007e13980df10320112006d04700fa009c1a1862920d6430402880350a5a18dc03a922303e60c44189809d03f6074400f800d060d00d603e83b500690116013807d068643048238637244641ac89b89e3044a0144058822b139a09e483f8605006a12541f68027016201f41014035804e09f401a80908083125449c4035a44641ac8608487004e09e416b8661005e2b8406a8b170cd648745054027808a01242718045004e01047fd82230092015c8358469141600d405a8f0080af011403e802700823fec111925f0092216403d89e8804f0114020807d01d6015c02e802701363bac28882230b6e45fa02ec045009201047fd81f320a2011c4c985b30c36204c85a4057809201140208ffb10b22b741ba404980fa015c92280d901b6499402481b9240a01140208ffb18d60eec0408495060e13f426580dd07da1c3c2a54057808a088c828906b008a2b740248359092a011c0208ffb03e601f4066805f02610126972804580ba09cc032804500d6015c064804900da0eac860406d81e601b40f992d710e21cbc41c8ffc80af0174032807d03e609cc0798045221e01b413c81ff00ae4b5c56b887110b21cbc2608819029a22e46c787ad018211a45058c510602488c0c04057a0d609e402e8ab103fe0194022806d04e6443c0798109103212540dc83ed0942314402b8076808b411c03590c100ca09e403e8045076a2164082406b80ca07cc139805d0b4a139c04286590bba35244398011034201aa042c065017a07cc273920504f209cc02e8609010a029436881eb034220c2042c1ff0236021416285af0f5a06f40c6408582360a140e7830d21de042a032d06b00ba01f4922806504f209cc2348117240a430456285ff010a0c9c505831916c5045e13c84a1021b414403b4109a06a4b5c1cc8306820b41440f540fb85c2035207cc49507d900fe03e803f06c9031628b882b0791026e66b822b01f2340c02a80c50136335c1118ce519a2213487b8c8481e3003c05d40c599ae01542cd8d0f12f2026c67680550b36343c0588cf319ae088c67282b90a5203141ae82a3020a16641438d030a2232140ac8a9b19a20dc468485eb0c4e1bf47c686d3167a0a340848d050b42341c2f6846f0c6612a42e9909f0639031604d8cd700aa166c68780b1044643dc668409b99ae0314025809b00aa166c8498d0e8137335c062805504463394294809b1a061af40cd8cb48137026c062c05501e2343c07c8d03190a335c03f80c481f34b9466b40f1854e340c642805501e20a9c6818cd702a20312078c05519ae02c4679851b0bd617bc8558d10818b088c67240bf981a018c13a9001213202fc485403387de31641fb400f82c209d4828800f01e209f407c80c50692216418c8397162602ac52d80330dee1ab4379869f03c604640c781c116361aa401740f184fa03141a4800f00c6032c05fc4190b660be40e38025063d003e06280bf01f203141a4885900c6166402a800f01e231441178225127a0804105850d1cdd03c607d91fd035900ce1a6834b03d222fa007c0fb015a03e4062834910b209f44488a1113a219a406980f11c9e018c02a8117044a0d740198e6f001e388403f8e6281f703e4062834910b203ec72780bf869202fa07dd05100c604345b180c5069216641a08e311cde003c2a4822f040e03ec731410d818a0d240868341029603141a4834101f22164727410d821a04820a5c0550b32003c1178225040e398c4268e20821b018c07c80c5069221640a5867f0219052e0b98063211e0c4c27680c5069203e40f7808512c20bd2090c06304c6167a086d0011415031613d827d04ea018c8288ae1072e0be448585b3018a10640e3831e821704d418240f981f209f482880cb14b6058409a81191a4903f603184ec81f30e5c2eb82f881ef058411840bb81762b9c828893b012229fc17281648177426458c40918176024418c810f06aa2b9c07b893b14fe1c445978175163103de4d7809101760d5457380b105ae043c4278a7f066a02dc59984c70476) (ReplayFast.packedGroup 6 0xbcc17888330c0e466c0088001016200342688642801b004400080b11066181c82881350c7a186c1798581001a2a740f4401180022cac3f18147031618fa006c0010066006428c838102de18f43218bd700261d240ff840b02e9000602a86050452000427085c9002a02f4000817b002200c400686050936125c0198a9d04da08c410f89e8802b03142e385c900aa0054386403380320dfa00ac139012100462e48f8b006200040068015009e012c02380330c6a00442ed85ff0c0244a414a83f7005d0046008822b0c1900460198635008e013c00083f70066079c30f862b002600042e392330022125c4e44011a0a2000401981e70026187c91986050022171c2e48139014a009400a80c50846088c04881a3059e0cbc0c081db092e053a019c0470096013c00a85c70b9200cc2ff8057079203340014057800217242e38013002a013c0258047006617fc0bf85250062003482885eb0c821864219822100ae0edc45d87c50156307c23f40578002013c02383f680670004006905103221904532844f00b20fdc055403180ae06b42e480550bfe015c060870d0c0a00c4113860a8063015402b870d0c3217fc1e490d9000200c401981748063015482880570e1a18642e485ff01820f2486c8001073a032445d803107ed015e02a86050bfe02348288135000217242e380cd00062ee402a90d90bfe08b4064811921521dfc1fb80c7141501562708001800218dc82884d10261000626885c90b8e000406684c72536015c006805d024e015482881350c6617ac02f86051c1e38346ff854700d1017e2e385c90002121426880cd0cbe02340ba405d8b8e17240008485019a13440c2405780ae134401a40578b8e172400080cd09a22a0c2e485c700021344242841515150156268802f0c6e2dbc268905101560034245805700aa0cac26889da80af131c268848700b90156243800d00aa015c19484d1098e00bc245805d8002197c31b85c720a22664577812b0902136c6ac4057a0a213440554055890e000432f82f30c1900063148637102e3fec31486650bb618dc02a85c901ba4b7c2e3874b0aba0dcc531817b00021c3440b8633001a4144268805705321e6402e832b0f95017647e8a711256122c92c4057816a0ce41b083870cfd015682886b28003414422685c90c52199406e85db102e4b7c31b800d0b8e4144359874b0466157411e837300020cb414c8352800301cc4e7833d00fa02244f38a03140a034c0a18167000206943a6849e801b0154006870d09c2134406a400d82f2171c2e480cd090a043c02e817920a2003425d80970b92171c066800300aa1904012831902721214087821b0cbe022c33583510dde1b2c079806500d6021412e8aa905ca0824119812f0c0a13940e381c925920b5402b813f00bd03ce2e485c7019a121406a8b21051100360bc85c70b92121408780cd001a0176256805c801b052c00685c70b9204e4242810f0436033482881e320461bdc37786ad0d9605dc0358aa9046604d4079835d032640c401281632592015a0bbc14b0b8e1724242810f0cd60334045841502ee06640cf41778166287a0a5c5c70b921214066905102950036045817920a20034226899e801b022c194832d001903162e385c9090a06b2045c0d5164229ea02ac62900aa4aec53d405580aa1b8c377861b0c5605e4828803d012e0314087820b204101562e480bd0c2e186430d862b0c5218440bc9051026a0314105835d041e022c17d82810546085429280550c0a13940e4821f02ed08564c6891680ab015409a86590bd60a84046822d09c6026c3e28eea818b04d4062420f923e048c4cb420b86360ca44cb408b8116426c4e14017802e000a0ffc06310a9066e031819a83db02c442d41d980c619020c6c0631a69061e031863a82ab018c1be40d18162034209bc5190f9a01841c2410b891604da082c0630729037e13d8452819f018c424406f80c60632029c0c708ba10d2006c1791401000e0c880630162000c0ec9051135a126c24a837700a601bc20a890314d62a442f18a8e8007018c0589051135a037c00181750376033c31c83350a36321c00684e706fa071c3c740cf8006037c03180cf0c7206ec0ba40cfa0a204d406f80b104ee003606f8003001a018c05889ad054e06440ba849508621284083406f819e04ba006c063028e05d2001c0df01624144153806309a204d4006800304ee4b740a384310d720552006c5b30392071c2bc80b109a2037c4d69051054e018c87d909318060044009801500de1ad40f689f1066a0c7c7e1810503fd000e2d981cb01be02c44d684d120a215c42bc82a700c609dc10e810b0346003400191ef11f21ae4120819f0246052a06fc0b120a218d4313813501be0a842d7818681bf43ec31984e70396071c3138517016226b41538063045a088c84980910026317c3fa83f100de16b42c980de821715c431782ff052e098c08541878406061c100420780c601ba101c51701c5080628b819100c605cc16541ff816215348c182c905a507f6031847c832302c4030819080070cd4149861b0af215c4082800300f507ee0558a1d016601120f9cf81012107c605f8396839b073412041e981aa264c1c940c592561fcc1ae4017802e03120f3c01703cd0036006849083cb00340f241d9801a29e2088c0170221))) (q (q (ReplayFast.packedGroup 6 0x2cf423282b703ea0b1a002c22f075e0ec473d8e811cba02fc6a580c1124e1bf4383866f1f1a1a441138e2701661db41c78b3d04e2119420a83a5056e1d1c04780ff000a2f844c18357058d023e1d783b11cf6030405f8d4b045e39747408227011e389a060cd1b040612e2047c05b03ee249c3fe86fd011e02cc1238e3a817f08bc72e83af076239ec0418011044e02745f090a9030602541f283e3139a3a7405d836d0e061d4c26140959c4e3a041d28e8704a61f5404a82b904b21034724818f0226255a04ec09f013a2dca05dc459087e36cc0748e90817338946008d36816719bc7c6805b0a560e3c10983f9056e126c03a40af9c4a38a47e38e26814b308473e40a188ee1f4c6d8409b827614f2008c22f0936043400889ad0941004606a810d093606e41d783b1094207d48638ffb207e31ac31b830b002210340b48277007a2c9401a40938a2e000c2ca81588123000c116822300ba024462d40638a6a0aec03140918162097c103818c811b134407d408b824619ac2254021824e0b94245802081130ddc0188cc504710216543810b1511020682884d1098e12ec06a8b170156059c0178125001e037c114407d845a2d8a027c0ab01aa04a453b400f801e013a016c00f00590106007804080f7003c0dd4079801e043a03ac00f036501ce00781b080df003c0d1406d801e077a035c00f171d01a6007817480cf003c5844065801e1cb2031c00f01b1017e0078b0a80bb003c0484059801e256202bc00f134501560078b6680a3003c496404d801e2c1a024c00f1395011e0078b4e807b003c545402381521eba00fc1470335006e2068bea8027128c752400f84f605842cc80f1035a00f407e827503e2003c82880130612006c0c381d909ce00940e485d480370404828807301fa1d7425d84c707a2012482880fd0eba06b405f803d00c60c6435981ff22e206dc5aa844d004d004e00091c0801f011c0f880fd0eba06b401e800f030e0764012801b003e2a8c0098f91094201dc112822f09320bd200fd257063d006e546800fa0a207c408080fd0eba06b405f803d00c609d40078319132207fc0ce9171036e099c1958026801f07c4098801b0046006c31b81f1020202fc0318275001e03dc09a801f156e0e9c02683b48037018c00786370a1e07c407e875d035a02fc2cc8225045e0bd415b801b15462adc76081491ede01440cb856308b64682028ccad0d7634da00dc0630b32006a024c6c1004d007e5a0843515fa031a00dc2db0d760d8a007c1f1001e015c00d801f045e046c0318054803f007c02b81d7001d007e028801b8036003c00f827b09aa355c07c401f80ae08ac031805904ea119c00d80fd003e0cc43ae8242803f1d748eb401b80ae08bc115801b003e352c0778cdc803709ec0558443004e015c117822b01fa018c13a800f02020b5c4078467087208cc3a3834b0dde1b2c02480b31972361c076802f035a1dfc2be801b04b629141fd8d8305b23a5c270903f02ad012603a8aa90091014605a805109a901660318161101d015e011800f009a018c1dd83b502c20a6c16c405585b20ee2029c0391a79010e7e78017a00242a2004c0091ca208b400b4009802e08b400b80550012010c11b842b00f1002600b80530012395472e8c650ebe3e3409b821901e20eb472980570a9238bc2a280a9048a1b9412c867d1c3d015e72e813720de06841138b411c3e1d9c3a34009826e151c10c8e5d0a1a015c1de89071ca6149c03385390e2e1d7c1e1866f00121d3a02bc3ad01e1015600c871280a7005c09b8e5e802f335400b92e519e9005e0298cff01a2005c6808cfb08ae414402a8cb30e861c0c3a9873f062d01560298cff20a2018c00181e5218e07ca00bc05500a633fc28b819102e6034467d8017087e16b467b405580aa33ec02980d119fd01560298cff00aa43ec66a405580a633fc28b8055040e055202ac05319fe33f42888cb322de1c1c348803919d202e431a809a80a70dac029822319a9014e6718cfd19ea08c4029816516a201fa029cce319fa32cc0708cf4809f009c05580bb00da2a54025c66b16d500ce2648a76804f4144055803315de009c57a802f091a050402587410d4602bc018404b804e2bd40198aef005e173c34a841f009605f457880a101a9012e06a81c700662bbc017802715ea173c05083bf15e1009e0138ae1008e0242013cae104ea2bcc4ff849b028e00cc577802709aa00bc05580b501660354245894d1b2500ce570802f01aa00cc57a804b092a3edc20f804f01560494247805500a61aac39b84610b7a00c2029c05300ab1254175405380662bd406a848f009e02ac092804b092a3edc0298031026a465c70584c70255014e0558443159e2664817404b8096013e0f791d315c1012e570849501aa00bc0258af50e1e123c17a80788097051c05580310252126c09a802f00662bbc2458e0f008e2bcc2cd8e0c808f126c0374033893605ac049814c806302040188a73082a4144536897b14d6299c040809314de29a48898a71084212f401983770912059c0f085cf11fa449c0a080a1037e1d0432886a30cae03b40ae403394d22c84533402d81ca1654073821721663e0420b80d9053e02a40a2802d17c200cc102825e806701ec1498152806307c453440158002183a008c0530259003600080110162) (ReplayFast.packedGroup 6 0x136405e864101260172004c3f707e2000c2bc80e3080a06aa002d05100123fc431084e109d212ec0e3800b000a000428e86370b9616bc68c8012800b002c0049051026a138425d86211fe2001400b80ab004e0354046802f0022003c0068a230025004601a801d05ca02da007c387001e0c6425d8cbf01de056c8ed817101d5003e66480cb01de34ba005c00b0012414409a8005002e035415683bb00d60d3a005c00920a213847f880050c6e04c41dd8a948013414405a800909be077482880ab002e03540058001257612cc31d823b0c362b5408f8a768017002482881350156137406a81f5004e00bc26f81c9038e07742438005002e1284120800f001605f483b823b083e00942dd85d50b9a11c44ea82391691002e0fa80270802002a007c0b7097a00d469880ef1995002e00e8b47169a00ac5444009802a139c26384bb090e005c828808d0012125424d800f002212840054011a0a204d44b880ab01b603542ab801b0632045c008807704e2007c01e8a89006a29843248a34803f16f41528b4d1fd62b6a00dc0111ff5003e004849b092a414405580db09ce023401781cf027a131c25d80d5090e00142dd86370262006c7fd82d702be1a6c34e87390e6a118c1b583b507120214191801f0386003c8dc8ad8803f0754173401b826a073c2508013026609041608d18802b139c26384bb01aa4144055802f011a04d40048495093600542dd86370036009c0818a8906ee47ec543401b802a139c31b80df1ff50056004849b092a414409a84e7011a00bc26384bb01aa121c0028017002201dc250855704e20c2c3928115036a10b41c381cd03f62142008d051026a25c401780d501560b5c005855706aa18f40988611001e16f45448a8702ce09a2007c37706462b6a005c02f01aa414405580270026288c18c820d234e19ac0234009a0a204d405580db09ce023401784c70976035400b8009092e02ac0788a7716362c5c33382e90b7a059c3268241001e0bb455c400981aa02ac0788a77162e2c54004802105ee215c566802715aa07440e1400981aa03c40278b17162a10840ca4005802200148288135001216c41d683a90015002600880051fe2075c002801509420022008c011044e18847f88069064a0172008c22d0022020426390510e26069c1178151011a03544b8803325ba10bc61d4011845e139c0e590c70192414400b801b0476400c88288bb0021006e0008254802f005c00d8191016226b4001822700ba0c9462d8f81216218642ae81a8802f02c44d6801709ce000c26992bb040207f403d862f00de00b4858859511d5006e058801709ce072c001801b0002003407a81ed0821006e05889ad002e0a9c0c880030122006c28b805d046242c410b87a711f2041a00dc003002e139c00d80cf0209006e0c48f8100dd005e00f818a8027035401780ab024a009c4cc820d008e011456f804a8023103c034400b875a08b4002800900c2002c13b8013005200442cd807908620e6a008cdb305623a8a005c22d000a074c201400980e200240bd82410076001411680611cbe089c70f807f1cb9001e84a87a2800b08b4041822f00220ebc1d8800500da089c02080071cf63a0472e8e270a56016c005809d17c242a404a83e31d3a02ec03c400b9cf627346a583f3101e249c01c8746800f0104002806d044e020c043822f00220ebc1d8800b000e0fcc1fb8079002e00dc2358747081a02a480784a70aaa09c42558be1028a1dcc3868064802f40fc5b180230239001e0208005044e00441d783b1002e486483f8006802f027c00b400b80820014113808700220ebc1d8800b007e010c00383e30036014c05083a3068a1c842ec40539cfa39cc04c8e32800f27340038e730136388c2828e74800f001c47186ff00763e6442680ae800f36d46ce8da91b56001c03f404387620ebc0088087000a089c020800b007e010c26292188087027c8ad90a8807f01b401b846b081a2c8a005c06d00f2002c09a803f20fe436c509403f87e60fdc03e84cd0035002e4e6800b2176308c1fb875f0eca06bc3378f8d0e0a010c1c7867d07f20964037803e80873a0c73985231a8501060028227010608bc1d783b100f2080c03d8c0b0016010c611852900821d7c7298e731d0a05b435e845d1c8e350c3b08da8808739ec751845d08ae11146d98e9d1d223124074404187620ebc0088005044e01e4101807b0016016c60591330ebe19bc7c6838f04220fe412c805d00de431c800803f098a010461d400b9c46389c8b590bb017100160028011075e0ec42cd800b0086273490c83f3014a3a0c744907f044e36d4714856f11c5010e00583af040601cc001400b800a08bc00883af00e2089c00580090432387c5618e5301820f9405f805b00a601741b8803984b23292005c0050b36023c0058d4d013e010a005c3af000a166c0478e83044e38a402d83b1002201d41ad800b0072218437e80b303f209c43a38e3c811f00441d780bf00ba42c40014075814a39cc71180bf01661d7c10187b11cfd002e11380050b3608bc00883af0762002c07f8be10796028c054808f00ba0964137865f018a02940a383e109ce494403a40c590c21bf437f8f8d1f3208447128e2921c217bc1018e2a811f166c05f80a51c52023c74140bf87c2431a047c52710c21bf43378f8d0722)) (q (ReplayFast.packedGroup 4 0x1e43cf8ae5135629ec0458934800f001482881350032134400183f707de027c2d981cb073e001c88282dd1b961ae44868410800f00141cf8001092a13442599051001242640128007090607aa003c2d716690006002801909a2000c1fb80ad07de027c00483190b66071c1cf848720a2426404b8449066a06f409090a90b7600043158025139a44a424e830f018627c40038a970cca25442e682b70dca097c16b800d001601e4007892b0e4e2c0c9478afe801f01e411c89550116271a006c377047200c2005c00d026a025c005892b0252049c11c88de801b025c006823900a2013402b805f13a90036033805500b22754024400b8442025c0ca8367001608e40e2859b1b81002e04b8929087a199c7c791f1172a1e040e092631341000e00480050b660e7c84c9051000618bc00580d70b2a01ba005c3350c5e15e42b88003016207240e3806f022242c42ca852d0212029c103880a801300142d981cb09a2426400486430676000c14e80630821002600680050b66071c1cf84d10032425426c80090016186c84190110126412a005c0050032134400684d900120e7c8289099026a16cc0e581c9012e002c2bc851f07de41dc3208bb9210a027c1ec8411121a003c0908bae801f16ec2ea848705a20a8447c808904da125453d400b801a) (ReplayFast.packedGroup 0 0x1400c84d100060fdc056800906320e7c243909920a200042598495000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26871 : (runProg 6 (evenMask 217) (s26871,get4 s26871 0) p26871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h76 h84 h86 h88 h90 h104 h106 h112 h116 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4326,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5366 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1984 40),(R Z6203 u18 18),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3101,Z7158,Z3101,Z3101⟩⟩,⟨⟨(R u84 Z173 84),(R Z4752 u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1235,(R (R Z5549 u36 36) u90 90),Z1235,Z1235⟩,⟨(R Z2238 u111 111),Z6611,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,(R (R Z7262 u18 18) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4970 u38 38) u76 76) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1479,(R Z5735 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2533 113),Z6828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3635,Z7650,Z3635,Z3635⟩⟩,⟨⟨Z669,(R (R Z5108 u90 90) u106 106),Z669,Z669⟩,⟨(R Z1760 u106 106),Z5966,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u63 Z2815 63),Z7005,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4436 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5394 u86 86),Z969,Z969⟩,⟨Z2084,Z6255,Z2084,Z2084⟩,⟨(R u127 Z3164 127),(R Z7177 u18 18),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4819 u90 90) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1289,(R Z5575 u90 90),Z1289,Z1289⟩,⟨Z2300,(R Z6702 u116 116),Z2300,Z2300⟩,⟨Z3437,(R (R Z7290 u18 18) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z466,(R (R Z5002 u36 36) u76 76),Z466,Z466⟩,⟨Z1505,(R Z5763 u36 36),Z1505,Z1505⟩,⟨(R u113 Z2577 113),(R Z6881 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3689,(R Z7694 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z706,Z5142,Z706,Z706⟩,⟨Z1812,(R Z6019 u116 116),Z1812,Z1812⟩,⟨Z2912,(R Z7040 u18 18),Z2912,Z2912⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4553 u36 36) u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u86 86),(R (R Z5464 u36 36) u38 38),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2142,Z6410,Z2142,Z2142⟩,⟨(R (R u126 Z3227 126) u128 128),(R Z7215 u18 18),(R (R u126 Z3227 126) u128 128),(R (R u126 Z3227 126) u128 128)⟩⟩,⟨⟨Z286,(R Z4868 u38 38),Z286,Z286⟩,⟨Z1370,(R Z5619 u38 38),Z1370,Z1370⟩,⟨(R (R Z2370 u38 38) u48 48),Z6736,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3505,Z7361,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5797 u38 38) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6907 u18 18),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3724,(R Z7731 u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z731 15),Z5167,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6083,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2987 u62 62),Z7066,(R Z2987 u62 62),(R Z2987 u62 62)⟩,(R (R Z4084 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4614 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R (R Z5523 u38 38) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2159,Z6547,Z2159,Z2159⟩,⟨(R u127 Z3259 127),(R Z7237 u18 18),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1401,(R (R Z5708 u36 36) u38 38),Z1401,Z1401⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R Z6763 u18 18),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨Z3575,Z7577,Z3575,Z3575⟩⟩,⟨⟨Z590,(R Z5076 u86 86),Z590,Z590⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5850 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,Z6971,Z2753,Z2753⟩,⟨Z3794,Z7839,Z3794,Z3794⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5337 u86 86) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1958,Z6155,Z1958,Z1958⟩,⟨(R u127 Z3057 127),Z7118,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4346,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5371 u86 86),Z917,Z917⟩,⟨Z2019,(R Z6215 u18 18),Z2019,Z2019⟩,⟨(R (R Z3119 u116 116) u128 128),Z7162,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4759 u38 38),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1256,(R (R Z5554 u38 38) u90 90),Z1256,Z1256⟩,⟨Z2245,Z6623,Z2245,Z2245⟩,⟨Z3359,(R Z7270 u18 18),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4976 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z5741,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6834,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3642,Z7674,Z3642,Z3642⟩⟩,⟨⟨Z689,Z5116,Z689,Z689⟩,⟨Z1765,Z5986,Z1765,Z1765⟩,⟨(R u127 Z2840 127),Z7022,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4480 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R Z5405 u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2109,Z6291,Z2109,Z2109⟩,⟨(R u126 Z3209 126),(R Z7186 u18 18),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4831 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1295,(R Z5591 u106 106),Z1295,Z1295⟩,⟨Z2327,Z6711,Z2327,Z2327⟩,⟨Z3452,Z7331,Z3452,Z3452⟩⟩,⟨⟨Z478,(R Z5006 u76 76),Z478,Z478⟩,⟨Z1512,(R (R Z5771 u36 36) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2598 49),Z6889,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3694,Z7703,Z3694,Z3694⟩⟩,⟨⟨Z712,(R Z5149 u36 36),Z712,Z712⟩,⟨Z1817,Z6031,Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z7044 u18 18),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4564 u36 36) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5488 u106 106),Z1075,Z1075⟩,⟨Z2146,Z6454,Z2146,Z2146⟩,⟨(R u63 Z3234 63),(R (R Z7224 u18 18) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4874 u38 38),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1383,(R Z5636 u106 106),Z1383,Z1383⟩,⟨(R u112 Z2378 112),Z6743,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,Z7397,Z3531,Z3531⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5027 u38 38) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z5805 u38 38),Z1606,Z1606⟩,⟨(R u49 Z2707 49),(R Z6913 u18 18),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3729,Z7758,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,Z6095,Z1899,Z1899⟩,⟨(R u126 Z3002 126),(R Z7079 u116 116),(R u126 Z3002 126),(R u126 Z3002 126)⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1168,(R (R Z5533 u38 38) u90 90),Z1168,Z1168⟩,⟨Z2211,(R Z6559 u116 116),Z2211,Z2211⟩,⟨(R u63 Z3271 63),(R Z7243 u18 18),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z349,(R (R (R Z4943 u38 38) u76 76) u86 86),Z349,Z349⟩,⟨Z1410,(R Z5715 u36 36),Z1410,Z1410⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6781,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3594,(R Z7631 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z632 15),(R Z5080 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5866,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2777 u38 38) u62 62),Z6978,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,⟨Z3810,Z7848,Z3810,Z3810⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5342 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1968,Z6167,Z1968,Z1968⟩,⟨Z3068,Z7126,Z3068,Z3068⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4374 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R Z5380 u36 36) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6223 u18 18) u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3124,Z7166,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4789 u36 36) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z5560 u90 90),Z1273,Z1273⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6663 u116 116),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3380,(R (R Z7280 u18 18) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4981 u36 36) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,(R (R Z5753 u36 36) u38 38),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6838,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3649,Z7680,Z3649,Z3649⟩⟩,⟨⟨Z693,Z5127,Z693,Z693⟩,⟨(R Z1789 u36 36),Z5995,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7028 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4518 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5419 u90 90),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2133 u106 106),Z6318,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z3213 126),(R Z7191 u18 18),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z259,(R Z4852 u106 106),Z259,Z259⟩,⟨Z1304,Z5600,Z1304,Z1304⟩,⟨(R Z2342 u111 111),Z6718,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3462,Z7338,Z3462,Z3462⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5012 u36 36) u38 38) u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R Z5777 u36 36),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2634 113),Z6897,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3701,Z7719,Z3701,Z3701⟩⟩,⟨⟨Z717,(R Z5155 u36 36),Z717,Z717⟩,⟨Z1859,Z6039,Z1859,Z1859⟩,⟨(R u113 Z2952 113),(R Z7049 u18 18),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4038⟩⟩,⟨⟨⟨Z87,(R Z4590 u38 38),Z87,Z87⟩,⟨Z1096,(R Z5510 u90 90),Z1096,Z1096⟩,⟨Z2150,Z6491,Z2150,Z2150⟩,⟨(R u63 Z3240 63),(R Z7228 u18 18),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z300,(R (R Z4905 u76 76) u86 86),Z300,Z300⟩,⟨Z1390,(R Z5656 u106 106),Z1390,Z1390⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6749 u18 18),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3542,Z7424,Z3542,Z3542⟩⟩,⟨⟨Z568,(R Z5034 u76 76),Z568,Z568⟩,⟨(R Z1630 u24 24),(R Z5817 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2732 113),Z6920,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3745,Z7762,Z3745,Z3745⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5317 u36 36) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,Z6106,Z1918,Z1918⟩,⟨(R u63 Z3025 63),Z7108,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4733 u76 76),Z141,Z141⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5537 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2218,Z6571,Z2218,Z2218⟩,⟨Z3319,(R Z7247 u18 18),Z3319,Z3319⟩⟩,⟨⟨(R Z374 u24 24),(R Z4953 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u84 Z1429 84),(R Z5720 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2515 49),Z6817,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3615,Z7639,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z646 79),(R Z5086 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5943 u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u126 Z2787 126),Z6982,(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3823⟩,⟨⟨(R u79 Z792 79),(R Z5350 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1972 u104 104),(R Z6182 u18 18),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3087,Z7132,Z3087,Z3087⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z949 84),(R (R Z5385 u38 38) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z6231 u18 18),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7171 u116 116),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4806 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),(R (R Z5569 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2276,Z6683,Z2276,Z2276⟩,⟨Z3420,(R Z7285 u18 18),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z450 65),(R Z4988 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R (R Z5758 u36 36) u38 38),Z1500,Z1500⟩,⟨(R u113 Z2573 113),Z6870,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3665,Z7689,Z3665,Z3665⟩⟩,⟨⟨Z697,Z5136,Z697,Z697⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,⟨Z2859,(R Z7034 u116 116),Z2859,Z2859⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4526 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,Z5431,Z1037,Z1037⟩,⟨Z2138,Z6342,Z2138,Z2138⟩,⟨(R u126 Z3223 126),(R Z7198 u18 18),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4862 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1343,(R (R Z5608 u36 36) u38 38),Z1343,Z1343⟩,⟨(R Z2347 u111 111),(R Z6728 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3467,Z7351,Z3467,Z3467⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5016 u36 36) u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5789 u38 38) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6902 u18 18),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3716,(R Z7724 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z722,(R Z5162 u38 38),Z722,Z722⟩,⟨(R (R Z1869 u104 104) u116 116),Z6063,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2958 113),Z7056,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4600 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R Z5515 u90 90),Z1129,Z1129⟩,⟨Z2154,Z6535,Z2154,Z2154⟩,⟨(R u127 Z3253 127),(R Z7233 u18 18),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4911 u36 36) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1395,(R Z5674 u38 38),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6754 u18 18),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3564,(R Z7441 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z581,(R Z5054 u76 76),Z581,Z581⟩,⟨(R Z1655 u128 128),Z5830,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u113 Z2743 113),Z6934,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3765,Z7768,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5330 u36 36) u86 86) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,Z6131,Z1923,Z1923⟩,⟨(R u127 Z3049 127),Z7114,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4153 u38 38)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4740 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5543 u36 36) u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2225,(R Z6591 u116 116),Z2225,Z2225⟩,⟨Z3324,(R Z7253 u18 18),Z3324,Z3324⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4966 u76 76) u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1452,Z5726,Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6824,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3619,Z7646,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z657 79),(R Z5103 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R u126 Z2796 126),Z6995,(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z6195 u18 18),Z1977,Z1977⟩,⟨Z3095,Z7136,Z3095,Z3095⟩,(R Z4308 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4334 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5367 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2003,(R Z6210 u18 18),Z2003,Z2003⟩,⟨Z3107,Z7159,Z3107,Z3107⟩⟩,⟨⟨(R u84 Z177 84),(R Z4754 u90 90),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1236,(R (R Z5551 u38 38) u90 90),Z1236,Z1236⟩,⟨(R Z2240 u111 111),Z6615,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3352,(R Z7263 u18 18),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4971 u76 76) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1480,(R Z5736 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6829,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3637,Z7651,Z3637,Z3637⟩⟩,⟨⟨Z671,(R Z5109 u90 90),Z671,Z671⟩,⟨Z1761,Z5970,Z1761,Z1761⟩,⟨(R u63 Z2826 63),(R Z7006 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5398 u86 86) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2090,Z6286,Z2090,Z2090⟩,⟨(R u127 Z3165 127),(R Z7178 u18 18),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4820 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1291,(R Z5579 u90 90),Z1291,Z1291⟩,⟨Z2315,(R Z6703 u116 116),Z2315,Z2315⟩,⟨Z3439,(R (R Z7291 u18 18) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z471,(R (R Z5003 u38 38) u76 76),Z471,Z471⟩,⟨Z1506,(R Z5766 u36 36),Z1506,Z1506⟩,⟨(R Z2593 u116 116),Z6883,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3690,Z7695,Z3690,Z3690⟩⟩,⟨⟨Z708,Z5145,Z708,Z708⟩,⟨Z1813,Z6022,Z1813,Z1813⟩,⟨(R u49 Z2920 49),(R Z7041 u18 18),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4554 u36 36) u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R Z5466 u36 36) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2143,(R Z6438 u116 116),Z2143,Z2143⟩,⟨(R (R u126 Z3229 126) u128 128),(R Z7216 u18 18),(R (R u126 Z3229 126) u128 128),(R (R u126 Z3229 126) u128 128)⟩⟩,⟨⟨Z288,(R (R Z4869 u38 38) u106 106),Z288,Z288⟩,⟨Z1371,(R Z5623 u38 38),Z1371,Z1371⟩,⟨(R (R (R Z2374 u38 38) u48 48) u62 62),Z6737,(R (R (R Z2374 u38 38) u48 48) u62 62),(R (R (R Z2374 u38 38) u48 48) u62 62)⟩,⟨Z3506,Z7366,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5023 u38 38) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5799 u38 38) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6908 u18 18),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3725,Z7754,Z3725,Z3725⟩⟩,⟨⟨(R u15 Z737 15),(R Z5173 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),Z6087,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2989,Z7067,Z2989,Z2989⟩,(R (R Z4086 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4616 u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R Z5525 u90 90) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2162,Z6551,Z2162,Z2162⟩,⟨(R u127 Z3261 127),(R Z7238 u18 18),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4939 u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R Z5709 u36 36),Z1404,Z1404⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6767,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3589,(R Z7585 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z618,(R Z5077 u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5854,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2757,Z6972,Z2757,Z2757⟩,⟨Z3795,(R Z7841 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5338 u86 86) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1959,(R Z6158 u116 116),Z1959,Z1959⟩,⟨(R u127 Z3061 127),Z7123,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4258 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4350,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R (R Z5373 u36 36) u38 38) u86 86),Z934,Z934⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6218 u18 18),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3120 u128 128),Z7163,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4761 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1257,(R (R Z5556 u38 38) u90 90),Z1257,Z1257⟩,⟨Z2246,Z6627,Z2246,Z2246⟩,⟨Z3366,(R Z7271 u18 18),Z3366,Z3366⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4977 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z5744,Z1491,Z1491⟩,⟨Z2541,Z6835,Z2541,Z2541⟩,⟨Z3644,Z7677,Z3644,Z3644⟩⟩,⟨⟨Z690,(R Z5118 u38 38),Z690,Z690⟩,⟨(R Z1786 u36 36),Z5990,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2841 127),Z7023,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4494,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5409 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2121,Z6302,Z2121,Z2121⟩,⟨(R u126 Z3210 126),(R Z7187 u18 18),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z244,Z4836,Z244,Z244⟩,⟨Z1298,Z5596,Z1298,Z1298⟩,⟨Z2329,Z6713,Z2329,Z2329⟩,⟨Z3454,Z7332,Z3454,Z3454⟩⟩,⟨⟨Z481,(R Z5007 u76 76),Z481,Z481⟩,⟨Z1514,(R (R Z5772 u36 36) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2610 49),Z6891,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3696,Z7704,Z3696,Z3696⟩⟩,⟨⟨Z714,(R (R Z5150 u36 36) u106 106),Z714,Z714⟩,⟨Z1846,(R Z6034 u18 18),Z1846,Z1846⟩,⟨(R u113 Z2943 113),(R Z7045 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4568 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1084,(R Z5489 u106 106),Z1084,Z1084⟩,⟨Z2147,Z6458,Z2147,Z2147⟩,⟨(R u63 Z3235 63),(R Z7225 u18 18),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4876 u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1387,Z5650,Z1387,Z1387⟩,⟨(R u126 Z2382 126),Z6744,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3536,Z7411,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5029 u76 76) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),(R Z5808 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6914 u18 18) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,Z7759,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z744 79),Z5190,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1901,Z6099,Z1901,Z1901⟩,⟨(R (R Z3015 u90 90) u106 106),Z7095,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4676,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,(R Z5534 u90 90),Z1171,Z1171⟩,⟨Z2212,Z6563,Z2212,Z2212⟩,⟨(R u63 Z3273 63),(R Z7244 u18 18),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z353,(R (R (R Z4945 u76 76) u86 86) u106 106),Z353,Z353⟩,⟨Z1413,(R Z5717 u38 38),Z1413,Z1413⟩,⟨(R u49 Z2509 49),Z6791,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3595,Z7633,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5081 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z5883,Z1712,Z1712⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z6979 u116 116),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,⟨Z3811,(R Z7850 u116 116),Z3811,Z3811⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5343 u38 38) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1969,(R Z6170 u18 18),Z1969,Z1969⟩,⟨Z3071,Z7127,Z3071,Z3071⟩,(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4378 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R (R Z5382 u38 38) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2029 u111 111),(R Z6226 u18 18),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3140 63),(R Z7167 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4790 u38 38) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1274,(R Z5564 u90 90),Z1274,Z1274⟩,⟨(R (R Z2267 u36 36) u48 48),Z6667,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3397,(R Z7281 u18 18),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4982 u38 38) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R (R (R Z5754 u36 36) u38 38) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6842,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3651,Z7681,Z3651,Z3651⟩⟩,⟨⟨Z694,(R Z5128 u36 36),Z694,Z694⟩,⟨Z1796,Z5999,Z1796,Z1796⟩,⟨(R u127 Z2850 127),Z7029,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4520 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5421 u36 36) u90 90),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z6331,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z3220 126),(R Z7192 u18 18),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z261,Z4857,Z261,Z261⟩,⟨Z1307,(R Z5601 u106 106),Z1307,Z1307⟩,⟨(R Z2343 u111 111),Z6719,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3463,(R Z7340 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5013 u36 36) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u126 Z1542 126),(R Z5780 u36 36),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2635 113),(R Z6898 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3703,(R Z7720 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z718,(R Z5157 u38 38),Z718,Z718⟩,⟨(R (R Z1865 u104 104) u116 116),Z6043,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2953 113),(R (R Z7050 u18 18) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4042⟩⟩,⟨⟨⟨Z88,(R Z4592 u38 38),Z88,Z88⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5511 u36 36) u90 90),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2151,Z6494,Z2151,Z2151⟩,⟨(R u63 Z3241 63),(R Z7229 u18 18),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4907 u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u112 Z2389 112),(R Z6751 u18 18),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3553,Z7429,Z3553,Z3553⟩⟩,⟨⟨Z577,(R (R Z5039 u76 76) u106 106),Z577,Z577⟩,⟨(R Z1631 u24 24),(R Z5818 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2733 113),(R Z6929 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3746,(R Z7763 u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5327 u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,Z6118,Z1919,Z1919⟩,⟨(R u63 Z3035 63),Z7110,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4138⟩⟩,⟨⟨⟨Z146,(R (R Z4735 u76 76) u86 86),Z146,Z146⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5539 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2219,Z6578,Z2219,Z2219⟩,⟨Z3320,(R Z7248 u18 18),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z382 88),(R Z4954 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u84 Z1438 84),(R Z5722 u38 38),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2524 49),Z6818,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z7640 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z647 79),(R Z5092 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1736 u36 36),Z5951,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2790 126),Z6983,(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3830⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5352 u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1973 u104 104),(R Z6186 u18 18),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3091,Z7133,Z3091,Z3091⟩,(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z950 84),(R (R Z5387 u38 38) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z6242,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7172,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4815 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),(R (R Z5570 u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u112 Z2285 112),Z6687,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3432,(R Z7286 u18 18),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z452 65),(R Z4989 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,(R (R Z5759 u36 36) u38 38),Z1501,Z1501⟩,⟨(R u113 Z2574 113),Z6873,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3666,Z7691,Z3666,Z3666⟩⟩,⟨⟨Z702,(R Z5138 u36 36),Z702,Z702⟩,⟨Z1800,Z6011,Z1800,Z1800⟩,⟨(R u40 Z2871 40),(R Z7035 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,Z5432,Z1063,Z1063⟩,⟨Z2139,Z6343,Z2139,Z2139⟩,⟨(R (R u126 Z3224 126) u128 128),(R (R Z7199 u18 18) u116 116),(R (R u126 Z3224 126) u128 128),(R (R u126 Z3224 126) u128 128)⟩⟩,⟨⟨Z275,(R Z4863 u36 36),Z275,Z275⟩,⟨Z1344,(R Z5611 u36 36),Z1344,Z1344⟩,⟨Z2348,Z6729,Z2348,Z2348⟩,⟨Z3498,Z7352,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5018 u36 36) u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5791 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2669 u20 20),(R Z6904 u18 18),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3718,Z7726,Z3718,Z3718⟩⟩,⟨⟨Z723,(R Z5163 u38 38),Z723,Z723⟩,⟨(R (R Z1870 u104 104) u116 116),Z6067,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2965,Z7057,Z2965,Z2965⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4604 u38 38),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5519 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2155,Z6538,Z2155,Z2155⟩,⟨(R u127 Z3254 127),(R Z7234 u18 18),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4912 u38 38) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1397,(R Z5678 u38 38),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6758 u18 18),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3566,Z7442,Z3566,Z3566⟩⟩,⟨⟨Z585,(R Z5073 u86 86),Z585,Z585⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z6935,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3767,Z7833,Z3767,Z3767⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z5331 u38 38) u86 86) u90 90),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1955,Z6139,Z1955,Z1955⟩,⟨(R u127 Z3050 127),(R Z7115 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4742 u38 38) u76 76),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2229,Z6595,Z2229,Z2229⟩,⟨Z3325,(R (R Z7254 u18 18) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4967 u76 76) u90 90),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1470,Z5727,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6825,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3620,Z7647,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z658 79),(R Z5104 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1754,Z5959,Z1754,Z1754⟩,⟨(R Z2802 u86 86),Z6996,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1978 40),(R Z6198 u18 18),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3096,Z7139,Z3096,Z3096⟩,(R Z4314 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4336 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z5368 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2015,(R Z6211 u18 18),Z2015,Z2015⟩,⟨Z3113,(R Z7160 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u84 Z179 84),Z4757,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1241,(R (R (R Z5552 u38 38) u90 90) u106 106),Z1241,Z1241⟩,⟨(R Z2241 u111 111),(R Z6619 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3353,(R Z7264 u18 18),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,Z5738,Z1481,Z1481⟩,⟨(R u113 Z2536 113),Z6830,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3639,Z7662,Z3639,Z3639⟩⟩,⟨⟨Z682,(R Z5112 u90 90),Z682,Z682⟩,⟨(R Z1762 u106 106),Z5978,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2834 127),Z7012,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4470,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5400 u86 86) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2104,Z6287,Z2104,Z2104⟩,⟨(R u127 Z3166 127),(R Z7179 u18 18),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4824 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5584 u90 90),Z1292,Z1292⟩,⟨Z2318,(R Z6706 u116 116),Z2318,Z2318⟩,⟨Z3445,(R Z7292 u18 18),Z3445,Z3445⟩⟩,⟨⟨Z472,(R Z5004 u76 76),Z472,Z472⟩,⟨Z1508,(R (R Z5768 u36 36) u106 106),Z1508,Z1508⟩,⟨Z2594,(R Z6884 u18 18),Z2594,Z2594⟩,⟨Z3691,Z7696,Z3691,Z3691⟩⟩,⟨⟨Z710,Z5146,Z710,Z710⟩,⟨Z1814,Z6023,Z1814,Z1814⟩,⟨(R u49 Z2921 49),(R Z7042 u18 18),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4556 u36 36) u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z5473 u38 38),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2144,Z6442,Z2144,Z2144⟩,⟨(R u63 Z3232 63),(R Z7217 u18 18),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4870 u38 38),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1381,Z5630,Z1381,Z1381⟩,⟨(R u112 Z2376 112),Z6738,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3527,Z7387,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5024 u38 38) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5800 u38 38) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6911 u18 18),Z2700,Z2700⟩,⟨Z3726,Z7755,Z3726,Z3726⟩⟩,⟨⟨(R u15 Z741 15),(R Z5175 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),(R Z6090 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2990 u62 62),Z7069,(R Z2990 u62 62),(R Z2990 u62 62)⟩,(R (R Z4088 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4622 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R Z5530 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z6555,Z2189,Z2189⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7239 u18 18),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4941 u76 76) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,(R (R Z5710 u36 36) u106 106),Z1406,Z1406⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6768,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3591,Z7587,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5078 u36 36) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2774 u38 38) u62 62),Z6976,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3799,Z7845,Z3799,Z3799⟩⟩,⟨⟨(R u15 Z763 15),(R Z5340 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1960,(R Z6159 u116 116),Z1960,Z1960⟩,⟨(R u127 Z3062 127),Z7124,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4362,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R (R Z5375 u36 36) u86 86) u106 106),Z935,Z935⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6219 u18 18),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z3122 u116 116) u128 128),(R Z7164 u116 116),(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩,⟨⟨Z194,(R Z4786 u86 86),Z194,Z194⟩,⟨Z1259,(R (R Z5557 u38 38) u90 90),Z1259,Z1259⟩,⟨Z2252,Z6655,Z2252,Z2252⟩,⟨Z3375,(R Z7278 u18 18),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z437 65),(R Z4979 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1492,Z5745,Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R Z6836 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3645,Z7678,Z3645,Z3645⟩⟩,⟨⟨Z691,(R Z5120 u106 106),Z691,Z691⟩,⟨(R Z1787 u36 36),Z5991,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2846 127),Z7026,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5410 u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2130 u106 106),Z6310,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u126 Z3211 126),(R Z7189 u18 18),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z247,(R Z4842 u106 106),Z247,Z247⟩,⟨Z1300,(R Z5598 u36 36),Z1300,Z1300⟩,⟨Z2338,(R Z6714 u18 18),Z2338,Z2338⟩,⟨Z3456,Z7333,Z3456,Z3456⟩⟩,⟨⟨Z483,(R Z5009 u76 76),Z483,Z483⟩,⟨Z1517,(R Z5774 u36 36),Z1517,Z1517⟩,⟨(R u113 Z2632 113),Z6895,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3697,(R Z7709 u116 116),Z3697,Z3697⟩⟩,⟨⟨Z715,(R Z5152 u36 36),Z715,Z715⟩,⟨Z1848,(R Z6035 u18 18),Z1848,Z1848⟩,⟨(R u113 Z2946 113),(R Z7047 u18 18),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4570 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1085,(R Z5492 u106 106),Z1085,Z1085⟩,⟨Z2148,(R Z6482 u116 116),Z2148,Z2148⟩,⟨(R u63 Z3237 63),(R Z7226 u18 18),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4877,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1388,(R Z5653 u36 36),Z1388,Z1388⟩,⟨Z2383,Z6746,Z2383,Z2383⟩,⟨Z3538,Z7412,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z557 79),(R Z5030 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z5809 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6915 u18 18),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3735,(R Z7760 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z745 79),(R Z5314 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,(R Z6102 u18 18),Z1906,Z1906⟩,⟨Z3018,Z7096,Z3018,Z3018⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4702,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R (R Z5535 u90 90) u106 106),Z1174,Z1174⟩,⟨Z2214,Z6566,Z2214,Z2214⟩,⟨Z3317,(R (R Z7245 u18 18) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4949 u76 76) u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u84 Z1425 84),(R (R Z5718 u38 38) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2510 49),Z6807,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3613,Z7637,Z3613,Z3613⟩⟩,⟨⟨Z643,(R Z5082 u86 86),Z643,Z643⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5887 u18 18),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u126 Z2781 126),Z6980,(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3813,(R Z7852 u116 116),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z787 79),(R Z5346 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1970,(R Z6174 u18 18),Z1970,Z1970⟩,⟨Z3085,Z7128,Z3085,Z3085⟩,(R (R Z4278 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4386 u38 38) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z5383 u38 38) u86 86) u106 106),Z943,Z943⟩,⟨(R u40 Z2040 40),(R Z6227 u18 18),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7169,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4796 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,(R (R Z5566 u90 90) u106 106),Z1280,Z1280⟩,⟨(R u112 Z2273 112),Z6675,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3412,(R Z7282 u18 18),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z447 65),(R Z4983 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R (R Z5755 u36 36) u38 38),Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6847,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,Z7684,Z3661,Z3661⟩⟩,⟨⟨Z695,(R Z5129 u38 38),Z695,Z695⟩,⟨Z1797,Z6006,Z1797,Z1797⟩,⟨(R u127 Z2852 127),Z7030,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4522,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5422 u38 38) u90 90),Z1025,Z1025⟩,⟨Z2135,Z6335,Z2135,Z2135⟩,⟨(R u126 Z3221 126),(R Z7193 u18 18),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4859 u36 36) u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1311,Z5605,Z1311,Z1311⟩,⟨(R Z2344 u111 111),Z6720,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3464,Z7341,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z5014 u36 36) u76 76) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5781 u36 36),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),Z6900,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3708,Z7722,Z3708,Z3708⟩⟩,⟨⟨Z719,(R (R Z5158 u38 38) u106 106),Z719,Z719⟩,⟨(R (R Z1867 u104 104) u116 116),Z6054,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7051 u18 18),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4594 u38 38) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1100 u24 24),(R (R Z5512 u38 38) u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2152,Z6495,Z2152,Z2152⟩,⟨(R u63 Z3242 63),(R Z7230 u18 18),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4908 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,(R (R Z5663 u36 36) u38 38),Z1393,Z1393⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6752 u18 18),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3559,(R Z7431 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z579,(R (R Z5040 u76 76) u106 106),Z579,Z579⟩,⟨(R u88 Z1643 88),Z5823,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2738 113),Z6931,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3756,Z7765,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5328 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1920,Z6122,Z1920,Z1920⟩,⟨(R u63 Z3037 63),Z7112,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4142⟩⟩,⟨⟨⟨Z152,(R (R Z4737 u76 76) u90 90),Z152,Z152⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5540 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2223,Z6583,Z2223,Z2223⟩,⟨Z3321,(R Z7249 u18 18),Z3321,Z3321⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4957 u38 38) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5723 u38 38),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),Z6819,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3617,Z7641,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z648 79),(R Z5093 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1737 u38 38),Z5954,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2791,Z6987,Z2791,Z2791⟩,Z3847⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5353 u36 36) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1974 u104 104),(R Z6190 u18 18),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3092,(R Z7134 u116 116),Z3092,Z3092⟩,(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4423,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z951 84),(R (R Z5388 u38 38) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z6246,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3162 127),(R Z7173 u18 18),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4816 u36 36) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),(R Z5572 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6691 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3433,(R (R Z7287 u18 18) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z455,(R (R Z4993 u38 38) u76 76),Z455,Z455⟩,⟨Z1502,(R (R Z5761 u36 36) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2575 113),Z6874,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3668,Z7692,Z3668,Z3668⟩⟩,⟨⟨Z704,(R Z5139 u38 38),Z704,Z704⟩,⟨Z1808,Z6015,Z1808,Z1808⟩,⟨(R u88 Z2889 88),(R Z7037 u18 18),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5443,Z1064,Z1064⟩,⟨Z2140,Z6402,Z2140,Z2140⟩,⟨(R (R u126 Z3225 126) u128 128),(R Z7200 u18 18),(R (R u126 Z3225 126) u128 128),(R (R u126 Z3225 126) u128 128)⟩⟩,⟨⟨Z277,(R Z4865 u36 36),Z277,Z277⟩,⟨Z1364,(R Z5614 u36 36),Z1364,Z1364⟩,⟨Z2355,Z6730,Z2355,Z2355⟩,⟨Z3500,Z7353,Z3500,Z3500⟩⟩,⟨⟨Z512,(R (R Z5019 u36 36) u76 76),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5794 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6905 u18 18),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3719,(R Z7727 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z726 15),(R Z5165 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6071,Z1871,Z1871⟩,⟨Z2981,Z7058,Z2981,Z2981⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4610 u38 38),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R Z5521 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2156,Z6539,Z2156,Z2156⟩,⟨(R u127 Z3256 127),(R (R Z7235 u18 18) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4918 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1398,(R Z5688 u106 106),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6761 u18 18) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3569,(R Z7486 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z587,(R (R Z5074 u86 86) u90 90),Z587,Z587⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6959,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3773,Z7836,Z3773,Z3773⟩⟩,⟨⟨Z758,(R (R (R Z5333 u86 86) u90 90) u106 106),Z758,Z758⟩,⟨Z1956,Z6147,Z1956,Z1956⟩,⟨(R u127 Z3051 127),Z7116,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4155 u38 38)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4744 u76 76) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5546 u36 36) u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2236 u111 111),Z6599,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3326,(R Z7255 u18 18),Z3326,Z3326⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4968 u76 76) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1471,Z5730,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6826 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3632,Z7648,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5105 u36 36) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1757,(R Z5962 u18 18),Z1757,Z1757⟩,⟨Z2806,Z6997,Z2806,Z2806⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5363 u36 36) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1980 40),(R Z6199 u18 18),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3097,Z7146,Z3097,Z3097⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4342 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5370 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2016,(R Z6214 u18 18),Z2016,Z2016⟩,⟨(R (R Z3118 u116 116) u128 128),Z7161,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4758 u36 36),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,(R (R Z5553 u38 38) u90 90),Z1254,Z1254⟩,⟨Z2242,Z6622,Z2242,Z2242⟩,⟨Z3357,(R (R Z7269 u18 18) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4973 u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,Z5740,Z1482,Z1482⟩,⟨(R u113 Z2538 113),Z6833,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3641,Z7673,Z3641,Z3641⟩⟩,⟨⟨Z688,(R Z5113 u90 90),Z688,Z688⟩,⟨(R Z1763 u106 106),Z5982,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2837 127),(R Z7013 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4478 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2108,Z6290,Z2108,Z2108⟩,⟨(R u126 Z3208 126),(R (R Z7185 u18 18) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z238 65),Z4827,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1294,Z5587,Z1294,Z1294⟩,⟨Z2326,(R Z6707 u116 116),Z2326,Z2326⟩,⟨Z3451,Z7295,Z3451,Z3451⟩⟩,⟨⟨Z475,(R (R Z5005 u76 76) u106 106),Z475,Z475⟩,⟨Z1511,(R (R Z5769 u36 36) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2597 49),Z6885,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3692,(R Z7702 u116 116),Z3692,Z3692⟩⟩,⟨⟨Z711,(R (R Z5148 u36 36) u38 38),Z711,Z711⟩,⟨Z1815,Z6027,Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R Z7043 u18 18),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4016 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4558 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u86 86),(R (R Z5474 u38 38) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2145,Z6450,Z2145,Z2145⟩,⟨(R u63 Z3233 63),(R Z7218 u18 18),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z295,(R Z4871 u38 38),Z295,Z295⟩,⟨Z1382,(R Z5635 u106 106),Z1382,Z1382⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6742,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3528,(R Z7395 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5026 u38 38) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5802 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6912 u18 18),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3727,(R Z7756 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u79 Z742 79),(R Z5176 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z6091 u116 116),Z1897,Z1897⟩,⟨(R u126 Z2992 126),Z7070,(R u126 Z2992 126),(R u126 Z2992 126)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4626,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R (R Z5532 u36 36) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2191,(R Z6558 u116 116),Z2191,Z2191⟩,⟨(R u63 Z3269 63),(R Z7240 u18 18),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R Z5714 u36 36),Z1407,Z1407⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6777,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3593,Z7596,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5079 u38 38) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5860,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z6977,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3800,(R Z7847 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u15 Z764 15),(R Z5341 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1967,Z6163,Z1967,Z1967⟩,⟨(R u127 Z3063 127),(R Z7125 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4263 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4370 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5379 u36 36) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6222 u18 18) u116 116),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7165,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4788 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R (R Z5559 u90 90) u106 106),Z1260,Z1260⟩,⟨Z2258,Z6659,Z2258,Z2258⟩,⟨Z3378,(R Z7279 u18 18),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z440 65),(R Z4980 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,Z5750,Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6837,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3647,(R Z7679 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z692,Z5125,Z692,Z692⟩,⟨(R Z1788 u36 36),Z5994,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2847 127),Z7027,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩⟩,⟨⟨⟨Z35,(R Z4514 u36 36),Z35,Z35⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5415 u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2131 u106 106),Z6311,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3212 126),(R Z7190 u18 18),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z250,(R Z4850 u38 38),Z250,Z250⟩,⟨Z1301,(R Z5599 u38 38),Z1301,Z1301⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,⟨Z3460,Z7334,Z3460,Z3460⟩⟩,⟨⟨Z484,(R Z5010 u76 76),Z484,Z484⟩,⟨(R u126 Z1530 126),(R Z5776 u36 36),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2633 113),Z6896,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3699,Z7711,Z3699,Z3699⟩⟩,⟨⟨Z716,(R Z5154 u36 36),Z716,Z716⟩,⟨Z1853,Z6038,Z1853,Z1853⟩,⟨(R u113 Z2947 113),(R Z7048 u18 18),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4578 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,(R Z5509 u90 90),Z1086,Z1086⟩,⟨Z2149,Z6486,Z2149,Z2149⟩,⟨(R u63 Z3238 63),(R Z7227 u18 18),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4886 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1389,(R Z5654 u38 38),Z1389,Z1389⟩,⟨(R u126 Z2384 126),Z6747,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3540,Z7423,Z3540,Z3540⟩⟩,⟨⟨(R Z562 u76 76),(R Z5031 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,(R Z5814 u38 38),Z1629,Z1629⟩,⟨(R u113 Z2731 113),(R Z6916 u18 18),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3739,Z7761,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z747 79),(R Z5316 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R Z6103 u18 18),Z1911,Z1911⟩,⟨(R u63 Z3024 63),Z7107,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4130⟩⟩,⟨⟨⟨Z139,Z4722,Z139,Z139⟩,⟨Z1181,(R Z5536 u90 90),Z1181,Z1181⟩,⟨Z2217,Z6567,Z2217,Z2217⟩,⟨Z3318,(R Z7246 u18 18),Z3318,Z3318⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4950 u76 76) u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1427,(R Z5719 u38 38),Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z6816,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3614,Z7638,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z645 79),(R Z5085 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5915,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2782,Z6981,Z2782,Z2782⟩,Z3816⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5349 u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1971 u104 104),(R Z6175 u18 18),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3086,Z7131,Z3086,Z3086⟩,(R (R Z4280 u38 38) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4410 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R (R Z5384 u38 38) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z6230 u18 18),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7170 u116 116),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z218,(R Z4804 u38 38),Z218,Z218⟩,⟨(R Z1282 u90 90),(R (R Z5567 u90 90) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u112 Z2274 112),(R Z6679 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3418,(R (R Z7284 u18 18) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4984 u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R (R Z5756 u36 36) u38 38),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6869,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3663,(R Z7685 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z696,(R Z5131 u106 106),Z696,Z696⟩,⟨Z1798,Z6007,Z1798,Z1798⟩,⟨Z2855,Z7033,Z2855,Z2855⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,(R Z5429 u90 90),Z1026,Z1026⟩,⟨Z2137,(R Z6338 u116 116),Z2137,Z2137⟩,⟨(R u126 Z3222 126),(R Z7197 u18 18),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4861 u36 36) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z6727,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3465,(R Z7350 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5015 u36 36) u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R Z5786 u36 36),Z1553,Z1553⟩,⟨(R Z2645 u116 116),(R Z6901 u18 18),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3710,Z7723,Z3710,Z3710⟩⟩,⟨⟨Z721,(R Z5159 u38 38),Z721,Z721⟩,⟨(R Z1868 u116 116),Z6062,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2956 113),(R Z7052 u18 18),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4596 u38 38) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5514 u90 90) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2153,(R Z6522 u116 116),Z2153,Z2153⟩,⟨(R u63 Z3247 63),(R Z7232 u18 18),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4910 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R (R Z5673 u38 38) u106 106),Z1394,Z1394⟩,⟨(R u126 Z2394 126),(R Z6753 u18 18),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3561,Z7432,Z3561,Z3561⟩⟩,⟨⟨Z580,(R Z5042 u76 76),Z580,Z580⟩,⟨(R u88 Z1646 88),Z5826,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2739 113),Z6933,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3763,(R Z7767 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5329 u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1922,Z6130,Z1922,Z1922⟩,⟨(R u127 Z3045 127),Z7113,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4146⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4738 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 Z1218 88),(R (R (R Z5542 u36 36) u38 38) u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2224,Z6587,Z2224,Z2224⟩,⟨Z3322,(R Z7251 u18 18),Z3322,Z3322⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4959 u76 76) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1447,(R Z5725 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6823,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3618,Z7642,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z656 79),(R Z5102 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1750,Z5955,Z1750,Z1750⟩,⟨(R u126 Z2793 126),(R Z6989 u116 116),(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5354 u38 38) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1976 u104 104),(R Z6194 u18 18),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3094,Z7135,Z3094,Z3094⟩,(R Z4306 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4426,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R (R Z5390 u86 86) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,Z6250,Z2083,Z2083⟩,⟨(R u127 Z3163 127),(R Z7176 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4817 u38 38) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,(R Z5574 u90 90),Z1287,Z1287⟩,⟨Z2295,Z6695,Z2295,Z2295⟩,⟨Z3434,(R Z7289 u18 18),Z3434,Z3434⟩⟩,⟨⟨Z459,(R (R Z4995 u76 76) u106 106),Z459,Z459⟩,⟨Z1503,(R Z5762 u36 36),Z1503,Z1503⟩,⟨(R u113 Z2576 113),Z6880,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3686,Z7693,Z3686,Z3686⟩⟩,⟨⟨Z705,(R Z5141 u106 106),Z705,Z705⟩,⟨Z1809,(R Z6018 u116 116),Z1809,Z1809⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z7038 u18 18),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4544,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R Z5457 u106 106),Z1065,Z1065⟩,⟨Z2141,Z6407,Z2141,Z2141⟩,⟨(R (R u126 Z3226 126) u128 128),(R Z7201 u18 18),(R (R u126 Z3226 126) u128 128),(R (R u126 Z3226 126) u128 128)⟩⟩,⟨⟨Z284,(R Z4866 u36 36),Z284,Z284⟩,⟨Z1369,(R Z5615 u36 36),Z1369,Z1369⟩,⟨(R (R (R Z2369 u38 38) u48 48) u62 62),(R Z6731 u18 18),(R (R (R Z2369 u38 38) u48 48) u62 62),(R (R (R Z2369 u38 38) u48 48) u62 62)⟩,⟨Z3503,Z7356,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5021 u38 38) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5796 u38 38) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6906 u18 18),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3722,(R Z7730 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z730 15),Z5166,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z6079,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2986 u62 62),Z7062,(R Z2986 u62 62),(R Z2986 u62 62)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4612 u38 38),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z5522 u36 36) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2158,Z6546,Z2158,Z2158⟩,⟨(R u127 Z3257 127),(R Z7236 u18 18),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4919 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1400,Z5700,Z1400,Z1400⟩,⟨(R u112 Z2493 112),(R Z6762 u18 18),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩,⟨⟨Z588,(R Z5075 u86 86),Z588,Z588⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5844 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,Z6970,Z2750,Z2750⟩,⟨Z3793,(R Z7837 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5335 u86 86) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1957,Z6151,Z1957,Z1957⟩,⟨(R u127 Z3056 127),Z7117,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4749 u76 76),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5548 u36 36) u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2237 u111 111),Z6607,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3328,(R Z7256 u18 18),Z3328,Z3328⟩⟩,⟨⟨Z406,(R (R (R Z4969 u36 36) u76 76) u90 90),Z406,Z406⟩,⟨Z1478,(R Z5732 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6827,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3633,(R Z7649 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5106 u38 38) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1759 u106 106),(R Z5963 u18 18),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u63 Z2814 63),Z7000,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5364 u38 38) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1981 40),(R Z6202 u18 18),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z3100,Z7147,Z3100,Z3100⟩,Z4322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26871 ok26871)
