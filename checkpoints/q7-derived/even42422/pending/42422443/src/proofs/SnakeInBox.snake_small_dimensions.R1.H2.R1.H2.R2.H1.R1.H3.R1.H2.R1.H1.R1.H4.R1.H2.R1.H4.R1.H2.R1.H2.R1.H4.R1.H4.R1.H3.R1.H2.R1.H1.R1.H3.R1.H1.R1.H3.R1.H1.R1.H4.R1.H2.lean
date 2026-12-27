import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s37995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375433) (lf 846777889042399268) (lf 90117)) (node (lf 88859811084653856798556166) (lf 774711497837576208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173319) (lf 11677532206) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 1004418179583852624) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3416479) (lf 6936777505910978658346) (lf 2885804043)) (node (lf 59927477755949) (lf 981897974504865808) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020455122562727954) (lf 954876376337989704) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 909801896485978120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312403) (lf 1080971124227833896) (lf 7305757427780161077298) (lf 10537312403)) (node (lf 4094107685) (lf 9298140883638609985564) (lf 4094107685) (lf 4094107685)) (node (lf 136354475983060) (lf 1004403881369075724) (lf 136354475983060) (lf 136354475983060)) (node (lf 114852675792889672658288700) (lf 882782497342357516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730843) (lf 131954482479176) (lf 9002920943954426413126) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 8855220876281263800364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 1004403883382341674) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 7231925398996240449556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342675) (lf 891820483057057828) (lf 1335435)) (node (lf 26940786663461) (lf 963864884028997648) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439435) (lf 8265069182209072152622) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 100066497314832) (lf 936846584397054000) (lf 9887652990688889487364)) (node (lf 61026049810471) (lf 1080987063388209168) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 117661971955796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 9002839845076273135624) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 1116987276527599660) (lf 8117414170323392626744) (lf 12282159251)) (node (lf 11437512781245968695334) (lf 6715398561528040243240) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9224371956933029675210) (lf 860288693830090772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 9002857861673805905932) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615890572) (lf 16644595832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 954857684640268332) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 122610311200816) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 8117414150532183326740) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 120953527566372) (lf 9463472261)) (node (lf 1400875) (lf 837769590141796368) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 9298276001523035996206) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 7748299118475156291592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222795) (lf 136350381572112) (lf 945859281344233520) (lf 11745222795)) (node (lf 7583703087) (lf 6715398554930970476572) (lf 7583703087) (lf 7583703087)) (node (lf 16443482325) (lf 136354475212896) (lf 16443482325) (lf 16443482325)) (node (lf 2040055) (lf 8117513223126915891208) (lf 2040055) (lf 2040055))) (node (node (lf 1515669) (lf 1116999921649516590) (lf 8117504242315940200504) (lf 1515669)) (node (lf 466999) (lf 11274879016) (lf 466999) (lf 466999)) (node (lf 12839492374438441861204) (lf 1098983322371915796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 747678904554389524) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 1117009268907638868) (lf 1564827) (lf 1564827)) (node (lf 4094107697) (lf 7896161321232462676012) (lf 4094107697) (lf 4094107697)) (node (lf 7852564517) (lf 882810542673657912) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 9003001981259928535060) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 7305739406784581795878) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 113254932742160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 12482838586) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 1098953083654012936) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 783718705078321192) (lf 1098989367538040880) (lf 5570207763)) (node (lf 133603213598867) (lf 1008892084880998428) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430134423) (lf 105012487651336) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 828739301008506892) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 13087752250) (lf 936852083834486844) (lf 12550627467)) (node (lf 32439015923739) (lf 7896161319033439420456) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232471708) (lf 122609505796132) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050865) (lf 9002758786880050085908) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813469) (lf 1117024662070427760) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 819750794525327406) (lf 1613893) (lf 1613893)) (node (lf 16712081639) (lf 909834889686761540) (lf 16712081639) (lf 16712081639)) (node (lf 3350935) (lf 103358119936036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 936849882931986468) (lf 548875)) (node (lf 127005338443943) (lf 954855485616750608) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1008901980485648430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1004423677276291154) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3383707) (lf 7453313361573549899818) (lf 11476770955)) (node (lf 59926403915789) (lf 981901273039798288) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410819158163) (lf 1117009263874179144) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004498644) (lf 74774038839304) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14295474325) (lf 878297596391964716) (lf 9002893911361545863218) (lf 14295474325)) (node (lf 7852204069) (lf 6715389554328785485864) (lf 7852204069) (lf 7852204069)) (node (lf 67626072694859) (lf 1004418175020449804) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719069) (lf 76973062094860) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638221) (lf 13825761358) (lf 8117513257211776352326) (lf 103914654638221)) (node (lf 1548349) (lf 100067101294636) (lf 1548349) (lf 1548349)) (node (lf 15101304993) (lf 1098983323848310826) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 107759387836452) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 1116987273641295888) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173196812426) (lf 8855392014166615818286) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194347) (lf 9002641686692668473352) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 1335312) (lf 846777889042399280) (lf 95118293049483)) (node (lf 96218744414351) (lf 1135039055815114768) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 136353669906516) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781943) (lf 7674692286165279014920) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 7674728341350577111096) (lf 14429905047)) (node (lf 101717107957911) (lf 7822203205952626606120) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 882810540257738772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889000144529899614) (lf 882782500026875916) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 778273) (lf 963883583041880142) (lf 778273) (lf 778273)) (node (lf 103916399599773) (lf 1135001672419442732) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892515) (lf 860288695843356722) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 801731996492890150) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 963870381587218448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 113261912113206) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248952529) (lf 747672307484622856) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 891820483057057840) (lf 13892968591)) (node (lf 7583703085) (lf 7600842270470639566876) (lf 7583703085) (lf 7583703085)) (node (lf 16443416725) (lf 138555109113976) (lf 16443416725) (lf 16443416725)) (node (lf 16712114361) (lf 666609713080860684) (lf 16712114361) (lf 16712114361))) (node (node (lf 1515657) (lf 13087719478) (lf 9002956965054864048184) (lf 1515657)) (node (lf 8120639543) (lf 1080956277062434856) (lf 8120639543) (lf 8120639543)) (node (lf 139103053766869) (lf 12818186276) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 846758097832935444) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 1080981571400237142) (lf 1826967) (lf 1826967)) (node (lf 1441222253529727024) (lf 9150539918246993887276) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16443547845) (lf 1004418177973239864) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 846767993437601828) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7305658333200028598407) (lf 3342709) (lf 9002857875967457067046) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 136347495497744) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 136351925076026) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 7305658325498614562824) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 878304193193394216) (lf 1098992666072973360) (lf 10403094675)) (node (lf 1089973376418857106) (lf 117658213859356) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116066455) (lf 882810539452432392) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 936825693676011532) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 1008913531397734458) (lf 9003002003250161090620) (lf 1286173)) (node (lf 11585104750433446215706) (lf 9298113868637915480104) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778327) (lf 122610311200804) (lf 778327) (lf 778327)) (node (lf 1157563659344281824) (lf 828743699055116308) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 352291) (lf 774704900767711248) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 7896026214343152943150) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175112361) (lf 107764958199876) (lf 16175112361) (lf 16175112361)) (node (lf 3473729) (lf 114354578391076) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 882808885621522468) (lf 1204357)) (node (lf 100617059360903) (lf 1134999473395925008) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 113261375242286) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764498567338) (lf 122610311331932) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3506559) (lf 9002857878166480322602) (lf 11476885643)) (node (lf 12617883818) (lf 1135023662652096528) (lf 12617883818) (lf 12617883818)) (node (lf 8929206034056162730178) (lf 1117024657037197384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147507) (lf 9002812823478508863496) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 107213927022636) (lf 9002956961756329164850) (lf 1237015)) (node (lf 7852236821) (lf 7600833269868454576168) (lf 7852236821) (lf 7852236821)) (node (lf 121510733439131) (lf 105013292859412) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 7231952416195958210572) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572181645) (lf 14362632278) (lf 9003002010946742485066) (lf 121506572181645)) (node (lf 8389107771) (lf 8855256905078282829868) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 103360468844592) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 7748461254658811691028) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 1098987168514752548) (lf 2483101701)) (node (lf 31338833158153) (lf 11677319184) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 9298122879135705120814) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 666607514862911496) (lf 16040943823) (lf 16040943823))) (node (node (lf 94567463469188) (lf 116559171977232) (lf 936849882931986480) (lf 94567463469188)) (node (lf 855780147877691534) (lf 92369446043676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804051) (lf 131955757547606) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756623476) (lf 7748515291257270468616) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12416376969) (lf 11678277678) (lf 9002893914660080746552) (lf 12416376969)) (node (lf 100617327796375) (lf 100066832859176) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 7748569336651822268428) (lf 2105567) (lf 2105567))) (node (node (lf 10551960966120767406094) (lf 1080977173353726030) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 103916332482716) (lf 119858310889516) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990851) (lf 891817741525762098) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 9002893894868871446548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 936839987327270950) (lf 2617319431)) (node (lf 102815948431499) (lf 1116992771199516688) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 131953610063926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 828737101985251336) (lf 7986896979) (lf 7986896979))) (node (node (lf 44531361882121) (lf 981874339434151964) (lf 990899676335603760) (lf 44531361882121)) (node (lf 62125695639569) (lf 9150368772665060474908) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 8855446078252865290324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 6936642381429482881036) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107144219) (lf 1008913531129298998) (lf 7674728343549600366652) (lf 6107144219)) (node (lf 8120639529) (lf 116559507521576) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 122607894986788) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056893) (lf 945837291111481364) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 1080983770423492698) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 9298140892434703007788) (lf 565315) (lf 565315)) (node (lf 2023655) (lf 1099000916973879352) (lf 2023655) (lf 2023655)) (node (lf 3424567) (lf 93461709930532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 828755793683021866) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 14362001424) (lf 59926403964965) (lf 59926403964965)) (node (lf 16107839694) (lf 13825065032) (lf 16107839694) (lf 16107839694)) (node (lf 8389566549) (lf 765686706665242632) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 13087604776) (lf 120953527566384) (lf 14161207443)) (node (lf 3825623061) (lf 136349911810076) (lf 3825623061) (lf 3825623061)) (node (lf 1761493) (lf 1098953083654496264) (lf 1761493) (lf 1761493)) (node (lf 9298289549712696230074) (lf 765688905688498188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 1597512) (lf 9002920942854914785348) (lf 51131384569869)) (node (lf 103916399583387) (lf 6715398563727063498796) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 909808493555744788) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 85766739034128) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 9297978763947629002798) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117024664420122792) (lf 1098987173548294214) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3178821) (lf 134148203610148) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 945859281344233508) (lf 1204359)) (node (lf 8486285992611741450374) (lf 94562832187408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063694914) (lf 131953073193006) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 630578717038575624) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 107213658325008) (lf 9002947950159027896362) (lf 1155085)) (node (lf 12617883788) (lf 1135024762163740688) (lf 12617883788) (lf 12617883788)) (node (lf 8929206034056095482002) (lf 123159127523406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 7453313342881852227592) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 963864889196724268) (lf 7305757431078695960632) (lf 1237139)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 105013292957716) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 828739304498331660) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8117288054694580748428) (lf 15033720928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 499757) (lf 7822257251347178405932) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 122609103093808) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 7305757411287486660628) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3293533) (lf 1098992666072973348) (lf 4630618117)) (node (lf 12416524455) (lf 1008901980485435408) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967755) (lf 9150593962542034059310) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 7231790284410349322248) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 123156241842192) (lf 1098979471933243440) (lf 1171471)) (node (lf 8781505959233624260750) (lf 8043555121041219354652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 131956025983066) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693423836756623416) (lf 9002920909869565952008) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12416458901) (lf 1008901980485435427) (lf 9002902921859335503928) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 9150404808059149271080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 990896931314827284) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 9002956940865608237068) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 1008922875703066708) (lf 1564833) (lf 1564833)) (node (lf 138551150084252) (lf 138550008840236) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852630117) (lf 105015306715186) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 9002920916466635718676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 6789203551122010554406) (lf 10134560903)) (node (lf 6862972516324592599178) (lf 963872580610506768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523123217) (lf 9150539923744552026166) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 909801896485879816) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849072140) (lf 1116999920441557020) (lf 945864778902454320) (lf 82209907429036952849072140)) (node (lf 3959873587) (lf 102265050841116) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 105013293342740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 666609717912698892) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 7674737350748855124028) (lf 12550643867)) (node (lf 16711622825) (lf 131952670539816) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 108864469516324) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969249) (lf 747678905225494548) (lf 8657969249) (lf 8657969249))) (node (node (lf 270353) (lf 1117015863829921888) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 9150666019036560490540) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 990896933999181884) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 93465736462372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368171745412) (lf 3187075) (lf 936842186350526506) (lf 92368171745412)) (node (lf 33538393350181) (lf 16643981328) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 15033172040) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 828737101985349640) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 981891932425502760) (lf 7305739413381651562546) (lf 7748434236364146507923)) (node (lf 7852236851) (lf 8265096193911231774748) (lf 7852236851) (lf 7852236851)) (node (lf 16711950549) (lf 105012755988492) (lf 16711950549) (lf 16711950549)) (node (lf 68727329366109) (lf 765688909715030028) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186389) (lf 119859854393416) (lf 8117513256112264724548) (lf 103914386186389)) (node (lf 138001260109995) (lf 7600842279266732589100) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555735073) (lf 1098983323579875366) (lf 53332555735073) (lf 53332555735073)) (node (lf 3318163) (lf 81371108605972) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 1008892084880637968) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687883271) (lf 7896044228741662457902) (lf 56630687883271) (lf 56630687883271)) (node (lf 136355549839528) (lf 1004423676739420234) (lf 136355549839528) (lf 136355549839528)) (node (lf 3293509) (lf 891810587452260388) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 882806686598234148) (lf 90119)) (node (lf 88859811120682653817520134) (lf 783718697226534928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 927837185985019950) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 1004423677142073424) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3441021) (lf 9002812842170206535722) (lf 5033517067)) (node (lf 59926672416781) (lf 1008919572671741968) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438020456222074355730) (lf 963886874261880904) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 936823494652854280) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408787) (lf 1116999921246863400) (lf 7674692309255023198258) (lf 14295408787)) (node (lf 4094107669) (lf 9298167905236374257692) (lf 4094107669) (lf 4094107669)) (node (lf 1794139) (lf 882810539720867852) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 891789696731316236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88521223348365) (lf 136350381572168) (lf 7748569368537659473990) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 9150368781461153497132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450596896) (lf 882810541734133802) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3244301) (lf 7305712375291212873748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3359063) (lf 936856480001851428) (lf 1597579)) (node (lf 31338833174565) (lf 981879282806915088) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 9150512897748741242926) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 7748263089678137262088) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997286160605194) (lf 107214597963792) (lf 990889780730806320) (lf 9887652997286160605194)) (node (lf 11142049619144025096206) (lf 1117015860944044048) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 64327135158341) (lf 119860995244116) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880279) (lf 7231970428395444469768) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 846777892263657528) (lf 14429642899)) (node (lf 11437512781245968695318) (lf 6862972514117985091624) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8191345281055680184474) (lf 1004403881905946644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 7305793435686459179020) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 16912769148) (lf 270363) (lf 270363)) (node (lf 8389107741) (lf 1008900880974020652) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 12818677808) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 846758101054357524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 1098999263142838308) (lf 10000343173)) (node (lf 32438747504683) (lf 100060390408208) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 102266795671606) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 8117233999950018412552) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13892706443) (lf 136352529055760) (lf 990895278289027120) (lf 13892706443)) (node (lf 62125695688721) (lf 6862972507520915324956) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832803989) (lf 138553498501216) (lf 14832803989) (lf 14832803989)) (node (lf 16712130745) (lf 9002956938666584981512) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416458889) (lf 1135014320159031342) (lf 936849884811231288) (lf 12416458889)) (node (lf 3825655849) (lf 954855485617012776) (lf 3825655849) (lf 3825655849)) (node (lf 123709890978005) (lf 1099000914557960212) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958111) (lf 81367081975828) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 1135023667417153620) (lf 1826971) (lf 1826971)) (node (lf 3825606689) (lf 8043735273822407524396) (lf 3825606689) (lf 3825606689)) (node (lf 6778560549) (lf 1004410481391730744) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 1098959680724369428) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 7674674288259443916838) (lf 11208417415)) (node (lf 1417261) (lf 116553870278672) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 116560715481146) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 747672308155727880) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 878297596123529256) (lf 945870276460675120) (lf 5570256915)) (node (lf 837769598262853778) (lf 1134992876326420508) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16577650887) (lf 860285394489851912) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 846753699786424332) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 927843788759089210) (lf 9002947960054632546364) (lf 14698111115)) (node (lf 67623924949035) (lf 8265096200508301541416) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 115461539381284) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 6936741465019331723284) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843361) (lf 1135039060579942512) (lf 1843361) (lf 1843361)) (node (lf 55531042054213) (lf 100067235512366) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128745) (lf 945863686705791044) (lf 16175128745) (lf 16175128745)) (node (lf 3375425) (lf 107756703318052) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 990893079265738788) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 1008898681950502928) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 1080959575597318190) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 122609640243282) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3408255) (lf 828755797172748330) (lf 13624254603)) (node (lf 59927477723149) (lf 1008922871206674448) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 1135023662652096584) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 1098953083654111240) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14295408773) (lf 819749701120606252) (lf 9002902918560800620594) (lf 14295408773)) (node (lf 7852204053) (lf 6862963506918730334248) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357961242) (lf 1004423672578670604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 1098955282677366796) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506840682637) (lf 13826023502) (lf 9002956972751445442630) (lf 121506840682637)) (node (lf 499771) (lf 7600878308063751618604) (lf 499771) (lf 499771)) (node (lf 17248821457) (lf 105015306240048) (lf 17248821457) (lf 17248821457)) (node (lf 3457297) (lf 6936804515414115024916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1098986069003108388) (lf 1089541)) (node (lf 31338833174537) (lf 1135001672419213328) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 8265105211006091182126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 666607514057605128) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 1597456) (lf 882806686598234160) (lf 95118293049477)) (node (lf 131403384971431) (lf 1135043453861691408) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 138552693194836) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577650871) (lf 8117414143935113560072) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 878304193596047406) (lf 7748515317645549535288) (lf 10134659209)) (node (lf 135802102669491) (lf 8855220874082240544808) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1004410478975811604) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 9002893890470824935436) (lf 2105595) (lf 2105595))) (node (node (lf 221207) (lf 1008919577168183374) (lf 221207) (lf 221207)) (node (lf 139100906021037) (lf 113261241024556) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990891) (lf 1004403883919212594) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 7748515297854340235284) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 828753594659766310) (lf 13221666949)) (node (lf 102816082665643) (lf 981884780365135888) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 116560447045686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541456) (lf 765686706262540296) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 927837190347636870) (lf 10940022812) (lf 909834881834975280) (lf 927837190347636870)) (node (lf 62125695672337) (lf 7895990175650529263644) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 8855392031758801862734) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114361) (lf 666609713886167052) (lf 16712114361) (lf 16712114361))) (node (node (lf 828750302433935496) (lf 963870386754863158) (lf 9003002001051137835064) (lf 828750302433935496)) (node (lf 466985) (lf 1116985074618269736) (lf 466985) (lf 466985)) (node (lf 121510733455517) (lf 105015306240036) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 882786895388770324) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564815) (lf 1135024766928781398) (lf 1564815) (lf 1564815)) (node (lf 1441222253529727008) (lf 9298113870836938735660) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892455) (lf 1004423675531460664) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 882796790993436708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3252619) (lf 7748515307749944885286) (lf 1122313)) (node (lf 59926672416811) (lf 138546787188752) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353743) (lf 138550948364346) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867093) (lf 7674593206973476683784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 92369916067880) (lf 990907372917112880) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 119857237147676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1004410478170505224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 990868890009763852) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 1098981670956924988) (lf 33537050976269)) (node (lf 103916399648939) (lf 9150593959243499175976) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 12818677796) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 846758097833033748) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 783712100156669968) (lf 417827) (lf 417827)) (node (lf 125358554259650) (lf 8264961095818015064110) (lf 125358554259650) (lf 125358554259650)) (node (lf 16711983273) (lf 1098986074036666436) (lf 16711983273) (lf 16711983273)) (node (lf 3506497) (lf 115454224236580) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 891816085010481188) (lf 1335429)) (node (lf 127005875364007) (lf 783720896249823248) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 116559910174766) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1099000919389798492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3539327) (lf 7674728333653995716650) (lf 13624369291)) (node (lf 11611226252) (lf 1008923970718318608) (lf 11611226252) (lf 11611226252)) (node (lf 8043744303020015894674) (lf 1135043453861691464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 6936804508817045258248) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 11544059948) (lf 9003001997752602951730) (lf 5838659603)) (node (lf 7852040213) (lf 7822194198753371848744) (lf 7852040213) (lf 7852040213)) (node (lf 138003542139083) (lf 122605478903828) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606975676) (lf 7305739392490930634764) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121508719730837) (lf 14362894422) (lf 9003002014245277368400) (lf 121508719730837)) (node (lf 4094124061) (lf 9150404810258172526636) (lf 4094124061) (lf 4094124061)) (node (lf 942183) (lf 107764957872176) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 8117396136133673811988) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 111057922768932) (lf 4630585349)) (node (lf 31339370061833) (lf 927837185984806928) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 8265123225404600696878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 6567707497755597504520) (lf 16040943791) (lf 16040943791))) (node (node (lf 94568470126730) (lf 116561319460880) (lf 945857082320945200) (lf 94568470126730)) (node (lf 1071961176664260774) (lf 7822176177757792567324) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916741) (lf 136353804124246) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515448) (lf 8117450172732132589576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237129) (lf 13087653934) (lf 7674737348549831868472) (lf 1237129)) (node (lf 135801968418983) (lf 7822239234749645635624) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 1004417076045676564) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 8117504218126684389388) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 1135020368882270286) (lf 1319067) (lf 1319067)) (node (lf 138551150198956) (lf 123156845821996) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990819) (lf 1004413779524010034) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 7674737328758622568468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 990883183661023270) (lf 4764803079)) (node (lf 129205167038635) (lf 1135007169977434128) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 136351656640566) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 846751500763168776) (lf 7718199347) (lf 7718199347))) (node (node (lf 44533509398541) (lf 981891931620196380) (lf 107759387836464) (lf 44533509398541)) (node (lf 7583703057) (lf 9297942725255005323292) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 9298167936022699835476) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 7231790286609372577804) (lf 2039993) (lf 2039993))) (node (node (lf 6107389979) (lf 1080963977066709046) (lf 8117450201319434911804) (lf 6107389979)) (node (lf 12416639145) (lf 117659019165736) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218653) (lf 105015977410596) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 990873288056274964) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 1135026965952036954) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 8855446056262632734764) (lf 581699) (lf 581699)) (node (lf 1892551) (lf 882810542942093372) (lf 1892551) (lf 1892551)) (node (lf 3506487) (lf 828755793682972708) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152082650513412) (lf 3449251) (lf 846770192460939306) (lf 9740205152082650513412)) (node (lf 33538124898317) (lf 14630469648) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429430990) (lf 14227767368) (lf 131956429430990) (lf 131956429430990)) (node (lf 112434676557187077582389332) (lf 7674611221371986198536) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 927848736896958504) (lf 1098999263142838320) (lf 12013756563)) (node (lf 7852204083) (lf 138548935098396) (lf 7852204083) (lf 7852204083)) (node (lf 16711950551) (lf 1099000913752653832) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 6789167508031340363788) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 113262784528456) (lf 7748569367438147846212) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 6862972516317008347180) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 860288695038050342) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 936830091722620948) (lf 3260675) (lf 3260675))) (node (node (lf 3020234789) (lf 10469212176) (lf 3020234789) (lf 3020234789)) (node (lf 1026937276495052932) (lf 837765193034842158) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131956832239784) (lf 1099000917913403462) (lf 131956832239784) (lf 131956832239784)) (node (lf 3195205) (lf 828760191729549348) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 990895278289027108) (lf 1335431)) (node (lf 8486322021408760414342) (lf 11543085072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328513094792527882) (lf 136351119769646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314407980) (lf 630578717843881992) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 24740152582155) (lf 94568939094032) (lf 828760191729549360) (lf 24740152582155)) (node (lf 1433647) (lf 1008926169741606928) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 131955220676686) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 7674674271766769500168) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237127) (lf 981879287706239020) (lf 7453331383668640809016) (lf 1237127)) (node (lf 31339772796967) (lf 8855211866882985787432) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 122605479002132) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 9002839847275296391180) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 499741) (lf 8043618180232095678508) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 114362027737136) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 7453331363877431509012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 990907372917112868) (lf 2483200005)) (node (lf 11342766217) (lf 1080959575597105168) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300559) (lf 9298167915131978907694) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 7305577260705321746440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 123158389325840) (lf 882808885621522480) (lf 3154255887)) (node (lf 3288719405) (lf 8264916049926136627228) (lf 3288719405) (lf 3288719405)) (node (lf 134705007206611) (lf 136354072559706) (lf 134705007206611) (lf 134705007206611)) (node (lf 1693423836756607032) (lf 8117504215927661133832) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1319061) (lf 1008901980485607470) (lf 7674755362948341383224) (lf 1319061)) (node (lf 9076653869361651826838) (lf 837761894499958824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 1004423673115541524) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 990868891083964428) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 1008922877850550356) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 8265069181109560524844) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 1098983324385181746) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 9002947938064399990804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 6936777503711955402790) (lf 11208302727)) (node (lf 8633913991695816810658) (lf 1008908577555300368) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192783) (lf 8855401025763917086774) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 936823494652755976) (lf 16443662515) (lf 16443662515))) (node (node (lf 82209907429036952849072136) (lf 1134996726765027356) (lf 108858899480624) (lf 82209907429036952849072136)) (node (lf 102816619585683) (lf 8855274910680699322396) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 860268901815189512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266875) (lf 9002677717688710758412) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698127515) (lf 1135014320695902262) (lf 8117459208518689669180) (lf 14698127515)) (node (lf 136351858475176) (lf 136350717116456) (lf 136351858475176) (lf 136351858475176)) (node (lf 9298167940976811344028) (lf 122608834625572) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056881) (lf 6936723450620822208532) (lf 1056881) (lf 1056881))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 6509830161) (lf 6509830161)) (node (lf 1630403) (lf 9298239971626505338924) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 105015977803836) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 1098971775351734308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1138699) (lf 3219847) (lf 990885382684278826) (lf 1138699)) (node (lf 26941055082509) (lf 16912449552) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618231379) (lf 16107044936) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 846751500763267080) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 1008898686447255592) (lf 7674674294856513683506) (lf 1220629)) (node (lf 3422855189) (lf 9298113862040845713436) (lf 3422855189) (lf 3422855189)) (node (lf 1843413) (lf 105012756086796) (lf 1843413) (lf 1843413)) (node (lf 68727329366077) (lf 801717702841729036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 123156241842248) (lf 9002956971651933814852) (lf 121506572230805)) (node (lf 138001260109979) (lf 7822203208151649861676) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695248) (lf 105014769352746) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211529) (lf 1098959680723877908) (lf 3211529) (lf 3211529))) (node (node (lf 56628003282983) (lf 1080949679992307728) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 8264979110216524578862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 122609103372362) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 936846584397053988) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 891813885987192868) (lf 155655)) (node (lf 100617059377319) (lf 92363808899088) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 954858784151896110) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 122609506025552) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3539325) (lf 6936804527508742930474) (lf 9597722763)) (node (lf 33538124849165) (lf 1117005965339246608) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953392339) (lf 1008922871206674504) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863588) (lf 945830694041813000) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117108525670547) (lf 1134999476013858856) (lf 846774593728774194) (lf 117108525670547)) (node (lf 7852236857) (lf 9298275991627431346204) (lf 7852236857) (lf 7852236857)) (node (lf 51133398278219) (lf 891817738975625228) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 936825693676109836) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914654638229) (lf 136352529055816) (lf 936857581392625734) (lf 103914654638229)) (node (lf 9224227824150619963546) (lf 9297942734051098345516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305041) (lf 1004413778987139114) (lf 15101305041) (lf 15101305041)) (node (lf 3293453) (lf 7674647256766074994708) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3408215) (lf 945863679390810148) (lf 1335443)) (node (lf 22542605918217) (lf 1008900880973791248) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 9298086850338686091310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 8117197971152999383048) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 102265520603152) (lf 97863783039024) (lf 9887652997285959254020)) (node (lf 11142328842871013457934) (lf 1135030259721961488) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 46734814781461) (lf 123159530176596) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 7305757404690416893960) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 9002857885863061717048) (lf 12282159239)) (node (lf 11437512781245968597014) (lf 783718698971414568) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675162) (lf 860290892853379092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 7674728317161321299980) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 16913031292) (lf 270359) (lf 270359)) (node (lf 4094009373) (lf 1080958476085690412) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 134153237332016) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9002857866071852417044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 134148204101668) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 12214255632) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717199) (lf 12214403126) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323012656) (lf 666607518889443336) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 103361341259824) (lf 11745222791)) (node (lf 3288703017) (lf 783712101901647900) (lf 3288703017) (lf 3288703017)) (node (lf 16443416773) (lf 136355548954736) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 9003001974662858768392) (lf 17249018101) (lf 17249018101))) (node (node (lf 1319049) (lf 100066497462326) (lf 9002947957855609290808) (lf 1319049)) (node (lf 8120639543) (lf 963862685005971496) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218715) (lf 105014500835364) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 801722100888141844) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 1008923977362178134) (lf 1237135) (lf 1237135)) (node (lf 8657510449) (lf 8265096202707324796972) (lf 8657510449) (lf 8657510449)) (node (lf 2007269) (lf 891817741928415288) (lf 2007269) (lf 2007269)) (node (lf 3244337) (lf 91262686642212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3228021) (lf 9002839861568947552294) (lf 13355901063)) (node (lf 26941055131685) (lf 123151745351696) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 123157785346106) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 6789149491433807593480) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 819747502097350696) (lf 990906273405468720) (lf 5570453523)) (node (lf 1089973376620322978) (lf 113260167282716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430036119) (lf 860288693024784392) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 882782497342259212) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 954865386523361338) (lf 8117513251714218213436) (lf 14698373275)) (node (lf 11584825526706189451290) (lf 8855392010868080934952) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794719) (lf 122609640030244) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 9002776801278559600660) (lf 17249018097) (lf 17249018097))) (node (node (lf 303139) (lf 1135043458626453624) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 7600878309163263246382) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999657) (lf 1004418178778546244) (lf 16711999657) (lf 16711999657)) (node (lf 3408193) (lf 108856349163556) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 101162317971492) (lf 1106053)) (node (lf 127005875314855) (lf 1080956277062172688) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 1116988373153153070) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250155) (lf 1098993770618060882) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3441023) (lf 9002839863767970807850) (lf 11476787339)) (node (lf 103915460059277) (lf 1080980466318344208) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605092909203) (lf 1080981565829988424) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748884) (lf 6789203534629336137736) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117108525670533) (lf 837764099630121004) (lf 9002920932959310135346) (lf 117108525670533)) (node (lf 4093943829) (lf 774711499716657192) (lf 4093943829) (lf 4093943829)) (node (lf 121510733439179) (lf 1098983321835044876) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224522429) (lf 9002812825677532119052) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719763613) (lf 14228414548) (lf 9003002008747719229510) (lf 121508719763613)) (node (lf 4094124077) (lf 7822239236948668891180) (lf 4094124077) (lf 4094124077)) (node (lf 15101206689) (lf 105015708942384) (lf 15101206689) (lf 15101206689)) (node (lf 3490065) (lf 7231952420594004721684) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3539287) (lf 936857579513495588) (lf 872488965)) (node (lf 31339370061861) (lf 819750793317302288) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 8855401021365870575662) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 6124985639985762959368) (lf 16175194319) (lf 16175194319))) (node (node (lf 774704907278172292) (lf 113260637044752) (lf 891813885987192880) (lf 774704907278172292)) (node (lf 131403384971407) (lf 6346436651858344083484) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045589) (lf 119861129461846) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 846751503984590856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376981) (lf 95668450951214) (lf 8117450199120411656248) (lf 12416376981)) (node (lf 101717107859607) (lf 9150368779262130241576) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817045) (lf 1004411578487455764) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 891789699281633292) (lf 2105591) (lf 2105591))) (node (node (lf 221199) (lf 1008919579315667022) (lf 221199) (lf 221199)) (node (lf 139100906021021) (lf 116559775957036) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 860290894866645042) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 8117450179329202356244) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882786900221427845) (lf 3228003) (lf 846767993437683750) (lf 882786900221427845)) (node (lf 96218878664843) (lf 1008906378532012048) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 117659958689846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 74770012209160) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854089) (lf 13087506460) (lf 936856480001851440) (lf 26939175854089)) (node (lf 3288670225) (lf 8264925057125391384604) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206549) (lf 8265123246295321624660) (lf 134705007206549) (lf 134705007206549)) (node (lf 2105593) (lf 6567707499954620760076) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 981884785264377910) (lf 1098979471933669432) (lf 1269787)) (node (lf 991289) (lf 1134999473396187176) (lf 991289) (lf 991289)) (node (lf 139103053766813) (lf 122607492284452) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 891794094777729044) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 1008926174237950042) (lf 1826959) (lf 1826959)) (node (lf 1441222253529661472) (lf 8855401020266358947884) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 6912794663) (lf 122607895412792) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 936839987327189028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 9002893904764476096550) (lf 40134926016521)) (node (lf 33538124898341) (lf 13825064976) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429430990) (lf 8043744288718243676218) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389599349) (lf 8117315064743311228936) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 107213658587176) (lf 115455969345584) (lf 14161191059)) (node (lf 4094107699) (lf 123155772080156) (lf 4094107699) (lf 4094107699)) (node (lf 15101255893) (lf 1004423672310235144) (lf 15101255893) (lf 15101255893)) (node (lf 16846250171) (lf 76973061996556) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1135014320964337722) (lf 7748524331441874059332) (lf 51129237020685)) (node (lf 103916399648923) (lf 9298167911833444024360) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 134153237332004) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 882786895388868628) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 819740897712504848) (lf 1368227) (lf 1368227)) (node (lf 116561454579844) (lf 8855256906177794457646) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712081577) (lf 1099000917779185732) (lf 16712081577) (lf 16712081577)) (node (lf 3522881) (lf 120952453464100) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 909830483788398628) (lf 1597573)) (node (lf 6715398561535624495238) (lf 819749693805658128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1477224663142154248) (lf 117659421818926) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13429788193594314408036) (lf 134153237332076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 107212852920336) (lf 7674737340853250474026) (lf 13624500363)) (node (lf 103365704237196) (lf 1080981565829988368) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929188018558074372242) (lf 116562057658446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 7231952413996934955016) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838659591) (lf 954857689941966892) (lf 1098976173398786098) (lf 5838659591)) (node (lf 11363716799950966112276) (lf 7895981175048344272936) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 7674674273965792755724) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 14631067738) (lf 1098992666073202768) (lf 121508719730829)) (node (lf 8389107771) (lf 9297978762848117375020) (lf 8389107771) (lf 8389107771)) (node (lf 942187) (lf 108864469516336) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 9002839851673342902292) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1098989367538040868) (lf 1409392645)) (node (lf 10920724719606218145800) (lf 954858784151683088) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 100949364644900102929432590) (lf 8855419035764380090414) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 6789068426640514777096) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 117660831105040) (lf 990893079265738800) (lf 774704907278172292)) (node (lf 1071961176664260750) (lf 6862963500321660567580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 138552827412566) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515448) (lf 9002893888271801679880) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1515671) (lf 927848737299611694) (lf 7748524324844804292664) (lf 1515671)) (node (lf 7010591510958326464662) (lf 7896026211044618059816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 945860935041040404) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 936825695555420172) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 963886881576763476) (lf 1319063) (lf 1319063)) (node (lf 138551150198940) (lf 131952938975276) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 990896933328093234) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 9002902902068126203924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 91266713255974) (lf 4765048839)) (node (lf 102816082649227) (lf 12482723856) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412361) (lf 138550679928886) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 882780298319003656) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398537) (lf 1008895937198424092) (lf 1098986069003108400) (lf 44533509398537)) (node (lf 91882494582086001678942224) (lf 100066027552796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426781003799) (lf 9298239993616737894484) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 7748299120674179547148) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 1080971125167358006) (lf 882808888305942588) (lf 10537361555)) (node (lf 136901614297257) (lf 119858042454056) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053717661) (lf 122608163455012) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034785) (lf 81371108507668) (lf 8658034785) (lf 8658034785))) (node (node (lf 270365) (lf 1080987066810892384) (lf 270365) (lf 270365)) (node (lf 614467) (lf 9150593961442522431532) (lf 614467) (lf 614467)) (node (lf 1892519) (lf 1004413780195098684) (lf 1892519) (lf 1892519)) (node (lf 3522871) (lf 846770192460890148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342520455) (lf 3506553) (lf 882798990016774186) (lf 11342520455)) (node (lf 59927477723179) (lf 15033171984) (lf 59927477723179) (lf 59927477723179)) (node (lf 131956429430990) (lf 14362001480) (lf 131956429430990) (lf 131956429430990)) (node (lf 139104933028083) (lf 9002776794681489833992) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 954870334661230632) (lf 134148204101680) (lf 14161240211)) (node (lf 4094058533) (lf 9298086840443081441308) (lf 4094058533) (lf 4094058533)) (node (lf 1843415) (lf 860268902083624972) (lf 1843415) (lf 1843415)) (node (lf 68727732019261) (lf 6936741460621285212172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280076) (lf 116561319460936) (lf 936856481880997956) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 783720897994670124) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 1004413778718703654) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 945837291111579668) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 927827290380009488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 102266258800686) (lf 1630279) (lf 1630279)) (node (lf 136354878750888) (lf 1004417079669555274) (lf 136354878750888) (lf 136354878750888)) (node (lf 3227973) (lf 846774590507466788) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 103361341259812) (lf 1597575)) (node (lf 8486322024707295297670) (lf 927836086473162768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 138550143057966) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788191944845590572) (lf 6789032397843495747592) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559941) (lf 107213926793232) (lf 846774590507466800) (lf 15944059559941)) (node (lf 26941189349415) (lf 1080983764853276688) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 136353267253326) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130791) (lf 7748461248061741924360) (lf 16712130791) (lf 16712130791))) (node (node (lf 1499287) (lf 1008900885470511148) (lf 7674692312553558081592) (lf 1499287)) (node (lf 30239992635415) (lf 9150359772062875484200) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 860285395295158292) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056891) (lf 7674692288364302270476) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 16107462768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1024061) (lf 8264979109117012951084) (lf 1024061) (lf 1024061)) (node (lf 1990885) (lf 122609640030256) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 7674692292762348781588) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 115455969345572) (lf 4630683653)) (node (lf 12416524425) (lf 1116988373152940048) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 9150666020136072118318) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 7453151213295266594824) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 131952334995472) (lf 909830483788398640) (lf 5301739535)) (node (lf 3288719401) (lf 9150359765465805717532) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785941) (lf 138553095848026) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130805) (lf 936823496532164616) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416360585) (lf 1008913530592428078) (lf 9002920936257845018680) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 102265856147496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 105013293449236) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 9003001976861882023948) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 1080980469741125716) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 8855364991469339918380) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 1099000916571226162) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 8117513229723985657876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 9002812839971183280166) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 1116994970222805008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412305) (lf 9150593966940080570422) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 990866690986508296) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1098987168514752560) (lf 1204243)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 1004384089891045384) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 765688905285795852) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 107214866546746) (lf 891816087560699964) (lf 12550627475)) (node (lf 1531963) (lf 138549740404776) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 111063492804644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056865) (lf 7231871355800711905300) (lf 1056865) (lf 1056865))) (node (node (lf 794657) (lf 1135030264486920288) (lf 794657) (lf 794657)) (node (lf 1663171) (lf 9298276000423524368428) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1099000917242314812) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 97859890708516) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3375485) (lf 93465736511530) (lf 2885787659)) (node (lf 59926672416805) (lf 954876376337989648) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438020456222141603906) (lf 16643981384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028053) (lf 882780298319101960) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704491029) (lf 1008913530189774888) (lf 9002839868166017318962) (lf 5704491029)) (node (lf 7852154917) (lf 9298122869240100470812) (lf 7852154917) (lf 7852154917)) (node (lf 2040021) (lf 860285394758287372) (lf 2040021) (lf 2040021)) (node (lf 68727329235005) (lf 828739301008605196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386186381) (lf 123158389325896) (lf 9003002007648207601732) (lf 103914386186381)) (node (lf 138001260044443) (lf 7895990184446622285868) (lf 138001260044443) (lf 138001260044443)) (node (lf 12986944728738600452128) (lf 860285396771553322) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293449) (lf 6789203541226405904404) (lf 3293449) (lf 3293449))) (node (node (lf 56627600613383) (lf 1116978477548142608) (lf 56627600613383) (lf 56627600613383)) (node (lf 127008023109831) (lf 8855274920576303972398) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 1098989372571549770) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 97863783039012) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3162443) (lf 909828284765110308) (lf 155659)) (node (lf 96218610196615) (lf 11274616848) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177349128326) (lf 963865983540854830) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 1098992666073096272) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3359103) (lf 7231952432688632627242) (lf 10403029131)) (node (lf 59927477723173) (lf 1135020364117164048) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361361107) (lf 1080980466318344264) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863572) (lf 990866690986606600) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537312389) (lf 783720904101576748) (lf 9002857882564526833714) (lf 10537312389)) (node (lf 3825508373) (lf 6420241649148895789096) (lf 3825508373) (lf 3825508373)) (node (lf 67626206978131) (lf 1004417075508805644) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067049149) (lf 990868890009862156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506840682645) (lf 138551552344136) (lf 9002947965552190685254) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 819749695013699628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821469) (lf 1004423674591936554) (lf 17248821469) (lf 17248821469)) (node (lf 3326221) (lf 7748434233061047418900) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3424599) (lf 990899676335603748) (lf 1597587)) (node (lf 31339370061863) (lf 1080958476085461008) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053955576127045770) (lf 8265096203806836424750) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449731119) (lf 630578721870413832) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997286160605188) (lf 13086818320) (lf 1098976173398310960) (lf 9887652997286160605188)) (node (lf 11142328842871013425166) (lf 1117024657037197328) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 64327135158293) (lf 131955623329876) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781975) (lf 7453331357280361742344) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 7305793459875714990136) (lf 14429642887)) (node (lf 101717107957927) (lf 95668786282536) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1004406080929234964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 7748515293456293724172) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 954876383787122766) (lf 270351) (lf 270351)) (node (lf 8389107741) (lf 1116987273641525292) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 134155384815664) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 765703199339659302) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 927841584031383568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 1116992771199664182) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 9002677715489687502856) (lf 16175194321) (lf 16175194321))) (node (node (lf 13892706439) (lf 878296495806578716) (lf 1098981670956531760) (lf 13892706439)) (node (lf 3288702993) (lf 95667980976156) (lf 3288702993) (lf 3288702993)) (node (lf 14295802005) (lf 138554572243056) (lf 14295802005) (lf 14295802005)) (node (lf 2040053) (lf 1098953083654602760) (lf 2040053) (lf 2040053))) (node (node (lf 1515681) (lf 12215148598) (lf 8117513249515194957880) (lf 1515681)) (node (lf 3825655849) (lf 1008898681950765096) (lf 3825655849) (lf 3825655849)) (node (lf 123709890977949) (lf 105014769303588) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 828743699055018004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1080981569252753494) (lf 1564823) (lf 1564823)) (node (lf 1441184869865881632) (lf 8855392013067104190508) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1876165) (lf 1004413779926663224) (lf 1876165) (lf 1876165)) (node (lf 3309873) (lf 828753594659684388) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 846767996659007526) (lf 13356032135)) (node (lf 33538393350187) (lf 131948912115728) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192721) (lf 131953878499386) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 7231871349203642138632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 878301994170105896) (lf 114356457701424) (lf 10134659219)) (node (lf 1089971177395601554) (lf 116558702215196) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164759) (lf 1004403881100640264) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 891789696731217932) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1008908582051905594) (lf 9002956967253887303740) (lf 8043618171440365453450)) (node (lf 11585104750433446281242) (lf 9150539916047970631720) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778331) (lf 120959097602084) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 801722100888240148) (lf 17248952545) (lf 17248952545))) (node (node (lf 319523) (lf 756690501989793808) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 7822239238048180518958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081637) (lf 1004423676336767044) (lf 16712081637) (lf 16712081637)) (node (lf 3440961) (lf 111055640854564) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1098979471933243428) (lf 1138821)) (node (lf 127004935774343) (lf 1116985074618007568) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 1135002771931070510) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1099000918718709842) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3473791) (lf 846770195682263082) (lf 13624270987)) (node (lf 103365704237196) (lf 1117009263874179088) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605361344659) (lf 1135030259721961544) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 6936777487219280986120) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 94568939323436) (lf 9002947954557074407474) (lf 954848892909928580)) (node (lf 7852236837) (lf 94569274638376) (lf 7852236837) (lf 7852236837)) (node (lf 138003542139091) (lf 1099000914021089292) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664395965) (lf 6936804511016068513804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 14228676692) (lf 9002947967751213940810) (lf 103914386137229)) (node (lf 4094124061) (lf 8264961094718503436332) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397716005126304) (lf 122607894986800) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522833) (lf 7674674278363839266836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 108858899480612) (lf 1409359877)) (node (lf 26940786647049) (lf 95662343831568) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 9150548926545760272430) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 6272559592575707807752) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771370446980) (lf 113262784528400) (lf 909828284765110320) (lf 85771370446980)) (node (lf 131403384938639) (lf 756690504137375772) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 123159664394326) (lf 64327135043605) (lf 64327135043605)) (node (lf 2039929) (lf 9002857859474782650376) (lf 2039929) (lf 2039929))) (node (node (lf 1237141) (lf 107214061240366) (lf 882806689282687032) (lf 1237141)) (node (lf 135802102669479) (lf 819747495990444072) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 909832138022010900) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 9002902897670079692812) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 1080977171206242382) (lf 188431) (lf 188431)) (node (lf 139100905906333) (lf 117659287601196) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925283) (lf 882810542271004722) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 882786898073387028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3309923) (lf 882796790993518630) (lf 1105927)) (node (lf 129204361732267) (lf 1080963973643681808) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 123157516910646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 801715503818375176) (lf 7852679251) (lf 7852679251))) (node (node (lf 26939175837705) (lf 954852741669879836) (lf 945863679390810160) (lf 26939175837705)) (node (lf 7583703081) (lf 8855220867485170778140) (lf 7583703081) (lf 7583703081)) (node (lf 134704470204565) (lf 9298140914424935563348) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018041) (lf 6789068428839538032652) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959660571) (lf 1008906383028650038) (lf 7305793462074738245692) (lf 3959660571)) (node (lf 8120639529) (lf 113260972589096) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 105015708942372) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 936830091722522644) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1441222253261226016) (lf 8265123224305089069100) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1958119) (lf 1098983324787834936) (lf 1958119) (lf 1958119)) (node (lf 3408183) (lf 990883183660941348) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9002956955159259398182) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 14227767312) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097870) (lf 8855419042361449857082) (lf 15034097870) (lf 15034097870)) (node (lf 8121131093) (lf 9002758780282980319240) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 11275624488) (lf 1098993765584617520) (lf 12013723795)) (node (lf 3825623077) (lf 131951865233436) (lf 3825623077) (lf 3825623077)) (node (lf 16711868629) (lf 1098983321566609416) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 1098955282677268492) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1335368) (lf 9002902928456405270596) (lf 51131384569877)) (node (lf 138001394393267) (lf 9298275998224501112872) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 134155384815652) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 891794094777827348) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 837755296490422288) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 9150404811357684154414) (lf 125357547602052) (lf 125357547602052)) (node (lf 136355549855972) (lf 1004423676470984774) (lf 136355549855972) (lf 136355549855972)) (node (lf 3547567) (lf 7248150564) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 936852081955274788) (lf 1138823)) (node (lf 8486322024707362447522) (lf 837764092583575568) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663051) (lf 123156980039726) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 5460866824533992112136) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 92369915805712) (lf 936842188229836842) (lf 7453250302387237781643)) (node (lf 103365704237196) (lf 1117010363385823248) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206032956583854226) (lf 119860592590926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 7305739390291907379208) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 954870334929666092) (lf 7231970454783723536440) (lf 5838921751)) (node (lf 11363716799950965997588) (lf 8043555127638289121320) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 138003542139035) (lf 860280997248581652) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606779068) (lf 8117396131735627300876) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6936696433977169445004) (lf 14631329882) (lf 9003002015344788996178) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 102266124582956) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 111063492804656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 7231970434992514236436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 114356457701412) (lf 2483134469)) (node (lf 101716168335497) (lf 963865983540641808) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 8855446057362144362542) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 6936642379230459625480) (lf 16040911023) (lf 16040911023))) (node (node (lf 94568470126724) (lf 119859854393360) (lf 101162317971504) (lf 94568470126724)) (node (lf 1071961176664227982) (lf 94568469331996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 123159932829786) (lf 14295916693) (lf 14295916693)) (node (lf 1693419988264583224) (lf 9002902895471056437256) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10805747849) (lf 954870335063883822) (lf 891813888537444408) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1004418175557320724) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 9002947933666353479692) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 981901277938794580) (lf 1319055) (lf 1319055)) (node (lf 1135011022429847708) (lf 136350985551916) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876069) (lf 1004423675128807474) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 909808495837659156) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 1098969576328527910) (lf 9597689991)) (node (lf 129205167055019) (lf 927843783054671888) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434569) (lf 8855392018564662329398) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 891787497707962376) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 1008913529384468508) (lf 936857579513495600) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 7822239228152575868956) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 9298167939321234718810) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 8117234002149041668108) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 1116992774085738550) (lf 9002893916859104002108) (lf 10537361547)) (node (lf 16711622839) (lf 123156577386536) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520916) (lf 107764957872164) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056889) (lf 1098959680723779604) (lf 1056889) (lf 1056889))) (node (node (lf 6509830173) (lf 1080987068958376032) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1004418178241675324) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 936842186350477348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342520453) (lf 3539321) (lf 891806189405732906) (lf 11342520453)) (node (lf 59926403964941) (lf 16107044880) (lf 59926403964941) (lf 59926403964941)) (node (lf 16107962577) (lf 14630469704) (lf 16107962577) (lf 16107962577)) (node (lf 136905641320661) (lf 801715503818473480) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 963877533915988008) (lf 6936804531906789441586) (lf 14161436819)) (node (lf 4094058517) (lf 8043735265026314502172) (lf 4094058517) (lf 4094058517)) (node (lf 2040023) (lf 1004384090159480844) (lf 2040023) (lf 2040023)) (node (lf 70926889492541) (lf 7674611223571009454092) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86322065875085) (lf 117660831105096) (lf 9002947964452679057476) (lf 86322065875085)) (node (lf 102816351084699) (lf 95669054717996) (lf 102816351084699) (lf 102816351084699)) (node (lf 70925010313297) (lf 1004423674323501094) (lf 70925010313297) (lf 70925010313297)) (node (lf 3293443) (lf 990873288056373268) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 963856087935844368) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 7600896323561772761134) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549855912) (lf 1004418179181199434) (lf 136355549855912) (lf 136355549855912)) (node (lf 3260741) (lf 882803388063301668) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 1098981670956531748) (lf 1204363)) (node (lf 1384489) (lf 954857684640038928) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 7896134300734210031662) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358828) (lf 6936606350433440595976) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957921293) (lf 107214061027344) (lf 882803388063301680) (lf 24740957921293)) (node (lf 61026184060971) (lf 1135026961187029008) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327672045651) (lf 138552290541646) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 828737105475076104) (lf 16712130775) (lf 16712130775))) (node (node (lf 1761431) (lf 1080958479508570156) (lf 7748479288848530505784) (lf 1761431)) (node (lf 65424633258023) (lf 9297933724652820332584) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 1004400583371014164) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 846753703007846412) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 16107724912) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 11543314476) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 120959097602096) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 7748479269057321205780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1098993765584617508) (lf 4630814725)) (node (lf 101166412513416) (lf 1135002771930857488) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858267791) (lf 9298239972726016966702) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926084186161) (lf 7674512142180183867400) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5301985295) (lf 131954482479120) (lf 936852081955274800) (lf 5301985295)) (node (lf 3288719377) (lf 9297933718055750565916) (lf 3288719377) (lf 3288719377)) (node (lf 14832804037) (lf 131956428636256) (lf 14832804037) (lf 14832804037)) (node (lf 16712130805) (lf 9002947931467330224136) (lf 16712130805) (lf 16712130805))) (node (node (lf 1220745) (lf 1080971124630487086) (lf 7748569360841078079544) (lf 1220745)) (node (lf 1515577) (lf 8264979106917989695528) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 122605479493652) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 1098955282677858316) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 1080980471888609364) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 9150512896649229615148) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1004406083345154104) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 9002956945263654748180) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 589840) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434513) (lf 9298276005921082507318) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 74774038741000) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 774711505823563816) (lf 936859778536783920) (lf 3422724115)) (node (lf 133602945163411) (lf 10469572636) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650899) (lf 105012487553032) (lf 16577650899) (lf 16577650899)) (node (lf 16980599027) (lf 76969035464716) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 12483584058) (lf 9002902924058358759484) (lf 14698111123)) (node (lf 33539064487979) (lf 7822347321140702724136) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763703452) (lf 122609103093796) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 7748380189865518874644) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319069) (lf 1117024659922944112) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 6863008546213539004462) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 891820491177246788) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 101158828245028) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033271307) (lf 3391869) (lf 6789203553321033809962) (lf 5033271307)) (node (lf 33538393350157) (lf 963883575726948368) (lf 33538393350157) (lf 33538393350157)) (node (lf 102158438002440724053245970) (lf 16912449608) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205973) (lf 891787497708060680) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10182981046450943836164) (lf 1080956280485314600) (lf 7231970451485188653106) (lf 10182981046450943836164)) (node (lf 7852154901) (lf 8265123215508996046876) (lf 7852154901) (lf 7852154901)) (node (lf 2040033) (lf 860288693293219852) (lf 2040033) (lf 2040033)) (node (lf 68726792364093) (lf 846753699786522636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572230797) (lf 131952334995528) (lf 1098986069003436100) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 8264925065921484406828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 860288695306485802) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 6936777493816350752788) (lf 3326217) (lf 3326217))) (node (node (lf 88858040197222780681601030) (lf 1134992876326060048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151111) (lf 9150422825756193669166) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255283307) (lf 1099000918181838922) (lf 8255283307) (lf 8255283307)) (node (lf 3211591) (lf 1098976173398310948) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p37995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1141f852e98ae215b428052e78baa17d2972c62b0c5216d2971c3bd023a0cd2970c5650eaa15fc35892df908221c64398870a5bb15940eb853b0afd4b6e2ea85f0a5b33f048be84a5232d4b5e39687350e2112563328494a5ab055c0548196a0df1d84389506d9ec241bc252906ca5a7350c70784a51bd94b4686a8f7b094a43ba24ac0f709294b3e3b09239257616d2966c5650eba15fc92183cca5970f7430785b487070eec1c152c9836606f40a547bf8fc21efa963c1bb0392052a962d2b92587077c0de819aa58303b424b52bf80b6086a95ec56f0ae2124295dc5dd0bb21d1a95cc1df02954ade140828b1dbd4ad61ef80ed09294ace37283829ea74acc7a8849d1ea54ace25584a5207548e63b09238a5630f7c24a477d90761df2957c11d06754ab61ed85d3080d4aae86e90e1085e43a2954d16f22e210bc8bb52a783da175410b42a781760a9a1c2c3bb07094a961dd86e507094a8e0ac819ca543183c04a825ea53f154c23b529d8e9619b438042b7877e0ada94dc2751e114a6615992978c6e18cc2da424983d201f412447b984ee1ee294ad2951cf2034477e529581a6035470e52939972331c2978cbea5231d34380528f80724a2a946c1e901060922945c5bb07d11ee62dd860307a207a403e803904921ee41f447f990761fe23c8c83b0f214a26387928789821a1a942c7fb0f271f843c94eb39d823b142518eb2a507168c2d286f0a503166c2ce86f0a3a7177c8e9527f81fa05ca93ec4670eb2189493dc84324f3218442f8644a4ef189416180bb054949d63a883ca8e3702a438d805f005149ce1e885bb07c949c67f18641204549be928875f0e8d1b0e36186cf0e8d49b60418246a4d709341278428a4d32ecc3098cc2a2ff49a42e085bd22fd49a681485b920553f2e11782291f95499e7f18225209d1fce07b84988ef71dec3f9526580660f92931c3db00c2032420552618052476c16f8338a4bf022c212525d82b6055c212525b8ae2477492cc02902aa073a92bc7e30f8322243e052559e8608947ac525391021e5a928c6e10dbe16d2927cab70a622ec205bcfe920a2089474140b38166003c05b421983da0862926c08b084d474e0f691d2a4971b8c2a68716889b15cc064844ca493022c21452478dce121c29252458aca0774920858124871fac422c847108949060ee83cea47f011c0738028a47b1b740a98366a4770eec37692398c521d1a91bc56f07761bbc3a343ef80960fba91ac67d0e2948ce33280f705cd068632a85b50d3a1a220cfc19f03660682918c1f500e221ee3d4877b90f61dea917c62f0c9548b60298072a4571b943a352298ec21c42913c1f5244b1644911c8550f55488637c861ca43f00b406880a0a43b167c2cc8406a437180430c52198c0609dc30c5217815a05dc0c181cea42b0dc40e7521387ca1874908c7f510ab21ac42a520d831202b23dcd20d0f71483e35581290671483643c87f0a41718f42384807900e21e43d352098046003c1f75207826e04ac0e752058b7e00f425783e8a407198c37782e8a4031af43628746a3ff18b432551fd836e06d415b873d067547ee31782b6a3f31ae43e6888910d947de37185249c4f47dc13e827b1c4d47de70c82831cbd47d604480aca3e717bc8f7c6c10d9a1d1a30fc3dd23dd186e2ea8239065a018c10d45918c3e164430d51f18c0218728f7c60f012a109a073c0e901ce073a226c63908990ad61df82b4a34b15cc31c84508e3705dc0c180a9039e039c8d247198e321cac38d51a583da02bc0148177030646928e3c1f1238d47962b9844c90b71ca432288871112216a3fec879100d1db63b687fc903b0f648f2480990f21ee23b7c76f10111ffe08f81ce8eeb1dd440e476f8ede1ffa8f6c3d9098e0fb23bcc7790f791ece43d87b2a3d717142e3902aa3cb17248f251e987b2171c1f751e5899e0fc2158c3bf056120360198031005a00ac8f291e31dc91de63bc880ca3cf0f641f851e58b8e3b923d8c8790f61478e1ec83ee8f7721ac3dd51e181da12dc08751df90861e2e430878aa3bb048c0938028a3b704940908028a3b3046c08c8028a3af1b8c0ad8524a3ab02ec15f80daa3a7019c10d468d81d60b9a343c68d0b3a1a1a59cc34d06820d2c59c51d19df23bc4144907c9df309f413d82651df1473e76f8fef04ee3f428e6c1ed055209628e5d0451fe20a0c77751c9851209f47854b9b87320e2c5cd8b9d0a5a2e628e3c0eb0cb60b9a8e2c1b5037a06728e1c15702b610a28e0c1b7037e06728dfd14b061e402a8dcc4a9093a45220fac1e503e946d60f685a505ba08728d5d1b9235646d28d6d1ad237e0bb41808ffaa37f440c1779016a35746ac80f82ef220d46e68dc830505da0c047ff51b7a36e0c141808ff0a37b265c23d8992a3570bcc1848ff4927f46ac49f82bf117d46ee7f082fd213946d68da91b9a3720be41878ff2a373403c17a90fca36f3f7c18790b8a36b400487b82fd224946be8d791b1236731e42338a5ea363118422b8c98a35f32fc53b846318f546b687d900905ea44728d5c2c105a6227a8d4c7330e62469e02f91a580c6073a8d1c2c105a628f21f9c04907e54686023810ea33f467c8d0802d00623b228d0d19f1c5600dc70b519f805e00d401d8e18a33b0a2c14082751de1466e13a8281050e3f428ccc1dd0795) (ReplayFast.packedGroup 6 0x1d3c2c0527d858649f29c0c6d906d14dfe3b3858ea6fb17248f347ff8ae21ffa9bdc86b0fc920164028842a6f3041c0808028a6ef209c26d5375908a15ea165c09f05954dce02483eca6e30ac415b863304bd4dbe3d787faa6db477c2c142cb859602ec12180d924ee1f043c4536b838a052a9b4c4fb0d114d9e1278610a6cb476c19d5363817e10d29b0c1e30b1d4d7e3778528a6bb0fdc9adc699022e136a9acc11d06714d5e15f80bb26a14d561499353808e02ba9a8c3cd26560362442c24b05691e763ce88849def0a2477b534f82a61b741b4534d85b60cd29a5c26105254d261208292a68f016c10c53458baa08629a1c1e10aa6163a9a0c15b0a4d4cfe2539172a67b177c204533ba446187299cc1df0212066299bc1650dde149a99ac36904820ad2999c1d526594cc6994932f8fd621142c1532d8eb60f32995c78d0fd54ca63ae83cca64f1d741e69325a4861602991c5c50be94c8604580b4a63f188c1fb8434a63b1fb4431531b87ee105298cd2b700f14c5e0a886d708f6142a98ac62f05694bfe31c82b4a5fb174c2fa52f18b8e0faa3fbc7750fed4bb6435883ea59f477c06d47bf8fd6211483547a58f7e1e9295bc05700b2073a957c1b110a14a6606c86430f1f1e3c431528b9fc616fc7f8526d89463db2935c0c10561499e31782b2a4cb1f7c424526181ee19941745239801a0064087523583da4b3a38dc0470e3548861df92fc8f2b14d43ca5217808e485a909c3bd24c148361e89212a3fb1a5497851d5877a4aba7e5c3bf2531224e7e59266912316e4910488f87764bfa446c56725d92226370923891030a1c95b487f87a24a2a43cc3d124c921ce302926c90c30f749354847837247f241dc041241920d63af9234848b07a4122424783d2091a3f7c1d923a916062b285808407079c101420183ce08020ffc1e703fd106e1ea841a87cb0f441f243e987a20fa223fc3d708fd0fee1e983fa88fb0f5c23e448387ae120a219c56b08651e863f787a08fdb1fbc3f647df8fde1f7a3eac7ef0fa91e3e3f7878e8363211c0d8479b908e1e6a40ac84710291f8642388348f1b211c3c647af8fc21eba3c3c7e10f0d1dfe3f0877e801720ec0054839907620e240bc83b102d1e1641d8784903f20ec40f485f90c2217a409c8611025201643088048f9721cc3e5482790e6209a401c873100521ae440887e9063220441847d991021f623e4c8810f912136444884c8eef22243bb482f911220ba411c8891045203e444880e8faf22243eb47cd91121f32405c86b10151f1643587c48f0721ac3c1484b90f2212a3b5c8790ed5206643c88188e53223c394488b91261ca2443c88b0e5121464488728909f2234394484d910e1ca22cbc84d0b2d212e42585968f4b21442cb47a3909e165a0d8c7a303611e863d281b08f3f1e840d847778f3e06c2005c77700151dce3b9800a8ee31dc4005476b8ed6002a3cbc1d70aca160441f88810f2e053c0b9887f0db21c0441e88890fae0bfc1b3450b8ace142a26bc56909ad13662b484d889b715a426d44358ad610d220ec3d5083910661ea841889030f5c240457f8aca15fa2bdc5650af515f62b2857ca0d7077483552eb87764baa1f8c3d907e147de2b791f6a57f07b495f43f387b20fca965c1ef25954ace1dd92b2a5830f7c96053138b8e40a2920c75d24814a36302928ca4bb0f7492e525f87ba497a3f9c6650fe549261ee9248a40b0f44902520383e2480a926c3dd24990fbe1ec83eea48f15bc92351fb877e47ea988c04923c5475e2a691d6a3db012c8f642b3877e0aca15cc3bf057111462b9845084b307bc12c425d83de097212dc1ef04b54c3e1ee83f28a4315bc29043ed87b20fb21f5c3d907d510ae1ee842a884b0f74212442387ba108a346c1f10d19112e2b9844a889315cc224444f8ae6113a19bc3bd066d0cee1de833a867b0ef419e449187be12421c3c3bb070d0e061dd838086ff0eec1bf421b83da086a10bc1ed042d08760f6821c84bf07bc12f51cd811a4732171c1f105c50b9e0f882e689330f7c24c449387be124a10ac1ed042910261ed840889d715c42754335877a0cd219cc3bd06710bae0f882ea85cb07c417242e983e20ba2130c1ef04c1102e1ed840a880f0f6c203440387b6100a202c3db0809109e1ee842688530f74214449787be125a294c56f0a5114962b785248a4715bc29145278ade149a8e1c3dd2385163e2b6858ea5f70f6c97d52f586ae4bd295ec3df25794a860f792a0a46707c4919520f877a483a986c04923d1186e0f6861a903b012c40e530b8b8a1a12984c05f04314c1e0bc81cea60b00f41f3530389921a1a980c5a50d091ede43987b69057211c41547d190e61f4297fc24b06fd41b60ac81969ebb3d7483652fd8e8e0abc0e752fb80ce177c20552f9818a030401443e787a20f9a97bc5a7003a086297ac3bd0d42047419c506b8aca1d742bf4f5f9eee430c0b58f06892b0f7c24a4f5d9eba3d7c257906a9ebb129c2518f5ca5e7053c0b95179894e45e2978c7550ad24bb423d882f10622224440883d104a4bc42bf4795829e15a4976847b105e20c444488810f2a20940b992f1834a1362977c7550a764b740eb884902e61e763f7879ca59b077496652ed82a61b7423d850aa5d71b941c04f539ea640947a584a1204d160e2b2858287e3)) (q (ReplayFast.packedGroup 6 0x8e411d94791afe37041848d569b830ef41df85d5043a005c027800d254e087c11c823b29323704a6a84a90612359aa6ac5bf29aa535c3bd94d90612536e6a480cf19f1536633483bb077a02bc0c7941ca9af103c1848d58a9ab0c2466f54d18f5a1fe41f44dc1877a0efc2ea821d0032013c00692a7043e08e411d94991b8253440c884c3021d534e3be806e8ef700cc3bd54d18b7e0c246ac8d4919be33e4019840f019e1dee1f3877b00e1370633483bb077a126c0878193283935fe1de83bf254e08e46e083bd077e4a9c11c8d8d047633946a7803f043e52646e2840f0b8652cc1318265292a35fa946c3bd077e4a9c11c823b28f11e9630287a52519533e019877f0ff60f92a4ac3bb077a0efc12d949504b1533615f8b06a997161423954c98a1a1242a63c5ab0d0953163fc887ea9870eec1de83bf29830b9417185a5003208726d8c3bb077a36c2a5fc3bb077a37ac6bc8dae9be309841484db19b6235e46f854bd81120982a5dc195052152e603e80a0a96f161423b54b585de3702a59c1f50f5a1fe41f254ab80a652aaa58c60f012a0982a57c879295b1fec3bf8072a9571df4039549f8b8e527aa54c00d23c5529e15f8c12a94b28c41608a76a947168c21354a19056136aa4fcd15077a0efc8f1800d0baa0872a4ec0e10c9e11fa918c0cf04f648c2905c42d2415526e39d81c1096612fc2925499877a0efca4bc5df00ce0872a4ac5a3002e0872a49c017015d52463d387ad0f561ff43c288550836028422f8618a91f01fc3d687850149523621b861ea9171374a44c05d0811521e0418605083952162e483eaa9070eec1de948181ee1994175547f8b8e51a2a3ec8550c2d35161dd83bf28e1345668a8d44a8f706543885479838e06e40a54d798cb60b926b9d399014935c603e80a48f071e0c3d54d159af235c417d8d1505de35caa3bc00300dd51d62e28688a8e706448d0547181120962a33c5c7038e06e4a33546f89ba4ad2a36c4dd28d7174c20443f18b9213141f84d7987760ef417293ef0cb634541898d78a8d301148f15467a3ce4ee4025814aa8cb477ca214d73828235caa31c39d24e9518636c884ca8bf0e4408b869905b20d0419192750f9a1f8a9a8c75b03b20b4c9a8545da6de07d2a2dc5a5080e1232a2cc1ef03da0aca246c48d09d5197e331865ea8af1a5c16c8345064151567c7914506264022a29c34d0cda4512a28c58508dd4f3601492f92799513e2e49310a89b0ad415b824f041216d2a25c6950d614e4e312846505861912414c0bf27251c8605e88291046204c41e84350e42510aa24c1650dde14929f6c74f27d94cae99583cea54b0eac95254478d520cf2a22c75d288546a639791a9056d510e0ed84630b05510634c811706491f6e3e887daa87f4074756822f218950f63ec8886a877170c1f354398a5e32ea3ccc85f0f3148fe04481ef247d334e29b853519a550dea1b8efd04fa3b82a1bc28905063f7a934cf1904f6403255fd269197d2ae655c8bd10a622afa55cc52f0a7a2ae2a1ac12909d550ce34a86b4a86305540cb542f81ea03c40e7542d85064102a15c19d2546055c12f4c6f8db21b5c6375429877605640e754278a8e163aa12c1590709508e395864aa84318e4064844ea7b3045c9ec541f871a090c9a7541da7de46aa9cec3ad27394ca60ee9328a8373304a0cca7908c631f2a0bccc508c231f2959c159256550561a08a50a827196c34454118aa60784951527783b249dc3ad87c10fc60f3aa07c1510a6a49fa2fbc5f70b3217e29d0c1592741218631c92ff01920adc43082070412102422852998eb2076c94c41b1822e1a640d887d3064550360628211056d502e081810b00514db60ed936d01b5502602080aca7eb4fd40af82e2a80f04240cd540588e24f7e31c93dea8074bfc23854018562071419e53f5a4664fd417253ff802202c29fec60d04bd4fee238858ea7f30bf474553f7998214f457853f58cc614929f9c81310854fc616c923ca7d7045c9f553ef81d60b8a9f6c57f25db4bb438053eb8ad21a6416c83230faa222a9f4c0bd0176308a9f3c49909a14f9697c82b6a7c70f7c1ee8522a7c30b6484e53df81920ada9eec24324ee1f0c1b453db82b2066a9ecc69906454f5e22692a125fd4dde9bb8810a7ab057c0e753d38a4e06fc8f253c98e5a1cbc9e447c38fb21f0a9e8c04723e94f3e02380ac8f2f14f43cb53cd849a0ad2088c7d70eee0d9c08882d70671142e0a8850aa797081415982b10e7a4f1a9e4c205056e4f1e0e2833aa78b1edc11a434383f20d0c82552ff81924bfa9e1c0a127831e1c3fd4771883a202c3b853bf8e761c5a9dec1e126fd4e461dd9390a777010c95b8028a77301141f653b780ca13942ed8408899f133c8f3532783ba4c9a9dac59b0b561a229d1c25127454ece4138840a76320c441f53af879a05d60ba879b0fd54a6631180bd25314d0e3b19342a75b1d8491753aba6ba208c9d4c83d0b054e9e08f84eaa74b08449d1c2db00514e8612592a4a703053c9c0539f82aa055c0145381872e4e029cec15925494e6e39687350e2d4e663c38858852f098414b53978dca1c5a9cac6a30e8d4e4e3138432a7231ba41c1865f8cbe1d1a9c7c62705494e368e18450a71700e405253898c1a09829c3c24b110a06fc952538581760afc06c53838a7a) (q (ReplayFast.packedGroup 6 0x44007880910320bec74887870852140c240864d10c91e1e2d5860f05d239d41ae8db88ca31b0c2fa4509808a3b1c03f80450096391c73092f10b8e00ac144830d0a1202940b684bf1d8917e62f985f90b4a173c174836f0d85142630085bd051201fc0f28cf107ae1e043c387850ffa21643d68e0d083a186430e81f50a0a142431e874d0c464a4410f85f310fa172c42686510f4521a603f860129212196174835d06d636e473a46738b82489c357867310d221943d7885503ea164410f863d0be5489e2fa85ef043e18f491354ed881238eaa75c36b04bd53a63718520a9cf141465154df8c1e10a2a6dc3af0531535e06880a6a4171804706920b0c3153461d48298a98701fc05054bf828e04d40e754838aae056c2b0547b82b614a2a1ac31905cd50461b582e8a3c30ba41ae836b1b7238ba706c07f0c02106a6dcc60304ee09226dac327043536b637287128f531ea40fa4d7d864e0b9a6a5c6ab286934962cd8599086e101c68ec017084d345e1d6941099fb00dc0188e208fef1fdc1f447b3844207d23d4c7b30f5133d6433800519ea33f417a8d2499fb34741868dac99eb219c0028cf510ce352c67e80051a2d34865f186b49a2f345ca4194be9a2f522c24d8db90b8600fc1f487fb0f5e35f468e8d1704e234826bec2fb1afa09c4a3d4d4b90ce00146a54cfd90ce001467e8d4b9b5e0bec6944d35803e02c267ecd4b10ce001469a8cf599fa0bec67a4d398d964a2269ad1e11a6a347425584af1b6a38346dd4d35a3c234e425584a9093a3504a618d349a730bec69c54c38b8a196436386889a7334e417e8e0d1a814ebe0ea93aea3c3522c8f08d1729160bec6be548b851a35128f0d48b23c252fe68e83131b75522e8f0948385fa0bec6a051e1a3c236e669e82fb1b7147862e1803f04e2520c68e94d11a4136260728d889a43170c01f83bd03ea0bbc10f91e11a41520e13882fb28f7170c01f83bd07d21fec3d781f5060e087c6d491e18d920d6a706c3bb032a1c3c1da4d898ca612026a5c867000a352c6d68d2585f634926a5c867000a352a6b1c00505ea36ba6a5c2f5061a34726a3c6030c393456365868699f31b4c2f74cd98eae1ad45fac3cf17c71fb443b4867800a352c5f188671a220bdc6a94867800a355c43381411a9d2f8e0028d4b1aae219c6a78cf907762f8c1d8818f19b234425f1cd4b19f2013c1dd83bf051a351c6a4829d17c62fd266cccd91a2a215c1dd8d631a8a0ecc6a386f31ad616ec301861d04d635226b1c7bd009e098c1468d6b1a8e3524301829d048a2f8e027828d1a8e352414e83bd077e0b645f14d15807a1fe443f8d6a99b3345466c8d629adb34442578d6c99b3126c1dd8cd91ace06541da870f1ada12bc68880ed2341345625281411a21219e67c83bb10ce34546c48e0d1ac61294688818f076938366c48d15077633641da81951acd36266c48d4a9a2b352c68a8d8985da354a68acd4b1a2a358c66c8d670e1e0bcc6b64cd9895634440238cd89a2b128c24e8d6d0e1e359a686c59b0b561a0a66cc18f23c1219e6a5886719f23444027831b07760ef41df82ed05e6354c6b6818f076a0ec41468d471a920a745f3834d0cfa2fba433c2f11a9503362e9948a800b00140668cf92906358c6ab83bb077a0efc17193ef05ca007c68885a50c9a16ac2ce865b04c235b46a38cd91a1a0ed41d9819510ce359c37c8d6a9a1b35b46b18d571a221cec1dd87330de6219ca3d83b090cf12941318d6b0c06343442b88670c2e19cc31e86af0bdd34363fc920499b335b468883111aa506c63d88200819b03342df85b91bd103361dd83bd29be16ec6bc8e14800b0b5c00285c30b8252fa002d4dd2986001468694c329ba00141898cf4800b001406683130da606c23e2c6030c310336a4180cd094a12bca718e0c819b033418981b08f23005c058447d8022007c05741b187760ef418394e681c70fa49088618819b0ef4189835b29ae538c01f804f043e08f46d28cef00a203340fa826304ca35146c440cd87a2013c0f383bb077a1e9c3d6876b0f2201ec07f816905c60044057400587760ef417294831a6a345469094e31a82193c25182d70da634642d594db1a2e16742d28d2119b200fc02781e704420a7413281f50f4e1eac40487b110321f144398d2f249217bc2fa85030c7a08f4240847d05aa336c00280e303b203340d881fe9a2b0eec1de8d79067e34546a054d781ba535a686d4e31a19539e6bc8dcea9cb07d4a69d4d30f59538e1dd83bd1af15386028806ea9bf0b5ca5f54dd87760ef49f754db87760efca5e54c385ae0eec1de93ef297e0c4c694549f886e11c2a4cc28903e922463018890a51b141420e5231a44618623b7c76f0835370616186189b6319649584d7f8b8a13148f34d1586120c4c6904ce38b7a1862027cd15077a0efca4f92a7047635fc6e0928d29ba013c01f803319bd013e1de83bf0baa087400c800d254e08ec0278d491ada338c1e08d5299c70ef48e38d4b19be0eeca6f818f29b6295416c8a44809f0ef41df85d5043a0064027800d254e087c11d94990b860c0417794c31b5a36c46718d8b1b76103ca6f818f246233f2a6fc4c9021d53769468dc11afe0ef46ab8deb238e0bbc6d754d98d8e17baa6bc0e107760ef4a4182eb0cb63832a6ac40f245937061de83bf254e) (ReplayFast.packedGroup 6 0x170cab0555b84ee556aaa9c23b2aa554c6092953083fb04740fe4cfd807e33f2246c6a3091951be25b946ea7430eac9d0542783c2509a9c1c1d727054a3e1e8928e90e707a443951998eba46628ebc56f23ad558601f83e4aabf0aec15e88deaabb0ecc1dc8159070d556e03e8603048d55662868428aaaf4dc412c555581ce043aaa9c5c50d8e4b9aaa8c5cf0ba21d1aaa4c54b2a91553e34b8322aa9b151c9de554b8112021415a5549890a5512aa3c01f0022062c057554582b61492aa1c30706163982aa0c73d0e6e199c972553f8b4e167c2f7553d80ca1012a9dc1bd036a0662a2dc0190246516aa9cc5d7080d54de03081ceaa6b54d453a8459193154d6231845514d954cea99846308c229daa99ca7508ca32faa98c20b0675495e15f83c724ae0a9aa97d52f05f60c4c887552f9f760bf47c24f839f060bf417d8fb49f073e0c189910aa9cb0894a724ce1809e08941108ce0aa5b070c0e0952b8cbe0ba2a94c2d90629549e30780950a9a10a2a92c6310b6949163ae9244aa47024c28a8428aa43022412f53d58e5e1cdc38853b18ade4f5299ac14d037e4cd22bec88d276215f2a8fc2c905a62892a8ec7552865353618982ff1a99546e2b8856f0a6232b2a8cc57115d1545e0c78089051a4f3aa8ac65b1af92be632d86848b97172c57c4e0188da3802a89c24b254954461d68714aa1f03ac08743f38b920fcaa86c56d0ae611baa85c18f279d54260208089015d1e7e3cf84daaa0f19f41dc550581120972a81c18f2341539e24e94e6aa030c9c17254ff84fa346aa7ec56d0ade53ee2618558a9f30b9c1c354f79bf6141470547f3896a1fca9e0c2bf17f912ee25d87f299ab19bc66a4d3388da34ca6fac46d1be948ae21783fa814b0fa49e080a4899b064c2b6856f099a48aa25ec4bd10351efe0ee875d0f7e0f3aa54c5710ae652a4202536d95e214c4660477388ba02f49b640e587aa53cc0728772a5f735dc97d8deea9eb15b42b785350a7632daa79c5051b1153c61448d12a9df196ca76c0eb05d153ae358877590e2213a1fdc0550b9a0fea3b9c7750ee5524696f86b88f3f209c3cf543d832a1c4a9c7c5050df232f29bdc6010a0a106299ec6cb25d14af62b885730ce54a36260928ca52312fc1f5489184ee2242946c56d0ade155a942c56f0ae649e604a860f085548ae387855aa44f196c17451e1806a03841eb84a501fe4a3a763c8710d7138be1698e2e9cdf15c42b787929cb30dac1d84e4b807e51741f44e45817e4e3a71ec5710ade32b42978cb481ff4a1407f4e33875e1c5a717c75b0c46076422f8e2d95f60f3a678c6dd287a4fc2677c1a50b05336e3ad83c895f749e43f44af783ba1d7436b852f073a518c432d37b0e0120862028403001a16648f14201853a080240dc5710ade1eea3f9c65925791eee07684928f270f7c3f9467380ba10122e5cafb0a5e2bda2cbc6ef02ca0e12284c60101c716ec07143f980ce4cf2168c761245507f61a9833a80170114025802b001e4bc424d85090c9e002c0fe8e2b01c212fc72e816d07f23964214850305a212021fcc045009638ac25f8e5d02da0384327849b00562194168c8210f2603fa0fec509062607f2124c055040107f62848045009619442848045009607f41848e3483fb003c02580450016092416885090b82193c978849b0056004400681fd03ea1e9c40c84810a0610a471e850507f107f610f85971b6a07f22cbc5a505ce0c9c0fec1fd1c590b4628485c103ca002c32785c7008a012c0158011001e0f5c07280e11c66092433987810f4e214c0fa830f061238dc71a82d1084e10a49018e45103616942e591e105d21eec1b585970c0638ba40dc21f19ba336c405c5f30bea18b436142d1849217040fa8e3d05a239123d2c5d51b690b4630094c30c320b447184673801e012c022800b01c2039471982490a124bc40088809061e38dc72291e10b4a193c24d85c7008a012c01584bf1c861be43394787a89214940ad83b48bf30c640ff424984c60a141378e3729d638ba005c50925e20114025802b002217ec2fc800b01ca03847198e2b1c7a09243d387fd19de0fe625f8e42849317042d5830f06120ba41738e371c6a0dac1938e2f1c5a09bc0fa81fd844238c2005d2f10a1217e42d585fb0c9e126c022804b0056004400683d70f0e38ac71e81e50b8201fc1fc87a70ca20c3c18482e905ce38dc71a835d06d60c9c7178e2d04de09240fa87a50f7a07f400543f98b4617ec1eb881910961dac23f84d307f253b23c3d2f10a120c4c02285f90bf6193c72c88651036202c3c38cef80fe4a32432c49b008a12042828786903f1f641b345f9801a0044015804b008a171c24d85f88f0f12fc72e45f98bf2194632882fd05fe38aa328ce330626393a2fcc60f0b56168c32783d705d20b9c1ae83bb0bf238ac72f8e4b01c20c2c0f4807d1b7239443de8327103e002c724847f00aa134c2048e568bf3183c30586070b460c4c2e0830919ba39147178e35051236e440487a703ea087c32845098b8e0114025802b0022003c7238e6119e633bc2848eb91d8e0a242de830d1d5e1e1c3d381f505f60c1c10f8e911d4217e443285a30c0e182c3284865843e33bc6798427085218b490186c325ce39bc1108e8a8f0f01140258e4701c23984978849b1d8e0c3475785091d72)))) (q (q (ReplayFast.packedGroup 6 0x458a84ac46508ae2872849d1291d36103c8994e73a12642542078e72abf30b4c50a55cd81e65732a5cc1d5074649d23c1c0370f0652e2051c03701461e0e3c181f483e7562405381f32b120b245ac46518ca2391c17d8e90900f201c20e55f7a53a1c8c35955f5807607d2af9c0fd25dd57c613c95ef84fa09ec78f55ed8e8a1d0c0c793cf025a030404381ceabd75664ac447978e9e1e5aaf4c407018a0ac2af3d5d900ce18e4a9c55d78f9a5102ad1c2c92b453926031821a846708cc1138e489dbb3b74aeb55e5897e0fb27fcd0311e9a0bfc7fc55b3859256caae3c0872b8d578e04580b0abc340a41418ee4abbf0a0c81755dda06e0a0c77455db82ca0e1aaecc06704315676031959c814f574405355d79fb209a477655a78182569a76ec28304d63b72aeac6511cc1574e81b826b1fad5746164902d858e29da811ce5b205a408aac8c7370e5e564266ac66d19a956de0df95b70561573e03284e5081157361b682e8ab670b1c53355a3858e0aec51d53eb8db24faaad0c74b0cda1ad2938c61b039d41063ab81d908b20f2ca4887e717a621c4ad086b2814f029c5da500b89fe11b2053c0a7208249c42ce873d2b4617ac11d900b26ea2e4c9e5833b066e0dac09082e8ab471714ad186390bee565c27b813f2b663d34802830b20612e4e1a68341172556e680195b91ca1572e40a8874ab93063c05955c782fa02b2ae2d21110fd56f63a287430c724ab400b80c500ca4dc490a82b0ab3b0cb410d5041a4e208f48205271a6ea18e482085990b8a171c2f595692b7e56f4320959d08e249c4ae1c4f50805567632095bf26ea18e423a92712072100c33784f12b3956f682095bf0bd655a42e285992626397cade9045081e19bc817959d2b8313b420155bf85a62862aded1af08ea40daaddce61081e40c2938ce5b24e240b6207902ca01717149ba8639201520061fb931b09b6208c40054cb80ce4ab2805d00d0c82402480794cb20164f5437c8b1aab73103c80255b3859e2c44ad98b0c900b20142c1432590da21dc3e687ed064a06941e555b786e202449b855b586e2097aad9c3f7162956c63aa9490ab5f0f2c763cec70fcd568639b872f2b4156b63f683caab571d143a182e705ca0db407781ceab530774a4855a781120ac2ad2c3f709b5568e16082cf160d5686337866d178e56445ed559f83ba564aacec2d3143d565683592432331564e3ae932f233156462a78710ab0b18e4239556985a628a2a7cc7370e5e4dd410282ab2ad21c440ca80ad0762007c04394f8aad30aac39b87430e5e1cf41d983b902b20624ab49220aaeb3cd40678ebc97972f2c3368bc8aad355d41c3537585820b4c5094b95832a02ca58dc2d3145527a6a178498814f27a40538b1b0502400416482c7172a17acac24b95850209ac7ea859b04fe022412e82ab1f92089c5ac4b1b8e5e27a40538737172a2c6c1e085c50e2655a48074b1b8e5e1cdc2e2871317b64dd458d85eb2afe2f629bac34b20012e5639780a70e6e2e542e2871326ea2ee2a48d4910b054dd62e286fb0782403a5cac72f014e1cdc39e90010b8a1c4c9ba95910bd60b045ee8b8506922e54ab6c20503f94dd62e29595203d029e2e280a6a3d710e430f46f78f0a530a31fc2d31435029e19f87370e5e1c4c31f82812ada029c5ed86f70dfe1bec82191eb047a17ac7308bd9174a104c81c86bb0b0a21d49ba8bd2814f1cdc39787130c7e564c37d80a6ab371a5c35c40a785021cdc39787131771028e05380010145564e1408bb90c8240e414086ff2b26410aab6c2812ada0a04820463f8e6e1cbc389859b0b6e407c2e390110c7e09ac13f8fd50112097431c82ab1f92566410f823d1ca60144164959b058e2aa2acdc6f920360b1ca6784132996405aa67c033299d566616482c516b1565e02e92ac8c7f171c808833f2b1208f472980330c7e2f6c5d286710826103c28490172026349480a463f8c82405c31f8e530b3256545d4840f202610f420184dd2032128c5e584ed17ae46640ee932eab2b190480b86f92036564e1608b770c72532aac8c2cf163d563e22e8bbca99f533c038558da5be160aac5c159070556265da9041859e2c3a4f4d01d0b8a27a48068305208927a680e8399203a561c11e8e5f0b8e40a482287370e5e1c4c4f48bdb174a1bf4209840f208240dc8178585087a11b24f4d01d0e6e1cbc3899587208a171c81485eb047a397c16082d3142618e44f4485d90e221724f4ca2b1452286437e83a30cd6104c82089e9143e40dc2a88474ab0f1b4c2fb5585869a2a9aac1c66d1989560651382bf170155fe336834d224955f604480b081cb01fc072557b8ce219bc5ee55798e2655de5dc8395172d55d607782e6aae7397cab8c041016155be02e8406aadb0e745ed427faada0a0413f8eecaadb3b8c141901caad716142ad55698df62f6aab3c09104b95596155825aa9cb055407c471b83da1c6a0f5c03129c903960f580e4a79b51649e6544da52e5132a11c73728454e960f893a4a42716c4909520d8b76483292bc1d924ad15f6296857ca9c308aca7054d7805a535a390c4590e414a6622f9298a6af07649ab4797872a1e5aa96c0f32a59526601b949885a30eec16855638b7647c2669c53119a549de1699276a35303148d4538583b24e1298fc457263d4c5e29a9316aac3) (q (ReplayFast.packedGroup 6 0xec48925375a6ea2ed293ac5392b5524260ea83a324ea2f8ca8f49078b4a16ac31d489d8c5618a40d68009113a242415f8906921318ac31481ad0012227497282bf12111e765bd82bf143d05ce0b9879d25392ad62a49246918f2ad41c486290e6e559cb0d839b118d586e3a287370e861cf4972923503de07c4b0d4ab587360e2c55a56298d0a46aab13c3b32aee4492b12c339066e049410c556785ba0e04ab38382ac4708847b056218c5a569ab0dd61b06790e9e3a583a6ac3f047c2805375835a4dd21d3c1d7074d58761c8959ea4ff053c1c9927eac3706f41c356198cf21c42b0bc1ed03e20cdaafbc6092a0915fe96f86b6874f0e9c29e866d2bee15fab01d4610db20e5cafcc87d0e0156fe8a28585229556267c985851f1d55a62e785eeaa4b18d4a9241ad8c5e06b45da53a983ba1d741a485830d76210238fc0bd07ee1c8421a84db101e1c7c9d4551f8e9619ac35a4bcd88b242520d6cbcd09fe06b29e5c4872a892f365db9589035a2f345cf5259a3b249625e6c7530c721cf45d5956d09ea2e245d78b818d2e580c8164923822e569235dc8710d7619a4a1941ad835a547a0f9c341170106b600486370c66585c31c862f2b7e11d414d81f32b121cf416981dd1c0e210441e88270fae203cab481ad09ee248a0d6cbcd040a0d54b0c83372796100c51082d70cb60b7412083f7263e461c50b9133035a0c141b25569853607cc0ee8e07108221c43ac95890e7a55a4816956d2bf1586610283550b6d575eaeb886cac2f0b4c44e561585ae0e0ab09c1f107be19942da4923943a28549ae8a209243248449185b4ab1318bcac446bb8d32045c39b873d104e1f4435d48018d322002b08c459017a425235dc4d927b211e416b86668d6f1aec38f86b6ac1f1c3c343489d913a226c2da560d85765812af8ca29057e2e0aae9cb75057e2862a97d52f1449568eaf895d2801300242f480090c5e568caf6c2bb2bd9568e004862f2b4600242f48b0eac17056c0cc56098196073ab03c39d2b3d58161638a2eac0721d4a50c3f7022e5282b00c66f0cda2da2affc1f91eb957f629c8bb8abef210441f887110d657da649c08d04b9322e649866f191557ee63f8455193d57c613e95f0a12b045c84a55f1a12e099481b55ed858a2c9aaeacb4108aa2d3a84ac3f70d324252aded5a3161d56ae1ce9594ab4f2e7c77c8bb2ab470af45bb4ef988aa2eaa76ecef91db956061c4959eaaeb0afc5bb4b79857e2de2a97c2bf16fd53e6316846ea99b305ca59c45d182151f622c8baaa7ff007c00c80ca94274ffca3e82c5057a284aa3ed3ff14020aec50153ff859a0b1ca66537782520cf2992c11709b147e6ad39370a32b11cc8ba518588ce116c50e5175aa5e40e47a782ff1ff53bce32895d484d309a477082651de509a613d82691fa542569bb8434a08314f41d19594a05b0d24acd4ff9ab464dd20f9c1f316fe2e8c31c845717753e0e0de833c9d7b149c290815f256139ce3ae93252331381e3ac858299fb3e0c7fc4bbd8a8a149a5c8c66f0d692e061cd959e902706bc21a4775ab464dd4ac04729ab6e073a37ac4552b3d1a4e01f83e883a3074475e461786ee073a0f9c45b26ea18e45d541eb8dfe1bec8a540d780a207aa053c16502ba125a004c0a703e6035c00486392b4618e434995808013029c0f980d70d26002413e827b0b32171c794861708e23cd230bc6171c4e55bc796840d2b65185e20980d514cd002623880088b6f04a419d4009814e07cc06b86930bd62f642e385c5144e2e945de84590b36166431d829b043e16dc39e8009047a08ecab786170dea52643d387b10eea0d24ab68b908deb0d3478a4617a32a0c248a14009814e07cc06b8693144e2e9422c829b043e07942db86212aea33f40fa87a70f5621543ab800917021bd411f40098c06002430b46938d2618fc13d827d0b8a08f479f83091e3106c60d887a68d2718fc13e8ef904f6568caf88e27055618e42e38f292b66104c2078f351e5a11d42c695bc8d2305a41dc40818cd61aea004c8090ad621cc12382450012020436c843310261ca4348869310952f361698a1c970318e415582072a7239ca58dc3ad0e2d1ea601f94b28f1351f43d540d781ae40b416480d683a345d4207918481af026431081d100d61ea45138ba5057e07645c08639177a02f422c80d70f121e2c4078843086a0fdc5e684f5288a2f4a3d4c1d103e6029c39e93752b7e18e40a480752a7255b423893750c72425414d821f0b6e57e411d85c70bd655a41a491290eea00fc3d44801822e20023bad063226609262e6824883a307cc0e88a27174a0afc0ec8b810c722ef422c8775047e17ac0fb820517b22e443ab8697069252445e984f5179a47e4a204775944e2e9437ac33f0c722ef439b872f06a60d645c88bd90d2e17148208389073a1c4c5ed41d1a6ea18e423895bf26ea18e484a81f30b3a074411f85c50bd60814ab495f90d2e2e4ca2a86f5008e53e20e8d5bf26ea18e484a81f3014e16742cd833f06b255a411c85c503a20d4cafc86970dea57b4a9795ab05ce03049ff46f58ea61cdc39786210e262c6c33691631c0e465435986f50ee907463a9833f26ea18e484a87450e8607440da81b70562548404492172bf657e434b949103c6547aafdc7370e5e1cf419e836b0e262c6c3368fbb061a) (ReplayFast.packedGroup 6 0x173c2f78aa70b3a55a419f87430e7a11dca998aa10eaa076c0a08147026a0d4ca4891750d2a48cc1728c2d2852111c2754a9d98da2b5c3978009154e18c4ab4833f0e8a1cdc3a192df03c238cc0a0813506a613d427d8a9d155305f40ca967f039d2a7654a81e1052252f40ac838303360b5c91985472d0a2aa454e8a8d19aa0e7423d9166ad0b1d4cb3a886d0f9a4f64b41c2c1145959fe220858ea5bf002456b8c6d0b9e17bc61e8aa70b3a55a419f87430e7a11dca998aa10eaa05040a3813506a645d491982e507520564a14819b088e14ac275857b25be59d2b32c3ff00d12b5e11e95690b9e17bc2ce8ad72cca0cfc39b872f154e302c0a0835309ea13ec61686952cfe1c4423e94930b0a0b9cb40c4092acd59fe16982bf159e30fc4848c28accb0cfc1a984f5154e27ac54a869513f70b04b3689fa98b715a4b324ad7acfe0cfc5538aa10eaa076c60584632886316ca48884110921a5c43887ed06a613c435b866f2c662b5ab3fcaa715420cfc1a989eb058259fc4fd839b15e959feb3d82c1208227ea62dc33f06a6316ab3ec46718330afc60c567b947e0b045544c0b85a6302ab36c1d52cd927ae4f58a2d2cd7075434b966c987b30f45334c37985a2a5654a8a36954330dc5504c2d857e30b261bc2d3186d30b61698c2c954359ac5504a9585822a528d1cc2b09e2309a61cc2bf187130de15f8c36987b0b045174aa7954e468c15f8c3c954f468c5534c5b8eaa59e40ed8583108221c435c82d318b559e63aa967510ea2114b3bc1dd0b0559d635c959b0d2a2922b39ca8314ca0fdc5495671acde0afc569566f873627e2b36c39b2b5d59ae1608a38acbf004c01080aea4271cf490983392cbe4b92a49c00d292559a623e82e898170afc60556198e6e1cbcb0c56678e6e1cbc1d787170e26155434456658d2a19b4a30886d289538ce39b872f0aa638cab31c75b079508de19c8237067920160489650882b201420a56618eae0f2a9fbd3f71991597e01382e8acbb175c205565ba746592cb2856598cb60b9a57ec1d52b5e1a5457e55af8eae56bab2bc3cb0fce21c481686b717ce19ac5f856558e6e0a341c19650aca7018c4114c5b8d2a1a5c62d56518c120982ab4c5c52ad1593e2e39568ac9b003c9a5564b803e0ba2b24c5d70805591e0339538ac8b09441da47c98f921f920d3c697034d484ea98921292971d5c1e587e710e2566c35c869512952b761c5839b073a2b72b21c29305320ea4130564183de0a4ab1fc34d188d31b63a287370e861cbcaa895690b3618ea57ec17502a2053c6364af5ab2a466429587e727aa21c4a504ae383ba567c2c188490fda518c463c1dd07362b4c57a8ae3118e2bf2abfc39d2afd58de1cd839d160905d60ea839b02ea58ca561c39b07162b0a56dc39b07162b6a569c39b073a2b4a411c7450e6e1d0c3978822ac63181c213562f8e6e1cbc83784c10e2d56960ee88c699df0d34acf481187ee10d4408880f104e20f467795a4ac4f1d143a19605810e02140e747298e8a1d0c15582ad0e5148563a287432802324c90a55ad81e60db4171540f80c2101a409c69507ee204c26d4009801258ba84ac60904b928ce16c93d8905b02440e741a7a12a248c0d395ad1059208e95d821c8013589c0d680090e7a18b4317862b0c525814a07960d09ea100c4118353023a585c19c82c7057658dc5198a370b6a0fdc32d834d2c7e44e2411c4f50c5e583431682c7057658c43ab8a2d146628dc34b8923104621b4a19963f8c5e13ec3378a34ac6b1a54b0156058c5e18b40d6940f057658d4b0282c714660e641a686f4a5c31a5c970563d828a073ab1dc27d211d58de163889eac6b0b1c51c5631858e0d24516562b82ee02d2ae9c2e9067956ae1cc86f482e7075407e8172aaf3181c926552f8966199a495c1bf070d24a6495892925c9528633486b6a81f0aec1638a3c82e71b5c29b815102e5217642e86b6a803182412d4ff98c7a3fe29b8c017018a4dc29e5c27d04f63b629bac26b1fa949a6a1b92689f9b152c9e54ef983de07b40f89400835b06b49ba85ed2b5539ae1cd940e96fb1cf4a98920f025254e4b0984ea9223510434c94a10fa5243e488890f0b692886735822f1f99231e22a83f716fa160a44ec5cf0be506b60d695f1118e13ecb13862d118e13c439e962f035a1cdc397952f2ba63be4510835303fa54c49ac889d069a46d432d959f071255e25bed3f326c528860d68a21113a4ea4b154a2194420afc5be562fac5e589e0049568ac3702fc22a9094918f231c5db55758d2e248aab3d1751de6104467e4b79aaea286a463c1ad2c364dd4ae9879d0c5a19bc27a88c7069a2de2463d3752c62586c0d6862d2ba61e7433784f52c6a0d3439e93592a6207f40f181ad00121cbcb1b858f113a46d432d96270aa6231cab3563987ee116489956378e7a4d64a9881fd035a161444e91b50cb64f54b135635867e0d4c5bcc7572c561a5c35a8875105658d45bc82bf12462df2b1aca1d12462882b19c1d507360f2ab18d3752c5f18ac00485f4ac37586c0d695f0ac5b07b411f561bac362ecab10c48b0ccd586e1a695ab26ea2eb4337875503ba586cb108583108221c435a8697171158ae5b882bf1429586e9ba862d00121cf408e83530672504c32395a7228956f60ed845d0b0556ae0d695bcaacf))) (q (ReplayFast.packedGroup 6 0x4fa461c8c2f18463034a0c83f70e3e204426a9182950b140424d862d03b20afc5428a9515ae302460192e508ba46d4ac9838b17e52a563168a95184258e48d14a9583b2511423188412b264024438830f0d6d2a1661c8c2f18463034a0c83f7226528f62e7857f0e7a27aca9889fb0c5a101c52786470c4228f41a6862d0c4228f4542967317e244ca542c62d17e20774ac992e10a020e241ce86952c5e2a6251eca69147a2a145518a970eba56924fdc57f0e7a27aca989617154e2a844fd8c0b08c604749ac8477069a55a449f8a9493f72a9c2bf834d13f52b168118309158345dc8c3840f1d7d27eeab489fb154d2a56a2a8047027603acb13802893f730f4550847713f61a5454a84f12a661cdc3978c5728a61c44b3d49fbaa664b824f5c62113d627ec57a862d09ea2f341a689fb0e5e078c57a864709f6163c316862113d613d45e68099001214ac39b872f0c42076415f875718da38cc2a28afd0e2619a435b887510ee20ac3f6963315822b14565957515912bf63ab838907562a7457e8ac098db0afc5c0839d2cad2bd64fd89eb00122a9c1a684f5186e1a5457a4c57a0124514a2a82fd28e603ac87d4af585a6076415f966d2b5e2b3c1ce8e33187d27ee4f5857f13f617a43238af5069a30c615f8c0f86822fba57ac62d2b52002439b872f03b20afc6078af507120e6c389871727520644b3394cd0cb63e3c17b90fa981f076415f8c0f25be0e74acf8a9d17d527ee553834d18162a9c550875528862104438892d0d6e566c34a866f185a13c45f382c318ad27ae2bf80090e5e50545be81e313d6191c31684f50b1e29e43ab967510ee1fb4b1989ed1c66065460392872afd27ae5be81e3282a15fc2e7872f154e31b4b2795690bde1d5c2ce84f509f630dcb3a886d0f9a30c42c786951482045caa782d7235606544fd89ea98631cdc39784530b0a10e43888ebd118e124489e95bf2262539c8a44b7da82a30c45be5415869a5052618c62d14f22fc453a8a450d2e4b825becaa7069a2a9c520869716f93096a0784ea981f0afca664bf1aa6a297a5c0cbf1184a303cb088c30924f0afc56b8927170224f29d4cac1159a2e0456252df97e230ec6078b818d2e0d2449649ed8eae27c44fa89ed170227da603c75714d6294c5438b8115312f865358aa514a62a1c22a869706924b823cfc69907ee045c3cf4b7d954e1d5c61e8aa103ba54cca484a9d8d2e0d24ad74a4f8b9e17a4314862d16f92906b418a4e918f19b43378a908aff2a7431686470bd208f419f80090c42231c0548a4106a615fc71993bd09ea13ec0bf8195179a0a44b2a82d7057e0764b2b8be1073a2fc25f0c7572b3621b443b87cd0fda4f64a318c308aff4c3419f857e925b076c96f457f8c5a0afca6695a9125a13c46008be10d2e2f9c5f5866f0afe51125f0c1d925be305a496c2bf0c5a191c2e784032c6e2b5c5f0892d1812301c9d492e4ac6f0764811963717d62fa434a92deac6f1d5c0ec86972b364b7cad7886d18560bd43e693d8ab530afc60d4a418012231c0548a9d0c8e17a419f872f0c420d4c5208e33284e4ef427a817f032a29e4148965505ae292e3ab967510da21c43e68a710ad21a549ec884f14a61b5c5254a418c5a0024054833f0e6e29e4ad48a43148e293437a838907160e741488a4114a60564837962f28265952ad4c69714be54d453a92e18eae56a2568c5512779231e54e86470bd20d4c56888c6a5bf1d54231949095a304d40a396270c5a0cfc00487450e6e1d0c3978621057e076456884f509f6163c5e692df0a8a11f4a4980cb039e059c1d5906f0cd21adc43a8877105620543f6966107362b145648acb08b2204a96fc2bf15a6595a568c1d9057e18b419f87370e5e2b4496f8af5071241bc38b96370cd214ac56692e115812bd6ad78af50d2e2faab1bc757067e026400487370e5e0a4483787172c5e504c2959655029a05d296fd2df158a2b345648ad30de94b7eb36869717d641045f84ad1857e30e4a0c8ad103e62fba463c8c7071218b419f89fd09ea29e4571c75725be59d40ea887513e227dc4fa89ed105655d24fec9fd15c62bd4526966b13f1231e09a81472c4e18b4323833f0b9e00243978291118e59c427a858f080614ac316833f01321cdcb1b906f0cd2504cb2a814d14f21d5c35b8875105605d4b3c5637ac6e1d5cb3a8875105627fc96f81d52cf327c44fb89f52aea27b24ffc39d073627fab1bc68714d22a1454b8a8f155658dc1fb867122bd59c64fe862d0e6e1cbc3ab8ae320de1c5c334852b0d6e21d443b88450fda41acb1989f895c759c4571967913e227e437a89f4acf3075482095af0d2e2932571ca8715c62a92b38d6712d0a0e74571ca6b14a627fc22a81f293fb27f45288aa3283207ca463c62d0c4213ec278962f15c61d5cb3a88770fda231c96f919903aa27e2463c7572ce25a14b3c88c708aa41044f84ae3954650643ae8ae2acaf07643ab82bf2cad5a1e15f8940ad0b27d41d18a86acff1a5c5f44bcd857e4fa45f78c0d18462f3461752df8eae59845f1967499ab06cc2c74ad7857e24ba554c2c111792a7619f87450e861cbc6368ad7154e2a7496f81e1026a0d4c27a84fb185a2aa40048e330c621cdc14894bd02b20e0c16b82d319aa1adc43687cd27b22fb615f8beca5bf2b5c54e8c0b18da) (q (ReplayFast.packedGroup 6 0x27ac909807b003e489c8378711071214ac4938c390c421cf415f81d90eae0d345fd8939127630845668c2b2c6615ac0a787eb0fc604443bb8175102a1b6c36e8113022a034c04e87710865249e08e892693d7167c4f549278c5a0afca5981db069a249cac9493dab521e6e00484d502e61aec08e857f12520e9c314964d06a61cf49ac82d72a6207f439787450e6e1d0c53c8a39127a296c4fc966f13d648d43ab834d03aa196c1e587110fd61f8c295879b0fae49fc91e8a8b1d7e2a6a51cca79074e18b435d811d0afe002426a8a39069a28f24f5d6410b3a596c149492983be0ebc52646bb96fa1aec5f5857f074e18b40b989eb001213542f49641127a4b941a286970c420afc0ec875717f630841c5856b079633c43f38c3310e23afc5c88c268d77002426a83a70afe2df44f581db0bd218b415f834d29661aec08f959f124f0e244938ac28d771d54ac98583071621045fc8bdf0d7624a2526c805052927ae5be857f074e18b455189eb1499293e1d7924a949b30c45274a39871227bc493c927052915fe56d8172888f1fb4b194173801213542238a3909aa002439e863b02e615fc5268c3517d61a5c1a281d914a33af4a314a4d82e60e9c3168ad702e615fc00484d5069a5344569457f82e60e9c316857f154627ac618960682e7111c26a800902e628e614c8293076a249e0ef880491171cf4b2384ea8fab0e743ea41738012135439e863b1116505453c8447074e18b40048927154a28e45f88a4d0d2e19b43168a830eae31b49198173075227e451fcd212c6505ce1ce8737070605640b284f113f22a6c0b98a8a924f50541d3862d124e0e2451ecbf12b3d249e1d3844714f25054445862d17e207743ab8ac90e6e28fc5298a870d2e13c44638c6d2466562c54a488ba82a29e41d3862d001218843ab8927147a0ea44fc96330fd6222c40a8c2e947b135414c8008924f505400484d51116560414c488b874e18b45f844478012135408f811d088e222c5f782990712249a4fec7552b1a5472493c2bf03b24b7c6088a9d17d11f5636c87d49117047c08e844711165054b2983a709aa002414c8389076a43dc08e811f0c5a1354310812d2a7614ac3ab8be12b2a2a4c62d8a5a91172a8c2bf8a5d152e29440ee945e888f0474b29800909aa04d4223811d2c820a4c11f825100ee47644938a3c888f0474a0a800909aa0a641d48389074e18b44fe43a789aa00241d381e3088e222c08e9653026a43da223c44715b7002426a93a8888f52941d381e3127e002426a964117da111c8d1888b0e5e2a9c39b8621023e04745fe8c3714822b6ca138c3f084211c256dc5690e960b4c1ce8c6f0faa4f02223c4d50012111c542c3b50531111ea528aa717da19b426a8009150a2b6c3438293294a2a9c5208345074e002426a964104a22ff430481e30e8a1d0c14c836b06e2073c2c084470882302c614914501a63c6a614c1490282559a5fec93f23b2594c03b8135047d2b6e27d83a6959f06f40e2809723b12a8630384390845207e40f954e950b1cf431dc35326c516062e7863a874f1cbc55384d500121cdc5508755294a076c94383a7150a077c1d787130e2e0a54b3e86690a5620142c0811f023a210461b8a4110e20d14a8e4a858012135455394a5250e2a8439e82bf05a60d3456d8bfd159e46640a787e70fc657cc3e887d718522a14520835326b20b5c9a48364950b0b649ec84f118590e9e5508bed150a0e9aa0cc11d11170a4c402c7450e8618241308805011a073a3eac697068a0b6444587d50fbe4fa6aa78af783560d9a542c66d03b61cdc15f82d3073a0d3457b8bfd0db23c545428c28a50f24fc00484d52c82468c94393a987560a628d1c7370e861cf40ef8159075250940cb838304a2041c080937923b2468ca145363a6b24b86149836b05310e9e1d38aa0a50f2a9c55094a5074f2fb415f82d3069a0e9c5674bed85a62fb28dac5490e21468e02f80c703fa241c17350f7826608fa78ac66b0a724fb275fc5492c312f8e5f186b698af0fdc62b94329d7b2f8cad04aab9e2a033c74d457f8afe2aaa636c6210e7a13ac1fa86b518af572c9b14c3ba4c2352a101c055040530d615f8c3a950b0afc6088c352a9230b240fc81f0f9d29065428a4097032e0433694630fce21c461e4c2f94722a0cb39936297ff52f41484bef857e07642bf8bef17fe517c61749ef87360e2c4f74c418eae294c5438a99034e29aa61fc547268130f615f8757286659fc35a493d91760afc49e4c39817a02ec6104beb857e2faa551cc391545308e02080ae982319b43a581d9069a518c606cbe3286530268bb858522f9300e1868fba95fb0b4c57e4bf390da56825f6c2bf187d2bf615f8c2895eb2a341608a3495af117415f8c1095a7076c15f8ad32b252b2e7c590f705f6400254ac1dd15292b261ce9592952b27fcac94a8585a62fb2527c2bf2b3e0e2c5ff4a3dad0e230a4f5c45d193915fe15f8c4089ab13542bf89eb149e191c397873d03fa04740f18a3d0476052c2c7802709f651ca527c4d513d615fc49f8a3d8e7a54c4b0b81fd023a4d640f1823b2c4e052c27d804701d64de408749fb81ee125a408c5450e211c7e750840f226113562bf873d13d654c4b0b85cf0c4227ec2f486470c5218b45278407147a07f49ac9613150a076415f83c5069a) (ReplayFast.packedGroup 6 0x187c8cd8426a39f0a34059465d8cc219743a351b18d461d1c33084eaa04b127c812503b894640ea8d1ccab0cda32a28cec88904bd466e06082b4a293030412f50f798e632541fb8ca0a12f4ab42e9940f00ce47ea844c5d5043541f632b86550e8d41de34284f90d153f3611c92e69f7b16149174c0d83b21d5c60683ce9f5b1b941c34f9183b20e841e64f518eca48ba34ec74f0a7219c436c92ed0af51a6e34e869b0b691e3e232875b0fde1e3c9c94f2783b23c9a79ac35723a93c9e99580da9def1a84ab6477185a61dc2772c7591dc92fd63aa834d17ea547277ac42108a13ba63af87109dcf1c9c3224ee583b6119c2c14b2b8ec2192a57ec199013233d2506c48f0a51280e5018b2b057e283257acafd15e93b8e1ed805d00ee496a761c4032c923afe2ed87469d7b55442f74c39987217da5b7d60116dd29061a28a408e3f1c7c89c4e7f881e4352501c2d30582280a738c3f9056e18e4b244e63820e04041df92f9039e055c9bc4e41a8b200a497c805b056d2dbe5b3867116dd38e60f682b899e3004c00d807890bb21746784b45968a2d32690c1d9079933c63a9864498df14cc23d919698db04740a54c5b83b2222a62bc5a90b4217ba623cc2d0891310632c8490987b433487284ab1ee530e611f85d50bdd30d62d285ee974b30d416982c7178d2866ad98a1905a62e9261bc39907162e6261aca8d0592287a619c5a5281d2e065c090d121e612bc7bb4c318956433a617c07900ae01742274b45968a2d2c6088a04985b102403091e49857017403c4c299d8e0f3a613d0d121d612947bb481f80960fb20d2c60b0845068e0d281a3103d2bde3f387e30fa21f5c57b832298431d5c31dc1dd0c75307e2f385e124a1305608e833c9817178c2f49250980f174c2f94c058472561a5fec22f17cd2fee2e794d897f305b40b88f6a97ef323c1d18ae097df00bca704bed8a5a47f2564cedd159128fe3b18a3e977b1b8c5de4beb8c1255925f4c6a328b52f9e2de94988bbf1b9c7e645b78d5616da246c5df2bb1048e091848c96fb0eb4959480b8ae6202a49ec93d1c0d2b8e571835116f92f966a585d98bb2579a5bec347188d2b4e21e953895874db465d49239586248a564d1cf159247441378f088f6f2b4c5be8f3504de40da11ac2350f6e1f9a4e8c9c913a211ec4df4ac3a33a2b0a5f0c60708452b0e5618ee304e23bd2561c28915852f365e691b108aa326a5efc05d2a712f368d88cbe9723016c5414a59894e3c9a529ca5314b23d5a529c4a3095e3d4235dca530d764b425c0cb811ef612a47b64b81895a12ac86a4b7d95a6425a57dc3491665085e2ec821695c72d2c1a48b2e8c87190c3b84adb8c02180c8444ad7a59a2d1a569cad304e23bda569cee904ee3f5a566cb1d06922c22564d1cf04e24742561c27705163f52552c64326592a8e25483e88c874c743214a9b895212747614a9983de0a4254bc0330a112a567c68f9509463e42549c2311cc52a1e2e090f49507176410c4a81a1ea12bc7bc4a7fa51617042e190d494bb297425784a52291297689884a72255296e52d8e391c82128c7234a5b94b612bc2528ec294b73ad42538eb094b3129481f4a5394a64b4252bcf711eee3db4a738f7494a7129c25790ce949b3a24525ce4d04e239c2516ca2d219a292c73e4a2d945a292c2068e7e945b28b47414a4b8822104c8644a49a1ce09c483c4a47a74e140251fc54f0b1d28f66228c732bfe300251cc289267528de772840f1dcd27ee33289fa946716ec8bf4a2d881e435a4ffd0ab215a103c73c49f9a1a6436c2078e8893ef577413e8f3504f657724f6cfe905123c124f5c9ed13d527d683a82711fc527be7f2827120ed27b68cd907d04da3fba4f5d073218a09c47f0493d8eb249ea49dc7d7283d24e63ad8afb266524a62988ca2924f587c0a549239e3e423c137901c91171d5c5f183ce8fab1d143a1879ba85e124a3c1c6952b5d1dde7de84a31f591dc63ad83ce8db7170c3d446438eb6190a35dd26d1ee918ee99792408aff077426cc75d2661135698e932c888f09bc3c143a7849605641d48384834f092c1d58290822b02641474113a70649949c0409d89aa002404e81e3022a50640894173ab5229e2089c009074e045404e84f50226069c31682bf03b20d340b98e3309f62b0cb3087e7104e1f444388447182a1a5415f8c3d0cde30144918be6888f307c5f28a3317ed069ea0a862d0012069c71989ef15c5069e3ab862d0c42069c2b58447153229643ea8a48888f18843168757034e15ac34a8c072cea21b4a308a54834f2a1c52b8a7f27d6291a08ac4d500121cf431d811482eb0ddc1b68294822b2b6c1d3809d09ea18b4089811502e7188415f81d9069a2e0208ac11315b602741d384d50012505427a81e30c5a1cdc39786210eae0454229858f2cea21dc3f6963313da0ea40ac85472c2a292a08ac4f50c5a188408a94d10c4218b44ff8c410cda1d5c0b98175149227dc34b8a3e82eb1d5c62b943313e2111c43b41738eae28b451b81a7145d04563ab8a8714fe291c33685690d2a045ca19887510da21dc415884d0fda136436b963308f22a044fa85472891044e1d3809d09ea18b43108bcd14f102761d3862d0c52002426a96410e5e1cdc39e81730d760d4c0fe811d26b254c42bf964d12524984445879b127a))))) (q (q (q (ReplayFast.packedGroup 6 0x532aa9ad26d25fe1092a70c5a50b3a17baa6fc21b254e017c15a54a38a0649b2692cd25086e478c006800f2946101aa5ac437080d52a62e39290a917143424b548185fa0c3c1898f7ea7874f0c17d830d220d4f0e7d282f51f114ebe10282b6a72b1b1c35d4f358d423cd2991c4fd0d150ffe31683ff089d30ee61d920ea5170964061928aa60f166c2d5868aa5fb003c020934aa5f713d4a44527b853a556a8d1c57127293b9e2d2859d0be938e632f82ea9c27057c24485229c13039c087812f260d1fa63a987e70fd221c442f8ee70d712a2e5458e0908c611845464e0994c6119c6434cdf809e337c1148d489c071d440a88537275d37e639183669bdf0bfc7f84deb84b2096c00f8de0868b0e541a2482d84b202344164de9859a0d449204de78446089473c4a939526412a3acc2c30c4a1d64772846724f50b2e0e982ca9bc7143c2484a9594ba2a5251eca3d168137862d185ab05d25892338c6712345377e4fd8d4a9ba71cf45c8833a9b970af41a14db78bca17ac2da4daf85163b826d0d57707420e346354d9383de2b244894d8783260a626c1cf8122120bec7d84d698b5216842f84d578b32102269dc5a30b3617ba681c1ef1c7133a61df87670c5e1d1a5bdc6a106712c8e2e392fc964311ac9de41ff9b26013c5908ce9045201446b480051b5e37a46818d830c0634ec5bd82631aae16f401881f50f4e20243d8824505b207fa590cda11b26340c69d83bb077e361c11e8b211645361e6ab8d69000a52d46d74b219a0635a40028daf1b2634ec1de83bf05b22c826b4cd0316f602641494d63886e565a681cd571b26358c6818d69019e33a46d08d87077e0eeca588de11bd2013c5f387a70f621ff41248e0d1bbe10b4acb4d699ad236866c9804f0442355a6c3cd93057a0efc1dd94b11bc237a46b18d030c022dec1318d931ad20b0c6ab8d778b7a48c45f34d699ac6340c1df83bb296237845bd82631bd2355c5f380370def1bdc3d64d639aae522c6e980991ac534a6018806e96f70eec6c98de916f635146818d29057e0efc12d85ab077a096400f82eb1b5e0a0c50b82d9142934a66c98de916f635146818283077e2dda5bdcde91b260eec1de83bf1b0634ec1358b7316e22dec9f78d7696f735a46e983bd077e2dc41dd8b731a522dec6bbc2d91b5d2dee39d83bb0e660ef41df948129c6378c6f583b30762129c388855516f535a61df83bb16e61cec399838907220d7c5c28daf29c61c4a69dc04f053a360a685c6c7264533b6021955502f6481a5fcc11d077a1d1c19e837b2a592fc65fc8ecb02de3bfa3d4cae7195614f46524781a73235c206ec0dd1ad1133e2b88573293103762678de7261a0372267d4e10b86133c67695390f021ea2267c56d0ae611bc2b980dd0ade133c92f8df8899f54d470185732b2e37bc2e1803f29c210bc1f287a90fe2087c3b683fb1aee016c2ea8da1045a372c09e8db51b6e34ea06ec0dd2a1a379c2b685731c0654d45f840dd81ba51fc67643d58d8e291a06ecd0b006e53840f285710ade4bec2678e130b820f546fc92851b0e01f43c081f50f4e1eb43fc93c31bce0f44a9c83e70ed6126c25180dd092638229e1c56f0ae6108c212859b241138469e1887887ab133c70985c11a160f543c0c22f1b410f5603f83d525f600dca7081e503ea55943d38de70ed6537c8f68d3a899f342c01b94e103ca368411780cf295237bc1e985c51c2237e403f95651bce028497d87810ed6537c69d804b099d5596a7095649c234a146c384470b7a3842a54c22f29c252a46f395658b8654e43d454a98b9252a297dc5710ae6014402992faaa7315c42b9840f293237baa9ac5731c0610342098def2b2e33b26dbc2fb1b6d5386708827d1b41537e07080df1b6e39bc70453e981c2129c32784809f0f4fa47c484a31f0d4fa625784a522212fce02480ae836306c40fa4345868a0b6434b86d927d22fca0d1c34505b2068a9f4c7cd0fae4fa2a68c48d0192532a9f6c53d03ae4fb2a66cee524861dc2418c15b03c2151c0cd48258a662232285c5350a1519fe41888248cef19fc33b85b4a9670efc31b8746a933174c20153c182c64f02995c0412655334604784269517321466884651515518e11d85f6a8bf17142f7545b8ec21a1a9d4c449275247929c1d383089d510e9b685b5083e149a484c349121150660b2935f092a5062a19c16528331bbc1c153fd8ba652229f5c5c50d054f060af8028a75306fc2218528a74f1124225873d270707142755381837e14a29afc16526bd33563b1854519aa2ef2338c66f0ce233229b6c6e70dd616d29b1c62d23c94d260498428a66754d45f8532d80924cb2998c26301654cbe020932d811602ba995c08b00514c760448028a5db021404591e4a5bf126c97852d18c0210723d9c5c30f6501c60168070a567381c9d984da9ce707747394bf197e231e422e8c70a5175004a5891e4a50f19d433d9524a4e30ef435087469f230b1c7c8526d812a537a932c5e70bc216d292dc7670c5a163c0db844e9a6b004469a51a7802600840584ff7a34e08727c0cff706260bf47c0524b86e64ff27fbcf4b05fe3fda8a4c62f23f6452415952358b46166c2fa4c8b8cbe0b924e1cc8b0ce219b464449c19382270c33789e4938319c433689c0a42749c48fd51fd802e030410d91faa3a3) (q (ReplayFast.packedGroup 6 0xd44820495187b60f7c34a869712a14bce1cb92f2a9731d541ed83df0d6a547434b94b89cd3088473456118eb60b04322560783861d1a3fbc03f0b861fdca7955f9a33a13d48de4e4b8b86392aac5d35f0abd520610f86daa79318f42168474a46300c42de923103e94c6e47b83f711e521e62dd887892b7170c0fa49438c4a188c49988e31315080e2e68202926b1cd43894803900615d4471846e9007076c3ae94810b06210c3c5884110e2200c49a806b128617b49d689e5205a256c1a993c9245d250e98d82bf12861d842f6809d0c954c6e1ec83db145a25c249ac7ef27864c6c3b093ad126a192c2f680bd013a036a98dd3c307b60f7c4d989870bda2794816931b2973256c6a589caa903114c22e93c313152256295853d0a5e22529e1c3db07ba4c5a46ec3db07ba18b4235844891a7234ca5c88dca33b151446b49ada9024f0a4bcc0ad159123e6197821a8acb15942b4856b233a26b2474c8e926be23e24aec3dd07be25749af897892a325446a589c4a9d3352c4a4457b8eaa15ea45bc53b0a5a225644a915b116d52e64ee853113a54cd685190f305fa3fb246bc3dd07be53a2469c8d30a6e14f44e748d391ae14bc4694f3d9e7a3b1406790f29f7b1d9c7de51a58a8e456a471c63911c527061fb872126b9238e1ed83dd0192114244fc8e3059a0af444f48e391320afc47143d5a34a263c466933507aa270428095f92c0e0f641ef8eb329723aac369958b258952e61ec83db2971562e1ec958b060a44b2b03c01d002a17b403c55f98b62167c34549c187aa13dc4e0558b87b60f7c2519189081e04fc76049c1a66a16c42cf868307be0f64ac589c125b1562e2d8859f0d060f641ed83df027e3acc4e094b9a31a103c8be43d58e324e6c1ed83df07a94cd64cd915b0a5a265a98bc62d08914bee39a8a46a34b263c4668b219642262c4b891a5257b13d44c951a5a2b6265c2d883d907b60f7c23d83f7231245b4254918b0d8e51d28cec4f51351456e0ad93e29d570f641ed915322b6103c7554acd81924692556d22724c203cc8fb482f8d420cdc2ea96248deb1b5c98b874b0cd620bcafc44158cc21242094d373103e0662022c0452c8e13dc094440bac2a2d5a094c04508160514094440b8bb65844ab78331a3a64f7a094c05d00f2003cac580452c0e2f7c20a8129077e4af4b2d833105a24672198ca01257a2f7c02e807900860104b238b1f06622c642e992fa86632c3420a9445066206fca6880c916221bd419f840b15990cc642487ed107a1f5c08f83bf23f61ffc8e9933516160cc4a148339155a0cfca5c533587221b6499a565bab160b1c50346f58dea41041c481971559595e1a68b1cac9f077ca14558b82520b14ac54415a4ce534415a412980ba1054094838900f2010414c4415acae0114b2796472c0e532c27b806b07ea105421b93ad059a29ea20ac44d08a611acb1e82cd14f2297c3ab81dd082904a6b2b960717be0114b2794d1110a474ca659647257a0174094845308d601e4008963d2cb60cfcacf565b877e483c324952aac730b3453741298de604a402296072c9e534498a824f17be58e444294cb00ba479403c804100860a6421483b52c17077cb05563d859a29d29e3c53f15d904a602296072c9e5344a658bdf110a591c1df805d00f2010414c812923ca05143ff8515278d04a602e807900820a64a689315049e591c8e981292c222f7c44284f7077e4af477386492c7a1d1ab2bc0452c0e593cb238bdf299613dc03583f52cae192c229846b2cb558f638386f10a2e58f2b2dcb5716822d6c50387552cb5595e022964709e20174022960717be593ca68964700f201043b087670e92221427b806b07ea0a641c48b572cae2cf45ad8b510db2077478a565b83b61052b2bca11169a076c2318414acab0e4478a5653a28a40e41809162ac9f01149ef9596ac9b092c542564787f24f7c3395607ac0e17dab1cc00f18554f1e008800f0302059a5acd3c716b158dea998b40a2d73e8c80e831322d558ceb19830f278558ceb198f5705f23d12b19c2f706223ffa28cc7470a325862a50d1992b2a1f9c295887129421342022c5d329120524b0385f50b8a137424685b72bfe017403c8045008613c451a8b391529587e2848d5c941f2cb415f8a0eac33197424b4b25857e2c92affd5ff140d41b61d4906cac2b2ac48208b5cac23176c3559488ac1318341b98260ac0f174c27b94889f0314642684bdf8c5a2f7a6c1cf811b0557fe15f8b2693cf41044f348e1912e0afc470558fac0a5822a2ec5c328b94f1e1698a0688174f7c2db965d08160adc2ed93c68c2f0b1c58743318662185a513ca272b1e2f4aaeed3df2c625772af3c2cf059a29daa63c59b298d577630f82b2abb3196424b55cb811a023c30855bf8cea19ec2da545d807e51741f34b65951a0b345b255a9a7be187aad2d12901a63c4260ccc1914ed566e01c83e4a63b07bc02e83db00824c7251ac2bd059a28d2abac5ab2ae928ee16782bd1475564e16682bd146128ee1668a3aab1b2c3cac5c2cd14355606317809ca7e70a640448290a63f02f498f93f31dc955fe2ea8f09823a3922440c389110209e413f488191023fbc1428f08a6ef1aac9bb5577a14e0bec7bd4d839b0640aaabac24f1f951f6e1ca82d927e21f6c9ec55658c16144c2145539886e) (ReplayFast.packedGroup 6 0x56f2285cde7152510c6350833a872f118c4b8426f8cde0d346064151806652ba011c50b004609bc1ed83dd07be10c44b088cd26be15641cb811f09d61cb40a844318862008c4b08b7d0a1609bc2d8802707b60f7c2b4415190660544218802312c21b94285899b04de263c2b38716872f0e5c285c4f507b60f7c28589930b3e1f844c5897107ee460c22c88aa8a17200c285859f84de1bd44c7450b92e2142c1fb89928a1710b4218826f07b60f7c2c29189131e20cc29a850a8863269421888d90a6620ca218c39d107e16c42cf826f0d061b6446c89a10cd61f7c35a882510a210c43a5856b07b60f7c380887d11862132428c3db231a16148c347df91b22684335874b0fbe008c1ee83df12d225449af89cf0dae1c044418871069a547a41fc6d710651f7e1ed83df0fbe352c2ba83968fbf268436c88d90fbe14e42bd884110e2252434b83492a3d1f7e3ef88d90db2008c4d083dd07be25b49af89d30a5a15ec4208871069a52e23efc9a10fbe2362412c8d913421f7c401899b104a2692419c02307ba0f7c4b0935f132d20964d086d911b214e42bd884110e21d54401826f13420f6c1ef8a470d1e1ac2401c98b0fc32374a9f46f58dea46f236cc26f131e1f8441984530db220942d8859f04de1a0c401842f081a20fc13783db07ba0f7c28093a712e520fe2d8859f04de1a0c01183df09ea20fc4c3895d18de25da41fc9a10cd6261a401c3db07be200c25484a32311200e1ed83df10a11f8636c882508a616c42cf826f0d060f6c1ee83df10061f8441f81e10b1e1cbc224898b085e21468c5849d231920fe4cd8803134a1f848ad86d9104a114c2d8859f04de1a0c1ec83db07ba0f7c29c918d25b2465c21780fb107e4f0c9d389d108ce22aa401c6f5100520fe1ed8973081a104c7da813f1d6d200e36c85b10b3e09bc34189a1134a155c4cb866b100611ec95e480387b60f7c401918a8db3008c1ee83df0db226843ef84530b62167c137868307b20f6c1ee83df255245ec4cb847b13164e9c4c94833804609bc1ee83df2b162582412c5b10b3e09bc34189a107b20f7441287df22e120962d8859f04de1a0c1ee87e107b64604401c40d12e11f864d087df8cd626923a7c97708f6257237ac02307ba0f7c36cd35f12c11ad61ee918f0b0a46422b4c56905cd19fe37283ab20dd16b634b83490d6915a66a585008acf26841c495f28a2f454c2519164872f09bc28040239342159c3a5826f07b60f7c28b8023234a263c4cb866b072e352c4c98695104a20cc43886b08047008c466451784de26842b3898f071e266a1cbc9a10ace0d144a4438f8db20774b2a429f8e9e19fc412402384de0a7c4d085170046159c36c8397132e263c1c786f52579159e14f89a480470a7c01186d91349145e4d2853f131d008e2b383db07ba0f7c28b80230d1e1cd439e85290a4206fc29584510b0a192c14f89a104de26944c7898b133e1d2c335856b1286580a28bc3dd07be1cac2c385208047159c01193e30a5609bc14f89a1134a263c3a583970cd61c04441887109ea512c4c9402382d216c42cf826f053e1a0c4d0802307b200541ef80af0a2e26944c788ab0a7e19ac79e813f25b1145e1ed83df037a13ac0e0856f0a56145c3a38621053e268413789a5131e264c3a5866b0ad258d22b3c29f04de0f6c1ef85ac871f2684137899b134a263c0eb8f14853f0a7c1ef91d7119a0a7c46b852b233a268446c899b0eaa075c96e883f24a649fa14fc803132e0a7c1c7856704de263c29a83db07be25c427a899308f60fdc2c291888acf0e3c216829f1006142e137898f119a154c5908470871f0a7c22989970dba159c40189a107b60f7c4c588e311ba24cc4cf88ab0c4a0b0c3a988c310b50a7e401876326c2200c9a18997134214ac28588d9133e23349d6893303aa0e3c95e875702a61b742b38695111a20dc3f087ed0fbe21441e6829f06d12366137898e8a1709bc4c788032686142c46642959e4a0a5479848c38d2a1a5ca7489928a1726843a98803132e1b741c788ab05a634843f587e12bf2142a401c997133609bc46189a107b60f7c4c78bed1326352c4018948918714b44c748038eaa41ac420887120591d3e23d93248b5b4bec1ee83df0a52520c290429589463cda137c59f0b4e54fc2fa89c511861d3c27d89db130a591c3ae967710921fb44819329071216b42cf85b10b4e272c49088430f161bcc011880312824e1404c829504c209bc1cd88d8920727143a784fb13b61bcc46182d3059a0afc4f08903100625024e5c9c509f6276c4c296470eba59dc42487ed03ba0e641e682c71185271627889c5132509be2aa83ad04dd27164e58971138a118c45549dd88aa11844d849cb89f6266a4e2c75503ba1a541a69490936707741a689fc84df1d849cb426984d209ba44ad0711fbe09c485b474f8e9e27941a6875709e2272c34a84fb13ba261c0ee9491136611844f1474f89e213ec4e2874f134213c434a8977112a597442487ed1dcb0e741a69198912b118c45a474f89e213ec4e2874f1342596c43a88452cba114c44a95bd1dca118cb0a8980912b2254835565d8e9e59dab23c46311852716b2389c4acb70d34ad0564793b6304445d426fa0e23f7c1378efca4870ba48d54f918e9e3e4492195bcac2b4f0c4b949b388a611549e189b2aa3b))) (q (ReplayFast.packedGroup 6 0x22cc1b18389052222621b1d4590e7a3be44a9959f0692277c27b897f1382271a18fc931063a0c7c0f881ed03de516493382b10e6e24ac4b54361906e07b40f79267135d0c7e0ed82d309b220dc0f783891106258c18f829112190c7e0f7831f253209d41438fd6863f07bc13982851fad0c763d08931106e26ac45989d50c4615ac0f881ed03de516415888b9114e1cf439b80b9037e3be41c3894f12ce07c40f681ef05a61d6c0ec90a120f241441b08363063a0c7c95748b383da07bc93348af9f5a0ec2456c0bd1e4d229e3d08931106e22b445388b8915b1e84498883708ce117c4d548ab9ff640241788f4e914f116c45648a39146273446a85351371228e45188d10a5a233a451c5310a7626da44fc3911219226648f838d12d522361a88022910707c40f7837f070206fc39b8d0290fb01b43f7485f8b66168483b4837819218e468147a1926207b40f7945927be499c15887a1106e217c432d6411b2520de0db872f27f51e8649881ed00425774498945903da4f7c0f79267056206dc39793fb126251640f693df03de0ac405c873d1df213ec0df87370a561e8214fc699053d1e860f881ef070e2624465895f1152251c2b5814f03a61e8427a89908f4307c40f7838712be26342d9802509a6045c95887a10a5220dc446899490bf07bca5d91a690b707bc8d38ac890a30994b1d4843a6ea40723f2d2530fca0f1a41fd65f2c8120ce2d985a1104b13fc9b4480381325902191cdf906450f660b283d88fdf1d5c7934551992a116c65341e183c215440cc47e18c7258c23efc40f00660c6c10194ab0f691e2e2ea823b257d1d3e26e83f88e4f0e0c1bf860d2a091c860c8808b26a51c0625584a5228d1bd63178dd28db30eb40cd40ff807a03fa35ad0e90c773dcc2d8c3131fd1167e2338a1a81ff03fc1f345698ea221941e44567873a2bca2b2c0150dd21bb493244d78066483222ac5350a7e14ec66b43db97e23d7a1ecc1f103de1bbc1c343d58eca47fa1cbca3b14050a3e5b18ab320822da2088cb6505a60b3c5044027abce2d62011c75b1c5900762df83e6802b008c4b8801d09fe00542308396803b00744b88027051e0444011813f02921b1ca2a439788ca22ea013c11100460f6436983d5081e44a200ec02309fe266c22980150c7a11d4471801c802b11542b28397002a009c088802307b20f6c4aa88bf09ee13fc1ac89c913ae27fc4e084d7127d11560a484550acb008c2f68014872f005401185ed1301007649f85b0802b0e5c2b385690aca229c00a801d00f20a3c2cf846e8ad3159c00e8023002a01e436981111cf10e5e31d85670ad20b34011839709fe25f22b4c569002a007403c863b02220f641ed82cd13fd0a3e088802307b20f6c3698e95051e3a5a31dc0271202239c44c88ed0c76114c22c93c311e518ee31d859f0b6223f231dc8ed004613dc2cf88f711fa27042b288f28acf159c47845a78c4e586a2b3c01d004e169c10d8569004613f427f856712e116c608884348acf04440368567117622cc11487bf0a5622da2b4c6d30045159e08883d907b64184207905e8acb238c44f44d791c626c221ac75d0c750f7e1bc82e887bb0a3492543d582220f641ed9127082644ca147c40d1d35009e1ee80230d420d5c97a8f3507b60f7c6a581110b62009c27f84fd0ace4bdc317828f12fa25d4174835d24ea1d3c4c38dc905a10a3e2b3801d002a01e414780231e6a159c97b862f09fa13fc3b286a106ae4bd408e83bd022216c401383d907b64ae4963874705d2480c26b82d106de156c469871f1f260c44755428f804613f40138015021e008c1ab813f086a3cd42b392f711c613f427f92f507b60f7c6a581110b62009c1ec82e9051e135c38f856509460f548554565822226ec4d395ab122d135e363802287ab04441ec83db224e3a54801822f26350a3e0b480270752092c1ea9473051d0f761ee802306ae1156088802307b20f7c27e813f137e1b1c54a43dd80464bd41ab83db07be352c2d8802707ba13f44c0843513a24d7c174443582220f641ed83df226a44ac2078e9c822310d4088897107b20f6c26b8a2d08aa008c26dc4ff08ed135e26b88e308aa008c27e811107b20f7c09f86c70d7626fc4598759126d135e3ae8455004613dc088897113ba59dc421885f09ae27244d486230c89135e01184fd022225c41ec83db07be135c4d384db145a04fc9ca44db88aa402c01144d7822225c422a89dd004613fc1ed83f708da435a22ac02309fa13fc1ef84f7022225c41ec83db09ae4f0c516813f0d8e1aec4dd89a7136a0fdc22a90d689af114c01184ff08de238c21a875d2cee210c3c58971004622ac49987ef00da17b44784435804613fc4cd43c588f636721e1d0d9081e433a0d5c1dd07321362088c8ab12e215a435a88e30aca0f141e1833f00460f041ee83df059a23cc27b84ff09fa116405e931b11ee23f447a87211382160c473883d0d42203c21a87270e4a136c26b81ab08f6044447445698ad2167e27f80228ad31ad447183c5078625c40118567235e15a416989b109ee3bdc2cf456991c625c48d78023115e22ec45f84f71dee381c45a856911451ad644f8567127d167e4aa89d7275627222b4d3b326b9159e2f68022872f229c0ec83970eba160c2b3884312e61e2c47187ef125d159e05e845d259e) (q (ReplayFast.packedGroup 6 0x237a345c1f103da26222d7c34b068223922d0c1f113450f660f88343a1720c7e7ef82fd21350b2e16588370596008408a83890c5a0c7c1a183d912f623042298cee87b30d0c165831d0bda0af444b434385960afc18e431f80420c7c18e82bf11710c7e23588ea85970084165862d063e17b44bd83d9068620fa1ecc46b13310c7e00d801311de01e44db86c911b50b2e1a185b303e21684165868b063e217c084847707b10c7e165831e87b342847f482fb1ee50c7e4ce811485970454412831f0e1e0d0c01280131066315c33e810f0b5e228c1ec965f2c820b2c462853b123916be0f88f770b5e3fb2412c115075e216a06cc1db01b10b2e18e89bd1162259446782cb12290d0e2d985a1104a0d0a4ced65f2c820ee2475c62d0d8e25ea1a1c45300420d0c475862d0bda25ea475c99d1152119c4cc434383e207b447588fb1ad21b2435e83370686254c450896f88ce253a1a1c31d03da0d0a47dc8ff112e119c47d48eb88a600840f680130c5a25ec3648c2f12de08ac44b846311d526de0f6822a92df008431688fb069625ba4bdc5b30b422cac342496f91f622e40108013185e25ec46d806d0d9239e2010c02112de22a24d1ce4d27f239da4c4d0491f8a0bf482b496f931211644b74803863a02ec08a83891005244e7bd8f6705fa3d0a401c80326a121961ae83b0907f04541c4857e8043244c0108013107e02b443248e1857a2382489c85b115204541d789a3063a04541c4875110064d5a42dc85b122526d60e081b915f9123e373848f2a8926c62e2868a935f0194a9b49ab82ca1bbca248495070526a648b8198934f25540cc49a5812a183c12e46d982b21b621c6c38d0afd2686214860b0e2d267e0ef92c9032d266e890911f093a445a4cbd01f05fe3fd24cac0c70051264e1c381cf05524c224c8c2c714090d862a58360931f02ac05488f6931709f436d46f784f6033c01886f717f9261e0708480930b16a42ea85d300d200a21bac375076926062de80d692ff1b8c38943258eae220c1a48697064925f6043962a92f349349af49779876532c2db49758b6a22242f74973875e067a4b8c5d503da1714362920120fa18342da496d8bae3afa4b5c34d14a1005600a95be92d300549f24967802a55d24b1c0151b6d19de00a867692c30054995495f802a510a4aec01526d9256e00a93c092b300547204955802a4e7a4a8c0151815253600a8c1e8d37005434d4949802a398a4a3c01526c9250e00a928692830054932493f802a2b3a49bc015274524ce00a952492630054aa0492f802a4f32495c0152899249600a937892430054a05491f802a48fa48dc015252d246600a93a4922f00549dd490f802a4b92486c0151f951c6e00a871a920b005493741a1802a0682481c01524a1240600a91da91fb00548ec48f7802a4772014c015005116d600a85b486471f9c3f187d10fae0c8a473c8e7239523d600a83bf2a964964a0448f38c3e54d45f0919a91e30054900860d0ced23b637c859091d309ec13e8f2891cf09ec13e8f3e91c737bc7ee48dd8382581a46dc5a10b5217d23fbc49d0fed2366312961091af0eac9c348d5871258ca469c2211bcd234637191b4919b0774a6647b3807e1eca44fc5c517f51ca6394889e919300fc4ad48c38cc2378a45fcce119bd0ffe06383fe917b18bc9d748bb898a52123b8c1d90ee122de2b68ce8916b11ac92d415f82be28321eec08907b9229e00a829b063a4be2452cbcd18f1227e304921491370d34b3640818e96020244cc1d51cd5220e3ab902c8457142c7e28fdf0456393230aca491fd116be17d90a2854316ec30a4115863a07bc2d78115054207bc14889128543090c1508fd4906f0c7415f8aa9063904560f881ef022a4bac4af45af871616ba3d0c46b268516be0f881ef022a4bac54c839912190dfe94d8ef0822b045418e81ef057627aa150d08f04fa27aa08ac1f103de2a644928115113e0e8c1bf81591189045608a85af06b216cc2d0868505421e822d7c11503da08fc0358a99063a16cc2d085af0b52226c487878f123e17b42d981f10b4258a23d0c31d03da07bc3d042a185420c740f881ed03de46ec17e8fd5053a3f223d0d0c720d20a7484842a1863a07c40f681ef2102427414e905a822b07bc148831d11de0af408a85b303e216842d781ed0b5207bc492890d113e1d448268d911fc241cc0fc82a10446242c1e493770fc62464a3086951e6a24822b4c15b0a964ce21c0d1df27090d860ad81df280d045608a890506c225640f881ef06fe056446d831d03f20af40f6839b209904561ce811486c700e46b84115863a04541b181f91532237a08ac1f103de0dfc0ac836107b20c74485894d11ca232415e81151c050d8e0f683d903e207bc1c086d506fe056482d8fc905220d8a26cc4fb0abd0d8e18e955f11be246c46283470a6e0bf42b4436183e207b40f7838106fe1cd47c1431f84c600840f7801312f10c7618e8931106e1e844598472863b24c418e831f114e0d8422e88b311790c7e18e8931063e07c40f681ef28b2499c158873d0c421cdc45e81bf1df20e1c45281ef03ba0d8c44d82c9071a41e47f4827115490d8e45083630682567a1b1c1ef07120a4218fc31d03b624c418f836305a61364498831d063e0d8c16981f103de0d7e850835f20f10d8e1ae81ef06c2) (ReplayFast.packedGroup 6 0x231457681d506d220f46604369871615c42b68caf0d2a0d343ab966106d21f8a2a8c56d0c2615bc65b81ab038615444628aed07564a941cd92851bae188e2828dd48aa315b43118c170c2615bc65b81ab0a5606ec0e185730752067453a925f057e15446ce462383561ce40e183a704964a9446246138ada39bc4078c650ae232bc309838b1036330434a875706d21f8c1e5856383b229d21b4c56d0ade32dc0a986dd0ae632640e685630fae21341b486230c4e090465f9315182d206e73786130ada203c632852b0e721cc42b8856f1036330c4438715106a3102443c56d035639bc4078c650c26206c661852b0e721cc41d788a9107b19f4388481b8ada15bc65b8571195e1f6c97a8c4e901f06ac39c81c307060eac1d488c48c2707242b6873f067e0ce41a08c4e8aa314146cc41d783ae344a283ca7b0a5e29ca1f9d43919910e962b68573266611bc6b042c9802e01e20d5c1ab2a1a1d0c398864a83af05046a841ab8ade06ac0b488b911520b2446088a10a6232e431181d70ade13f465d8e07108220f4413880f102631da164c56d176632fc1d286230ada32fc5d985730592229449c43c585fa35420d5c3f303560f14084846d8ada15bc22dc46d196e330c2998ca4878b06ac1f981090a560f1439c87310ae61c5c1c4845b175a329c2a8888688b715bc2b9852d1972325c5d882c908b615fa1e2c56d197e15b45d982c90ade32dc2b88caf0212206c1e28ca488db11b429c852d197911b6655852f194506ae2b6856f11722bb455b8aef118215b457682c903550fce29581bb038615bc1f981991172141c460846d0e722314398852b0e22228446288a90cd219f44d98af088db14ac0e181bb07e60664283856f11722304309856d0ae605b42368d068a0f184c29581c303760fcc0cc856d15da05b445c8cbf0c46231445487390e621c4433e8cc10ea615c42b68caf0a56070c0dd81991152231433e8cc10d2a19a42b78cb70ac612d4a7585071a1123162b6856f0fe716846618cb70a6e2bb22d0c5a115e614bc57546138a56070c0dd83f3033222e42b6856f0ae6236c1f98cf70ada2ecca788d3e87e715b41f98d3f1a26184ca7f8bb28c270fcc39c87310a56184c388856f0ae6497c69888c5197214143f98d3691b7230469948c58e721cc429587111a2619a469f85710ade15cca7f8baf17562ec422d852d13662eb433e8bb68c270fcc69f856d0ade15cc9498abf11b6184c64f845b1a650fce1f987f31cde2312443c2c90afd1686298853d19790fce2b7857324be14ac39c87310ada15c42b183f311c223946fd88ef0e221c5c33e83891abe16846578bb3193232dc65f8cc104e2141c3a986230d2a0bec6c288871b661f641b5923d18c91686472856f0ae6497c39c87310a560fcc6fd88ef0e2e1c446af83890cfa19a42d09417069a1314a5045a18ade15cc92f85711b3209f42d089b3175d23be2b7857324be15b455f929311b6184c64f845b1be923961f988e10ada15bc2b98505197232dc64b8bb108b6239465e861308da3812472c56d0ade32dc2b88cad0a561ce439887110cd219f44d98cba91c314ac39c87311c16238438886690cfa35942b6830711ca2ecc2b88573175e2eac5da8bb703ba116c4fe48eba49e2eca470c56d0ade15cc55f929311b6184c64f845b1c01236e5d8852f17710fce2b788e111b6382c1f98e0b0a561ce439887111c1e1be42568caa87e715bc46d8d6511d612ac1f98de491d72eb4472c27d1b3923862b7857324be37dc2508bad194e0b246cc48df9c1e0c4c6b248db8a0a128465148cf918a350c68982fd1a3d23166a68dbd05f635ba460c45b15de14c465c48a98ade22a4460853b12512306575852d15cd22e62b6856f0ae6325c64c853115c922c65b6866d16d51e460068790915315b4576856d29ea3292450d51b2a31225e1dd856d0ec61b944b6483f87da0fac006921c854b02f431382bf0549144e2898f80906f17a4412c90f0c951a2e48d89688c871a6499245a9872256522d0cbb70592331223fc0c3018e24821ecc0e1094a11fa165c4b325e109de2e286c915f100868238fc504e2415200dc01b11b6006c16581f119e24bd4010868b0b4209dc477831d03f201b44a24277863a225c0fc88a080430c7414d88e0803709dc2f682cb104a006c18e81f103da0f64321829d1f8e419417e90588037209408a8389004223044c1801b13b2118cacf4021906e22a200dc02104ee0b2c0f8801b0b5211ac27a814102925a0241bc83f116220da42fc76710bd22c608a88a38712216a42fc62d08d6192a42dc1d9153920fe0f881ed06a64b8a41bc8251142255c4a2831d057e04541c487571a421fac42281d9288a252c27a894e904b09dc0f881ed067e17b4971834d104920ce1898f7c904b0d044ab464383e207bc83f8fd305fa423213bcc5704ee0b2c18e81f125ea228441b868b0c8607e41ec8359112d190e34581f10c85200e87482fd1fd116be76f8efb05fa3c2a13bcc57059607c441b92f50d1609dc1ac962d07b201ac2d786438636429c1848fdc8b5f0c744a9878f128909de16588370d1607c497a831d04ee13fc47d81f912de254a13bc31d017604541c4882503f2254c0ec85af0c4a200c93b864326a209dc4854825863a02ec08a838911fe07642d78625100649dc321935104ee)))) (q (q (ReplayFast.packedGroup 6 0x49a44e8467783de49e430792cb289219dc92394b10bde06fc8fd49d38b7a028a4e8d437216d273e2de85c11f852736a2494b0939700dca6148078c02201a30ad5a30c290af651782bd140927261898f9c938f197c17349c5a3aa3cd42e885f4846b08d41e749bf92ba149a4dec37d04c126ee2fa923510360eec13049b989fe17da2b2c3bb0aca15b24dbc161005126ce186830f1ef526be2b6871107760ed24d6c9ad060e0bbc7c249ad9f1e0bec87d489d86020bbc84e479f8c5a227209bc413045e262a095c047025604dc444879f015e05dc3bd49a988c610d24d1c1b726d526761de811d039d266634795b0932f174cae74993877e047c0ef88a10ffe052c03b895493133abc0689162930726b44cb8f4892f7107c375938108a125d61b592608f3f006c4448047124a02ba2b5c56b0f3d1a4e2e1869292e3018c02f81ce92df06fc92e91c30c62113a2b9c0330ae525b697185b7092925962df930492af20f44a9c177039d253e1a091988eef1ddc4a78fbf09523eaa4a7c49d093e3ec23bbc7771f81252e04881ce9293109c212860b0a492516155965092731a0c49486550cae191c324856c925330d4341407380e6264a48fc073135d24760398970922f01cc4b6491580e626a2485c07312e923c603988f0920b01cc64548f580e623d247fc0732b1d1466039851891f701ccb0c48ef80e6593a472c0731c11238603991ee91bf01cca5f482d80e620b246dc0731c71233e03994b2918b01cc5fc48c180e633b23cdc0730f3522e603991b0915301cca9548a580e63af2450c073129122660399212911301ccb02465d80e61972443c07320f921ee0398ec290cb01cc7fb484d80e64c62425c07324e120f60399554906b01cc903481b80e65542168c07305a1197e039865e8fcb01cca1447b980e6247a3d2c073285d1e4e03989168eff01cc9c8477b80e64ada3a3c07324411d0e03992168e7f01cc444473980e64aea38dc0730e351b0e03986c28c2701cc48245f180e648022b8c073247515be03991f281cf01cc073456d80e61d1a0e7c073039d15460ea839b0fca2262267c0730cba27a2266c073135e101a25ec6410e610f5e4d29336874b196ca0842f980b608ec9a241e5a446486a0ebc5a50b3a17ca0e4c5cd109506ae3fe8855241503862ce85f0803b12bca56801c81bb1694344409b8da63f32039c1c902820e9426788350aa2072404d83130b82052406e856f0e721334029840f09460f9c3fd877f0c2601ca04dc1c9013603760d580dd097e15b42b886d30a01026e41a8d430076154407081e5099e0fd41eb82f903ae07240d580dd099a4b4c2e181490ade20f402983e70fe21dac25e945d0ef6098c04d8b951a1d12f641a84bc899f1d0c267873e8e87133c6ad473f906a34b41898df28adf20d4679831319b9133641a8ded062634aa25dc2890db50da643d84ca83af075c0d580dd09820da40ebc1d71ade377418684ba897b08bc6d344bb8976350a0ebc1d70979132e0188051044a01ca25ecd550626213225dc1410391075e187831103ad0f1611c87a485f306ac06e8479097612f42a841c9903620d46e881c91b7e0c3c6a841c9903620d46e882f91b5606ac06e8d510626348c07581930392370c265804b021d072640d8dcd039236040d580dd106a37446a883131a46064c2b7857105f236ac3c98dc909460f14680829310ca1ee21e2c81b1aa20be46d588351ba20c4c69180eb03560f1406e41c9903620d46e88d510626348c17c8dab06d653b42d2873f03924fbc19d92851b8e06ac06e819301d61d0c6c783b1051a34046e686f719ce010c02d823b125e4d1a1e2c4c328e50be61e282f510360be46b788871aa10f1640d83c505fe13346df8ddd110f06ac06e84c1267913361e284cd10360bfc6e881ab01ba1c3c94644cd878a03ec16b81ab099a03721e2c2d7103606ac06e884d078a348c266cd39119d0f160d580dd099a206c0a083c51ba1075e40d81d6909b349c40d81411b7d20f66798ded081e37ca40dc1ab01ba15b42b78835103620f46b783051aaa064ca7d483d906a206c18483011bba06ac06e819329f920d60d580dd09820da240dc81b1ade0c2c689481b860e0c246a1480f8636080a39cc739007a00cc66e47399a5600bc675473184fa08bc91846238baa17ca309c22f1a3515ce0688e108aa315bc2b888cf0f26237c69b446d89fa0d6a1f9d36f0d250da636392e8839b077434a896a838714e42968bd083772a2429c8a9e835706ec39c81ab0e6214ac38b41bb8356073429581bb038615bc2d0940708d906ae0d583f3075e11b427e836887e70da429587390e6222a441e88c486d30e242b6856f06d22b0c0e681dd11421a541a695ae86d30e240e681ab0ade15cc1d78e3d07e6077434a834d12d657ecacf41cd8ada154463286130c460da40e68cc08c4715b42b14613901e15b42a88c650716184c2b78cb70a5606ec0e18573033a375c92f8622839b203c2b6856f196e184c2b981ab0a56070c1d7846d106a0734282881b24be4ce20e6c56d0e86073415a8c171b3a0b0415e8cbf0bda2d5a40dc52b035615b440783af08da20d466186130ade32dca7b881b0df237fa41ac1c3051a4ce240dcd990ada26643a18739039a0ad46c28611182e0a7433b85d51ae9203e2b6855118ca14ac39c87311152) (q (ReplayFast.packedGroup 6 0x15b2617d009200a10bc8034bed985e2fb2620c4ab0eed30d63bb84af25b130be6c18f530eee0bec7c349fd8dd216d24c8c00d13211a9e8d186a70b690b1e0318389058e27f4acf8a648377018c1c482c713fa06ea60fc5ab04bd2a461638a6e83772994aca81bb0a5a14bc5484c0b8cba13425fdc5a314852fe64ae962097e312942578f3896cb1e949584b599da63b6c2518ed495fb1c342b64aeb95d612ac256913095d744b4257914a959f12a47c94ac38d521a942da4aa98c1615b2530c4fb08ed23a647495e0948716ac3564283a7963b241418f5491f3241407c43878ada0e1c32f86ac91eb22840e783710761210e1b881ce8fcb2aa43f28ea5081a3a8a3f2c4110826453a3dcc2c72829039602880e48eff17b43ba42bb92a21c5a140ce93222e103c88c427f9c3a3c442078f1284f30234065426b825e04ec0e742679e3a034c0678ea884cb177447c4259858e0aea031c26304ca09fc421808904ce0a0403195711ca5018e131825904ca09fc421827900c62864133828115d640449ef840f2026425c2e9840308ea503c279826a84cf098c13f884301120994ab9826304b2099413f8843011209e45758063143240a49ef840f205e425c2e992ad08ea503cae7800d26e216343f280ac80c7098c13f827910862bac044826504b20efc08a82a90556018c3dc8a1904ce4074808803d0baa23d4729840f20261d3cae795392996406480a842d094a21fc3f887fd26f6406c26580b284cf28641318259077e09fc42182a900c61ee4155827915d602241328115050240a42ea88f51cbe103c817874f07f240f427184a504ce19242b680b30c1a54840ac877f06f216d42e288d494330b1c52f427984fe210c04482632ae209e24c8c01912b110ae91a825e84f32b3c13f88430112099412c826314864f7c50c862f2846192c5ac8991212e1d842f485e304f210ac7298ac301aa298250cc26504c62864acc823f16ca0a0472984130822404480985c715f92d961328e5f082610449898afd205d2b3e1329017050240da521c84304ca09641558acf0c963d443b08b59058a09e4729901701aa29a450282050472290c1a4900084f30a0472f903701aa09e25acc27f04ca2d9472f903708262d62567c27f04ca56cc5678b658502394c80b841316c92b3e2ea8e5f206e104c2089029262640bc02491e70bde13bc1fc4979837e06dc0cd44cb831605fc0e7442b8c1e10ac265851b0c1e4a8426596130705210e1328acf1085247616892370aad214611c92da8f7309947aa82811e91018e0448063279d1ed64ee8f4e8997022430792a112f210aa13fc26504fd09e61d08a6a84cb09f413c8265211e09ec78f825904c6132c3da885127be2acc756840f082645748b085d3080e425cae7940f001a4dc423a91f50b1a1f923dac089077e045415482ab11ea3ab442885d50112103c8ae95cf0e862472265c27d04f20994847827b1e3e096414d82630f724f7c833822115663ab450c909722ba09243da877d099524767d1916b060e24742e28fcd224523d6020805b2812077c47a47b985520efc0598d3517e2018e04487430306018c3dc4bf19f4645ac18382fb224654548824991858a26425f6c2c714c52f460ef87fe979b44941898f8a8c2f185c5034b2181d6271a4ecc3bf055617544ec42e185c216d24e4c9c922c52aa68ac8ea9081e45424ecc5ef0e4f1a6c309426b80120ada133cba509da11da12cc26b05022764393827f04c6099c7ec95050b46166cafb8d6b0c1a1b0c2fa823d1cbe022412c8b212c1a2aa45acd30d20512aa62d1840f082640bc554903684d72764393827f04c640741358fd52a0a168c2cd95f71aa6183436185f5047a394c0448259164258345ac8b65a61a40425acc5a3081e104c809901715531924554857096432764393826304fe2d6413382811fb235ac5904b5993b209fc39382631aa640741358fd5164357dca8285a30b36183436185ee95fb174c67c4aeb809255f2567c26705023f62561d015085e404a0a1c4e5080904c60a1813111110aee15d8a3093b309ec13e826504f21c9c131908f1bb63c7cafb95050112168c2cd860d04b21b0c2fa85ef047a3ab4b0685a313b24584986864922aa15c4207915d1553138c204800d2af927662098851a2aa47b40248d7f22d51c9e131885113b22aa4af6823f158609fc04482592a0a394c3ba960d0e4e405c9868649202215c42078acf20251c9e209841120221c9c8094ac384fa09ec78f8ead04c6022412c95050eea58345619161261a19248aa8571081e4574567c4e307f12b0e209841122aa4574393c04900ce1c9a554c26310a22acc13f826310a22aa4559c0412af92aa64ec95ee954b0c2c80f4727aa0a02242d1872704b121464ec884313b2214254fc133153322240584a93828a04cc0e74727822a00a410e815d05b61c9a4ecc3c113b209e4140900c94a325540e749d9a00209f489146ff8df21bfc86348e393b2238a51dc75f145f240c3884a0d860e0c2c7f84a03860e3fa24feca43069229a24f7c07503be25540cd49ed9fe2472487a49e993ee27b487349e59dd650b47f649e392ba14824f0c72d0e7a192a4efc6011b8110c608e843093bb0c1c1859038886310c419d85d10bdd276e149837105312766189957693af27bc86d49d59fda41ec13890f093a3) (ReplayFast.packedGroup 6 0x2cfa705c71912fe1562704d651002e208a68dc0991a350b8612982e10705381e673856c9a6f243c69b4e05822a2534364906e8f2f2bc4664879718d1380e04882609a5b34b47439053044a3fb2700d2d9186a45e43bb4af38aea2bca6ffc6d306b523de47b84dd00d12bce3d485390a762bca6fdc34d176d37e64a8856c9bef103436d4df5921e15b26f9c411224d1a9e353856c9bdf25343614be38cda2f8c77248e381f6238a6f6c50b1fbe39441148fc69bcf196407c4ba397022eb2469c4351745142e28588d3045e08b47324de586a22eda6f1cd8d0442353a6eed0030442417a6e5c36f05c92dd65c38dcb16e9109604984249bb725c410c4d2d9a5a39b41108e5c9393272480b4d999b322f126ebc36f1151143e28785569bab42ac20690ac9ba30ee48544dcd8746567a6e4cb8f03f22dfa6e3c1d5079d370e4439474957b2af41d18bdc9b831b948374dbf886a2f526dec7370e2d0f2634a87571d8e0f226dbc757079136ce2bf8bb2915f22bc1dc4dab882240826d3d449092a340239cc04f0e71367648b8ce89b3357f45d64d95969a2d1c29e8aae82c31bbc0b04d9392b64d226c8c2e72ab9363e2bf8ca48d0714c463c4527910e1a0a1dbc03d1d910586293852909624ac204bc09712aa05841db4b918c5e2e423fbd0ab215e42d484d90b30fee3f7a6c2c69b0ac936061dd81ce9603224c73e4a49822a0054389476f89ee5922296c52d160109c6842900104e2448a302c5990b4a1a0a217c0091491020e3028083085e1dbc915426da11609b489149f5801227d26b7cd6f168135d6306825a9adf0d1c79a8c449ad318342b64285850a3c626b2c28705123c3a6b0c57f168d357e21a8b469ab742a47ef8287216d2cee360876503de35142b288e10c1a54821c6c009168e0e3459d4d5386822cba2d3cb3116ae2d3c59385a716a535362bf8b568287247c0a181ce9173002467d8da30512352228ec11d077a1aac6a588b90ada03d40de84f109d6147424b4d3f98f231fc56f853d1a674c9c63c4a4d98fa19b463f49f593ea434a525c0091499275e00489d713f227d42078a4a99cf17443564c0980d225525f6cf6b0626431a559d5590d752a4672684131fc52a1ea658a2c924739347f2840f1fc50dfe004892306fe0a141398fd086ff00241bf4881801222047f08eff051243123efc1ff1b2a1f7c6c549f5801227d244ac009112928de01e8f42943331d463f8c7d039a31e24fbc5bd150d277621a8c788f6b1ed44ee83091f7523d6561833891d32b0c9ac47b998124cfc7d444a794b6104c52d841122de3e9c253916c858b04fc699400980120b1213dc27b029655fc15b42c7838a186c15b4283812256d213dc0c513460966020807883a30efc15b82b311c2030492541bb95860cf2004c0092ba1018e9648c6d1a1d00261318259001208eca3f91fb27be03040318767245e55c44749451027e09ec14184ab09f62a42031c259001208ec9ef82c704c62acc933400984b20efc2f6806304c606ec3b3922f08d6425c47a823923f656dc93380c10c3e492c1a9800903a228dc50c41d18f724bc2004c263001215b4031930d0166542c5ca8d35187e13ec27a89c719ce23ec0e848f5837623d46a68a1891eb09640dd8767245e11ac84b83bf04c617b400485e90bc6006c031954b261a02cca858b95031205f411f820509ea268c27d93150c3e0f744df856d0f361ab4443865f03a333f45f641bb84b206ec0e8823927be0b1e23782c68f7312fc26293391a7d0b1e99989f683a306ec12c82c7134622f40e842c784b20efc00d806304c604bc09d8edd047e081c15488f483a306ec2f687b924d106ee12c85ed0bd2178c0e8823906a64f7c237806324ce0f749ef91fb281e098c004801b0c961cb43b083b304ae0dac2da81bb058e01246bf952e858f354c99982c683774f7c1318009003614045238123091625a40dd80491aa5074612c826300c617b4004954b2a16178c11f89a3040a4c54986806307ba098c004954b2a160efc9988189032a4ae449395cf03a219246aa856c83a3508499981d11431355627886ad1817221c6054d53a66607426a8c1590765353613185ed00121d9c325846b047e532c51b8d4389f64bc269fd229077134de30885b49a67050411f4d318122097a696c22f04523f3a695c2291eb9349e9739446946716fc2e18a332089348e2e28705114934862e288870d09347e0458450946f28dc7134d1ba61a33d205ac12f016933f667e8d83081e3bca689c23f1a1f17544324d0789523e324bec04712f927f6155823e8ae31ba4376896284fb0eec2b6857113f907460e8827d2045337e39a8d06946f23a42078cdf11d2103c51b827d1e5934268978e9f081e44da421c843105909ee4f2827d04f63cea683c6111585340e07789c69a031bbcaed4cf9997a212a05ac889016933de0be888911fe33ce00680b099e319749584ced828e05040cc4ceb8ec20ee2674c91f0811339e44386890b321ab2670c9710429337e13d95de99bb1ce443249098d2e242257ec70715f9335e561856c997b1cd41b7833898df0efc15982b500be31ba65bc05f0435264600b8990993f403c7f982ff1e8d185e2b0855d09624d7a162c263058a185a64cd59f168d325e3af884a991718bc14d831d077e1d9434d856c98df1ce410d4c57865e))) (q (ReplayFast.packedGroup 6 0x2c2c5898b17053e2c52730c4c11cc141f621d81cea0f71c142f8506b886a2f5a80ac379202941a6a198556a0cf10d458c50619562027c503505f9bda3ab4849505b8eca006c2b288a8863f17b43b290b920b6191c470897b063d416e8ff90b11bda3ab26b4d0ab217242cc2518d688ab7130c2ad4a0b819e282a82cd0c7218a1be48614f8d8c0e4922093c1271f193ade2068eb6981713bc60593e69a3f021468f427184e221fa829c0b315913b8e85590531cf1284604a8ee29417567c50549e79416279c5084f8d818e59926b4d0ab1cf242dc54b90ae959f2bac7c68acf1f292aae6f6823f1632280494a8aab086935166a28d692a41414e20990b0a0a3192c8ff81ad2b4e42c2826c4351449412601c80e2a08f180c0715041811e10a21f2d21107c940f62108028a06f1b941d84f91a84a165c0d24b63898615825afc5610a492826244954485432c4c5b48b6314123e445af42758afe2c62138d211054109b6136827504e140be33c86810b6940b605580a9128d2c9644480ae857b0af45924e63964a398c8554ea19d420c4c71a50298cba1242730c88727d524be317892e9c9f398418482f31c9d398674882ef1cc14086a498408964b2c945024bff97fe0a62596c2bf165925a63178968a0330d2c1a68b4a985b30b4a4c4b6b869a2daa3c4c78903e93f2600c8fc8a02b183437847398e72376a273c4e716c9404e0c880b29bc3378487d4b3386822cca588d3b708a11af60f786bc93832c645848b1514022c344e08b108e8707bc02380891a8a23f43a14fd58ba633a27e5c8811e720ec2478d1b71f963f5486346bd91e21af2285c44f0467031c9a2422b845637b42858232a0234a5455590b0a017206c2da500795860cea800c639200133ce204801719e5400606482b899e733cc2044ff78baa537a7e9c56d122e1ab27e4c01702ce25c219bcac3066d36beb1292a69acb3a2472682891c3509d613a82871fa509b6136900c850b35947e48285201935967e48d651b5d3f66187911c9bc3451417e9008936325c49a246c5a68a00646f046bd8d8a1af4309888713613f5e1798fdc979b2f348004fd586123f827e7ce2d05d1356e0048d5a9f9746dc8544fc99e1e400414491228a5b115429c852c9f8f0e2c1ce8c6a9f5b31fc1d18ade9f571efc63c4f839f0610227d4d10305f63e72601c30f18053e9e9228bc486db0e74655432986520db40e7498391aa260a2b3c39b0acd3e0e941891693db06f44f6495b831a06040e7452992b614a27c0c70510353dd60c4817d039d337e39e8cde9edf16649804f1f9e3e3d0a731d45d1fbd38b60778e2c9c0357ac8fd8a128eef38043bb84ad1cc53d7eb2682928847181c2114f5d9eda12747ba40a7814e352a792cf6f1e4a43726c0d6590cb603ce07980ef1b020b927a9ca0d1d793cee30384289e6f0c3479b4f3995920dac4404f3785f64272798c009045a1b6a554cfdf1ed20bec84d46078c0e2aa2796c3fb1f893ca67948b809dbb098c76e4f298a1a1aea01ac035007a00e47654a0d941a3d0c1848f7a9e4f0bec8504f2586263f9278fc3111fe1280e5018f729e3b233cace874697db2fb47f04f158c260ed2789c67b0c252f1e97082e8943f3dcc18990e892272f1c50f48e391c6244a772cee513493b4e01f8ed299af0ef466b4ee3abba3b8a198c33128411ee63dc9173093e45da77cd5650ad93bc69458ac89dcb508430f43b780720eda769c03700763b4a2cfcbb50b3e2eca5e3cbc508ce2f1a771d26d286652c276ec9a5159103862d280e09dab246c15b40359e0200d47b6492fa81a24ba763cfe31d8b0c4c86a4083a16242ac82590ad20e2020c8574de3801256323bcc8730ef2521a4f6c1b5032d15963b2856491cf239c4f649d5801227522b9c4130ae5372e08e95d29143077c4504083881a020a681c1c71a0516b63ab85ac92d351644b449678b36259a459c8b312a127ae00489ea9257006c495490d8036243216ac00905a9088e1118de292f7198c6e546318c6225ea761c12126993afe01f943a8f6700243d9415f8dce057a39cc1f70e7135de0ef8ee291330efc44c469d851235da1cac3950d392fd60ee8bf4926f07c449b4ebd9ed23f7c18990b8835b00240d641f983f2495a756d5d516ad3aaeac995fe9d530c341878f949d4b032c0e74e9f9fc6434c1448f0085c300247a18f7905123b2a0aec15d05c13a766528c9508ba29ba74dcf6d1fc60bec84f4d37ac4e2224399864a9653006c69b4a35946a2ca273bd0d51fc60c4c7b64b7595c622545ba8b0c8f6b1ed4a2a4b2994120afc5944dd59baa42c215ec2cd05790b2600782c89bcf196c6f34e6f98fa2b7c6398c77069a15426fbd0ad21563f7c6fb90b09cdb191c32488dc91eb23d40f683349a4f349c2fa4e6b869a0d2c5ad4e6585264b841304e63894231048bd4e5fa9620a42053c665014e49824a3d617128d39761a0963e9c8339041a68c5303e62bc2720c34d198138f68be918d081e3b1257dcafb16cd38e61d58260870b4004854822f1d250b8608a82e1070938b607981ce9c4f530c9cc921a8447013c11182271a913846acf8b569bc7378c0274ddd9bba42aa707caaf07462d32630c39d16b92cde59c959f166d2db629e8c7e967f31f46308c7f068a311259ac1d5153a56bc34a8b34966f2cdc5b68b6b068a) (q (ReplayFast.packedGroup 6 0x268c07f823f0d8e179c2f084ff09ee1d9400d8e1f23f608ac56b8d03211d2abe07f85ed14b231740ef8aaf020e04bc54c4aaf98ba077c07f85ed14b213f427b85e11a164b244d18fd5155e0654700822b170227fc5a14aaf8bda296427f84fd0bc2342c2f3876500364b1470f855712ba23843238d5b20a129661df8a131b1928361a6834118b1279e678877692fb2d645f88a591e550e561ca8b3c92f706fc0e58d9c9293281c46ac46316ad0da657993c7198509fe0428450824f073c678808f129103fe07f823f1cd503fe1b4827f003603fc093858512f6041c080896909ea11aca4c84fb11aa0ebc343867121721c7c840497b83be4b2472b819891ab049c27a836908d652642c2827f03be006c9628107025e2354604819c91ab0da413f81270b0a4b14083810112d204bc27a846b2932192427d80ff04c6191c00d863d015205dc49280690396370c67889491ad208fc755412786d209fc46a81090a0216dc07f8453024e0e241d483af045608fc59b412786d203fc13f88d50212140414c801b01522494093846e91ab09fc0ef80ff06d2191c00d92c9134651e472b91fb17a241b40cc8fd528a21144a588292916311f48d0427f847e09fa1c3c4f119cd09fe07f826306d2114c31e92351dce23541c48387025e04ec11588b10de60eaca7692e31672279c4bd83bf141a25f468495b904fe48945f3497d99322abc4be8b4a96d727fc85b90ab1fbe12ec77e497b92f607fc6e28ce51b1a103c15e4b45899251d24f3c9e7165b4f7c84b49e78ba6342c4bd8dcf1b520bf46a7497b91460a4c1308e031213023413548b1870e23541c483691dce03fc229930b076a2cb4458824b24cd22c6115826311624b8c2db91d51d864b845a2868f234213ec4f38b6b12f615fa458cb391212126c27d8e630e3e567c4584b2d877604ec2e988a313b609ac507c43f0999228e09d812f14190e1e1b489a323f651e446a8389246a03fc3238649070e0eac30b8a0f165a0a4c130801f11524b8c4514b2d86d208ac4d191fb1dce03fc59692e323aa31b4174954725ad2cb6a3c89a31dce098c2298b3905ca2cb45ff84f503c616145b2877716a12ffe67e8c98965b126c67e8e62941f48d4596946b1a06005c9a546179f02342a1c3c3690456268c8fd947911aa0e2477380ff04c6191c3248d21076a185c5078909070e13c41b98e06941f08ac2db91d518da2d1434781e313ce3d4c4bdc34d141d0e1e1da94791a422ce4484849b070e398c4bd881a92132ce44848b6f0e3d0e1e59c94792592126c2788e63070e25ee4bd8cfc8c2f23541b483b528f2191c3248d21134647ec9648ee70ba6573c0a581e3165a51ac2018501003210dc30b816127cd2cb627885b709ba3d4c59c8a951469235607f8b2d06d248d407f8647134647ec46a91030ba20b445ff5103a46a342c33f8bfe91ab0da4a3c80ff0c8e192469088d50b6e47542e8822b05322d148108e6b211d2356a3c83690c8e19246908b392206235459c822b1212423e140908f2b7123561b48b39220651e432386491a42268c8fd8ee7246a03fc27884fb19ce15b4115829905222b5ca5e828106f22352881d47906d2191c3248d2101fe174cae7814b03c608ac14c8d0309e2137454a828e9a07524ca354a0d91124d4a4f3c9e703b22832596c29927e64d4a506c9e713fe56bc59640ff86d2192450681df01fe0404083810912d208ac11f8ee7142651d468183bd25c616dc8ea94ed0a021cd40ac85851b3a1c445a28e6b13fd340e3468b39068503fe50681df02d20da432386492592268ca3c92b918da2f446818fd5047e2ce4700909b216e3da485589ff01be0bfc2dd80ff2172126c6e14a0d98ba2834115823f167204bc09d83bd25c642747e596569a0b033c2078d048fbf1f7c0274a0d98ba37ec50683b1016631748818f3925c5440e11f8b38941b268c62e9103172647542e8823f1c02342c5065103934647ec440823f246a43eea8289eaa097078c6364ee3807a00cc71b4e1f92061c4a6cac4e308a1317611f822b016627445874b75811a00a25a6c341069a3172133c26701a6035470f4b359dfe42fc0688e7a965f1d8415d4afb86922dc24bec4f516690da6115823f169a2ce457d897d04c608fc1b48b7500362cbc09d9353124a3aac0bb91a9245d34de56191d496eb08fc4d191fb12fa098c755836984563b8c7ef90ab1cf2412c1b488c892fb08fc115897d15f62ce45a6c9e123a92bee8088a0692fb08fc0598d3503be2bec097897d008e02c44b480851112284c4ce8b391b192bee05992b902362bea597c13b025e34da57dc9a3047e47ec91a950515f524265a58b2f169a2abc4848b4295af383c6ca82bd15ad2bee11f89a31c0247ec11589e123aa2dd47718a2d0ba6102468584f109ba1aec57d50db976e286c5d7826f175943666398a5f18fa09bc63a509fab8a164272bc0ab015236ce47e92b8929702344a547b78f6e36ca6d5ce571b56395272bc40d0826395a84ec889279d424e07588a8880f2fa42668407002e059a68ec403080a168c68e509189521be4138429f94f629bc52a8a4514e20a7c539508f861e1c7a451c22b0532281c5ad88a316610aee00d82baa11b06b43254b7980122de2842c9512451146626f851898134704604508194be0afc6004e3b881a38ea83fcb09163e) (ReplayFast.packedGroup 6 0x1cdc6eb4a498ebe29220b0c16502c11f7e1f08c348b970f84620452d8b9614b43ef4abb97ae2f3c29b8aba937f26fc2ce92b497772a9434691aa84e7002413990be944f289c8c28a2508be2eea139cf0504e641e20b8cf0f02e205bc7674f4f886a2dfa7a3c95503393cce086810500513c3e7c5912102da3c3a795c0d501a63892790d1b9226115ce8558efd20e239e485c8573216118fe31f8bb49e2b34d4059939d05d53be60d682b30ee939c673890569de756a44d24ed7855a324a761c35318d93aeea76868d023a23ba754c5a50d4a58921afc35f217d1c6e0fb804f0e35388680786db22612f3680d830922d12a965e68e211d522a947a44ea9860a0c0c7ab4bcd979a3aa480783111e8d3ace7599653060a0c2480b4eb3aca63f648044eb1a37e4482714c4731c4746bc3da4e21860e0c041848fa493832704759420f9c42388c2518e2880d3083c0344eaf9c5a0b8a756c50514e526264c48f209d4b4794225863508113a1e1898e4c9c3329ec1698cc69c2f386470b83131c5139fe15593449607474c5668b0297ff11342468bfe9267265449991e4951b57340cc4a7d951a115c53e4e719eb20c4c7e24e639d0e034478349bf8f76056c4df4e5b830a05e43bd47698b161da26b3ca5f05a631ea688cd6702da3442502d3df1409395e195836f0ad9390e4ca844e9c0f37b47b990e3094a4332701c46518e538067f68e4b21a137b68668e4b1fd137961dd82e29b9f09346824a05940a1f821bac3b507760dd26e2c99512c2112a6dad0dd1cfe3a2a6d4c90d292d35be11c862286eb073c1ba856c9ad3455c8af840f1d5d243697f890c9ab739c406280c90809243648694cb0b3257a26accff120ae08947454d5389da4f9a59ac0d11dbd099e1338b349a9f08a41108e5a9a7f56a4a584d2b9f520c3417a8f8494b71aec6958a5a9a0b229c1584cd999b23dda681c90d0919330e6328345198533fe8728f33019e3aea679c5850eed0ade93182b699cb48cc4714cd99c86033c76b4c9994b6033c4be4c5d89221aea62cd0cf21aa127c8684c338b0e3be2502c61f24d50b3e50282cd059e299a618d2ff24da2b3260acc27094230c201ec033007a38aa604c1ef04120aac3934b49815202ac0144a05940a0b4c5a44c0385ee3cdc7ee4bff889611240638a8297e3033c77749bfa56a1eec2d289be96d73fc436d90d4865b25c41968ea4921b4bfca65890d18660ac25accfe90db643325a5c1bf036e065a59dc8a705692cde1dd8adc960f0bdc7a74b03891a085410b805f08a115ce2df8572932b030c4ca4aff80be113a56bd533236631ea557c39b15bd2aae34b8cd8941730541ad49c9aa4641f24bdc8c312f63674288879a830f061c0bd81ce86f7073c1bd8fce882b1b8c20a457380fa15ca2d3c9c90b4e282a54dc0191b69296632e92b49417409481549c9a08640ec81345178a2e45a24e0ca9b1d62127c75a48b199560e44631476f83be1dba402c15b0a451f7e581853315fd1dbe0cf92a329d9169e254849d207d03ce07982e687cb2724601903906223d3a1cacfad1a7d0846108839487c73794b2b4395823a228495c438d83ee013c0c5817f12e20af21c0c92525710c7e0c18a98857b062c0bf88fe84eb0f9430c41d182f24b2207fc22b04ea03fc2f686c70d8213f427b81d104c6179c2f0831f1e6a006c14c82bd0c8e15941c08613075e354c599804f03fe51e41f1923927de51ac72787df1a0a103c06b8d58870303fc2f686c100363cd418f81d104ea08ac15e86470aca114c27e8b3309fe2d741ca8b56857b0a641c484ff09ee1d948ff922f1d5a169c15e8d6084eb026407f86c7063e09d4002886705de0c246dd427581fe1b0400d82750c8e159436384ff09fa07443b28f35120a0e040ef80ab0152395c08088fd005211bc063895687032aac8d54275845603fc2f686c709fe0c7c3b28f350c9647fc3b78ead158a354a0e8c38d0c8e114c1c080ff0bda1b1c36084ff09fa13dc2f385e10eca3cd400d822b100a253438986130712074445c8a1304e92016360801b0aca179c2f085ed100a238445c8b0e900b257483f8ac9110207446ba438d81fe17b418f87650c9647fc3b781ad145a35ba1c0c0ff0bda1b0427f84f70bc2006c04c880508a6191c679822b0aca2cec933838d13ae280458c8b07070251121c6c38d1619201607f85ed09fe13dc3b28f350456192c8ff922f13823ab4afb8614863f03fc2f6831f025e04ec52c84ff11621d9414c8389052608ac5058101020e0ea44b488050c96114c7084a0b845603fc45885ed09ee13fc52c829907120c7c36084fd0eca48e4a358b6b155e192c555845319fe282c6724aaf845622c45b580ff0bda13fc316862f0c8e417c15e4aab8bce178400d85651e290c7e555838928f2268c07f85ed09fe13f42f08d0b1e6a08ac8fd831f146a0af454a92331de6360c2098e1095572964458829894b303fc2f686c109fe178468585e711623cd400d8a59155e2aac2b2861307665072557c0ff0bda296436084ff0bc2179c458801b18ba267c55585650c260eca555c64713a22aaa458c0ff155e08fc27b8f3500361b1c45881df1cae05dc0c78ded1682423c7ea83bb283922c607f84fd116203fc11f86c709fe13f427b8f35134651e456b91fb063e28d415e8a9524662bce6818cfc95af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb255ec4f509f623942a9827f033e25cc68b801b0ec644647ac911b159120fe38887770daa329c6318c1327ba29ba1becabd159909fe9a18cdd003623942c687630aa609fc41f89b506fa293c1d78e330156066c38b89a1037e255422884010b8a240a1bec4fb0aa62e946de8cdd11ca4d0c3b1858d03364e6c1be92ff19ba34d44728ba51062154c3b187170dbe125c4d0827f11ca4d0c2c6855303360564418877514ae405c60a8c36974b337441f801b128630d241fccdd04fe23943b185530e324f5438883af075a26d437186df1a6a354c45488fb0eee2e94471427f8ec6154c88e88bb26e601241d793d525ae1c4427688d101621e4439d883f1f1a09fa311c5c70c4544764728553033e513c38c45ad83b20f1c3f387e310e21f5c88e8c0d0b5944766348cbb27e2314a88dc8e5268616342a983af1a0d44662d1859b276a28ba683d5211a0d3d6650d8bb505a6436a54fc58d00822a7a758c0411099258e38886e10dbe258a4dac8e50aa626d247cd02911f1341e141819899bb11c49a14aeb95d656246838f9498b3337447f813501fd26de62c8f591d61239647284ff075e1d8c2a98e331a6626dc38c48e5828213fc3b1855311ca1c646de8d33136f13246e148e5a68647b42c6817909f6041c09f84f5020226dc88c81f707f2013c47288a716f2436c4eb90d8a23303fc7d2c23f0bed26de080813f020e13ec9a1858d0ec6154c5ba80ff1a7637847d289b6a22f00dca479036a20b00dc0188e1aa207492c6aa856ca2031b2ca094d719ae24e646a350ffa4be10940cc50f99a6a0662588c1c5162135f61bf83db156d2a6e2ce8599153635f2875c5c50ada254429350dda46651249fa50c7a236447c89094e7222d430638c924b1dd139a644980b7082610346d58e6914593c4e773930a944304b44f640b7944202da769c1f7009e07b478948d9940642c23b8c23904c9135616987e90ee10ede76983b685830b0426a88d8a17b0a4cb2293f2a11f42ac7258fdea0ff55a46cc507da1563f7c85a90b90952392a494c5c5125141a686a8e4b1fe136f63978dbca0bf191c828c5f11b85410e2e994b4a07f06b459d8a128d9f1b3c32485f6a077127434950398ada0cac4825037806e07d2813c1ef11fa409a484c107020207bc0148955121126de09781070202077c0f79027002e023445089b6a04f097c12e88a711dd2dd600d949512e22dd41355025831e431a49cc6c712712bfea4b8aff043931ee63d8a5f08be31c2811c011003201e2760c0570195395656382bf13e538960df8e548a333b040058e2489d7474c581851909d5355eacf8bd298af25c41324a819502434a5b2d3df0c72315a42ec62510b920fe6ab91e2904320fc276882087af0f5c68046ff8b0a2e02270c4e116c91bf637e86ff21e9406e87886fb21e5405632f90150ad939ce7398bb2974300245d04f8f8d8e3782747c0e128e9393e5be90689b331cbc39b8712838736640e18bb29a9f0dac7574a219a9e288251cc5bd14722f9a707c6e50ec61c4a48bc91708113786a7094749383270411885a68a3f39ac70844398872147a6d6c4510a3f024c28f88dc9ac3383c6b049bd8122237430689bc9a5743fc747840f22012b166d58ac51a560c2472782ef08264422695c71f1a560bf420690f8958b2b146f04b17875636b258acc9315912c4e7c79129094a44fa2becb1316322c545858b1703ba15f26efcddf241d02d602380b4a02f430486190bb29ce42f21bec37d11b93516384870311b90df61be8d44946728cc8bf5001a23e44942519116960b2c141734ffba25a1c047c94c8f8afe323a4dbc12f03de039c13589b710593f6638890370e313ece36385f68a3f147c2144fad8b6e3cd428040dd8b3203724a1c94320f5307e2bf8bc4814f029c907437781220ddc60f8fce9f53356c6184fa58e761c426f9c40f1f6534ce39993be9a5737cc74a4abf8afe2afa582c907138d22ae4d688aa8d0734cc56f868318ed2af61fc82b92002592255dc109074212fca9d43a1898e052a1cfcabd07420e7c58246eba8924a8412f86eb0a412ae655c8aba960f34ac7fd8b07202d16b62d68c4c9ccf055c8e18bfb1e7539560e280f91329240613e9092865b006c480832d067937266e48b1896031efc53a48939602224c72a82211ccd08de00495f0824312549588121046d3e46059818b15313e1617a8f669e6f08149ef4e879c623a1c7454ce599ca13426f2cf6b1e6e3f824e3cde5138d1e76004879c863f02cc023831e9f034384879850521dd3d66254849d21dd287698a8cb7056502fe05d80bf14393caeacf8bc4982f29d415f8c169daf128489548cf8a7a29ea34dc0150d36233a76acfe9217e0c347b94e63a28244a424e913e82bb007c0ae82608a0f141c53a4cff99fe3cac7314ecf82021c6a758d0eb094643ca5e6c2a904f10c167588bcd060a0c048214bbb9bae2eec8d583bb0cbd3a7e0048e9e9883179c620406385f2018a6d5cdab2045375ea0e8aa4968b1b1c5a24d858c3e3e425ebc01b1da91f7e3958bd68b971f7c29585ca9413152c50449678036259a6aac6091dad348e3968d548cef171433b4097802e025a47bc00d11ed27660f689d880e70eec0394c418eca361261ac70b1a45018ea3c806292af011c4ab49398b8a24e24d0c08b13412f8e1a68be297af) (ReplayFast.packedGroup 6 0x4432527c3c11e1a429c0048fff1b7608eca3f82f900b61e2c0228a4f2212442c2e18b1b206e1eb43fc8ba1081a01e48119463221e010c3178649222a0524947920f093633c47c34ba1963651fc88483c11e1a3ffc25d91149637429c7ff822d029243f21e0cb1b214e0f04599cfff045e002498686db22110f061e08dbb1666442ca658ba10c3608e424691d329a2176415a8f7507ba0a343618b6519d617da5d0cb332216019c2ea840929960f0485380091b7643f490794971b5218e41ee828d241e23845c943c18782260a599c40f15192c6e7488afb8476016c12c4a8da61a44221e0d107214e0f040a090fc949f4bd43c54a0f831e02d609d80b493df033c5f789b5a3da3e2211bcafb046d26ce2dd841304e926b60498a92934306245078f74931f063c09c812d213926163b095ea92e70d6c6a5926126ed24ee3968a0a926b2fb4472c9b31e3d23164b89088906f171436384c1052e4faa3e1c56d0be24ed40d046e180fe558c9cc938a8bcb1b849b343e5a05a471419d42bb923659420c5c18b04862b5c1d782bb0e32536c0c883e5075e0aec38c818b253d16b608a875f0bca17ac70f45538202539215dc6c70316538415d8553168a25ca15dc18b0576154e2aa8de08577062c05480ab0b8a17bca7082bb075e154c11e81df168a4b0c196819a8aa70ebc0c58553258a0ebc08a818b0576154c05589ee8aa753845a242bb83163ecc15d438d8e5a24d215dd4db075e1c640c8818b048611dc56b83e485730d2c59942978e121c0c443900a84ff02ac8f3418b8ec20ebc08a8263048616b40c5846f266609fc10f85ed057625442f488371656155483783eb0cb25604703427f8486062c23793ad052e4bc413f42978aaa154a13fc2970486062c23793ad04fe1f0a14bc243031611bc9d683af0baa4a9c9a28125002e0ae438c8dc120de0e34370829685730ebc08a85c50bea240c15c8c968f870ebc07f8e051dce51d40c583af048611bc345d42320dd062e1d782990b5a1a2c2aa92f10c5a1d841d7809919ea062c828906e831716b4345855525e2026467a818b02fe02a431683af022a1b9437095650f86073c228898f1fa91f0e0648df08f4329bc2318ca48d1718b43b08a4f075e045438c871712e6171448189a10ba625e422845ad8ec2293c1d781150d1617142d68dbd0e2e0aec4a689030ba61e8414c80ab134211444de810513291e862d6824308de4eb42a9468b875e1c640c882988b5b0644a6d4553875e1c6445d81df075e04543b087170e321714481894d05764b9c13f80ff028204d496a8973033602ac196c1bf02aa261213fd47f05f21d841d7827f1c0a08f41ad82b9077a077c08e813d25aa3b040e788c50e6a4e6c352906f0aaa51d215cc27f0ec2293c1d7811504861cf43a2862f1b7a366431686290c56155400a835b023a077ca6d817f015602a415e832d123e27ec523427f84fe0ebc08a8d990c5218ac00a8dbd0aaa18bc14893f304c22df432d947484ff1d841d7811504fe2cac14c82bb12a2064468d855520be41ba13fc761075e077c13f859d0b8a370483787350e76375c9ac811d21260ba4811814a84ff09fc2aa8761149e0ebc12182b90aa61d841d781150486293c13f85550572387c36393b48aa71d8408a8e1f002a17d215cc5a50bc217442ea85d301fe408c24b8a4684ff1d841d7811504861c64699939b0e2e171444382d10e7e253448192e70d12174c07f902303be042469b922703362ce40df8dad08de4ccc4d690088487090c363827f0aa61d8c388824300362532121ca8d268623942c687630aa60ae412187190e220ebc36f84f30b5a284c47145ad84fe154c12187630e22006c4a842438b5a1a2c13f88bb05722a343d0893b0e0a090c4da8b1a8487056c5db8c691976327453c8c1b0486507c3e182a496371a2c9a1827f11760ae43d088e50b1a1d8c2a98199153e1e4447f811d18b124ee2a9876309f634cc49d45ad8b5a13ec4dec0dd1a1524ee6de8dc28b5b1a2c9a188bb11ca163449d8ec30b5924ee00d934311ca16342a9807700ea269c4da8a9e8b5b09fc3b1855305760ae427a93430d162de42a9858d11ca2af427d8db123ae19a4546838921b60d346db85ad0fc62954539893b14611a2e9a182b911ca16343b18553075e38cc0cd939b137a0a4215cc27f00364d0c472858d0ec6154c15c83af12e602ac0cd8719057617146858ee70baa055434542b984fe18bc3b183bf0572221c27d94748f1316f43c44abd8036004400c8d35134d13ce2798d3505d12a363b1855312871b9458d44f3951a067a15cc27f0c5e23949a1858d0ec6154c38c8711075a1b7c15c82e92a5a43e215cc5530e320eb413f83bf25ae1cfc88d87630e2222cc317934311ca163427989430572282c0df80ff153e06624a1c4f30aa61c641d6827f077e4b5c39f911b0ec61c449a188e50f421b8c36f94cb0c5e0efc2c682b5037e066454f8d3509ea354c24c877711c633f45d044f38aa61c641d6827f077e4b5c39f911b0ec61c44459862f0566171c973427f91ca4d0c2c687630aa6337413f819f0332345c4b9815709e622ec9ea87112a5a492c97f883f8eea238a279c8e50aa64d0c2c6827f033205540ad8157038206fc0a6819f071225cc68b8cdd00361d8c55e84f909e6250c24992d721821ddc79d837d107e)) (q (ReplayFast.packedGroup 6 0x3f0ca3f8fb116663ed47b08b370b763d5c16485cd00aa3dec004801b044200fc46481b10f4e0a6c14e87b11eca080c30782610632310459c8b7582923e5259bc5cd00aa002431e8d41043e08f42f185e91eae3e5446481e50f4e3ee43d8820304020c6c7b280070cbe4b2a599cfc31ef618f40228d631eae08ec7dc81e51ec12c7e02095e296370bbc0034b0580123dea57fc1bf23863a9256cce4518e12afe0cf8d7c857f0afc60e4aa78d462fe2546ca1b28fa2e7a527cbb31436118c5cf4a41837e06dc0cc4a11833e2ada4f7c6c71a41279632c84e093bf071419c8cb69397042405949b58dfa2c7a4c0c04701611bf682c86fd203504960928334893f127c790914a893f127c8a384a32259127e8dc849f225506460c887188bcb18cc2f249658d8e1a1a095c0050255247697182c29213337c9ac48bfa94a0b4c60c48a3800a228a3e1c72d0e6a1cf43e14867898611f4a3940058e2a47b404c8867000a05046c582ef1b191c56484804f03ee0efc162839684473764399873b0e2a2cda09ec8bf027a088a484c04f03ee04fc8f6814101fd241e99b9389268123de00489e51e0e0a24878420d8b6a083469b40a580720292421d5690b8a196448747dbaa4234c40cb471b9956328c6318c4b0fb63282156c2ad05251afe17d8efa8d1b02348814675873a31fa2cbd21b070701fc6b9425382b20eec00d84ff09ee13f41298101020e09ac45389950706064c7278d85092a4d7c2ab875f273a19d4484805f1e6a2c121c1c4ff0036094c0808159077609ac0838995266611bc45384fd103e0504097813f03be0e0c18f91c107120eb42cb8f3516ea2de43db45978b2e343c07f4597a66611bc3ba8abf21cd0e0e27f801b04a604040ac83bb04d6041c4ca933308de229c27e881f028204fc0ef83a925461c6c79a80ff0d9a165c39b89070d1a0e0a2cbc3a9138e46b2129c6d303be0eec0ac84fd04a613fc23b846f0eca18b42cb8a9301861afcab881990d82247235fc4ff04a611dc1d488428b2f13f412984ff08ee165c97880fe8b2f4ae408d84ff04a611dc0ef8c6d0bc217b410d45719ab65082225c4491aaa112a129c4fd09ee13fc0ac81df00361b3436085710752062c83692d50336393c0558557092a23f42cb935f246e23bc1298445249915c60ac81df077613dc7ea86c10d8e1b4c27f801b11ee508499986bf035a23842b285712bd523de36686c10d8e13fc4b288f70d69259600d81ad0aca1dd247bd33323fe2b5a2d8c5b121d11afe7b990b1061643a233ac7650776370438186750cf61afc6fa484383be05640cb83bb00364b5405588fd0bda213495c47c7837a070442146f79dc238741178efc8dcf489c552461d8c1a573c309895d202a23d22c9c72d0656271a25ec75706a20b34614416f82de1efa241c8cd13e50f061a88c20863b0e6c1c58ad885ab0fe4a108afe858729045534247895e25920d5c5c529b1035625b92b480e317dc97380fe800f01c482e81ab1d2201447ff8225000e443c12391090b86104ca6780d5214d06ae09f8fff1f1206ac7488149060e43f20d5c1ab09360b0c9789108858701c482e80511ffe0894003910f082605462e18150848f4b7c0d5d0a700e241747ff8009044206ac7259108835751fc038905d1d22001c88780d51ffe00244c09114800f001c85340d78ba603b4a3784dd092616743739499087a15ba003c07120ba3ffc0048221222a16f400387a70f6657d44da9108800f06ac88680d71ffe44542de807120ba088400488090f622064124910b1a4a523421b9109210600fc301955b048e3c34001800724be06c42818d1d0b26134c24184dd222106ae0d58f0d1ffe01c482e82c30f662a32161c1ab1e1a035c18e807120ba3ffc11080091b761e9c3d688090f621fe443982492106442c04485d3261a442416182d5255a5144201911320764444a0788f685ab06ac78691151ffe1eac42a930d22120024038905d04421e9c72585bd243618f4300861d0ffa10b420c8533296e444a161c0892a124ff4acb8045087e35da0d5d1151ffe16f4038905d044200245f387a703561eaa06bcfff222a16f4038905d0442002406b8f0d17ce1eb43d5878510aa0b0c88689df13950b0e7ff911500e2417411080d71e1a2f9c3d3876d053a420c6dd948d0c3e49b469f910b085a10ec0b283fb058644242078a931d210b0e038905d1ffe08845f387ad0efa36eca3f8e9113de237c87e41e58b7a00240f287b281af01c482e829d2106022414d8fff222a16f4004930d22121ecc3d5885501ae3a44ab8828d1422443490d863d0586529206bd30d2212035c885840f1665035e7ff807120ba4c3488487b30f56215414e9083222a16f4004948d221a486c16180d680e3293c74883c11e1a429c7ff822f097a1f1c03891090b8e033c8f483ef001a3e2418390fd047235bc9a2863d05360b5225ed0a707823c345278e91019e3ffc117877d097a442c0298d28897b205c3c290a707823c345278e91019e3ffc00494cb085a1bdc887911517fa535c32084bd0f5611a42ff88550b220e8c9f646f780e2442485383c11e1a293c7488fff1a4a443437b911480e3429c1e08f0d149e3a440678fff045e00242e188c90f5a1df43c287f916362e8488780712a72442a038c053081e01c25d0c4132b352c6e7868fff1396) (q (ReplayFast.packedGroup 6 0xe821ddc62d14c24c5a1d0c459190d0d8e27d8ca6844700dc2de8d7083ff0eac70741c7a1d216147c041c18d9255a20dcd3f318460a62010c009004104f627a8b52809f18bcac24039a9f211da002c00525e200e402783bd08d900e6002804f28fe171c01c83bb077a0efc1ac91ed097e1314a4d84fb210204f4a7085ef05ca174c23b9566827b013c00285c70072002439d87450e6607043a09229262233b44d7822305322ae2027c005038e06e4027947f0741013ea338004807304f48f68005800a0d8c20e82990132315a002c00506c60efc45f83bf1d5618f41df83bb083a33d404c8293296207fc01c8009043e17b4223871509361a1c02747159c96587c6b5404f809e35b461681e51a5e12bc6fe4447843e1d14399864b0c7a0efc1dd841d19ea026414994b103fe00e4004804f0de6062c223870f1caa34443d985c31c961e9c3d580fd0ffa215469e920b1a5d111e00484471ad635746b68508888f002402787b3244a30b220ec3bf16f10d8e002813d9a3204f4a718da50626352209ecd8b05f63522002c7151b4607fc38a8d490b8604f40028cfb007222e40fa87ab10aa1eb43fc87a70ffa03ec1dd83bf251e126c1b18d7b2962365c88b80a12ac601fc4348601083a05a46cf86f31b36140cab543638b8600e40fa87ad0ff24a3c25d87ab10aa1e143d38809088e1e641b14c57800a33d23ccc1d32432556c6dc83631a8e14fc3a692f30f324e4a620c4dd293130b670a83131a79133e0df815b099d30862ea8dae8eb71d6c6e34c1d9f423e7c60dc49d1c950296260910080fb01f40524c198c92191c6904c09882631ca5a1cb43059a298a601c2cd14a92ace55984131be52ace71d8e3e87a72acc5c041c987a6072251cc9a5105a35d4a008b110ad9227685488f11fc2227418394ef1ed50a5e59785e9052e28e25fcc65b03e21714363890b0d092c860478995084d27ee05793f30165263e2aa854d13f5255e00289568d1b537459040a18b7a02820e5c1cb0d191f1e0df87c6816b001405a42bb800a263a0f7c1ef05752fbe2dd921a86fb03241be4aa78e82315a18fc005063d0dee39d837a8b6716cc55344e7836a139a408c7631021164e39e85928aa704642a94b118e7a2c421dbc3e1076d2fb61558e08979b030c77a4ba580be2f323efc73b0fbd254e02380ad030600144a94ba189fa348a203c5a5080d025e007809696eb098c7e546c58d8a4a9a59bc0411b892cce1df8c088c2f1c2c30b4b058d8e398213ac5bb04e91ee667987b886f7198c1bd4abb8712300a553c5a5154d29862e98c2c9473045470f44e7838a139a35ec5c50d792046371881093cf252c12e49cf822a077c7a3425f85fe0c4c7ee425b84b6097c163894a934f13ec237491d808e063c5924817a0c22c3a407c4e31ab505c68748fe9061242c20b5c1711e1e3c5c0b58f928ceb19d41218aae900f31fc297c52f18ed1d460ef89a68c6b1d6c3a88cc681b3118ca3280d8883333141a48c5087f70a6471c8292857f119453742218c6a174c22440d383be2aea016c02d1f763f0c28e8fb101a608847234231886e5142016cf57005a147415f8fb0805b0fec7dc851d1f62034c72380331f8600b42078fb50ba652dc7e08b050832087c11885f70da63e5220cc6010b7607d472587a70f561ff442a95630eee14cc26e8419085a100a1fdc0d31c8e14747d8802d07f6103ca4f8fb487f714747d895610fe21db40168471085a10dc7da83fb1ec230147ca8f311ef51906481856e8a3b171c01683eb0a3a3eec2ffc4fb15ad14762e383eb005a2982234d24712bd028603f8be7100e180414491170a6e28e2016c0d31c8e3dec2348edb019e00b40048fc31eae08bc5fe87ad0efa1e14a3b80a088d33d5c234930d1f6111a60698e471ef608bc00489cf006207d43d588551f8618f46a0813724363eec7dc82bf081e3ed42e99043291a573c030879129263dd414842bf9ef6034c7238009045e1b6a116c2bf14f508867ab81371ef506c64c8807881a73d5c7bd8b050442034ca3f8fb103623eec0228fb52842103417c96230db508867bd81b11f7651fc7d895971f6a1034110822d16e908864c58fc281a751fc7d881b11f76087c11d8f7b1ec21ecc3d3876d0f62034cacb8fb5081a01542e6922b04023ee430f8f6481a73f0c11d93df085a51fc7d88f7b1ec21ecc3d588550f5a205c3fc8009043e170c01f81b11f7635044c5864110fe10340f287c50b2218647da8fb91eca17fc06693fd134a172c27282211db60a64069838901464fb423442218886132c99741b1836251fc7d841b19f860514099822100ea01dc7ab8f7b04763d843d987ad0ff21e9c3d8823d1f2a087c0d8801b1a82147476d94b711123f04014903b1f7e51b407b8fb5101e001a28ec1b104423d5c11d8f61047a3e547bd87b30f4e136c69d814502661eb43fc88091a820264947927b1eca252c28e84f508ea4f7c12e8e651239147624d82211eae3dec11d8f610f661e9c3d8823d1f2a087c1f093fd0a023ed46798203092a0c6c00342218362136c2fb41b18c7a19243238f7b1f8651fc7d88b33036208ec17c8afb0f16408c76d8f5716ea3ec40048d41045a392c34e849b0bf6180c3008f651f720aa454995230a3a279a0d8cfc328fe3ec47bd863d1ec206c47dc81e51ead06c632486471ef6) (ReplayFast.packedGroup 6 0xacc97385c505260a4412c813d0a06112c1da8547100a02ac45384890ce2054c3bc8eb9045e40d20a9ce75045e3f6a09ec1730c5e50340028173262a06dc0e28de30ece18bc11686af05664b9c1488293123a09642e385c5037e48d4773922f00e60d74040827b02e61dc478e84f509f61bc420a847a80e7001404081731bc61d9c317801b1806092c44282b3027a06fc0db81c502a6084c039873528461ba413e85c50b8e0a4c148891d075211f427a84fb093211ee679963882a705cc3178de31806092c7fb82b2810305cc6f1862f01022cf412582b31fee00140b9862f1bc6221406281c5036e06fc125890d05662d043b3801b042601cc39a827d0b8a171c149829104b224741b78cfc80e7084c45b833300e504f615986ef1a0248dc1998c6e810305cc317822d0d5e006c09e8b5502a648d42258b5d07220202225c76710221b8c2e28cd68103281c0ec822d16ba105cb3087e710e202045a884ed0f062d4a20bc6af1cd5054e5038de3045a2cc41ae81d9153a0e4418e818b16b904f65038b4f017a07645a08153082e2cc42b5813c882f00140b9850306ba2d3c5a087670c5e08b4357801b246a3b9c84b844b0bea2b0c66b928309f64eb46e192f1082d112e0b987670c5e08b42e285c70c96105c3558b5307ee13ec0028b530a062d44814847b0cde462a20bc0050a060d742b684f50de22d4c27d82430d2a10545a8831d15621e5407d8cf2845b05cc1168027082e142c27f846f1ea1105e2258417140e08b40138b410bc2179c0b9862f1bc6006c50e8241049e092c6458b3d12ba0e445aa934f0fba211427f944516ad105e225822d004e17842f381730c5e378c20b801b059a14cc50e8a450482093c1258347191629544ae839114e64d3c3eb87e3233258f427d84f7053d14ce11686d3059a009c1168173003618bc2f385e10eca212c4ae844b281a142c956854109fa00145368a5f14e20fdc539876502e618bc53790290a6611ec8c494511ea115062778dde8a1700142f3801b0bc21d94317884b12ba1a8497f8c310da61872225c41714f60b345ae4417845a05cc00d8de3004e18bc2f385e1129a322c64b824f143908b65ad82cd14f106a67d4846e82e722fc0d484170a16395475581730036112c04e8541045a164622f868f113515065f181728a1706a40b98b7909f6062c60b8be30459105e27d8c1683530014285817300363aac225809d0bc617a42a0822d03522f8c60b87670ada09f436a895d1f8e19bc1a686b710de21dc43587ed253a598429981d914e506a60b98541045a1d2c285866f0d1e2784358845310ea21140d48c170a7215ea0d4c50b02e619bc2a0822d0e961a3c3588875102a21c44f084530e6a217c44d896b1caa06a40ec8a3114da189c414884f082e1b5c61f8a728a833aac0b98b790036112c04e845f03161a3c44d8e5482e7112c0b9450ba94e29ba22fc0050ec237e2225ceab0bda22fa14bc0050bc6006c3b0873f052d0f6e44083db1421111e002860920f510369ac8a0c86f310dc68e431b80820a72161c03908a10a760028145109909260028145026621340ac8b24846f001454c4227859a297a100d4a3130d05763b7950e80df50844d2844a80ab0a444f595a6808b18b4a10850a800701147cb930d008a3e5c768800328fe38da001cf491f46000c5fe8f6a80071eb43c28fa300aa3e747a48289243e000c01b80d10efa01bc0ae8f4880ab3d2402a815d845e3daa02ac0451f2e171c02a92911f4101560228f970f5621543d688391f463d2414480a11f364bc424d80550c7a11dc2ba815d005a1be4448854129463d8a0aec04511763e5a02ac7ab10aa3e8c0228f9711da22ec0164045888e38dc02281492aa62a92022c4471c6e05247b58f5b088e38dc7c582271e921ecc3d387b1049201147cc820306320c6c7bf8055046e1674161902305cd01560028fa31ed63d243d987a71f3201542e68f8b044e0a747ce87b104023d8c101831b1efe168c0ae8299297a0de440d86490b1611da11bcf6b1f16089c7a487b30f4e1ec4101831b1efe0c6400482372466307211bcf6b1f16089c3d987a70f62080c18d8f7f00aa173410082371ec50a76206898a846f00147d19081081a3e74a5b94510c7a18b432481e50cbe4b2c7cd415d88be3e8a022c4471c6e3d6c7b58f8b044e3d243d987a70f6209247d193fd008a174c2db8237053a3d8c161815d08bf3fe44d281e51f3508de7b584471c6e01147c58237058717a42f582c2846f174c7c58f6b088e38dc022800902ba1dfc11b415d9ed63d242238e371f460a4414c93f3263a05743078f9b03ca18f445f415d822a16d413086e902b909267ad829b27be0924acb8f98888f111c7a4442b9b8210aa223cfa31ed604dc7ce845f088e52dc7d04447800a117c7b58009045e3e8c09b8f9d088e06b408a8e4b09521b6c24d802d081e171449c8f990ba6190222fc0051f463dac09b8f9d001208bc46487ab10aa1eb43be863d17de3e6c22f8fa11c9612a42c8849b005a1bcc49c445f806608c422f444780663e8c1318f6b052204dc1178f9d11921eb43be844708bf53547cc4447800a23243d588551f4652347258f9b09362fbcab1863d0de652dc49c8fa1083b12a401643bf801218fa1dec00513cd0bb618082ed06063d121d0c3a11996119464043a188be)))) (q (q (ReplayFast.packedGroup 6 0x57c0b984f51ab61d9c917885f03ca08fc0fb85ed05aa32cc192838905324c34a2884fb1a122cbc49c81eb19690b56a2087d30f9a20ac436935d110632720f2c02702e6057c11f820503ee04f42f6800914362e7c5c48bb717261a5c4968bb309ea217c5d789111755044e0f283490225057e013823b02bd044e6218ad5189e044c62a41e58f2e33020d1c00503be29420afc173027a009c2f6807700ea01ac317801b23f6499c9ef8969037e071430f85e30bd207944b3824b0b6a34dc5f4815f05aa228418e81a285ab2fa40358de703460e247e38297871a0a5a0d1c2d5148a29e452a8a73153a1b740d142d5845a32746598c5318fa1164400422d83b22a741a68783189907960b9802728fe04f493380772afa002450d817327be2e7ca3e8bab027a009c84b92670c3e17b431e8dfb045a44ecad28c2f22860794831422d800a00240b9813d004e17b46fd8bb727be499c30f862f0c7a11bc32484fb175a370c337900f20ca453489e81e52261054e27f846e827b04f409d812f027e054c1df802702e6006c6b38471047e47b4103820529962284116892126a63e3c56292e127dd08b6002824d11120a4a113c01f1b9d084e1138ca683e73b3c9a94153827a04fc002813d02e60efc97f824d0036009c9ef8207124a4d4c79b89210412093c0648639103e054c23b8ad72842113416a826b09ee1d3c72095232022398c5374153a7be4bfc104824f01923cdc31c84f51ab60b54566800504d6136c2c5843929c2339a09ec3bf02e6006c09e81f303c613d46b38d5b042611c497f824d04963f1c27d84db0ce21a1c0a9814b11fa4bc4026828d1ad1054e109815308e1084e0f9817309ea356c6b3813d09fe13ec0b994211c321a1c10982d3198a3044658421394ee29e40d8945283e704f470c8ad703e6009c0b982d3197e0e746778cc52b3e3bdc1a08c5083e7009c0b98a75073a33bc53c959f1dee084a09ec22d077e05cc169813d07360e2c4f993a114a904f609e84fb045a0b4c53a84fd03e629e2116c13d09f60efc0b9822d04f70e6c1c58aef2742319a116ccbf09fa33140f9cad719dd04f61df802702e604f49649513047e062c10281f304f6329c6338c51045a2bba13dc22705a629544f98a45045b0b6407e83411ef9089e1698a6e83e700144d1926105ca196c75782e30b3a078c008847d23ce089c6528ae7151607cc625422799322a54109c341148904f66b3813d02a611c40d88f8f0f6906c6232845714d9054e013807700ea0efc0b9801b25fe18e4126824f12b223f40a28005019218e400d81cf2762364c7d491e509ea11da09ec005004e4ee403b83bf02e6329c09e8c9b25fe18e479b80c9049a092c4ac8c5118ce0d0416c8153028a1e920a9c005152a05145498d8102aa3df407e8aee827b329c53b80271ace4ee40b9842d08b211c409e8ef7040a25b4662834d162504f66538c5106822c4c91988aa80e71ed46bc88aa804f01cc0134081a5fe11ba039c08100e605cc09e846f245d04f609e81731bc64bfc12580732c7a020491784530362054c0c5831d2b3d054e7e3959e827b01cc11686af140e2d5c5a084630a3e378c0b9862f18c2235c0c5831c810304f46f18073045a054c04041b1882e08b20a9d63d0ec21cac0b98351059a29eca8e89f3074e300c1c785a92c7214ac2838a0902b624bc0559338827b05cc6f18073045a1abc7358a070ec22d74395840b074e2cf41c88e1111aa2d02040c7610e56378c039822d0d5e05cc59c8081140e2d5c5ae840b074e2d0459e84632c390206b1e87610e5605cc0ee82cd14f62914a8e89f3074e300c1c88a9c80e7217c0b98de30ece18bc11686af010201cc1ae813d167248bc91a8ee71a86054c81181b113220964021878b05320524002817323f606fc31791d10ece377427a945109f6339c95896390ada148c2e587050de1054e0028173045a1abc040813d0ece18bc6a19097245e2ce4113807306ba054c2cc85c5143a084cadc827b0e3e08bc46d82fd1d19084e11686af027a0d6a0a9c22d0d5e04f46a1835b00e104f6002815302e6378c09e87670c5e425c11686af1dce48bc040822700e60d7473582990426004481191e904f6078c27d8dc3070a47ec4b981bf2c7251440a08ced14b60ed44088490870b00145d2950101ce33f213dc005204608ac03895b9174a1714117871f0b1a0c4c0738e34842700140b9801b045a1abc039835d0ece18bc7358153246a474484b922f0102089c6f1863d125e22a4109897704f6171c973833684f7114c11686af246a006c13d804326b223a427d87350b8a51443888aeb0ce243dc89c427b9dce002437b804d00e23424adc85c5045e3a6474a945101aa180424f9048842700140b9862f0ece01cc1ae88a91bc624bc0a9822d0d5e0b1c69385c7028205240264153800a05cc6f1813d049a18bc11686af0ece48d48e890971dce5034039835d010218f40048259261a0a340a98e6b042609ec18e847d1d4650fc7538e531c6e3b8c454860104ea0bec695427b800a05cc3b3922f0c5e062c4188fc718321bc41c28e5320721942109d3530282062c7e38e9282a705cc3b3862f212e48bc11784fb000a4c346e181530ce2514438c4153a03e40c4815840f0ce904f60b9862f045a1abc91a91d1281a01cc1ae80811bc6006c14d8009262a) (q (ReplayFast.packedGroup 6 0x17c21aac0050add039e00280e6869300142b641cf800a073a1a2c0050ec21b8c40d432382921714aa9900685ab001400d92290e7e40ba169c05d04b10ac677393ea84f714b46698455199e14f46664227895610720f5c309005907767258f42835f071461241a9800a252c130417393d62c2c584838b27c10156002801b00aa06a479a86a10baa05cc4a6873f149105ce79a805509fa06a497a817303ba06bc61b86c7000a49843af85ad1b32188c84986ba83bb1d7c372884b0d8e36620d7c1a9035d01563638054835f0d5c0b9889c80ab06a41ab80550bda07aa02ac1a906ae07ac00292f51e6a06bc36681dd0352368427f83570d42006c2f3805529da250448789a30d8a238430682b480ab001432f81ad17d618b43238055217d0776002823b20460ba44548b9103ad06be0d781a925ea0b741ab801b03ba25040f5c17311e1077600281af03520d5c37688e1035a23c20d7d2f505ba171499141a98352047479a92f506d647345f58e590766077c1bd8c9683531b1c0028f3509ee0fe427e84ff023a4bd41ab86cd25e206a4507813f035e001467c9092835f06b401c8ac9145a2e7a0d4c6cd06ae06a40d68f528353001497a86a110960dbc1d983b111522bf40ef8abc82e757ac77b8774829f244c60f413da1f62202098c00511c1044e00281311845034e3648f12804f009c08983be804f00240898a1b03522e24069833f035a009c2f68b9f176e1a5c4968bb30ece192c0ec896b2b5e16145dc8389165d044e089818b0352034c0b9813d044e499c12593df067e07ac7e3814f0e921d9c0d781dd23321fac42293330b05053e0028173022604f4317822724ce006c0a791fb018a07ac492824b1f8e4f7c19f80270c96241413d85e909f62cfc34383eb212e08f467e427b88a6567c0d742278472009a0f2cc3108dd06be6608cc3189d053e0078226827b07ac069833f035206bc0a787e710e2079470c82b1027a0b4c13d8cc4856307ac06981e51c3206bc0a787e710e206a419f8a79148a09ee34b95a083cb062c08941af82e6044c1c5839d1c324e840d7414f8226034c19f919903ca090c2b1814e83cb044c06981a902e607ac19f86350796076453c8e19148a0d1452a83a904960a420d7c27b05a629520a7d663233232fa089c1e5022606bc379814e835f034c013835903ca044c70c82b105a606a409e8cc5068a06bc63342b183ca06a470c80d30226009c522835914f20d140d78a5484273dbca2f41e581a6084c0f281a90ec2159c01381730bd208e411e864924ce2cb41258b3f076a0a6498887e4842700140b980d3004e08e4933824b27be178c2f489670c5e006c2da864b049a197c443821312a251449144213864a0ed44c141e58bda009a0d7c1af113e053c10981730de6092c97f81af0562079423886f302e60a6c00482d50a0614dc8c9832189b215720f2c14f01a605cc97f86f3235e050427d81e485ab42643bc918e856318cc3f0924d2179084e336958305a629e20f2c671042603f401641af81a605cc125802704720aca0afc0050d85053e0b9815f034e057c0f581af029e009c0b9801b063a31a452a81d50eae598416987e718ce21c43178b2b08be22cc229868f0d6619a433789992452318c2a78c6482bf053c6358e1902e6092c01392670472034a0a7c02702be053c15881e50bda04f452242b1804e05cc00d81a9148a314c09e862f0b2106be19f80d2829f07ac0ea834105b20e4c0a781730536002416a82b114f21a5caa7966128ae2bdc0d787eb0fc607dc39286dd102a1f5c9ef8a7306ca29b412087790866499c1598453235e281466a42b1829e0e4c16a82d902e60a6c00483490fd61f8c19188150fae06bc1b293f106ce09043bc87230e4a4bfc19081f724ce0acc1588a05037e0b4c65c8c9b177a46bc219434985b2053c1c982d527b2253cb308cc109ea32ca16ac2d90f9e1f343ec87e306ce1c741e541eb81a60d64013415f804e057c664835901a50796013835501a5057e0ea8393029e1d5c1a683cb0fce1f8c3e887d702be31540d4c02706a6034a0afc17305b2515c1b281f70482499c70c413d85a63142089caef05a627ca069c02702e6006c09e815f047e17b410381e503d6030498a824d0226077c1c08925124e23f405580d30099044e09e802702be05cc11f820703ca03041a48d5b262a09042f4892b0c5e221416a81eb040a17b418e8385259214040d4838f051a4c3414087e508a6044a1c7c173027a009c0af81e503d617a411f8207018224ac1a48385259217b428081a90c5e221454241a98c5e2cac55a81a8870b04f4013815f02e608fc10381e501820d2498a824d03d617b400d89210a01030600d80c113460aa4492935486930794013817302be08fc1028207027a17a42f6862f0036221449589930d4613c422f83b50d0e375a192d35315090b5609e802702be17b40b9823f040a39746228c7d03ca081c0fb801b11060c9443683890f9a0a44a2082a9049631d44c9831c83d7009c0b9815f047e08140fb813d0bda13d40f58c7d188a397463a95d7110507ae0f58341004e05cc0af823f040a04f42f6834d18a507ae0b9813d004e057c3b3922f08a613d46ad885f047e08142f6863d03d6314c6248c4d0eae1a541fb86b9226e3a5c80288750e6220ac40a85fd102507ae002813d004e) (ReplayFast.packedGroup 6 0x20e3ea93ff092501d603a93bd023613d427f84fb29520b7203ac7672a9a4ef408d812509ea13fc27d81332772052414f88150c9601d4419823b245e47fc4f08be104f20af40fe883515922e4c041429fa7721d9caa6824320460ac4249922f0c960be437a80271672375451e42218b9603fa0ddc33f024d050e50681268237077c27a86a7023613d42a381df0486161c27d812509fe06f40ac81810d7201740a581432a461ccc3038d0d0656260a0a1c125037a077c08d858709ea090c2a381590d7201740a5800d2bca16140a181bf09f61cc49b18027067e13fc27d81270d0e1aea0a1c81b080610cc0ac9282823713d40ef811b028606fc21f881a828713d408d83790b16049427f84fb0486077c0dd81cf0332050c309856d033618fc08c846b087a18141ee86b306fa148c35c83a906de20fa0ddc11b0b1613d4121815902b606ec2019283086506ee09281bd03be046c2c584f5048605640ad86b900ba052c19f84fb001a0fb426c84ff08d60a7c08d858b09ea090c0ac815b0d72100421e8125037a077c02e814b067e13ec00683ed09b20fe427f801b044216d429383910eee06ec38d4221823610f42358125037a077c2c584f5048605640ad86b900ba052c27f859d25021adc1a99586823713d427d81df02360afc410812907da0fac0df815702b600342cd84291d49046e27a81df023604cc02e94890ce6168c57f81cf0886088215fc33f03be163c39793bd09ea049427f84fb04860afc2b6806102b613641b191e523860a7e686829e86c713ec15f806109ea077c2b6815b09b20cfc9de812509fe090c2018605053d0afe27a84050812168c57f84ff09f6090c27a84090c0a16942028135067e077c2c7872b277a04940e78443187e124414fc777024f13fc27d883118e60afc1b1411b83be163c395812509ea13ec0a589a32592046cae7953b2a7a168c2d28ea509c21494924412589ea13fc27d824303be006c09f8141020e20ac3438127037e05ec0bb815902ae05e40ad895509b210741fc80ff024a163c39686711f8e251c4c4829e824b0fe40bc815b02b205ec12186870b160de4238843d0e2a04943388fc7218e45a48b39157093a283220ec12702f20564415813f09ea13fc27d83a184860e82093c107020213d40ef801b04d6265440d812687431a1c013867121b23f1c6b4412789f613fc27a813f1056049c2c282dc841b009c86c412783be13d410685a30b36041c080826b114e006c4ca882b028204fc09784fb074211c42c580ff0c5215bc5d2841d024e249429b819d2b96242465e847a8743083427f93bd1a75083600d84fb09ea0404083826b1052265412184ff105608349de8687004e19c486c89b7074243a216ec027145a4362106c01b0202041c13582dd114e26544158141027e077c23880ff0ade17c49a285e904190b7609f81410202041c415826b03be16942ce801b114e2654097883708e2162c07f841d11ea0b74323847a906f13fc9de94e0905303544df85ab1641093600d88a7049a20a241ad4bb052520ce00d807700ea068a418cca9194e1354537482d803610fc02e81a29057042440f482991fa073a40dc56d08092056ac0864a9027076425e480b9d1e20263b086d481cb3f147f58edf1fce3f740728e4c900b16f499d81f49003298c6068c888fff327c3ff802d05f6001a3ffc2fd106518de31b82b487430e8453e47e183aa2ada3eec4430b950b0e2c294512a460b0a267c6690e31001600284ce84b7001412d47d9800a28e23e9c00518311f460028bf88f9f00144f2461d800a18723e1c0050f851f3600289ee81af001406b47b5800a396a3d9c00513411e9600289ac8f3700144a54799800a23e23cbc00519ed1e560028eb08f27001441b478b800a43aa3c2c005153d1e0e00288c48eff001449c477b800a40e23bcc005122d0ca6002832889d700142754771800a2d923b7c00520bd0dde00283768e9700146a744e1800a13823a4c00520291d160028d128e83001472b473f800a3e4239dc0051bb51ce600289008e6700147334731800a25ea393c00514b11c960028c32830f00140c34723800a272238ec00520b51c5600290928def001483d46ed800a40a236ec00518151b5e0028f8c880f001420346d5800a370a30bc0050c2d1b160028b04824f001409342bd800a0af2265c0050995139e00284e68d87001439c46bd800a26c235cc0051f051ade0028fd28d67001467846b1800a3f3a353c0051fa91a8e0028fc88d2f001435e468f800a3cea33ac0051c59197e002895a8cbb00147ba4607800a181a211c005084519460028dee8c8300143534527800a149a31fc0051b39050e00281428c6b001457e4627800a30d2309c00519d117f60028ba08be30014687426b800a09aa2e5c005152516de0028ce08b5300145e84591800a1c9a2b7c00512e1133600284cc8adb001448f456b800a24522b1c0051215150600289048a6f001447f4533800a23ea296c00511bd147e002882c8a17001446d44db800a230226cc0050f3511ee00288a888bf00144524457800a222222ac0050cb9112e00288868867001443d441d800a219220bc00510990fde002883c879700143ff43bf800a20d21cec00510350e4e002880a8723001432f438f800a1e4a1c2c0050ef50dee002873e86cf00143094365800a))) (q (ReplayFast.packedGroup 6 0x238c3f182d724c21f5c8eb923d14450f360cb83ad0712062c1218433173a2f540ec8757079a238c3f182d724c21f5c8eb923d179d110693088e28867062c1f189a9173d0dde636811d00821cfa0cbc1df1b3210cc2208b4b056a062c0cb8377130511060c58d3508821c4c4c2893488831b7c37282e9130510ce0c58a13126910761218476880b009c49a435f982a3d74613427384e60d7c5cb4191831e06421f2c98f0d750f761a08b88874310fc0e7437d8f4231ca1bcc62f1d52085c07f436d8e561d84aae4363896e14821a7cc7916da2b7a124c9df056a3082066c4cb29250006124834f06c6000401390d0800309241a78363004e18042e995cf1fc60db442988590ffa1ebc00083791d3d00067f185bd0ba60334867850526f64b4421680012ade532c44981f4819b1d3c066904f006239f21b6cfe30b7a18f41b6861906f3098c14380b305ba42ea1b6ce9f19c63f8a1b1cb23043e51fc2e3931123da18042e98649003618f445d91e9059628bc4f183630a3223dc01392311fd90d8e013836301423b2c1898f0a86c7009c7f5938f1fe10d3e12482f923da22ec0138f7121c20c4c7f342f9804e432a16fc5c5089616d216ec17d0f6509263249043086e005ca4c84e304910afe02d80ae857b021c058429f810e0a7600d804111fa308c02d882d08dd00c6018822503e9021e04280870b9509e614c8ab684cb016c91c42498c0e109a0aed4ef0cb6543c0ae83ad04a61a1a0f2c5c50c920d9409cc39d0be904b6057812d0272115a0e3ce6d0a49023e04787a483771e747d341438a920792092d5bb2055046e0ad805b03be4ea452380c18812110c1e54083820e04045be939d1d760234813407584ca3c72031c1df02022af202dc4fb25e201d40ef84fb09ea162c13c8083024a13fc121805b0d0e33ca02dc0c10486049403a84fb09ea09e4031846b028606ec27f805b10c22bd43438f5280b7030409280750b16018c2358143023606ec82580ab0b0a0a7412c824902fa016c1f292e30e7a54b20ddc4ff06a617da08dc07500c611ac0ef82790b0a049427f819902ae046c69d84288237049403a81df09f613d42c582790106090c27f85850d0e33cc0cc81bf02860474031846b02362b3422881bb209620cc6e9414380ea018c23581df09f613d42c582790106049427f82430d0e33cc0a140cba492168c06540c18486049403a85850182067c0ef8d510331030603a806308d6077c09284ff0182047422b95711d8617da060c79100c601d40e38441018204cc4198258818301d4031846b09fe13d408d858b04f203040e3879110463e9403a806308d613fc27a811b0b1609e406081df09f6020c09287750b0a071c5508a57182a06ea0e3c07500c613fc27a811b0b1609e4060824303be04942c28abd09f6347c0e385a30b4a10a412e845112f236444bc8243157a0a7a0e3c11b00c601d423584ff09ea162c13c80c10eea090c0ef81250b0a2af427d80cb08a225e40e38349053f1f7c15e41c78d5a0e4432a88e28197492452186d681830324566926d24921b5c31b8a4280c7030403a847100c618bc0ef84fb09fe13d4092811b0b1609e40e391fb053e047447792f10106090c3bf92e719e64a041a4832f01950a7e238862f04861e0c9738ee702b24a046738348838f13d403a858b03be13ec13c8083024a090c3bf829f09f601d42388063018222f427a84ff0486071a116c02721ee42b20e3c36d195208b4537406380ea161413c812503be13ec27a858b010613fc12180630332056415f833f02921a1c0e38ec3053e1c6a0e3c243024a01d40ef84fb09fe1a1c27a858b04f2020c0e3829fa5e233ca0e3c4fb048613fc15f8149067e049403a858503be09e487f84f5146a0a7c0ef84fb09ea01d42c582790106114c27f824305ba071c0368b6716d230445b041c78d0e2a2454788c7038d0b7634386711d150a7e4e1829e857f049403a858500c654ec0ef8199018209e427d84f50b16020c08d84ff04864b249dc88330d0e33cc065c6870ce243dc5a88ca9069e44e2031c0c100ea161413c812503be43fc27d84f50b16020c27f824326e6018c0de815902fa032c419868719e622c451a9016819713ec9b9806302fa056427a811b09fe0e82031c0c100ea04940ef84710b9614b403180fe818301d42c2812503be11c427d858b09fe090c0df81c512f2066422b80c101961e5c00c83a90d0e191c23d8129804e238a060c12500ea16144bc81df037e06640e284fb025211c427a858b04f2020c08d84ff048618bc06087851a6a4ae434383b319e631cc67e8741138d0306062862f024a01d42c281df037e06640e2845712f213ec27a858b04f2020c00d80ab07520a34014879924ce154c16f8afb2a020302041c4d90dda1104238862f010509e603a8585023613d427f84fb0486077c0ad812904f2052434380270ce236d486c42bd8d0e11ac06482bd004e1bfa15ecaf511c50a7e4008c8284f313ec12184ff0d0e0494090c0271ea501d608d812509ea13fc27d824303be006c13c81332772052403a854702b6509cb0583850e5a1cac020845704b200a461f8525046e087c247826302421a1c0138df71e52283203ac279029213ec9dc8075024a13d427f82431252538424880270d76329c6398a6f08ca05c213cc4fb25e213fc08d84f505b9) (q (ReplayFast.packedGroup 6 0x77c00d8243133a05fc8fc862f041218e4319804f17d646bc00a90b10c2a2e4a0bfc99d0b961d120a7c18b010601a40ef801b1b7a4e6c0a7817702fe06343a1899d077e0ad43a2418d82ee041c08081df010a229c492838f04a905fe0a0814f810601cc4bc92c310664b140a7835902fd053e04181df033605540398159244e4e6c121814f06f62b5c23b8b06829f077c0418979258620cc278819b02aa01cc0ac92271b7a062c00d82430fb640bc15a89eb029e0034a35818d0ec21dd4062418da73636f46d695a708de2c1a0a7c157065901a604181df031601cc0c683e5033e0d641d68069276a053c6838ac880d3020c0c683e50292077c0cc81bf00e6067c382870b06b20d4ca9d801b0cf213c4262804d0ea209cc46e86b700d217f2139c6790d02006c487889e829f020c0c683e5029201cc0a794850099053e0c68083033e01cc1f283590e161b54041818d0316067c0ef807307ca582c0cc81552bb20e2419f8243035a09cc0a7937d06bd09ce0d6862d1afe569c1af8f2a831b05040c6419183be1e6c813418d831a01cc382870b0212064412bc73d032506460c6817900e61c143858107010604240ae81df00364d641a4813f0e8a1714317863312361a6ca70418d810601cc08486c702ff2cbc6f0408380e6155438787090e0605fc440818d0322064c2aa818b00e61cf412b805526b24ed432d808329dd095e0c581ad02f6041c03981010e1e15540ef801b0486471c5be825709b600e44ca8d552b4e09ca12bc73d00e61c0c38481df0316006c11f874517d60e0c49f8746832306340bd810700e62074080817f0e1e090c0c585550e12220438181df00361bcc0b4835914424ed40e78b21114e2654ad3828b0daa1dbc2c0418d82fe01cc387818b0aaa1c240ef89ed169650c4419899f1d861b2c0c6417f8316404c0ef819106ee01cc3848703073a17140bf8d3500360a5c32d8f1505d616d4abe825700821d1214bc0730e061c243878555031606140c9c3650da906460c590131a6a01cc384870f0aaa0d4c1ac818dacb21b540c2c1ad018b379455d8f851e8501ce0c58073018a06140c88193031a06ec3ba418d830a06440c9818d11e106ee6cc8296832306340904185830a0634039801b018a4f5438c92d709b21dd47a94185830a064400d80c5031a0d5403981bb0eea090c23991af216227a46fd41858e3206143da817900360f341df41858e3206140bc80c5031a01cc1c680c3133a1d121c6c0c5031a01cc38c92d7071a006c49243cd818624921c6c18502f21ed412ad5310e8906ee00d9085018901ce0c680c50376062c039825507ca04040838969040e0e344e7425583160f8c039c255079a06ec0c680c50036090c9ea841d25fe0acc15a8207038a228423a91af00e5107600d80c5037609541aa871903be0e3469d8d06871b05e40808107114e09aa12ac1df0376006c0ac939d075a09541c6819b235224921f2c1df033254ec0df883325910f360dd80c525ae55b21c6c6e52a210d563af896283770d549d68355070611340dd818d048646bc759428b804e437c85f90cd21ce3c1414586e087071534a9392ff11e50d560dd80c5253e22cc83741bb848606ec02786350e0e1c342a6824308de4bfc9ef8c311f5213a41e641bb8e1a064c1d683af031a090c91793d71c450636121814107ca0ebc1d6818d070606ec9eb83550e1a1c1c8d7841d035a1dec8ba435587060f941d683af03764f5c0c683550282031412193d503be06640df95b7056a08143a591af07190e0e0c683e5075e0d540a080c506a60e0c94f81df033256b441f4383831a0f941d78775075a0d541218383083b050435a43838b3e3bc48d741bb883a06363b083e5075a0ebc1c48355067e031412181bb25ae2784295818d0472114c23793df0fb22b2473941bb87ca0eb41d7835502820cfc062801b048613640d693d50c5a18bc295855528022b24ad381bb11c64bc41c144d98c6a42121f2c14108090e0e1f28b8086ab0e0c1d684d9032a4f541d783e3028206540c48d3509e61f7c2d2859d06a91386278946a89b3050447184d907060ebc1f18141048600243ba80c9144e465226cc383026a19721c1c141130603141a983e30706062c69a94e105cd0f8e3b080c5003642144a8943c871b11dc8ba438386b203120d1c10703450b5e1f1805506960d0458441cbabd64c5450941978e8e1b0a062c1970282065c0c580c51b320e340e583490dbe1b94a7691aa8397261447840c5832e06440c586f302d20eb406281cb0ebe26141f18fdf217242dc77e80370b82088c83892a1215e0e0c8f841cb818a065c0c98179075a06440c5801b04861c4437181cb07c64ce44a684f7069658dc2be41cb8316065c1d6819325ae4f5438a81cb0202041c81f8342839705e40e540c5832e064c96b8179030a0eb40c8818b00362b244e880c50ebe072e0e5826a818b2ce408e899d1bd60314450419785ae00247a986d3032e0eb40ef818b05ae00241ad85f71dce04743b088e306561ac417481cb002208dc564449da5ce282a247c89526b22ce21e6c2a90cbe1c42193c8e3064e3d4a16bc18b05ae57ac0d681970712006c12183cd0867253409843cdabd626148468453079a0f8cacf43cd944a0b3458c42d785ae1b4c7a942d7832e0eb41c4818b07c60f345148a171b6e) (ReplayFast.packedGroup 6 0x1c3c09f80c48343259414585e300361b1c2e287610ac61e2c32c8bdf148d067e2f68686832f2a447f44193950e03fa0c2c5e30d8e061439e958103261f447ef909b0e1e0bd485441858ec206120c9c21f00361b1c2e29581121e18b431788430cb642cc85a8fdf25e21fdc85595791dba306a0c2c6c70da90576404868681df16fc551408984c60a141368089281101ce11782291e8101561958333047d00d60c2815500aa1c14385865b2b9a0eac0c982e9006a19d403985cb003e0a4c1fd96510b36212c0a78333047e26ea039c65b07560ba400f884706660a4c4a2814e806b1c14385865b2b9a06140aa80550756064c17480ef003e1c3c55694ef03e2268c01a95350bca0c8a01ac055075653bc382870b0cb657340aa8193134606dc1748011082e06140aa80550756196c174801f0e0a1c2cae68193032e053c199884b02ba087c32d83ab05d2007ca7782630e1e1c2c0f886f300e60fec31e85fb2232009c24d8035041206320cbd6510525064e32d82e9003e1dec2968293055a594202ac193030a01540028e59076217140ae81850cb65734385870503e21a2427d846f007211dc0a78cd70e821844199843b0441064e00283b102ba055432d8193032e2d14026419780ee185a0c9c36b02aa06140c98055159237ea0c9c70f02aa00140c2865b2b9a1c2c334805506d6009c1c493610f6e064c13487e111162eda0c9c2db03e214b44ca8f392b4d06160aa8d7906d62b240c2867d1af20eac1d6866917261f840138b8915562eda0c2cd7907560eb438790dd004e061455b8bb1175a0f742a8418582aa35e41b58ac882bb196c0ae82e9002235fa0aec65b030a00441d585c9000a0574a83937c830b0eac32d82e700aa196c2e4815d898a1a220aac00502aa0eac05941558cb60014b3441398b8a0e742f940738b8a10c2034c3330bba086c00c850a80c710f4201400580e6077c0028555021219e403186d900d21c144bc86b1018901a60348073000a19f402787610bed01a603980050cfa1a04027813880c701cc027818b035a57ac4c2864b03ca00142aa818b009e26144a180730d02284c084801b0e0a240c0cf85d5035d0016027818b00e6006c00281ad2bd62614405894d03250016034818b00e60014031939d1a6a489a031c06902ba077c0c580730112018c9da95210dca05641d6819b0e1234d4b2c899d06ee3554195834880c701cc32d818b0ebe19ec02a825303de1502002c069031601cc00d8b7d000a018ca9085a30b3618241b393b480c70014034815d03be013c0c58073018a1c2c382817d02aa018c5544155867e0b5c363848e80c71b2409a8184800b0574062807316fa01a40c5800503965482002c73d0e6a01a4039801b00c600142e4930f0c220682002c069032a01cc32a800502ba077c0c5835f09ce08dc0a5406380d205f40ca80730caa00140ae81df009e062c3648aa706b61a249bb85c906be018c6d8400580e6055432c80050d9251d20c2c197141505ce34f8366800b0574027800505722aa2002c15500d205740ef804f26b2483c636872d0e7a001418d415583162df4034815d03be013c039855302aa2aa415c805526b231b497186a9276a1cf402093472a422cea0aac0730d96062c5be8c3700d205740ef804f00e60d6c08e8155051606fc06e8a0b0e760abc0a78de482ab1974062406982ba077c027818b00e619a4121806902e623bc0e7815b02aa576414b9227030a0e240a781ad0e522b2416b8aa903f22e645e18bc524821f8c3eb93f1171a0d5c19e8bc917ea2f945e041f980e6057403481df02e6073c0aa88ef244e062c14b8185029e06b4387815b2bb24b7c1af4185831601cc0cf81851a89072e22393b482e706fc5a5870f03310576039801b0202041c097815d0a561c3c3848703030e51cc440899504ae090c0c595a7009e0b5c1a48d55273a2e5c1c58e7282bb062c027812f020e04040ef8073048605a40b9815d16fa0a5c0fc8dbd238206740ad8157039650acaab85a31da64ed20e5c8810de6072c12a8b9b218a3f8477f822320e507e65be80fb009e062c03986690036090c1c4870b0e0a053c0bc81970c4206b439481cf1a0a0cf4564899505ae0bac0fc8a251b92495c5bf41f9a4821f9c3e58315062e0a9c16c8b7303f2285a153d2410fc61f043ae8b8b142a2dc422e88ad044a0a9a175c2d716322c2458592410f9254a214bc07305171cb439a825682e704bc0c7939b02ee063c083810103be013c0c580730036115c4ab8925071e229c2b78a1302e64e7412993b5032105cea389227067a05cc11586c9141509ce7a18f79050e000a03ac0750d8508de020823684ab3fb486182f52145070696292c312f220ca0d7d1f926e20714450897882ff42947f782fb1ef1053e38587050691020e564818f13d501a64f6870f2a75013e0bf804f00e6070400d807300d2053c0be804f06b205fc0d785cf0e7a1c14041824305aa14020d7c5cf0e7a16a40e088430c5a06ba0bfc04f06b20d4c0a780730e0a1c2c2258349070e064a027c069029e05f40c780730316077c027817f133a0f2c382870b0692112c37b8ce6841320147258faf060e44ba0c6cfef04e23f8a01dc03b146e3f8a01dc03f00763db2027c069029e063c0c5804f02ff02144d180770161013e0c581ad00d2053c0be8073075a))))) (q (q (q (ReplayFast.packedGroup 6 0x1474473816d02c6009c87a41cb8036187c936885f12ba07720b1c02713a63fc2000c21f032647b48f4930d059622ec0f9800b019e072c3238649003652a4842919f07c217a42f685e302c63cfc000820882c7058c0fc8eec8413006c842930d043e07e428e88e71dde3cbc2de805329a657d20fcc6f914f5058e18982e102c5002e70b800b004e3a12067c1f30396191c324930d23da064c8cf88bb0bd2178c10f81f90a3a0b841048f43019e3b22104c63d0b8207d43d5885502c6033c4768f7882c7006c31e8ed90df21e2417e85fb02c63b320fcc1cb0c8e192445d91e900224c348f685e90bc6087c0fc82090416009c785420b803618f406790f50d3a17ec0b188e284132fc47f841f9862607e40138ede840f271c3a0847a83f3033c7a988e30472271c2c981fc83e70b2ca5488bb23d24c340c98519003642148f685ed03e6009c53c8a7b0cda43ca0f9cf3d19b20c4c77580cf1fd9072e8f6930d25e20b2ca5488bb23d2003400781cb2846278400d90850bd217b40f58767116e2b4440a864b0c5224c4732909507722afa0f5d3330111072e00d9085032617a42f1862d10be072c0f584f109c24ce44b783ba83e3118c40341eb8fe611a40df84e1089d0776283954503a327cc4678a748397217c67f8a75004e43cc7bb8311259906ee5148a2517c628aa0d1c9a52596183c7328666832704fc014823d0241061e0c3885b174e11642318bbf10be2f520c3cb8708b2118c5c5885f171d059e02b865c82c70e442da40e98a02137c22a85630a1e0d22061c30703d502d60ee8f6c812747847f582f112ea3f72044c0270126022411e90b1140608ec1624093804e439c7f485e90bc6087c00d863d261a0fbc9788f051ee6126c34e8be70b2a17ec30086030f4e16d486f9079103249b42818487130e438a044c0271fd2024c131842f13d255f402380890d69024e0138e8321ce3fa42f6821f0c7a2d646f69231145a126c300860321be41e430f885f0a02137470380930589025e10f823b0bda17a47e691ed027602d404980c30c8e192431e846f09ea13ec3938097004e532c4db822d18e6072c0f840c3a6fe009c999819313d22d62049c5ed0c5a024c264809728b6192a04bc5ed0c921b52049c0b523da17b42f48fcd043e024c04b80c303760822061c097025e030c0df81870441025e4e880968187274409d801b04d615bc06189250442025e013907c8127217c09d801b03e60d740b1809304d615bc23f80c3124a0884842827b15ba0ed401390c28127058c0f9835d016a04ec09785ed0bd23f3411d801b037e03a40e881a30442059c84280930122025c01388f082c707cc1ae885f0c5a02d42f685e90bc6006c10481bf02c6056c0dd908503f21404111841f0b6a16cc5ba83251bf507e60b1895d096e24840fc836283e7217c31680b50bd217b42f1801b03e608240df81630376421411483f90a02114425b892103f3081c10581f91dba2e4a114c01b0bda08240dd9085037e05940ad81630bc617a431680b50446107c2da85b316ea0c945cb422388a213744f141bb837e056c42f862d09862d8c28a85010376365431a42098036178c2f4895d10be18b409d85ed04d615bc23f80c30192249410e85010d560d243b08b6312ba1494245895e83e7217c05a813b23da17b42f48fcd0bc6087c00d81f304d615bc23f80c30192249410e85010442377c907908509ba2dd413d8027136e38020f9c85f016a04ec09785ed0bd23f3411d801b01d207440d181f304424214104888106e22b22104c3b90411088642f94fa841306ec2ad8ab90609068e0df8179034622041058b9283e7059c0488ac9172d074614c829313b607443cd8166816b04ec097845703e602d20fcc95d13c605943c38e5e83e3423c8348309124502d6097813b08ae006c05a895300be24920e5c1c11d3e23dc4738413101a27a41848fef12464244a9c86011fcd07060048d64834311bc3188558811f00ec74d827102fd02262f189e11fd23dcc3e88f268053022401481a10992130404781af804e0f6a047c0410579022604481490052068426084c905324fcc0e08c22805302240d084b50d8e171404780871846010400d818902fa013c1c28af90aa600a2047c1af04c6022410f81a1093605241f88027211e02240d084c1035e098c24d83f10526087caa984b50bc6009c70081490036171404789e30396192432382df0c1a0d244d3885f1622132426083e50bfa1fcc01a8334839706841f88089004e098c10f849b1bda072c0f7c4fb2665072e27883ba811f02240d084c1035e098c24d86c707e20a4c10f9553096a178c0138e010292006c2e2808f2596183c33b865b0cf24f7c42f833704c2590ca2485a1169906be2e286c70342132404481af2aa605240f792e3006a072a0f7c5c50d8e068426480890bc613041f8801b03de40bc33c85630c5217f20f7c5c50d8e06842648089035e05240e5c4c909820f941dc41af8036010404395c7281220ec1c2804f005204cc6f3868481131b1c2e28ee701121a120b5c34f1f5502260a485c50d8e0514aa989c51a16174431581a10992130430b834505a22ce400290230592059c0448417008205ac13c41a18d8e26f40d781a1003617143e1876700361b1c3c5864726c106be0d0876700361b1c2e285850c962054487819f0cb6) (q (ReplayFast.packedGroup 6 0x6c013807b1c96126c1af884302b901ee04b808900aa17a42f6807a811f002417088f711022b244e883071fde3b7c0b68092811302840008097007a0edc02a804f032617b42f1801b0c7a08e40cf808900120b8447b84ab019612d406886490c8e1f4c16f86f30bf6023a068c8f70956002456481c104c627a42098ef314be039406886be8197015401e80890142025c170804f11ee12ac0c981c10bda05743238c0913d102260658055033e08e401e80970142013c00081930bda087c00d863d02ba5604421835f0111032e02a819f0472028404b803d009e064c10f863d093612d4044ce4b076e009c7f68fef1e863f747f5887f01ca411c32987f11fa22064100403d80aa028410f803d0196037c68a849b1c9617b402a80df298e1f4c065819f0472025c0278263001203140598089277a4ccc9ef91ff2a0a0db206fc00526621bcc050803d0236087c31e92251191032e050803d007e046c02a804f0bc6087c06582fb060e037c5978155030a426c00481a081bf00f4065830705f6046c04b80550142064c2f485ed0fa62be4455909b026e3a32065c03d012e015405085e90bda087c06f868715f2126c0b180ca81bf028401e803f0236025c02a804f0bda178c10f8b2f02aa032c004958103420572065cf6905de3d9a01ec5ed00aa17a404b803d004e01ee7ef8f4305e20c0c7ee81871fc100f604b80550142013c0008193004e3fb47a184ab007a0634323819718e500f60c980271c9a08e47e2805103ce028404b803d1e8601540cf8fdd01be0f4408d85bb009e3fb425583e90fe21dac03d88190bda12d47f594f30ca60f642408fe709a6140c0bf864906a6032a0bfc055009e17b42f189e128460b54a638428823705fc04b8055014217a42f6821f0236072c0e3417f812e015402785ed02ba1a1cac08b2f02aa05fa0e5c49b1c9600247bc8307216d071e8068f5505e20c0c7fe901d030f00d457c411b812e01540cf802702fd0156027811b0012015447b89d51fda43c487982872186545c1898f7680ab178c2f481930236061c0e386490c8e015400482630036025c4718f531a6a164c13e847a80ab0024473831305fa0b8402a90a5051216ba02ac01b0d1a015439c41c78236006c02790850142064c2f68089038e239c0e084131499071e000804f02360024044818704c6028410f80b30f224ef404b82270d260df43f88f5319ca13443d88239063251b473882031e49061e08d800904c6006c0279085014200040c985e90bc618f47268fef1fe200cc37c90910bf6180430185b51fce3f440c3819718fd061e4d2862f012a192422a86eb2a69046e31e81930142046c0c38027037739347f78ff1006623b490880ee830f046c02780271fd9046e050821f1c9600040278097019b009c5c040a3844e392a050c04f0002064c2f485e3043e006c31e80cd0236061c0dd802721a23f8c73e8f011d8e16f4918816d014217ec30180a305f216d483a80d10caa195c32c926d038e43320ddc001004e434a0c3c027030d068e00280b28343006c31e86f3205e17ec3c4419f809e09dc01a8b2e831b17b40ae4187819a00047f18ec7031a061c18390aa831b000406680fb0076434c7f1811b009e087c31e86f3000a2cbc3c491cf0c0641d20c3c0fb04ee3a6a08dc0cd0002098c0048e9f13ea34d47f190d3050e42ec07d8e77074a3a6a066c0270199025e0278096819b013c0008f6d012f025c162404f8002013c261811b019a009c7b640cd819a000402784c10236009c762411b809e126c10f80cd0986046c725826300120b845ca82728237033402784c10986126c000821f0236058e0048e4a823728cc1f988c90626098c49a8b9511cd03360668001009e130451984b10986126c0c9863d004e00ec7f18fef1e863fc47f5811b1fce1804284818d04c61bcc37d8fe1172a3b7c34891e082373f8c2c2823108de248c7f2842d07ce0c2c3f88fdf0eda08e479640e9a2ee45bc2088eb4819b009c00089e1009e130425884c3032617b40668a2d023603a4316885f23fe4e0c3b08a1881d3278407487670a86108a08dc4fb262e130426180e9a6661ad2067c54f2665033602785e3019e03343b091ff03d503362f1804f019e573ca1189e1098212c426185e90bda03a431684f1077651ac1fc82b70886003400b81fd023603340d182928237269408d8ac90d6a06ec47281868237132c99040e98bc6013c2788402819f217cae0404f809e161400087670c96033c0cf922f0bda205442f81930bc6087cae18a2d18e631fc6388c7d0cd64aac5b595791db9033e000804f0b0a17b43b3881510be064c0028545019e524c9568a2d1cdd033e000804f0b0a17b43b3881510be27842a28423011200142f4801b0c96243c91785890326178c06792ad08061334203801713b642545648a8c819f28b452f8c7318e231f433792ab2c1e2abc133404f809e11bc0f5404f823617b428085e90bc6006c31680cf0c9203a41a4864109c60684318804f0aad046e2f485e3003625744a88556819f18b428089e1284647fc1ff87610ac2155c08d84dd0a1a4c5a005d0f506263fba000d1ed032617a42f1821f003647a498682cb295222ec84281f30016033c0008163004e29ec87786f921d9058e00d81dd0396278c0b18ead03f240cc1898fb683bb0a4c5648a1a82c7) (ReplayFast.packedGroup 6 0x88c012821f0142014c8f690cd145a08a407590b080a702940508035096213743dd851128da01841354035804a088c03a90e9006a000436385c5187100d6052807521d212d47f480531ee61b2c76a82fb0d0e00d485040758c76014e01282230002014c87486c70b8a050461c4053a3da433487284a9028208b2012c0a50596014c27b8171219a029424d802500ea43a425490e5095e3dcc1118e83006608cc5168ee70bee522c31e90df21ce180413a8263202627a203ac6c702a60ac4aec83450bed0096052805302e2126c1198011004a03b407b81231ee609540f583ed219a30f425790e910861e4a029c2231d0602940b8849b0466435c0298495046e006407880f501da095428085f703c61d9c9b0814b25e2230c8668a2d00ea3fa405b815084ab42843638802846f05c424d80a5092a088c95886611dce075c09886d305960de2119c5d309ba51b42018019256216743308ee70f3e04c20b8c22902e23dcc116d0b1014a12dc7f48255061243a2114c23302e303ec7f48a1f0b8a029425a8236814b02940b890e9099202867f480a104523dca0b8c6690d6a3fa4184822c814b02947f48a1f014a05040b8424b8512392a052c0a521623fa436385c528260bbc85040a58496438c0a08f73094a128486690e50b9234e40528abb217d092e1258f7304ab1b1c0a090b1168a195432d840c8497171411bc0fb1fd2280c17d90b122024282111c13f044503ae7f486db05de0c2418090a121d242fc07584c92a0627a2119c1411ee508b60a090b0845316c47f480fb1daa0bec850803504ed089e2e9818c8447052446c422189362e0496089b68417161401c42099fde0bf485242018b7a44ba0decffb0e023b5a08cc5d502a6046430d812f0ffd046608e811905ce198c2ce81c5036a3604abf823b0002186c2ea81bd0bde04bc10041bd823a046417181bd036a1d14000824b25fe047408c82e70b3a07140da8d810bde04bc27f8e2884033d4c0d6813083df127c0c985a683d7168c2cd818c81cb039456040138b8e0fbc00981e1917604820d7c39d031905ce3af88d080f71b34360804e8027171c8f1800f261a1b4c7e6807b280a11dc0b98013052658242c5845e80271b4c2e38fcd00f650143ba930d0b8e0fbc1f580130da606342d2807b117611dc0b988e32b9a07841dc417380f61b4c2e3930d1f9a501445d83ef05321dd449a407b8da6004c3e9807a81730a640d7407b8b8e0fbc20285c70da60634324839d23c600443ef80010b8e06342e8849c8027171c8f18013001a01ec2e98ad328d605cc0c6407b917607bc2e383eb23c6004c0f5818d1f9a080427d85c723c6003c0c685a308520014a34930d08ee11bc0008acd08a20fec12e80b9004e2b244758209163a205c5008b1900f62c32104d2911a5908061a2881108ed07be2e383eb2b2200e20f5c65109f211da0f2c4651989045e0f785ff004e12fc26384b3098a067c31688b52842113c0df80c703ca18c492385250e6a4e0c0df91f7261a06dc0cc801b28fe47a400093451282045c19f81eb27ee074420581a103f31a5440941eb83d614620f9ca6914d62994a8e89f083d705ac580806d081507960cf85ff0c5a113c98b90410b46166c30581dd826206320ecc01b0a5251eca4941cb804e419a0e3c3290d6107061a4836f08f506ae00c92b0833f067c97841a194e231d42318cae833f171c2e991e9031a0034277946a83270c2458d418d8bea00042f74187809227ea0c2c719004e26d20c1c79b167505fe79c82e104be239a0b6c5c5103a01c20b3c6a30435058e27e84f7256105763c087c482ab05741f8815482bb04b418980271fbd055601390b882a706ac0008d0a826f16f4018412d804e3da2095c2df03ca17543729148823713c47d44117934647b407f40f99842006417440e981d2030c75040e99ca2550c71540e581d2104c75b40d981be1d5c07280d915d21a5401389f303b230a2072c34d01bd036606c8adf09ea2bb401389a913e5037e0728aef01be2bc44f980f9022e3bdc3ac8ac6822f2b5406f80e515de27cc23381db0aea2bc427b8ae9022e1a6456f8477288a4c7c9598ae507ea508493e8ac681f32ac41a580e515de120c06f40e581ca2b9431689f301be2bc4465802715be118c4d4857f063a00042b28ab10d420d1c56a40e581ca17b457840e593e6037c5588adf0eba009c036877281bf2bc427f8aec81b313dc1a68af081a3324c29640cba61617143b08824814342c41838f72812f24f41608b7e80cb00040324093804e3f1c80b4059a92601640b340658da601940a9408f88a22b34119406580ca191c68f930d0bce17843b2801b02621b044ae804f186211440df81b70f2a1af407f40898eee0ae203dc75501b1019603291ed025601ec0c181770da603fc1fc94cb09ca0e8203dc8a300cb13f49b98065003e006423e829d15a617b43b2801900f60d2400d801112aa178400295cf0bce1b4ca36895d01fe03e43a48d0280cb01949b9876500362b4c03d8349053e00042f085e7255a1b4ca3595cf01fe13ac30e8d0280cb1d94032806100ba019ca49865d09963cd427f92b904a64dcc36584f70a5a0cfc01c87190d66056c3bb871a80f71cd434f877880ab015c228404f86922574347403d808e04b2000c21f0002013c0508097007a022404780550bda))) (q (ReplayFast.packedGroup 6 0x29474581ad028213ec5d140a5804e0c4c05280ef0fea215447681411ef1029601381411eed026e0dd8fec807f009c229833f028216140d68e868043008c36981eb0042026c141803f0046009c36981eb0042026c8a4836b014a05040bf40a5aa2e238a01fc2a90a5900ce019803f1c99026e00080270c8e2b2415982bb03ee02947fb402181362b24095809b00462b245ca89d50292292c000802700260e24229833f20a600140c4817d0d7a008405c89d7132e174c16e40b99abe323c1128d590df23fba04dc0230da607ac14180d080471b4c0f58149067e008c000809b017204f40138453017e06b47268e8b061e39ea05fc02708a6161442f87190dfa06145c28ba917ba28ac05f887c8173026c369802300023b9c0138647022a07ac2298149067e05043c980b92a0a27ac07681ad0257016c05940ed9c9a39ec1868e3081371b4c01180011dce1924323811503d603b42e2814102561b1404d8bd7017225e405940ed804e03b44f592ff08de16140f341ad804e234c826806d039503b60118647058e06b400080270da607ac229833f08de4f7c06481f704d222040f3852b176e286c5cf8bb3161e01b4076857a83cf1c640f34269aa4223bc05941ad8046191c36981eb0b0a163412d81ad063e4f6c05941ad8e3222041344023804e52dc01186d303d606b4a82825d82820f6a0d6cc052809008e60286d304ba06b4011907f056506b61368c05035a0acc7fc426d93d609746028ef904d909764f586d329c20cfc12e827117b6114c21a8bd30b0a1bf42e2907684e3301477c425d980a3be44f58c050da6114c19f825d17ba1d341388b830c4a191443187ed1b7e336c02d839e84e34f7c5148e2f177d09764f58c050da609c49ef82b308ea55a42c2825c84e327ac36984530ed209c42c2825d113e1f3212ec33f0dfa2ea412e8a2a84e30cfc7a7906b0cda2172011c9eb067e1b4c2298005156e09b43ad81d50fd2008c3128b8284db001455b86d308a60cfc5ec843503aa2f4c4458585099d09a601381e78dfa2ee2034c72d00d1011600080448393079c0e441738cfa05ca031c5d700c5041625a8104836706cc3e34267804e1a0a12fc0271b1d08460138d4c83e3009c1ca41d1804e27720e6c0331365068624d9600833b181c21c407380e64952086c1ed042104160e287ce805b0bcc1858f44800f00b400382f10ffd03de4a48b4081e307c42ba93330a56114c56b80f7020a0df429d80f0820b1b8c31693d32452107c00d8345205d03de2ba933315ae006c0f885770af214ac229819d08c631fc29e853901b231cc0e681a1020a03dc1fa833f004e15d41e787e7104e4d6c6228357143103de229933300362b5c0e681a102b603dc20f9247000225045a08c7d0d2a12f2082c4532666006c56b81cd02b618b40f08105021a311c11f9421089e06dc06382670332258407f80010e750436229933300362b5c0e681e1020a056c316810d089e03dc5e681b7038a031c0cc826712c20e02086c599003607340f0815b07f2100407f810d0fba384a086c15b248e04340209338821b40f449941058c5a041408689951c864d8c11f840108423cca0cec1f10aea074456b93330a56114c53d853914de067408481e10036073452f802704be174c11f425f82b6006c12f8267a846282212fc62d089e06dc0638199166e28b211fd48907f203fa0e6c15b0c5a0ffc24295490a461cd421093831e660ff44ae85c5033e144a0cec57508a614ac9998ad703a207c453d853914de0674013815b0c5a042499c836101520ea4a11878727a608fc220419d8aea07440ef84530a5615d49998ad70c5a07440f8815b033a15e42bb85750a5607c453d853914de009c19f83cf0fce209c1d9944908f212140d08643039a29141ab8a78833b06740cd92ed130107c62ba825f03e2141a12fc26708c6097c539426798ee097e29880f084bb119426a425789f64ee208bc3690f5100d600992f12952045c01a41e1a3da078212ac3b3000a0ec211fc5c50d92531c34286870bbe10a210bc30b06123d5209cd2e30d4a53b2085c34d181d012e23a91af004900460a08043008e0a4c0258001047e1754085813913fa004434b8de0838311dc0124011802205b6013822882730044021804b047e1754013800d043a4bd402a82288023010c025823f008e004400792e105c62f1c10282168097011c14980270086012c008800d02da1cbc39b8e7f01fe075c09c825482db011c0138043002207040b68ee704ab2f1c11441c1804e004436386cd0d8223c40e08228846f011c008800f178e4b8473280e11e6e4fba116d0b71cf242ac857860109ad08a61a181931fae3fc2111c0011275085e2d58e648363093c59941838d4217ac1b340a18e6a32f438a8338809f1d940009023027e1b1c27b86c109fa1b4c02786470d66000438e947f25ea360c3ff80c314a60ae2027c04f027e009c050404f8002178427b86c10592179c3b2801b08a6060c316804f0775060e27f933282e33f641dc4151a5fe5142091c0271cf1040e63d81b11936116453b40f788a62b5c98b933281eb18bc31693fe81e3001406c40eda78a2102075c01b021624840818182816f55ec5e540a5864e39c203ac48d042e113a030c453022d0176013802480ab17140c6400380062b2c18382f11fe9014e02e8054804b) (q (ReplayFast.packedGroup 6 0x53a062c09900361d8432586290c5600549ea80c5009e52a407f40c58c96508c00081af0b8e03fc5ef80271cd6375200ac01500a9026604c813d002600040148617018a03fa09ec099027a004c07f813f024104f60c88099002606b40f58001006619fc1ad8141023a051c14981a927be11bc01386ff09f604f20c8c099002606b400286470ec20004a4980b308fa096407f81910cfe0d6c23d803d26ee2bca0c8c09900260004002949304b203fc0d686170125026604c80330baa054c00981ad0036000432381ab032207040dd842b1b82592a0ddc36b0375070600080270c8e1d847fb833305a21c547a94191813200cc0c84099800217540a980130c8e19fc04c8299037606440a0812883771d84034871524c218d43bb84d1027906462ea815302d902662ea81530cfe000400286470ec2524c23e821b268a11ec04c920f0322473c4bf87191f5251420c8c2b525fe277ca2892d6813300140d6800129264d1404c8093051a4bfc237819109f6037a0d6c647003610ca0d5c5a50b5616742c88ee68323000427d82430ec613d427f8ee703224d849788545092226f40d5949310ce0964a3584a701ca1ee42578ab283570a544be813f0282083c07f841108260fe47914191800213fc773801b09f61d8c32385850026064440881a1804e08820c8c1eb01ba0b7a0c7c08325710166020805900f10616041950e82ff2b5c012417d8532008a0bdc5c7044d049619f80e9018604941858f4d081e3d2a0a7cc73024f053c09e817b19520d34093417b89fe053e09e8ca7194a11840a7413d8002037e09e898d004e05ec0be837d004a00e42198cab0d5e097c45883a304a6037a0becca518e6009c6538461038105ee27f813d96a2009c654817b14de05f40128c7300da05fc652846b192a02f409e87ee82ff29bc3aa81db0b0621243f68de882fb29bc0be8c9508b231ca0bec17b10be0df20bdc17b194e380c537417b94de05ec02d80d903a6009c6548ca70ea62d4409e888d1c5e189464a8c1327be31cc0fb806d046905ee6538ca514de04f44664075866201d2060c56d0181021e0df938c80eb085402f807480ef026c4dc809b010e01ac11d81e3026601dc0be801f0f360a4c5648d0502f505f611d8087013613fc0f5818527be04fc09981e3029201ac0bf83bd02f905fe0f58e6507f605fa0c2c471004e040a043c09b0082021c15f417fa9c24c2c003417d959205ee5da8b7714361e3c5cf4103820600920bcc2931df105de27b85f6829f009c0e0413d96a20d44654413989ba06aca36411b8002123402240938126046c000835b0126008c08e8d270b8a016c9f98299023f4d4c4c1409380020d6c01182990656000477381eb00464fcc148811f0ece217c02d81390126192c9b0922f09f613d4b28924d2832157a09cc7670c8e0d2423e83de823704240008ee72616260c08d8022823f008c9f98299022a04240008ee72616101208dc29927e60456041935281a7034c084c0231c0a0004773809308de07ac3b08005018a19fc705897f05320a4408d94bc819714247f340c5804e0312049c01b01961a2a011c0270046024c062868a8127009c0a08092818b031408487610e2e4e6c36486e500023b9c2e28fcd000a0d6c23e8dca82131d842e286c90e0606ba062c0d30b8a1d8408a8703073a077408481410b8a1b24b17941301890456084829904b904263b085c50d921c140d740d38002034a083c5f703ae0d5c17340f1a59a03c42bf402d809a3892003c7ff000e0c2401641018cde31f207ec0fd025903ce45d881081df1b1c0a98f6f0ba2173c0a740ed939a49b2052c43f08e1024e06282771269020e04980a50105034698680fe814b0a440c782928127020c080810703be024c126817702f20a62049c0d1012605e400280a50212077c077930701d903be052802703be03bc2d580ec81df0294a5881010212016c0ef801b29da03bc4df8497023e1e6c48340ef8a46116c99a4093814a52c40688083021203bc05494bd120e00142cd85ab258209fc04940ef8532020a076c12f035103460418101021251cc6c340a58282029404183a902b2040408381df114e0e9c447899d0dd203ca052c08307520a440848253000a1a1c04183a902b20294080805b03be006c1288925071e15bc1158b6f01a20e5c07f93730531034685c8fad1671020e05281010212041c02d81df0036009c0978141000a03440ac825311de1a1c4ca80b701061e6c5d2838f04560e645ad82a10342409447340b78d0e009c05b82d721710346068800507650346052812f03be040408380d1039e229c28f80050282009c6d090a901060b5a068c15b02f205ec0028141014a042402d8da101a20b5c0e1912081a305e40bb8005028204bc0808109020e0dfc0c885ab260e490a05fc139067502e61a0834d18bd0296000805b013711dc04bcad700b900fe0e382e680671b4c01180210066301404d8005007e025c2c2858b1fb1025e002838908a60cfc23a93df0fc2355c3ba80970c4a3d3a01fc09b007e001482986d30046008401993d503d611dc2c6858b04b60dcc388409b804252dc3698023004200cc3b4817100b611da01fc021296d00ce31382128043008c36980010042185c3e94021804e004c01081411ced00860a4863d0002009c0108013007e026c0198453067e) (ReplayFast.packedGroup 6 0x26c4b0808b084e0e4c07f40fd8b3a02c6174812881374dcc2ac949300024d141ce8b290136076497e80ff0726058a04dc4550c5a058a02cc05900521c6202cc00100360164002847d0166026c014922925ae25343ef8a0a80b3016400280b301a2026e014801b2452253402a4087813602c41ab84f5010d026e04d8c78816303f4357809b00ba31e423584f5016103f60718143013601740008c7d09fe2d1c1a584ff15c213f40a880fd1909054627b935909fa125427f8c85023a1d942f385e10c8e06b4014801303ba2fdc05090008287026c02e814308d631e2071c11d01c5050e35086ab0163021c0b1409b804e10d404d800100ba06b480c409b81360474058833f01c7000c0c740b1804e10d204dc09b004e000480c8434813715d400080271ac20d2c02e806518fe15d401392450a56026c07c81f08137009c2979244810f13ec1064085804e2b64600407d813613fc5338c91004e01f40a1814e80fb009c034c4fb02fd00ae98690aa80070004001804f1cd5000e09981630c5a013c0ef80031856021c20b4003810a02c4811800302660b2402781df0106009c00d802b00d215ac9448f5280d30ebc131802703c205a431e815b030242d422d849b00d249b485b90ab0a1242ba034c1e10c7a01f489790031e22421c034815c80fb078431e80e32116403478c806900f9038e07185fb08522b6a001c1df010641b437380028163077c099804f02c60b4c3ca862d010f07ac0434085803605440208791016202144aa85ca82a3274458780270266013c527815082c74ccc06f413389fe04cc0f080011dce408c09f84f509f600a409692b114ba053a099c00102c61d9c27f8b3902661bd43254163827e13ec12b8027029e1bfc2c2825709f604fc27a814f004e058c6d8835e82c70004811415389724dca0a8cbb707822eca0a1c4f504de323208fc001203104661fc84090bb64752088c3f9008903e6041960a8007000c176812d061a0bdc7f940ef8052238a06fc46f00b9034e16681f2818b38349e4921a813b036410883a316b902664e0849e812f020c4514091830e0a62046c1bd025902264f08248805303bc044802909f63e3a014c6c700510226363808908ee00a604980288113025c069802982a6175401440698b86080202ac5d5031a00de0c5859b000e08e401b9345002e524c1fd4037806e001c11c958725fe1d8400a85e7245e269c237804b89ea083201bc007006e0cbc11c811f0712171c2ce818b055618d40258761002a48bc914802708a61b8c11080df09f6099a025cc05000d00de00382391bfd001e0c1859d000e00dc102809c806f04840448119030616742cd85d5031653b401b804b25ae0ce4a49821c8097062c2cd8867006f0fec149808d012209aa003c055000e179c00a8089023e060c2e3859d0316098c0258647006e18d4034822921023ef440781430a022d0c35584df152a48e484440378c7a1bcc91480270dc63bf47ef90b72156088401b909e80ab001c00a87610112046408f81830b8e16740c5828d0096191c7fb805524524b5c0508339159e3af493084d116850156a4981512689012e9d689e101f24d12003c11f0bee1d7c04481830b8e16742ea818b00964f5477486e300aa0b940b3813b000d01562fb811901422dec567926109a2037a025c11f0bee1d7c383804b23a61764425404b937217dc062847700aa5084167804a8113060c0448055013204442f380c509fe13dc16785710095044680c80998b3a17ac72e820521023d4ca768228811305dc0448099040a16742cd83fb003e2f1c0b64099813202240bb8293023e060c2e385d50bce0314155875f0d420d2431a8f0925ea13f405092610eee04447a9408982ee0a4c08f81830b8e16740c58bed0342422400c8b390d8213f40b18635247202220d0c5c70b3a00042f594b708ee204427d81a1141905de0d381b10002171c2ce94b702ee4b5c9ac41b1823e0a3404c80652806031204cc5f7013240620d3c1a7000202642f38ae2834f047c14685d50316524c23892ff0439047e14c93f3034e062c08f41a7830616740c596690531060e0d3818303fe19fc840817f88ee05fa0c1c1ff0cfe11dc02a417782ee0eaca5b871882ef4984a7694b70eee033e268814e818b16743af85eb268a4a9c4178019162e0ba2033c20b03b901562ea801503da01542e38623031a08ec2d6930d07560a4c0d883ef00ce060c904894480cf525ca60956680ab005402a8239018a019c102890d049e27642ce81a7013b0b940b64067818a0fe402a8239002a525c03384f70756483c93086ab002a5384a768f53013a18d43bb84d115e9019e11c83f9292e483c03394cb0b5a0a6414881eb297a24dc11b8aa4818b015411d81c080ab005403b801500aa05dc1fc4055802a075cac38055075603946d58ac506120c4ca76812c80ab03946d5830f0fc9005606285d5019e006c00a80550c5206ea067c001004e031404c8761019e4b9c2e381c30c95033e0008027018a175404c801b0bce253451d81310c5e2a0c0e18025001a479c31680ce838700045c885d9145907060138a2c805300a445d80fe8377006c4a683648323548c820852c827b498450540c5818a1b4c0a480990ec2192c315818d0b8e009c0a080990ec2192c00d86290c5600549ea91ff004a28b40678c410d76)))) (q (q (ReplayFast.packedGroup 6 0x1c98180d78ce236d2003c05b0762001c0d7404b89f613fc02540cb8d1e2fec21440c989f609948f684ff027e13d402e814f0196378406440cb820219bc0f28a7881930834a3580e4818f078407f408d811a053a060c1df00b6249a05bd22f254d001e2e28006813f1cac04f40b5836a0412053c765044502860df82c2813f1cdc0504091896e035a016c083018d0086013802d000b016c0b1862d0da6024404180050a9a152c3438001004e008402e837d25e203847948448800b0014010c0210002024c1d480910da6016c0b181950302077c1ad811d133a03240f581a90525001602d81630da60244002855709e207ac0c883ba81230244049c09f06ae024a04fc6d300020d6a048c0010122095400e8dff0106077c0cc815701f2290400280010122016c1ab81eb1dce1bc4b2191fb02c610a41978e6d26c5024604181df02b2066c00e819881132b3c95a849e80cf03645db809f14f100460088184807f524c9a2403d800204fc8f68141027603fc2ea803b012e00f45ff862d008a046c06480c1047e474c77380e709e21aac90782e92b9a05d41688881016d00f601e84fb02c500f60008097007604fc8f6814101fe175409d8083005200f491c821b255a019c01f80a702ca1eec735814f093e0c84039c0150419019e013814104d62e94564801105ae15ca01fc141000204fc8f680ff004e025c01d8029007e09ac5d28ac91cd615ca01fc001027e47b40a080ff0baa020c91c821b255a30ec09d8219004e00ec07d805d029a39ac0a780d9063a00fc9bf8587245d00fea0d92ef079232ba01ec5d5000248e408783f7030a086406480f5174a022201dc13f23da050407f84ff09ee00de1fc804502c50076013801c805f18f4043806706b5007600e802d003a020c986819500522e040c486d303d6053c268802f004a4dfc99984f1077600fc924402f805200cc1d48440805b016c0bf401da61a00f405980270226007410f8263292600a4000817f005a00bc01b8db5145a1bfc18980b4806f00040bf946b28da13b435d8126805f3d0c7f189231fe212bca3584ed024d00b6013801d000205fc0598029146608e401e803b0226087c13191cf08fa524c0168fef1fa23d0c7f88fc50c0601cc27a946a805b00a40fa87a710321b6c7b690d5005a51aca3684d3005d00b60fa87ad0efa43249168e7c803b009c986801d005227dc01b802d022600f4059826308fa00ec0fa87a71032032c0488db5145a561c3678585041601642b0855d093612c42818e87078636249f482071ecd024601b80b304c6007401489f7007a00ec0fa87ad0ff2044c06f80fd01222a0207ec263005227dc01d81f50f5a1fe475f8ec4819700dc0598263003a00f401d94930195038624d82330d75037e7188f7910f23db2065c02913ee07d43d687f901963db4a3686bb0d25032e01489f703ea1eb43fc831321ea4354a3686bb10fd00be86786bb2939007601b802d022600f40598263239e11f4a498fef1fa23d0c30180291fe24c3400e80df1f8900760148ff11fc612bc726802f1fde0144039801d032e52dc118863d019500760148ff1005e0072039cfe31fde16e47f28923048e0bfc3f88fdd0f620724101864d286900de016803700e634e47f84073816600dc3348113007a3d0c8e78fd1005a11f4a4980df00e64c3407040739c9a054c03984b1029d03867f183d10cd239340398fc51fde16e430181e91e86098c7f5864f01c21ef43d181fb0b9a091443982ff1fca0d747f38fdd20860ba4012859d039a18f460340e19fc6393401794c481bf0f1417f8fdc806f00f40168d39006d01ce0398893095e3562048d2731d8a3db201bd493022604a41e288e2805b4c3401e8029012200dc368847d076a4f5477486e30dba14cc0164037812200a4059847d076a0d6c02c92d701c2372c01b8850812300a401e930d022602cc8e794930756024407e80cd022e0cfc1478d2d268a4bfc74e80de81fb11f48e7930d007a00a404884f51b4e124c016c777029d006e00d802c80f7006c03d40d380360b7a063c01b1b6502c600d8e428137006c47e4091a61a00f401484d108fa13c427e84fb1dce12640b1803f02ca058421d852c807f00a4048808309a2122424285df000a056c0c484fb013609540b086ef163e15c41eb803f088a110c013815f145a286204dc01b1692031c2964091805202448e7809b016234041a99232816300a40488487096e11f4058409b8052024425b80b3239e4bfc04d805902e60eac96b839708da0c9c09e409b822600a404891cf25fe524ca3693450da60cfc27d805d01ee39a4069816a812300f42684081896204e203ed003062644c2033c00100f90166014805900ce020423594508103001402c8067002a009c2a7937308fa1514345950318e61aec27a849280cf068c002806701221a2c08481b900ca015407f4067800a1d848e78067010248ba033c1a3000a473c02c8707292611f433f80150002098c3b086f3268a019c468809b0286179c2e380fd004e406412c803d0459050e3b08059000a068c33f8707292600049a291cf00ce234404d839d1652058c000801b0c5a06aa094cd591d0e0c4c039409b873a524c23e800100364cb44b0872124be03fc07e839280cf0e7423e947301fa026c31480670c95026e9b9949300024d141ce847d0036) (q (ReplayFast.packedGroup 6 0x1e0008076800b00a487a40038186085c822400180060004369800680030004009800d000e00cc02e800502c64d8c22681eb162a293a002c007000200cca1189e100ba008c006876710be22dc1a48a8d159235540d9852c8003098c003833f0026003431e8027053200041c48e891d02386c726860100fe44142de86190b2e389c429885703aa1ff43fc83c708364b443f580bd0aa21e3406d814f10fe018473e4001800e000400280d88003001c000801502c613ec36984f500e500563b091ff002a114c0d6802e8003009c003833f001a0a641c481d5078e1f8c3e08169052609047af8001013e217c0788a748003009c003833f071207541e387e30f8205a4000801700362c9c1528b4f10be03dc6e68b568037009c006806d010a300442f80bb054607c41128b34802f00045ae806d18fd001e00b80130006031c000800702c600e40478003018e0fe400b800702c6004c0008b0301c6114c04381e100520054278874f013a053c2b08098800f000c0f08017000216142c6801b09f6001c0a7808d029602d4567401b89fe015459c40178026000400b8bff02c61d9c0018055016d005e00180c68027000c00d80c70042004c21b8001091a00f48e983f90886006c0019315275a217ca11803724d9004e0008021008a114c009808708d600fa009c021008a004c2ea801b000618b40008017254e47f402085e7005a009c4ff402d80022ce200bc021008a004c00d8003005a000400b802705ae27fa00bc01b002a003400b80e31ebd005e010804500261754014801b000618b40068001004e4d144ff80170082166c73281931245010603d8070807f2d04622834703a1006e006801b00421b4c0f5843b086e00cc149926d014a00fc050852c807f006c0068033052600fc39a86d30c92008400080ed0ee20d6a01fc00d003605f43248021087618b40ce8349007e0a4c04a9609028e226201fc033003700841ea805d0082006c002805d005200fc3b0803d00861584066837c8087008402e802d0036293c006803f052602540f584f10ae2044473280a6807f47fc010401b8002008477381eb000618b4006876703c600449b084fb026a13d40c894a92a4653240e784210e4a339c195801a8077004c020805c80430004010800302c600ec02e803f008203fc2ea8e49007a078c0a5404180c24bc201fc02102c6000c02a403b8042058c001861f0002004c32380ff00aa3fda010c0210c3e00ec0d28be1084a0034149800102fa057c1dc8255115e0d6c3b087408077187c0068293005205f41dc881102c500dea10874f021a4b242788b5e805b0034564803b005a098c30f8ee5254249b422180368077000c0168263001a000401e803b012a187c77292a1134a067c2e980ff009a08fc03a8919241d00b6006802d159100ee0068ac8805b00b430f8263254249b421d800d13a200de0b2852c805b00b430f8263254249b43778165087647ac098800100060cfc006826b006e15a4060403784c641841a88066805b0024131948d23d64a8493686ef005a000c0068e1b1e0604c408f840f00263c02016c26324da187c950816508760024006852d1df9000e02780011cd600dc00180d90292013c099802d008600040968027007633045ab8a7503f232ba01dc16f01e100de0a4802d008600dc096806b0112013c09984f1029e12ac257802716021efc62d8cc0806f013c0008e6a805b00a40a4804f03d651fc00080792046009c02b82c9013630ac09981630c5a014c0588429027e05142e583d30096146c067400d8002003402082c9015e0034001c005000500360168093001900b600e800d801a0194013803b005700a47a9400d8c7a00fc24d8037024600b41318027216e003402f808b215e2a5c015400d800201640068049268a03fa02fc03f006e00b4057818f015202ac04d4059807e00dc016862f2a9602e401f803700be009c02c405f8c5e552c5f940598c5e00b402c80ff00be221415a828d15ba42a202fc1b7038a017c07589a2805b0164000802713963f7c4d192c9025a025c317954b23f600b40069089061a04346e84097819202ca016c02d015900de01b930d01fe047c01f80010c92191c0f585d501a63c240c784f1012e40840924037a61a00fc07f84f109f600da01fc001017e025c96480c9261a00fc07f40c98002038c0ef85b701a102fe317954b022a01643438120817302ac01640a58a3614b202ac1e300a9027e5188e4514d9022604480272155022609191ed02a9018e189812c80ab0474008814a8097548c3918cd1039d00460a08007827e13d400384ff03c2031c1fc84fb00520834013801501ad001e27d84ff1bc2016c0f1813f09ea032427d84ff0b1609940258007025e0044031858523da0e240a780d908e207541da83b108a6538402a93df0112042c160841880c74fbc8f6831d00c60a04695802905e635a2031c40900c603745dd401181b216148f6809f01b209942c2858b23da004405286e51bc21c42052c14f260619c438f8e3d0a7e02e2008c58b0812018c05288970bb60dd2003c4fb00b6036406485850b1647b427f84f5000e027c0a791ed0052538406a81ef002205c204fc14f13561eec1cd899b069a00a465d85350a2d001e0138007005223c2003c12f017e04fc27a84fb04ca046402580270192162c8f684ff013e) (ReplayFast.packedGroup 4 0xe601b8687002600d4170814f00721c3c47b84ab290a3a7a009c2630256004a01cc0131102098c0954035810600d4131888127a227aa01ac2632b9204ec0978263006e2b2401181eb058a0a0c01a826a806f13fc009403585520ef2019c2e1095e3a7a009c009002500060008102806300040bc402f80025382016c0011bc100960008c04804700042fb4021800211c200cc8e30002008449a8e771ea63a1c209840f004a3c943699587006653840f5801d178e4b84149801f00320b941308f372559008600088e31ea608f48118106800b00d486a8a7f126a3d4c7f88021043e08f411c8e8b20ae008c2098db5004a001486a803304c604dc05187a70f5643cc3fe8855003a08c42c28f0b018a4382011c21f000a12ec00e8f0a80430004ac38f5280370004ac34017800201a200ac027002700040bf400d804e0004008817e80170004a5b4005800a3a2409f800a800b003485b8fef06120012006c00b005243d40068209002a22041318f3904a90036000800d0026434c7f795610ff61ebc0148a3321ea2324018821f0412415454d8d6e802b020c0238263057647d44f5400d801a434c009d1ed00150036000806b00160f8420989f9004a00a404890f521da128c7f78001005243d418490b72b0e00cc10f82631c95002e7bc80290015))) (q (ReplayFast.packedGroup 3 0xc41b582e5065607f2003c0271ced000e00380e901863d4c001812d045e0c4c03e8f1b0512001c125800b159e2a54332808080171c7c710400380064034031914c801300242c284ff09ea13ec01482431022003c19f814f01b2004c005400f80520044007876309ea13ec00b814e801f1d8c27a84ff09f600249dc881f1176067c1f680f3004201544d193d5001e032c22840178e2210543bb4013804e1542004c1e30011002e0138a73195a09bc65d40098ec6163c2a28a3f09fe13d400892f1029e009c016802f18b900060048017006e004c01a800904c6053c56482e10072239c01984ad11ee002c0bd806f0001) (q (ReplayFast.packedGroup 2 0x3c0008003000a238c003920500a22f1c97087f1003e0b943d880110bf1004e00680270da600aa008c29b1cc900060008fe2801f00047a1400b80023f82003c0011c99000e7e28001801a009c077803b00520034202800d0052000400e81208003001c001800b0002520400d400b80321b4c01780250036) (ReplayFast.packedGroup 1 0x54004805b004e00042b3800a80030ee40098023001a00a410f8121047a08e40138935003a004c0f5802f0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37995 : (runProg 6 (evenMask 217) (s37995,get4 s37995 0) p37995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h72 h76 h82 h88 h90 h96 h100 h102 h108 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,(R Z7227 u82 82),(R u1 Z4 1)⟩,⟨Z940,(R Z4768 u72 72),Z940,Z940⟩,⟨Z1810,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1810,Z1810⟩,⟨(R u49 Z2706 49),Z6632,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,Z7412,(R u1 Z206 1)⟩,⟨Z1091,(R Z4878 u72 72),Z1091,Z1091⟩,⟨Z2108,(R Z5761 u100 100),Z2108,Z2108⟩,⟨Z3008,(R Z6798 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u76 Z486 76),Z4244,Z7579,(R u76 Z486 76)⟩,⟨(R u26 Z1299 26),Z5186,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6056,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3200,(R Z6949 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z707,(R Z4580 u100 100),Z7775,Z707⟩,⟨Z1495,Z5324,Z1495,Z1495⟩,⟨Z2478,Z6304,Z2478,Z2478⟩,⟨Z3372,Z7097,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R Z7248 u82 82),(R u65 Z29 65)⟩,⟨Z971,(R Z4793 u72 72),Z971,Z971⟩,⟨Z1912,Z5484,Z1912,Z1912⟩,⟨Z2806,Z6721,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u38 38),(R Z3998 u72 72),(R Z7494 u88 88),(R Z270 u38 38)⟩,⟨Z1142,(R Z4898 u72 72),Z1142,Z1142⟩,⟨Z2143,(R (R Z5796 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u127 Z3051 127),Z6828,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4306,Z7639,(R u79 Z550 79)⟩,⟨(R Z1363 u31 31),Z5209,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2342,Z6122,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z6991,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z723,(R (R Z4616 u38 38) u102 102),Z723,Z723⟩,⟨(R u32 Z1515 32),(R Z5375 u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2529 113),(R Z6388 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z7124,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R (R Z7288 u82 82) u118 118),(R u65 Z62 65)⟩,⟨Z1023,(R Z4826 u72 72),Z1023,Z1023⟩,⟨Z2013,Z5508,Z2013,Z2013⟩,⟨Z2875,Z6742,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z340 79),(R Z4042 u72 72),(R Z7516 u88 88),(R u79 Z340 79)⟩,⟨(R u32 Z1191 32),Z5089,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2174 108),(R (R Z5812 u38 38) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6870,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4364,Z7669,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2369 u38 38),Z6166,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R Z7037 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4668,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 Z1617 32),Z5397,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2550 49),Z6454,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z7169,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,Z7334,(R u65 Z127 65)⟩,⟨Z1075,(R (R Z4860 u72 72) u100 100),Z1075,Z1075⟩,⟨Z2047,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2047,Z2047⟩,⟨(R u113 Z2955 113),(R Z6763 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4194,(R Z7545 u88 88),(R u1 Z415 1)⟩,⟨Z1280,(R Z5153 u100 100),Z1280,Z1280⟩,⟨(R u108 Z2219 108),(R Z5974 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3152 127),(R Z6905 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4480 u38 38) u102 102),(R Z7716 u118 118),(R u79 Z658 79)⟩,⟨Z1464,Z5292,Z1464,Z1464⟩,⟨(R Z2400 u102 102),(R Z6208 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3292 127),Z7067,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4724,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,(R Z5433 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2678 116),Z6538,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3613,(R (R Z7204 u82 82) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R Z7231 u82 82),(R u1 Z14 1)⟩,⟨Z950,(R Z4777 u72 72),Z950,Z950⟩,⟨(R Z1815 u100 100),(R Z5469 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6660,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z7426,(R u65 Z226 65)⟩,⟨Z1095,(R Z4884 u72 72),Z1095,Z1095⟩,⟨Z2116,(R Z5772 u100 100),Z2116,Z2116⟩,⟨(R Z3015 u90 90),(R (R Z6804 u88 88) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 Z498 76),Z4256,Z7596,(R u76 Z498 76)⟩,⟨(R u26 Z1303 26),Z5195,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2312,Z6080,Z2312,Z2312⟩,⟨Z3215,(R (R Z6957 u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z711,(R (R Z4590 u38 38) u102 102),Z7783,Z711⟩,⟨Z1500,(R (R Z5343 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u108 Z2493 108),Z6346,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R (R Z7255 u82 82) u118 118),(R u65 Z34 65)⟩,⟨Z976,(R Z4797 u72 72),Z976,Z976⟩,⟨(R Z1922 u102 102),Z5491,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2834 127),Z6730,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z281,(R (R (R Z4014 u38 38) u72 72) u102 102),(R Z7501 u88 88),Z281⟩,⟨Z1167,(R Z4902 u72 72),Z1167,Z1167⟩,⟨Z2153,(R (R Z5800 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u127 Z3062 127),Z6832,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,Z7645,(R u79 Z557 79)⟩,⟨Z1370,Z5215,Z1370,Z1370⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6999 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4628,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1534,(R Z5381 u100 100),Z1534,Z1534⟩,⟨(R u113 Z2533 113),Z6402,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7130,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R Z7307 u88 88),(R u65 Z68 65)⟩,⟨Z1048,(R Z4832 u72 72),Z1048,Z1048⟩,⟨Z2024,(R (R Z5617 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u116 Z2902 116),(R Z6748 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,(R Z7522 u88 88),(R u79 Z346 79)⟩,⟨(R u32 Z1197 32),Z5094,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2178 108),(R (R Z5816 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u116 Z3112 116),(R Z6884 u82 82),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4436 u38 38) u102 102),Z7677,(R u108 (R u76 Z611 76) 108)⟩,⟨(R u32 Z1401 32),(R Z5274 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2380,(R (R Z6178 u82 82) u88 88),Z2380,Z2380⟩,⟨Z3264,(R Z7042 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),Z4684,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5401,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2575 113),Z6472,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3564,(R Z7177 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z139,Z3849,Z7352,Z139⟩,⟨Z1079,(R (R Z4866 u72 72) u100 100),Z1079,Z1079⟩,⟨(R Z2054 u38 38),(R (R Z5678 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2965,Z6770,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4208,(R Z7551 u88 88),(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),(R (R Z5159 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R Z6910 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z4500,Z7729,Z671⟩,⟨(R Z1471 u31 31),Z5297,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6220 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u96 96),(R Z7083 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4752 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),Z5437,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2686 116),(R Z6562 u118 118),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3617,(R (R Z7208 u82 82) u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R Z7238 u82 82),(R u65 Z21 65)⟩,⟨Z960,(R Z4783 u72 72),Z960,Z960⟩,⟨Z1825,(R (R Z5473 u38 38) u102 102),Z1825,Z1825⟩,⟨(R Z2750 u118 118),(R Z6696 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,Z7443,(R u65 Z237 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4888 u72 72),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2130,(R Z5786 u100 100),Z2130,Z2130⟩,⟨(R u63 Z3019 63),Z6817,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R Z4276 u100 100),Z7622,Z512⟩,⟨(R u26 Z1307 26),Z5200,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2328,(R Z6102 u82 82),Z2328,Z2328⟩,⟨(R Z3224 u118 118),Z6972,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z715,(R (R Z4598 u38 38) u102 102),Z7814,Z715⟩,⟨(R u32 Z1504 32),Z5349,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2510 49),(R Z6359 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,Z7112,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z7264 u82 82),(R u1 Z38 1)⟩,⟨Z984,(R (R (R Z4804 u38 38) u72 72) u102 102),Z984,Z984⟩,⟨Z1989,Z5498,Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R Z6734 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4022 u72 72),(R Z7505 u88 88),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2163 108),(R (R Z5804 u38 38) u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3092 u44 44) u52 52),Z6842,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4334 u38 38) u102 102),Z7651,(R u76 Z599 76)⟩,⟨Z1381,(R (R Z5238 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨(R u127 Z3251 127),Z7016,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4640,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5385 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6414,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,Z7136,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7313 u88 88),(R u1 Z91 1)⟩,⟨Z1057,(R Z4836 u72 72),Z1057,Z1057⟩,⟨Z2029,(R (R Z5622 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z6752 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z366,Z4170,(R Z7527 u88 88),Z366⟩,⟨Z1201,Z5100,Z1201,Z1201⟩,⟨Z2187,Z5847,Z2187,Z2187⟩,⟨(R u108 Z3116 108),Z6890,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4456,Z7690,(R u15 Z622 15)⟩,⟨(R u32 Z1412 32),(R (R Z5278 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2387,(R Z6188 u82 82),Z2387,Z2387⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7047 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z758,Z4700,Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5411,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6492,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3575,(R (R Z7188 u82 82) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3860,(R Z7399 u88 88),Z164⟩,⟨Z1083,(R (R (R Z4870 u38 38) u72 72) u102 102),Z1083,Z1083⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z5753 u38 38) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u26 Z2984 26),(R Z6779 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4220 u38 38) u102 102),(R (R Z7562 u88 88) u118 118),(R u65 Z447 65)⟩,⟨(R u26 Z1291 26),(R (R Z5163 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6027,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3175,(R Z6932 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z691,(R (R (R Z4556 u38 38) u100 100) u102 102),Z7747,Z691⟩,⟨Z1481,Z5314,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7087 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4758 u72 72) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),Z5442,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2695 116),Z6598,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3632,(R (R Z7214 u82 82) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R Z7242 u82 82),(R u65 Z25 65)⟩,⟨Z966,(R (R Z4789 u72 72) u100 100),Z966,Z966⟩,⟨(R Z1892 u38 38),(R (R Z5478 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6714 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,(R Z3984 u72 72),Z7473,Z247⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4893 u72 72),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2135,(R (R Z5792 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6821,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4290,Z7634,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,Z5204,Z1341,Z1341⟩,⟨Z2338,(R Z6114 u88 88),Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z6980 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z719,(R (R Z4606 u38 38) u102 102),Z719,Z719⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5356,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2525 113),(R Z6372 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,Z7119,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R Z7277 u82 82),(R u1 Z42 1)⟩,⟨(R u116 Z1005 116),(R Z4809 u72 72),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2006,Z5504,Z2006,Z2006⟩,⟨(R u127 Z2852 127),Z6738,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,(R Z4034 u72 72),(R Z7511 u88 88),Z300⟩,⟨Z1181,Z5083,Z1181,Z1181⟩,⟨Z2167,(R (R Z5808 u38 38) u102 102),Z2167,Z2167⟩,⟨(R (R Z3096 u44 44) u52 52),Z6862,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z603 76),Z4353,Z7659,(R u76 Z603 76)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨Z2360,Z6154,Z2360,Z2360⟩,⟨(R u127 Z3255 127),Z7026,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4658,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5389 u38 38) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6442 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,Z7151,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,Z7320,(R u65 Z116 65)⟩,⟨Z1070,(R Z4843 u72 72),Z1070,Z1070⟩,⟨Z2037,Z5636,Z2037,Z2037⟩,⟨(R u113 Z2946 113),(R Z6756 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z377,Z4184,(R Z7533 u88 88),Z377⟩,⟨(R u26 Z1236 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2212 u44 44),Z5883,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6899 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4466,Z7698,(R u79 Z647 79)⟩,⟨(R u76 Z1440 76),(R (R Z5282 u38 38) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2396 u102 102),(R Z6198 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3272 63),(R Z7054 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4714,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5415,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6518,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,(R (R Z7200 u82 82) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3866,(R Z7404 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z1087,(R (R (R Z4874 u38 38) u72 72) u102 102),Z1087,Z1087⟩,⟨Z2083,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2083,Z2083⟩,⟨Z2997,(R Z6794 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z455,Z4236,Z7569,Z455⟩,⟨(R u26 Z1295 26),Z5174,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2280 108),(R Z6034 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3194,(R Z6944 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z703,(R Z4572 u100 100),Z7755,Z703⟩,⟨Z1491,Z5319,Z1491,Z1491⟩,⟨Z2469,Z6290,Z2469,Z2469⟩,⟨Z3326,(R (R Z7093 u88 88) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z922,(R Z4764 u72 72),Z922,Z922⟩,⟨Z1785,Z5448,Z1785,Z1785⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6616,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3639,(R Z7218 u82 82),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R Z7228 u82 82),(R u1 Z8 1)⟩,⟨Z941,(R Z4769 u72 72),Z941,Z941⟩,⟨(R Z1812 u100 100),(R Z5465 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),Z6640,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,Z7422,(R u1 Z213 1)⟩,⟨Z1092,(R Z4879 u72 72),Z1092,Z1092⟩,⟨Z2109,(R Z5768 u100 100),Z2109,Z2109⟩,⟨Z3012,(R Z6799 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z489 76),Z4248,Z7581,(R u76 Z489 76)⟩,⟨(R u26 Z1300 26),Z5189,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2295,Z6062,Z2295,Z2295⟩,⟨Z3209,(R Z6950 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z708,(R Z4582 u100 100),Z7776,Z708⟩,⟨Z1496,Z5325,Z1496,Z1496⟩,⟨(R Z2479 u44 44),Z6310,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3375,Z7098,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7250 u82 82),(R u65 Z30 65)⟩,⟨Z972,(R Z4794 u72 72),Z972,Z972⟩,⟨(R Z1918 u102 102),Z5486,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6725,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4000 u72 72),(R Z7497 u88 88),(R Z271 u38 38)⟩,⟨(R Z1150 u31 31),(R Z4899 u72 72),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2144,(R (R Z5797 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u127 Z3056 127),Z6829,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4308,(R Z7641 u118 118),(R u79 Z551 79)⟩,⟨(R Z1364 u31 31),Z5210,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2343,Z6124,Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z6992,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4618 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1516 32),(R Z5378 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2530 113),(R (R Z6394 u88 88) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7126 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R Z7289 u82 82),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z4828 u72 72) u100 100),Z1025,Z1025⟩,⟨Z2016,(R (R Z5589 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2883,Z6744,Z2883,Z2883⟩⟩,⟨⟨(R u79 Z341 79),(R Z4044 u72 72),(R Z7518 u88 88),(R u79 Z341 79)⟩,⟨Z1192,Z5090,Z1192,Z1192⟩,⟨(R u108 Z2175 108),(R (R Z5813 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u116 Z3106 116),Z6873,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z608 76),Z4368,(R Z7671 u118 118),(R u76 Z608 76)⟩,⟨(R u26 Z1396 26),(R Z5270 u100 100),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2375,Z6168,Z2375,Z2375⟩,⟨(R u127 Z3260 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4672,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1623 32),Z5398,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u49 Z2551 49),Z6456,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,(R Z7172 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,Z7336,(R u65 Z128 65)⟩,⟨Z1076,(R (R Z4861 u72 72) u100 100),Z1076,Z1076⟩,⟨Z2048,(R (R Z5673 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u113 Z2956 113),(R Z6765 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4196,(R Z7546 u88 88),(R u1 Z424 1)⟩,⟨(R Z1282 u90 90),(R Z5156 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2223 108),Z5978,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),(R Z6906 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4482,Z7717,(R u79 Z659 79)⟩,⟨Z1465,Z5294,Z1465,Z1465⟩,⟨Z2401,(R Z6210 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3293 127),Z7071,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4728,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1726,(R (R Z5434 u38 38) u102 102),Z1726,Z1726⟩,⟨(R u116 Z2680 116),Z6546,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3614,(R (R Z7205 u82 82) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7234 u82 82),(R u1 Z18 1)⟩,⟨Z951,(R Z4780 u72 72),Z951,Z951⟩,⟨Z1817,(R Z5470 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6668 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R Z7432 u118 118),(R u65 Z227 65)⟩,⟨Z1096,(R Z4885 u72 72),Z1096,Z1096⟩,⟨Z2121,(R Z5773 u100 100),Z2121,Z2121⟩,⟨(R Z3016 u90 90),(R Z6805 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u76 Z500 76),Z4262,Z7604,(R u76 Z500 76)⟩,⟨(R u26 Z1304 26),Z5196,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2318,Z6088,Z2318,Z2318⟩,⟨Z3216,(R Z6958 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z712,(R (R Z4592 u38 38) u102 102),Z7786,Z712⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5344,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u108 Z2497 108),(R Z6350 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3395,Z7107,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7256 u82 82),Z35⟩,⟨Z978,(R Z4798 u72 72),Z978,Z978⟩,⟨Z1923,Z5495,Z1923,Z1923⟩,⟨(R u127 Z2837 127),(R Z6731 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z290,(R (R (R Z4016 u38 38) u72 72) u102 102),(R Z7502 u88 88),Z290⟩,⟨Z1168,(R Z4903 u72 72),Z1168,Z1168⟩,⟨Z2154,(R (R Z5801 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3063 127),Z6835,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4324,Z7646,(R u76 Z593 76)⟩,⟨Z1371,Z5219,Z1371,Z1371⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7000,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4634,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1535,(R (R Z5382 u38 38) u102 102),Z1535,Z1535⟩,⟨(R u113 Z2534 113),Z6404,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7308 u88 88),(R u65 Z70 65)⟩,⟨Z1051,(R Z4833 u72 72),Z1051,Z1051⟩,⟨Z2025,(R (R Z5618 u38 38) u102 102),Z2025,Z2025⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6749 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4154 u38 38) u102 102),(R Z7523 u88 88),(R Z349 u72 72)⟩,⟨Z1198,Z5096,Z1198,Z1198⟩,⟨Z2180,Z5820,Z2180,Z2180⟩,⟨(R u108 Z3113 108),(R Z6887 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u76 Z612 76),Z4446,Z7684,(R u76 Z612 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5275 u100 100),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2381,(R Z6182 u82 82),Z2381,Z2381⟩,⟨(R u63 Z3265 63),(R Z7043 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4692,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5402,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2594,Z6480,Z2594,Z2594⟩,⟨Z3566,(R Z7178 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7356,Z141⟩,⟨Z1080,(R (R Z4867 u72 72) u100 100),Z1080,Z1080⟩,⟨Z2064,(R (R Z5679 u38 38) u102 102),Z2064,Z2064⟩,⟨Z2977,Z6772,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4214 u100 100),(R Z7553 u88 88),(R u65 Z440 65)⟩,⟨Z1287,(R (R Z5160 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z6913 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4502,(R Z7732 u118 118),Z688⟩,⟨Z1478,Z5308,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6226 u82 82) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7084 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5439,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2688 116),Z6566,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3618,(R (R Z7209 u82 82) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7239 u82 82),(R u65 Z22 65)⟩,⟨Z961,(R Z4784 u72 72),Z961,Z961⟩,⟨Z1831,(R (R Z5474 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2768,Z6700,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3886,Z7446,(R u65 Z238 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z4890 u72 72),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2131,(R Z5788 u100 100),Z2131,Z2131⟩,⟨(R u63 Z3023 63),Z6818,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4278 u38 38) u102 102),Z7629,(R u15 Z525 15)⟩,⟨(R u26 Z1308 26),Z5201,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2329,(R Z6104 u82 82),Z2329,Z2329⟩,⟨(R Z3225 u118 118),Z6973,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z716,(R (R Z4600 u38 38) u102 102),Z7829,Z716⟩,⟨(R u26 Z1506 26),Z5350,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2515 49),(R Z6362 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7114,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R (R Z7270 u82 82) u118 118),(R u1 Z39 1)⟩,⟨Z987,(R Z4805 u72 72),Z987,Z987⟩,⟨Z2001,Z5499,Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6735,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4024 u72 72),(R Z7506 u88 88),(R (R Z297 u72 72) u102 102)⟩,⟨(R Z1177 u88 88),Z5066,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2164 108),(R (R Z5805 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3093 u52 52),Z6844,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4336 u38 38) u102 102),Z7653,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1382,Z5240,Z1382,Z1382⟩,⟨Z2354,Z6144,Z2354,Z2354⟩,⟨(R u127 Z3252 127),Z7018,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4648,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5386 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6420,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z7138,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R Z7316 u88 88),(R u1 Z92 1)⟩,⟨Z1058,(R Z4837 u72 72),Z1058,Z1058⟩,⟨Z2030,(R (R Z5623 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u49 Z2932 49),(R Z6753 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z369,Z4172,(R (R Z7529 u88 88) u118 118),Z369⟩,⟨(R u32 Z1202 32),Z5101,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6891,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u15 Z634 15),Z4458,Z7693,(R u15 Z634 15)⟩,⟨(R u76 Z1428 76),(R (R Z5279 u38 38) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2390,(R Z6190 u82 82),Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R Z7049 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4708,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6494,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3578,(R Z7190 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3861,(R Z7400 u88 88),(R Z165 u12 12)⟩,⟨Z1084,(R (R (R Z4871 u38 38) u72 72) u102 102),Z1084,Z1084⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R (R Z5754 u38 38) u100 100) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2986,Z6786,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4224,(R Z7563 u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1292 26),(R (R Z5164 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2274 108),Z6028,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,Z6934,Z3177,Z3177⟩⟩,⟨⟨Z694,(R Z4560 u100 100),Z7748,Z694⟩,⟨Z1482,Z5315,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7088 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1763 u102 102),(R Z5444 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6600,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3633,(R Z7215 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R Z7244 u82 82),(R u65 Z26 65)⟩,⟨Z967,(R (R (R Z4790 u38 38) u72 72) u102 102),Z967,Z967⟩,⟨(R Z1894 u38 38),(R (R Z5479 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6717 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z250,(R Z3986 u72 72),(R Z7489 u88 88),Z250⟩,⟨Z1129,(R Z4894 u72 72),Z1129,Z1129⟩,⟨Z2136,(R (R Z5793 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6822,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4294,Z7635,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,Z5205,Z1343,Z1343⟩,⟨Z2339,(R Z6116 u88 88),Z2339,Z2339⟩,⟨(R Z3229 u118 118),Z6981,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z720,(R (R Z4608 u38 38) u102 102),Z720,Z720⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5358,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2526 113),(R Z6374 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z7120,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7279 u82 82),(R u1 Z43 1)⟩,⟨(R u116 Z1006 116),(R Z4810 u72 72),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2007,Z5505,Z2007,Z2007⟩,⟨Z2855,Z6739,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),(R Z4036 u72 72),(R Z7512 u88 88),(R u15 Z308 15)⟩,⟨(R u32 Z1184 32),Z5084,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2168,(R (R Z5809 u38 38) u102 102),Z2168,Z2168⟩,⟨(R (R Z3097 u44 44) u52 52),Z6865,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4355,Z7660,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1392,(R Z5248 u100 100),Z1392,Z1392⟩,⟨Z2361,Z6156,Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R Z7032 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4660,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5393,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6446,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,Z7157,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,Z7321,(R u65 Z117 65)⟩,⟨Z1071,(R Z4845 u72 72),Z1071,Z1071⟩,⟨Z2038,Z5640,Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R Z6757 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z378,Z4186,(R (R Z7537 u88 88) u118 118),Z378⟩,⟨Z1273,Z5135,Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z5958,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3139 63),Z6900,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4468,Z7701,(R u79 Z648 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5283 u38 38) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2397,(R Z6200 u82 82),Z2397,Z2397⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7057,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4716,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6526 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7201 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z194,Z3868,(R Z7407 u88 88),Z194⟩,⟨Z1088,(R (R (R Z4875 u38 38) u72 72) u102 102),Z1088,Z1088⟩,⟨Z2084,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2084,Z2084⟩,⟨Z3002,(R Z6795 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z459,Z4238,Z7571,Z459⟩,⟨(R u26 Z1296 26),Z5177,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6046 u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3195,(R Z6946 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z704,(R Z4574 u100 100),Z7758,Z704⟩,⟨Z1492,Z5320,Z1492,Z1492⟩,⟨(R Z2475 u44 44),(R Z6294 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3352,(R Z7094 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z924,(R Z4765 u72 72),Z924,Z924⟩,⟨Z1788,Z5450,Z1788,Z1788⟩,⟨Z2700,(R Z6624 u118 118),Z2700,Z2700⟩,⟨Z3641,(R Z7220 u82 82),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R Z7229 u82 82),(R u1 Z9 1)⟩,⟨Z948,(R (R Z4774 u72 72) u100 100),Z948,Z948⟩,⟨(R Z1813 u100 100),(R Z5466 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6648 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7423,(R u65 Z221 65)⟩,⟨Z1093,(R Z4881 u72 72),Z1093,Z1093⟩,⟨Z2110,(R Z5770 u100 100),Z2110,Z2110⟩,⟨(R Z3013 u90 90),(R Z6800 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z492,Z4250,(R Z7586 u118 118),Z492⟩,⟨(R u26 Z1301 26),Z5192,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2300,Z6066,Z2300,Z2300⟩,⟨Z3210,(R Z6952 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z709,(R Z4584 u100 100),(R Z7780 u118 118),Z709⟩,⟨Z1497,Z5326,Z1497,Z1497⟩,⟨(R u108 Z2491 108),Z6320,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3378,Z7100,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7251 u82 82),(R u65 Z31 65)⟩,⟨Z973,(R Z4795 u72 72),Z973,Z973⟩,⟨(R Z1919 u102 102),Z5487,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6727,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4002 u72 72),(R (R Z7499 u88 88) u118 118),(R Z272 u38 38)⟩,⟨(R Z1153 u31 31),(R Z4900 u72 72),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2145,(R (R Z5798 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u127 Z3057 127),Z6830,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4310,Z7642,(R u79 Z555 79)⟩,⟨(R Z1366 u31 31),(R Z5212 u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2344,Z6126,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6994,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4620 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1517 26),(R Z5379 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2531 113),(R Z6398 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7127,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R (R Z7292 u82 82) u118 118),(R u65 Z65 65)⟩,⟨Z1045,(R (R (R Z4829 u38 38) u72 72) u102 102),Z1045,Z1045⟩,⟨Z2019,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2019,Z2019⟩,⟨(R Z2884 u52 52),(R Z6746 u118 118),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4126,(R (R Z7520 u88 88) u118 118),(R u79 Z343 79)⟩,⟨(R u32 Z1193 32),(R Z5092 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2176 108),(R (R Z5814 u38 38) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u116 Z3108 116),Z6880,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4430 u100 100),Z7672,(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1398 26),(R Z5271 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2377,(R Z6170 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z7040 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4680,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1624 32),Z5399,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6458,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3547,(R (R Z7174 u82 82) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3845,Z7342,(R u65 Z129 65)⟩,⟨Z1077,(R (R Z4864 u72 72) u100 100),Z1077,Z1077⟩,⟨Z2049,(R (R Z5676 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u113 Z2958 113),Z6767,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4202,(R Z7548 u88 88),(R u1 Z426 1)⟩,⟨(R Z1283 u90 90),(R (R Z5157 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2224 108),Z5982,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),(R Z6907 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4486,Z7719,(R u79 Z660 79)⟩,⟨(R Z1468 u31 31),Z5295,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),Z7081,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4732,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1735 u38 38),Z5435,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2682 116),Z6548,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3615,(R (R Z7206 u82 82) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R (R Z7236 u82 82) u118 118),(R u65 Z19 65)⟩,⟨Z952,(R Z4781 u72 72),Z952,Z952⟩,⟨Z1819,(R Z5471 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2744 113),Z6670,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z7433,(R u65 Z232 65)⟩,⟨Z1110,(R Z4886 u72 72),Z1110,Z1110⟩,⟨Z2125,(R Z5776 u100 100),Z2125,Z2125⟩,⟨(R Z3017 u90 90),Z6806,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z503,Z4266,Z7611,Z503⟩,⟨(R u26 Z1305 26),(R Z5198 u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2326,Z6098,Z2326,Z2326⟩,⟨Z3219,Z6970,Z3219,Z3219⟩⟩,⟨⟨Z713,(R (R Z4594 u38 38) u102 102),Z7793,Z713⟩,⟨(R u32 Z1502 32),Z5345,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u108 Z2498 108),(R Z6354 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3397,Z7108,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7258 u82 82),(R u1 Z36 1)⟩,⟨Z981,(R Z4800 u72 72),Z981,Z981⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z6732,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4018 u72 72),(R Z7503 u88 88),(R Z294 u72 72)⟩,⟨Z1171,Z5057,Z1171,Z1171⟩,⟨Z2155,(R (R Z5802 u38 38) u102 102),Z2155,Z2155⟩,⟨Z3068,(R Z6837 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z594 76),(R Z4330 u100 100),Z7648,(R u76 Z594 76)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨Z2349,Z6136,Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z7007 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4636,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1536,(R (R Z5383 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6406,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z7133,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3769,(R Z7309 u88 88),(R Z87 u82 82)⟩,⟨Z1052,(R Z4834 u72 72),Z1052,Z1052⟩,⟨Z2027,(R (R Z5619 u38 38) u102 102),Z2027,Z2027⟩,⟨Z2912,(R (R Z6750 u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z359,(R (R Z4156 u38 38) u102 102),(R Z7524 u88 88),Z359⟩,⟨(R u32 Z1199 32),Z5098,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2181,Z5843,Z2181,Z2181⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6888,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z618,Z4450,(R Z7687 u118 118),Z618⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5276 u100 100),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2384,(R Z6184 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3266 63),(R Z7044 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4694,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5405,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2610 49),(R Z6488 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7181 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z7361,Z160⟩,⟨Z1081,(R (R (R Z4868 u38 38) u72 72) u102 102),Z1081,Z1081⟩,⟨(R (R Z2077 u100 100) u102 102),Z5693,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u26 Z2978 26),Z6775,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4216 u100 100),(R (R Z7555 u88 88) u118 118),(R u65 Z441 65)⟩,⟨(R u26 Z1289 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 Z2269 108),Z6016,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3165 127),(R (R Z6915 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4512,Z7735,Z689⟩,⟨Z1479,Z5309,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7085 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4755 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5440,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2691 116),Z6568,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3619,(R (R Z7211 u82 82) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7240 u82 82),(R u65 Z23 65)⟩,⟨Z964,(R Z4786 u72 72),Z964,Z964⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5475 u38 38) u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2774 u38 38),(R Z6710 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3980 u72 72),Z7454,(R u65 Z239 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4891 u72 72),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2133,(R (R Z5789 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6819,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4286,(R Z7632 u118 118),(R u15 Z530 15)⟩,⟨(R u26 Z1311 26),Z5202,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨Z3226,Z6975,Z3226,Z3226⟩⟩,⟨⟨Z717,(R (R Z4602 u38 38) u102 102),(R Z7832 u118 118),Z717⟩,⟨(R u26 Z1507 26),Z5351,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2518 49),(R Z6366 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7117,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7271 u82 82),(R u1 Z40 1)⟩,⟨(R Z995 u52 52),(R Z4806 u72 72),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2002,Z5500,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6736,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4028 u72 72),(R Z7508 u88 88),(R Z298 u102 102)⟩,⟨(R Z1179 u88 88),Z5076,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2165 108),(R (R Z5806 u38 38) u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3094 u44 44),Z6847,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4340,Z7654,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1388,Z5241,Z1388,Z1388⟩,⟨Z2355,Z6146,Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z7020 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4652,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5387 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6434,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,Z7144,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R (R Z7318 u88 88) u118 118),(R u1 Z104 1)⟩,⟨Z1063,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1063,Z1063⟩,⟨Z2035,(R (R Z5624 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u113 Z2940 113),(R Z6754 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z372,Z4174,(R Z7530 u88 88),Z372⟩,⟨Z1205,(R (R Z5118 u38 38) u102 102),Z1205,Z1205⟩,⟨Z2205,Z5851,Z2205,Z2205⟩,⟨Z3124,Z6895,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),Z4460,(R Z7695 u118 118),(R u79 Z645 79)⟩,⟨Z1429,(R (R Z5280 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2393,(R Z6192 u82 82),Z2393,Z2393⟩,⟨(R u63 Z3270 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4710,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5413,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6504,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3579,(R Z7191 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3863,(R Z7401 u88 88),(R u76 Z175 76)⟩,⟨Z1085,(R (R (R Z4872 u38 38) u72 72) u102 102),Z1085,Z1085⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R (R Z5755 u38 38) u100 100) u102 102),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2992,Z6792,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z4228,(R (R Z7566 u88 88) u118 118),(R u65 Z450 65)⟩,⟨(R u26 Z1293 26),Z5171,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6030,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3186,Z6935,Z3186,Z3186⟩⟩,⟨⟨Z695,(R Z4564 u100 100),(R Z7752 u118 118),Z695⟩,⟨Z1483,(R Z5317 u100 100),Z1483,Z1483⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3324,(R Z7089 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z887,(R Z4760 u72 72),Z887,Z887⟩,⟨Z1765,(R (R Z5445 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6604,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3635,(R Z7216 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R (R Z7246 u82 82) u118 118),(R u65 Z27 65)⟩,⟨Z969,(R Z4791 u72 72),Z969,Z969⟩,⟨(R Z1896 u38 38),(R (R Z5480 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2778 u38 38),Z6719,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z258,(R Z3988 u72 72),(R Z7490 u88 88),Z258⟩,⟨Z1130,(R Z4895 u72 72),Z1130,Z1130⟩,⟨Z2141,(R (R Z5794 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u127 Z3049 127),Z6823,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4298,Z7636,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1355,Z5206,Z1355,Z1355⟩,⟨Z2340,Z6118,Z2340,Z2340⟩,⟨(R u63 Z3232 63),Z6985,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,(R (R Z4610 u38 38) u102 102),Z721,Z721⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5359,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2527 113),(R Z6380 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z7121,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R (R Z7281 u82 82) u118 118),(R u1 Z44 1)⟩,⟨(R u116 Z1016 116),(R Z4811 u72 72),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2009,Z5506,Z2009,Z2009⟩,⟨Z2859,Z6740,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),(R Z4038 u72 72),(R Z7514 u88 88),(R u15 Z309 15)⟩,⟨(R u32 Z1187 32),Z5086,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2169,(R (R Z5810 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u116 Z3099 116),(R Z6867 u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u76 Z605 76),Z4356,Z7666,(R u76 Z605 76)⟩,⟨Z1393,(R (R Z5249 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2364,(R Z6162 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z7033,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4662,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5394,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6448,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,Z7159,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,Z7331,(R u65 Z118 65)⟩,⟨Z1072,(R Z4847 u72 72),Z1072,Z1072⟩,⟨Z2039,Z5648,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6760 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4188,(R Z7538 u88 88),Z406⟩,⟨Z1274,Z5137,Z1274,Z1274⟩,⟨(R u108 Z2217 108),Z5960,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),(R Z6902 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4476 u100 100),(R Z7703 u118 118),(R u79 Z656 79)⟩,⟨Z1447,(R (R Z5284 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2398 u102 102),(R Z6202 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7058,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4720,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5417,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6532,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R (R Z7202 u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3873,(R (R Z7409 u88 88) u118 118),(R u1 Z200 1)⟩,⟨Z1089,(R Z4876 u72 72),Z1089,Z1089⟩,⟨Z2104,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2104,Z2104⟩,⟨Z3003,(R Z6796 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u26 Z478 26),Z4240,Z7577,(R u26 Z478 26)⟩,⟨(R u26 Z1297 26),Z5182,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6050,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3196,(R Z6947 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z705,(R Z4576 u100 100),Z7765,Z705⟩,⟨Z1493,Z5321,Z1493,Z1493⟩,⟨(R Z2476 u44 44),Z6298,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3357,Z7095,Z3357,Z3357⟩⟩,⟨⟨Z927,(R Z4766 u72 72),Z927,Z927⟩,⟨Z1808,Z5451,Z1808,Z1808⟩,⟨(R u49 Z2701 49),Z6626,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3642,(R (R Z7225 u82 82) u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R Z7230 u82 82),(R u1 Z12 1)⟩,⟨Z949,(R (R (R Z4775 u38 38) u72 72) u102 102),Z949,Z949⟩,⟨(R Z1814 u100 100),(R Z5467 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),Z6651,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,Z7424,(R u65 Z225 65)⟩,⟨Z1094,(R Z4882 u72 72),Z1094,Z1094⟩,⟨Z2115,(R Z5771 u100 100),Z2115,Z2115⟩,⟨(R Z3014 u90 90),(R Z6802 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z496 76),Z4254,Z7587,(R u76 Z496 76)⟩,⟨(R u26 Z1302 26),Z5193,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2301,Z6076,Z2301,Z2301⟩,⟨Z3213,(R Z6955 u88 88),Z3213,Z3213⟩⟩,⟨⟨Z710,(R Z4588 u100 100),Z7781,Z710⟩,⟨Z1499,(R Z5342 u100 100),Z1499,Z1499⟩,⟨(R u108 Z2492 108),Z6336,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3380,Z7101,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7253 u82 82),(R u65 Z32 65)⟩,⟨Z975,(R Z4796 u72 72),Z975,Z975⟩,⟨(R Z1920 u102 102),Z5490,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2826 63),(R Z6729 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4012 u72 72) u100 100),(R Z7500 u88 88),(R Z273 u38 38)⟩,⟨(R Z1154 u31 31),(R Z4901 u72 72),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2146,(R (R Z5799 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u127 Z3061 127),Z6831,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4320,Z7643,(R u79 Z556 79)⟩,⟨Z1369,(R (R Z5213 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2345,Z6128,Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z6995,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4624,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),(R Z5380 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2532 113),(R Z6400 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7293 u88 88),(R u65 Z66 65)⟩,⟨Z1046,(R Z4830 u72 72),Z1046,Z1046⟩,⟨Z2022,(R Z5615 u100 100),Z2022,Z2022⟩,⟨(R u116 Z2891 116),Z6747,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z344 79),Z4128,(R Z7521 u88 88),(R u79 Z344 79)⟩,⟨(R u32 Z1196 32),(R (R Z5093 u38 38) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 Z2177 108),(R (R Z5815 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z6883 u118 118),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4434 u38 38) u102 102),Z7674,(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1399 32),(R Z5273 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2378,(R Z6174 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z7041 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4682,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5400,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6464,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3550,(R Z7176 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R Z7351 u118 118),(R u65 Z130 65)⟩,⟨Z1078,(R (R Z4865 u72 72) u100 100),Z1078,Z1078⟩,⟨Z2050,(R (R Z5677 u38 38) u102 102),Z2050,Z2050⟩,⟨Z2961,Z6769,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4204,(R (R Z7550 u88 88) u118 118),(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),(R (R Z5158 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2231,Z5984,Z2231,Z2231⟩,⟨(R u127 Z3162 127),(R Z6908 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,Z4498,Z7722,Z669⟩,⟨(R Z1470 u31 31),Z5296,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6218 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7082 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1736,Z5436,Z1736,Z1736⟩,⟨(R u116 Z2684 116),Z6556,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3616,(R (R Z7207 u82 82) u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7237 u82 82),(R u65 Z20 65)⟩,⟨Z953,(R Z4782 u72 72),Z953,Z953⟩,⟨Z1822,(R Z5472 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6672,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7442 u118 118),(R u65 Z233 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4887 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2128,(R Z5785 u100 100),Z2128,Z2128⟩,⟨Z3018,Z6807,Z3018,Z3018⟩⟩,⟨⟨(R Z510 u90 90),(R Z4274 u100 100),Z7617,(R Z510 u90 90)⟩,⟨(R u26 Z1306 26),(R (R Z5199 u38 38) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2327,Z6100,Z2327,Z2327⟩,⟨Z3222,Z6971,Z3222,Z3222⟩⟩,⟨⟨Z714,(R (R Z4596 u38 38) u102 102),Z7802,Z714⟩,⟨(R u32 Z1503 32),Z5348,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2504,(R Z6356 u88 88),Z2504,Z2504⟩,⟨Z3399,Z7111,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R (R Z7263 u82 82) u118 118),(R u1 Z37 1)⟩,⟨Z982,(R (R Z4803 u72 72) u100 100),Z982,Z982⟩,⟨Z1978,Z5497,Z1978,Z1978⟩,⟨(R u127 Z2841 127),Z6733,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4020 u72 72),(R Z7504 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨Z1174,(R Z5063 u100 100),Z1174,Z1174⟩,⟨Z2156,(R (R Z5803 u38 38) u102 102),Z2156,Z2156⟩,⟨Z3071,Z6838,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4332 u100 100),(R Z7650 u118 118),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1376,(R Z5237 u100 100),Z1376,Z1376⟩,⟨Z2351,Z6138,Z2351,Z2351⟩,⟨(R u127 Z3250 127),Z7008,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4638,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1546,(R (R Z5384 u38 38) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2536 113),Z6410,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R Z7135 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7310 u88 88),Z88⟩,⟨Z1053,(R Z4835 u72 72),Z1053,Z1053⟩,⟨Z2028,(R (R Z5621 u38 38) u102 102),Z2028,Z2028⟩,⟨(R u49 Z2920 49),(R Z6751 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z365,Z4162,(R Z7525 u88 88),Z365⟩,⟨(R u32 Z1200 32),Z5099,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2182,Z5846,Z2182,Z2182⟩,⟨(R u116 Z3115 116),Z6889,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4454,Z7688,(R u15 Z621 15)⟩,⟨(R u26 Z1409 26),(R (R Z5277 u38 38) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2386,(R Z6186 u82 82),Z2386,Z2386⟩,⟨(R u63 Z3267 63),(R Z7046 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5408,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6490,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3574,(R Z7184 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3859,Z7387,(R Z162 u12 12)⟩,⟨Z1082,(R (R (R Z4869 u38 38) u72 72) u102 102),Z1082,Z1082⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5699,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u26 Z2981 26),Z6778,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4218 u38 38) u102 102),(R Z7556 u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1290 26),(R (R Z5162 u38 38) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2271 108),Z6026,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3166 127),(R Z6916 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R (R (R Z4554 u38 38) u100 100) u102 102),Z7740,Z690⟩,⟨Z1480,Z5312,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7086 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5441,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6588,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3620,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R Z7241 u82 82),(R u65 Z24 65)⟩,⟨Z965,(R Z4787 u72 72),Z965,Z965⟩,⟨Z1871,(R (R Z5477 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2775,Z6713,Z2775,Z2775⟩⟩,⟨⟨Z244,(R Z3982 u72 72),(R Z7472 u118 118),Z244⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4892 u72 72),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2134,(R (R Z5791 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u63 Z3025 63),Z6820,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4288,Z7633,(R u15 Z531 15)⟩,⟨(R u26 Z1314 26),Z5203,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2331,Z6110,Z2331,Z2331⟩,⟨(R Z3227 u118 118),Z6978,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z718,(R (R Z4604 u38 38) u102 102),Z7839,Z718⟩,⟨Z1510,(R (R Z5354 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R Z6370 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7118,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z7276 u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z1004,(R Z4807 u72 72),Z1004,Z1004⟩,⟨Z2004,Z5503,Z2004,Z2004⟩,⟨(R u127 Z2850 127),Z6737,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4032 u72 72),(R (R Z7510 u88 88) u118 118),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5079 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2166 108),(R (R Z5807 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3095 u44 44) u52 52),Z6855,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u76 Z602 76),Z4344,(R Z7658 u118 118),(R u76 Z602 76)⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2358,Z6148,Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7021,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4654,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1550 u96 96),(R (R Z5388 u38 38) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2541,Z6436,Z2541,Z2541⟩,⟨Z3510,(R Z7150 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R Z7319 u88 88),(R u65 Z115 65)⟩,⟨Z1064,(R Z4841 u72 72),Z1064,Z1064⟩,⟨Z2036,Z5635,Z2036,Z2036⟩,⟨(R u113 Z2943 113),(R Z6755 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z375,Z4176,(R Z7532 u88 88),Z375⟩,⟨Z1235,Z5120,Z1235,Z1235⟩,⟨(R Z2210 u44 44),Z5865,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),Z6897,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4462,Z7696,(R u79 Z646 79)⟩,⟨(R u76 Z1430 76),(R (R Z5281 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2395 u102 102),(R Z6194 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7052 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4712,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5414,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6512,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7195 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3864,(R Z7402 u88 88),(R u76 Z181 76)⟩,⟨Z1086,(R (R (R Z4873 u38 38) u72 72) u102 102),Z1086,Z1086⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z5756 u38 38) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2994,(R Z6793 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),Z4232,Z7567,(R u65 Z452 65)⟩,⟨(R u26 Z1294 26),Z5173,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6032,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3192,Z6939,Z3192,Z3192⟩⟩,⟨⟨Z702,(R Z4568 u100 100),Z7753,Z702⟩,⟨Z1490,(R (R Z5318 u38 38) u102 102),Z1490,Z1490⟩,⟨Z2468,Z6280,Z2468,Z2468⟩,⟨Z3325,(R Z7091 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z917,(R Z4762 u72 72),Z917,Z917⟩,⟨Z1770,Z5446,Z1770,Z1770⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6608,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3637,(R Z7217 u82 82),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,(R Z7247 u82 82),(R u65 Z28 65)⟩,⟨Z970,(R Z4792 u72 72),Z970,Z970⟩,⟨Z1911,Z5482,Z1911,Z1911⟩,⟨(R Z2779 u38 38),Z6720,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z261,(R Z3992 u72 72),(R Z7491 u88 88),Z261⟩,⟨Z1133,(R Z4897 u72 72),Z1133,Z1133⟩,⟨Z2142,(R (R Z5795 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u127 Z3050 127),(R Z6827 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4302,Z7637,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1356,Z5207,Z1356,Z1356⟩,⟨Z2341,Z6120,Z2341,Z2341⟩,⟨(R u63 Z3233 63),(R Z6990 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,(R (R Z4612 u38 38) u102 102),Z722,Z722⟩,⟨(R u32 Z1514 32),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2528 113),(R Z6386 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,Z7122,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7282 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4812 u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2010,Z5507,Z2010,Z2010⟩,⟨Z2874,Z6741,Z2874,Z2874⟩⟩,⟨⟨(R u15 Z320 15),(R Z4040 u72 72),(R Z7515 u88 88),(R u15 Z320 15)⟩,⟨(R u32 Z1190 32),Z5087,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2173 108),(R (R Z5811 u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3100 108),Z6868,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4360,Z7667,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1394,Z5254,Z1394,Z1394⟩,⟨Z2367,(R Z6164 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z7036 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4664,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5395,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6452,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,Z7162,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,Z7333,(R u65 Z126 65)⟩,⟨Z1074,(R (R (R (R Z4859 u38 38) u72 72) u100 100) u102 102),Z1074,Z1074⟩,⟨Z2040,Z5652,Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4190,(R Z7539 u88 88),(R u1 Z414 1)⟩,⟨Z1277,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1277,Z1277⟩,⟨(R u108 Z2218 108),(R Z5962 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3151 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4478 u38 38) u102 102),Z7704,(R u79 Z657 79)⟩,⟨Z1452,Z5285,Z1452,Z1452⟩,⟨(R Z2399 u102 102),(R Z6204 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),Z7062,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4722,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5431,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6534,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,(R (R Z7203 u82 82) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3874,Z7411,(R u1 Z201 1)⟩,⟨Z1090,(R Z4877 u72 72),Z1090,Z1090⟩,⟨Z2107,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2107,Z2107⟩,⟨Z3005,(R Z6797 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R Z481 u12 12),Z4242,Z7578,(R Z481 u12 12)⟩,⟨(R u26 Z1298 26),Z5183,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6054,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3197,(R Z6948 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z706,(R Z4578 u100 100),(R Z7768 u118 118),Z706⟩,⟨Z1494,Z5323,Z1494,Z1494⟩,⟨(R Z2477 u44 44),Z6302,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩,⟨⟨Z938,(R Z4767 u72 72),Z938,Z938⟩,⟨Z1809,Z5452,Z1809,Z1809⟩,⟨(R u49 Z2705 49),Z6628,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3644,(R Z7226 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37995 ok37995)
