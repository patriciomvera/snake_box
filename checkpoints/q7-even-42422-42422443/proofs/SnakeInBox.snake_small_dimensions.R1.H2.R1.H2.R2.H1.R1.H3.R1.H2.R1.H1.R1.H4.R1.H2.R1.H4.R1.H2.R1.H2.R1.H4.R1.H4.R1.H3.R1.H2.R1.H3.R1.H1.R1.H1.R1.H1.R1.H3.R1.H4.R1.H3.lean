import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s37939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 1062968272133914712) (lf 57349)) (node (lf 1400995) (lf 918836589504331834) (lf 990885383489945642) (lf 1400995)) (node (lf 127008023060679) (lf 819740899725983772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 9298077857433082495048) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143287027277830) (lf 3211591) (lf 8707745983091911983112) (lf 9740205143287027277830)) (node (lf 8781505959233624260750) (lf 1135039058432458864) (lf 118754235842620) (lf 8781505959233624260750)) (node (lf 1679437) (lf 113261912113206) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 122604674154504) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3422773267) (lf 3506559) (lf 8707809040083765051412) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 8855355968876922372112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 927840484519739436) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554707312820) (lf 105014501015590) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 12550627475) (lf 13087653934) (lf 8117513238520078680100) (lf 12550627475)) (node (lf 68723570860061) (lf 1116992771199516696) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388194831515674) (lf 927840484922605620) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1056891) (lf 990896933730746424) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597575) (lf 3211559) (lf 6789140484234552836104) (lf 1597575)) (node (lf 56628540203047) (lf 927848738507571264) (lf 972875383026942002) (lf 56628540203047)) (node (lf 5973286983) (lf 8855337961075482624028) (lf 5973286983) (lf 5973286983)) (node (lf 1876133) (lf 7896134317226884448332) (lf 1876133) (lf 1876133))) (node (node (lf 1171595) (lf 3359063) (lf 738671706776043540) (lf 1171595)) (node (lf 63225878470707) (lf 702640712344371216) (lf 1062957271447568452) (lf 63225878470707)) (node (lf 14832738501) (lf 112163071557696) (lf 14832738501) (lf 14832738501)) (node (lf 7584211023) (lf 882810540257738772) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801155093) (lf 107212048072720) (lf 765702100633337892) (lf 46732801155093)) (node (lf 35737953558581) (lf 864776894657298456) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 105558753935404) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 1062954526560845862) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345243) (lf 1597524) (lf 828753594928267302) (lf 14832345243)) (node (lf 532543) (lf 981894675969933336) (lf 532543) (lf 532543)) (node (lf 6241869901) (lf 9297996782744185028662) (lf 6241869901) (lf 6241869901)) (node (lf 2023663) (lf 120959097602108) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 7969759126551875895304) (lf 11074084997)) (node (lf 25841543503883) (lf 981894683016511560) (lf 882806689014251576) (lf 25841543503883)) (node (lf 110514274869385) (lf 12885426220) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 981902372551442516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 85771571773572) (lf 3162467) (lf 801722101559345172) (lf 85771571773572)) (node (lf 8929043885775664726162) (lf 810727101253910544) (lf 1062968266563846232) (lf 8929043885775664726162)) (node (lf 5302231057) (lf 113263388508236) (lf 5302231057) (lf 5302231057)) (node (lf 7584194665) (lf 860278799299035172) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 112163272884248) (lf 8117369123332002562084) (lf 1237015)) (node (lf 136902151184565) (lf 13825064984) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973401673) (lf 1080977167783411756) (lf 5973401673) (lf 5973401673)) (node (lf 8389615707) (lf 1062954526829281322) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 109962102112300) (lf 8707755006783841157158) (lf 1564833)) (node (lf 1153027620231119008) (lf 119852807913496) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 121510733389981) (lf 8043645209526441345082) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056833) (lf 1062957277017636932) (lf 1056833) (lf 1056833)))) (node (node (node (lf 9597689991) (lf 3326269) (lf 8117396129536604045320) (lf 9597689991)) (node (lf 59926403964965) (lf 981897981551394894) (lf 972885277557686332) (lf 59926403964965)) (node (lf 58829979607051) (lf 136351119769646) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846266603) (lf 860285394489851912) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3252619) (lf 891794094777925652) (lf 13892722831)) (node (lf 101716973740197) (lf 8855247882485865283600) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033618231379) (lf 16643981396) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 945860936114782244) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846089) (lf 878307490923020316) (lf 1062939679261163556) (lf 48932092846089)) (node (lf 138001260109979) (lf 819754091852234776) (lf 138001260109979) (lf 138001260109979)) (node (lf 136354006221000) (lf 819754093865517108) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727732019261) (lf 105015306682418) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 2214797329) (lf 837768497676632116) (lf 93465468174378) (lf 2214797329)) (node (lf 1026932878649893058) (lf 113260167282716) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942183) (lf 918839882737614912) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 1004421477716131914) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3408159) (lf 1062972122370768988) (lf 90119)) (node (lf 55528894341157) (lf 107214866645050) (lf 7969822200036403380274) (lf 55528894341157)) (node (lf 118211393151111) (lf 837755298235498524) (lf 118211393151111) (lf 118211393151111)) (node (lf 8929278100447367282850) (lf 8855365006862502707272) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3162443) (lf 7969903241739952013320) (lf 900799099506311300)) (node (lf 16174817425) (lf 810727101253746704) (lf 129749620686908) (lf 16174817425)) (node (lf 51132458688581) (lf 136351656640566) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127639757) (lf 1004392886789505044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 10939924496) (lf 8707854076080038838292) (lf 12013707411)) (node (lf 101717107859607) (lf 8855364976076177129488) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 1080962874132037676) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 891817740720455718) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 13087719478) (lf 972867686445547556) (lf 14698373275)) (node (lf 35738221912093) (lf 981886979388424216) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003542139083) (lf 981883680853753908) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 1062954527768805432) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3244331) (lf 7453223270889304653832) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1080969474624847936) (lf 882806686598266936) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 8043708243428550230044) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1080976068271833164) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3359067) (lf 8117306064141126238228) (lf 11476787339)) (node (lf 92487031319406406334308386) (lf 100065222246416) (lf 1062958370959196230) (lf 92487031319406406334308386)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 909832138022010900) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840616371656237074) (lf 1116999919636250640) (lf 7748398213060121411620) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 963856087935844376) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415255) (lf 918844280247222316) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543862660726840) (lf 105014769451050) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 990879889489084564) (lf 14362894422) (lf 828753597881057318) (lf 990879889489084564)) (node (lf 1581247) (lf 112155823800344) (lf 1581247) (lf 1581247)) (node (lf 68725718605853) (lf 9150449851752004452406) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 129755190755388) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1613957) (lf 3424567) (lf 801715504489578504) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 1117002671837872200) (lf 7969903268128231079992) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 688172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860044900) (lf 8855419057754612645974) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112160656146564) (lf 3211625) (lf 8117369114535909539860) (lf 112160656146564)) (node (lf 33538930286643) (lf 927820693310373904) (lf 33538930286643) (lf 33538930286643)) (node (lf 925775) (lf 131955086458956) (lf 925775) (lf 925775)) (node (lf 16175194349) (lf 860285396368900132) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 117660831105048) (lf 7231952429390097743908) (lf 12282159251)) (node (lf 136352328261814) (lf 16107044888) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 136347495596076) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 882810542271004722) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564827) (lf 13086916652) (lf 801734196187250730) (lf 1564827)) (node (lf 680003) (lf 981902372551442456) (lf 680003) (lf 680003)) (node (lf 121510666272924) (lf 7527172404258653405242) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249018097) (lf 945864786217418822) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 891787497708158984) (lf 11208351879)) (node (lf 1351139265865949226) (lf 117660831105108) (lf 972886377069330492) (lf 1351139265865949226)) (node (lf 99740291233317385788735498) (lf 109963242962996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 882810539452432392) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3506553) (lf 990873288056471572) (lf 13892706439)) (node (lf 12148170917) (lf 9150449830861283524624) (lf 12148170917) (lf 12148170917)) (node (lf 102158438020455122562727954) (lf 136353804124246) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 990896932388569124) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210760) (lf 927848736091652124) (lf 7969876235535350530084) (lf 84628054252200188107210760)) (node (lf 1126004372998078618) (lf 918833285130780696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354006221000) (lf 837768492375031860) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227553852) (lf 105015708975160) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270353) (lf 1080962877555081268) (lf 8117450191423830261802) (lf 270353)) (node (lf 1026932878448541828) (lf 138548935098396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876579) (lf 9298077853035035983936) (lf 876579) (lf 876579)) (node (lf 3326217) (lf 1062972121162809418) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 6789068426640514777096) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1080966176089964602) (lf 97863514685490) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 7379562406379015110684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258149) (lf 981894675970031688) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960827576452) (lf 3178833) (lf 8707809033486695284744) (lf 109960827576452)) (node (lf 131954281660560) (lf 927820693310210064) (lf 8117477227315245695044) (lf 131954281660560)) (node (lf 7315497029) (lf 112162668904506) (lf 7315497029) (lf 7315497029)) (node (lf 139104127590605) (lf 1004396185324437524) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013756563) (lf 878300893047848976) (lf 6789149506826970382372) (lf 12013756563)) (node (lf 135801968418967) (lf 1080943082922999824) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 900822184887795756) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 945860936248999974) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 13087801408) (lf 1062939679261524004) (lf 33537319477269)) (node (lf 68723570810925) (lf 963875879145439256) (lf 68723570810925) (lf 68723570810925)) (node (lf 138003407790235) (lf 8855419039062914973748) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 108864469516348) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 738665112659066888) (lf 1409359877)) (node (lf 127005338427527) (lf 918844286085726280) (lf 972878680487854136) (lf 127005338427527)) (node (lf 57730333745221) (lf 1080949679992766492) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1080977167783460942) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3244381) (lf 747678906030800916) (lf 13624500363)) (node (lf 102816619602099) (lf 112159850332176) (lf 1062960569982451786) (lf 102816619602099)) (node (lf 131405532684431) (lf 112163608428616) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 972882532805312532) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339626131) (lf 1597464) (lf 8707628904894762926116) (lf 99516339626131)) (node (lf 66524279119897) (lf 360472) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191327264458147414166) (lf 1080973869248479276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130745) (lf 909832139498405930) (lf 16712130745) (lf 16712130745))) (node (node (lf 221207) (lf 16107724912) (lf 972868784883204134) (lf 221207)) (node (lf 1581121) (lf 1117004865827602456) (lf 1581121) (lf 1581121)) (node (lf 8389369933) (lf 927841584434233398) (lf 8389369933) (lf 8389369933)) (node (lf 8658067569) (lf 1004413780731969604) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3326265) (lf 8117369107938839773192) (lf 1105927)) (node (lf 129205167055019) (lf 963882483530252364) (lf 8117513249515194957880) (lf 129205167055019)) (node (lf 118760746287240) (lf 16643981356) (lf 118760746287240) (lf 118760746287240)) (node (lf 13282196226605860028488) (lf 14966128703) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3154239499) (lf 3539307) (lf 7305739396888977145876) (lf 3154239499)) (node (lf 33538661834773) (lf 1134986279256424464) (lf 33538661834773) (lf 33538661834773)) (node (lf 925773) (lf 117661569302606) (lf 925773) (lf 925773)) (node (lf 7986896947) (lf 105014366797860) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 138551552344088) (lf 8707691955289546227748) (lf 14429905047)) (node (lf 33539064487963) (lf 100059182366744) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865737) (lf 6715425586424339398702) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 909832140035276850) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826967) (lf 138549404860460) (lf 7969822195638356869162) (lf 1826967)) (node (lf 1728707) (lf 1135026961187029016) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 9298077849736501100602) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 990900782491205702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 990866690986704904) (lf 13356032135)) (node (lf 61026049810471) (lf 131954482479188) (lf 990902974870536252) (lf 61026049810471)) (node (lf 120410282221707) (lf 117659824472116) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224444023324234301610) (lf 909832137216704520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187983) (lf 3375485) (lf 7969876226739257507860) (lf 1187983)) (node (lf 12416622741) (lf 8043681215233716191248) (lf 12416622741) (lf 12416622741)) (node (lf 1089988771729391762) (lf 136355548954736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980582629) (lf 1062954526426628132) (lf 16980582629) (lf 16980582629))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 8117459195324550135844) (lf 6107144219)) (node (lf 35738222026797) (lf 981883680853491736) (lf 35738222026797) (lf 35738222026797)) (node (lf 67626206978131) (lf 9150449850652492824628) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599021) (lf 891817741928415288) (lf 16980599021) (lf 16980599021))) (node (node (lf 12953329809) (lf 918841538581725238) (lf 8707755008982864412714) (lf 12953329809)) (node (lf 47834057990151) (lf 85767544471580) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 981890277923520576) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 115461539561554) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 8117233999950018412552) (lf 1597573)) (node (lf 1026919682161262724) (lf 900827140743299136) (lf 8117459203021131530290) (lf 1026919682161262724)) (node (lf 4899528773) (lf 7527172387765978988572) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 9150548940839411433544) (lf 1941733) (lf 1941733))) (node (node (lf 2885902347) (lf 3227987) (lf 1062924286098735112) (lf 2885902347)) (node (lf 32439284441139) (lf 1116971880478343184) (lf 8707809066472044118084) (lf 32439284441139)) (node (lf 13758980293) (lf 131953878499386) (lf 13758980293) (lf 13758980293)) (node (lf 1135039063399416012) (lf 1004403881905946644) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1220629) (lf 878307490117713936) (lf 7969741127546529169444) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9298239956233342550032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617969311018801217558) (lf 1080966172666970156) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577880247) (lf 990896932522786854) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020239958042) (lf 13691543628) (lf 765703203097755686) (lf 10478164998020239958042)) (node (lf 95509714830349899919687724) (lf 918844280247222296) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9224371956933029609626) (lf 7527109351664846848054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 115461539381308) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 6789167505832317108232) (lf 4630683653)) (node (lf 1035927981061849222) (lf 109962102210632) (lf 7453367412465659838520) (lf 1035927981061849222)) (node (lf 5973286921) (lf 11677319212) (lf 5973286921) (lf 5973286921)) (node (lf 16577781959) (lf 8855419053356566134862) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537279621) (lf 3440993) (lf 7969759133148945661972) (lf 10537279621)) (node (lf 133603213615283) (lf 119856431841296) (lf 990907373722501202) (lf 133603213615283)) (node (lf 1071978770998018190) (lf 119860189937736) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 105013293416468) (lf 16040714415) (lf 16040714415))) (node (node (lf 98966516703378) (lf 107215269134360) (lf 7305712384087305895972) (lf 98966516703378)) (node (lf 11511308769138242387992) (lf 12482723864) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1777753) (lf 112155823800364) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 990896932791222314) (lf 16711884985) (lf 16711884985))) (node (node (lf 10551816850932691550222) (lf 16913031292) (lf 7453367402570055188518) (lf 10551816850932691550222)) (node (lf 11806492703664705601568) (lf 1080977167783411736) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 51132995575837) (lf 1135007169977679926) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056889) (lf 990899682979577924) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 7305739390291907379208) (lf 4764803079)) (node (lf 1053937981793255562) (lf 1117004870861127756) (lf 990893080071340088) (lf 1053937981793255562)) (node (lf 58829979623499) (lf 113261375242286) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960491) (lf 1004392885984198664) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301985295) (lf 3342701) (lf 8117396136133673811988) (lf 5301985295)) (node (lf 31339638464533) (lf 7600869285471334072336) (lf 31339638464533) (lf 31339638464533)) (node (lf 598033) (lf 138552290541646) (lf 598033) (lf 598033)) (node (lf 2023667) (lf 891817740586237988) (lf 2023667) (lf 2023667))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 945846087204700196) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 117653515894808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 7600959373956556062766) (lf 5973286937) (lf 5973286937)) (node (lf 16846119099) (lf 972882534818578482) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 927848737299611694) (lf 882798990016872490) (lf 2214830105)) (node (lf 97926681079912863791333380) (lf 102265050841116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585337443753328672) (lf 900825484228100160) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3285391) (lf 1062958376529264710) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 3260741) (lf 7748515291257270468616) (lf 9739988966106397196292)) (node (lf 11745452175) (lf 1117010368419266646) (lf 990907372917112892) (lf 11745452175)) (node (lf 8043708269824413548682) (lf 138550545711156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722466349) (lf 1004421473286946824) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10805715081) (lf 3539325) (lf 8117459186528457113620) (lf 10805715081)) (node (lf 31339772796967) (lf 7600977371862391160848) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 819754091852234796) (lf 48933972369477) (lf 48933972369477)) (node (lf 138555110080740) (lf 860285396503117862) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 8117477209723059650596) (lf 10537361555)) (node (lf 33539064504349) (lf 837769590141796376) (lf 33539064504349) (lf 33539064504349)) (node (lf 67626072694859) (lf 9298059832039456702516) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050845) (lf 945860937456959544) (lf 17249050845) (lf 17249050845))) (node (node (lf 352291) (lf 1080971125167358006) (lf 8707809052178392956970) (lf 352291)) (node (lf 98531217821732469624815622) (lf 7084360458003596869660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 7896125307828606435400) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 990910678095855704) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 1062972122102333528) (lf 90117)) (node (lf 1466531) (lf 918841538850160698) (lf 8707854088174666743850) (lf 1466531)) (node (lf 118210990497927) (lf 9150404801462079504412) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 927851480038883400) (lf 1925283) (lf 1925283))) (node (node (lf 9740205143287027277828) (lf 3227975) (lf 7969885227341442498568) (lf 9740205143287027277828)) (node (lf 12953444497) (lf 1135043458626453624) (lf 1062968266563715132) (lf 12953444497)) (node (lf 5167996997) (lf 12214501430) (lf 5167996997) (lf 5167996997)) (node (lf 110016824868412175078228012) (lf 1062954524547579912) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5570453523) (lf 3539327) (lf 8117540251321749930004) (lf 5570453523)) (node (lf 101717107957927) (lf 9298077826646756917264) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 98961684070444) (lf 51133264076869) (lf 51133264076869)) (node (lf 138555109966004) (lf 122606687060006) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 14698111123) (lf 12080930868) (lf 945846088681275428) (lf 14698111123)) (node (lf 35738221977645) (lf 900822184887795736) (lf 35738221977645) (lf 35738221977645)) (node (lf 121510733439179) (lf 8043708256622689763380) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 1004423675531460664) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3309863) (lf 738665109706276872) (lf 1204363)) (node (lf 10846928735012479320070) (lf 107215269298240) (lf 990889781536456754) (lf 10846928735012479320070)) (node (lf 7047028807) (lf 9298059818845317169180) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 8855365009061525962828) (lf 15369543845) (lf 15369543845))) (node (node (lf 1269899) (lf 3408215) (lf 7231862348601457147924) (lf 1269899)) (node (lf 63225610002451) (lf 8855139796094808195088) (lf 8117513257211776352326) (lf 63225610002451)) (node (lf 15906480325) (lf 113262583201856) (lf 15906480325) (lf 15906480325)) (node (lf 7584210991) (lf 1004410478975811604) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 7231889378995314442276) (lf 46732801187861)) (node (lf 31339772813337) (lf 900805692213133336) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 981890277923356716) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 1062972118746890278) (lf 2039929) (lf 2039929))) (node (node (lf 10805813397) (lf 14362001443) (lf 7231952430489609371686) (lf 10805813397)) (node (lf 516155) (lf 1080973869248479256) (lf 516155) (lf 516155)) (node (lf 8389369947) (lf 7527136373262611120182) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 122610311200828) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 765686710423339016) (lf 13221568645)) (node (lf 58827026571307) (lf 1080973872671359048) (lf 8707746009480191049784) (lf 58827026571307)) (node (lf 119310502125705) (lf 13422362668) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642341) (lf 1135024762163740756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918820095555354756) (lf 3195235) (lf 7231925398996240449556) (lf 918820095555354756)) (node (lf 8929061900174174208146) (lf 864770297587662864) (lf 1062970465587101788) (lf 8929061900174174208146)) (node (lf 647241) (lf 13690896460) (lf 647241) (lf 647241)) (node (lf 8657969261) (lf 1004393987374891044) (lf 8657969261) (lf 8657969261))) (node (node (lf 3691192343) (lf 113262784528408) (lf 801730900605157412) (lf 3691192343)) (node (lf 105565532897460) (lf 688152) (lf 105565532897460) (lf 105565532897460)) (node (lf 8120901719) (lf 1117005965339246636) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 1004403883919212594) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 109964249595948) (lf 8707773021182350671910) (lf 1826977)) (node (lf 565315) (lf 131948912214040) (lf 565315) (lf 565315)) (node (lf 139103053766813) (lf 8855301948771138011194) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 1062972120760156228) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 828737105206640648) (lf 10134560903)) (node (lf 59927477723179) (lf 1080977173353726030) (lf 990899676335603772) (lf 59927477723179)) (node (lf 99740291233317385855918146) (lf 100067638165556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726091) (lf 1004400582565707784) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3375481) (lf 909808493555843092) (lf 11745222795)) (node (lf 101716973740181) (lf 7084369458605781860368) (lf 101716973740181) (lf 101716973740181)) (node (lf 63227757764691) (lf 16912449620) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 1004418176631062564) (lf 16577880243) (lf 16577880243))) (node (node (lf 84626873552489231146975240) (lf 900809546141335580) (lf 7305793448880598712356) (lf 84626873552489231146975240)) (node (lf 138001260044443) (lf 837768490630152216) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564376776) (lf 9150404814656219037748) (lf 14564376776) (lf 14564376776)) (node (lf 70926889492541) (lf 122607492726834) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4362346521) (lf 918833290969448500) (lf 1062942977796046890) (lf 4362346521)) (node (lf 918844288368394372) (lf 10469670940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843843) (lf 8043699256020504772672) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 1004423676739420234) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 129755190755432) (lf 155655)) (node (lf 10773132750418740527108) (lf 963877535123947578) (lf 8117396152626348228658) (lf 10773132750418740527108)) (node (lf 127007486173319) (lf 8855274910680699322396) (lf 127007486173319) (lf 127007486173319)) (node (lf 1876069) (lf 9150512912042392404040) (lf 1876069) (lf 1876069))) (node (node (lf 900799099506311300) (lf 3195211) (lf 8707773004689676255240) (lf 900799099506311300)) (node (lf 12886327440) (lf 819734300642705424) (lf 7969885260326791331908) (lf 12886327440)) (node (lf 59928551710789) (lf 138550679928886) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 860278798225293332) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 13087408144) (lf 1062930883168501780) (lf 14161191059)) (node (lf 135802102669479) (lf 9150512881256066826256) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200349672429731908) (lf 837769590141796396) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7986896951) (lf 1004411579695415334) (lf 7986896951) (lf 7986896951))) (node (node (lf 8043618171440365453450) (lf 12483584058) (lf 8707836070477622345764) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 900825483422728216) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733373595) (lf 1080962874132299828) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 1062972119954849848) (lf 974959) (lf 974959)))) (node (node (node (lf 1597587) (lf 3260715) (lf 7748371176069194350600) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1080971125838446656) (lf 891813885987225656) (lf 88859811120685952352403462)) (node (lf 5973286981) (lf 8855364982673246896156) (lf 5973286981) (lf 5973286981)) (node (lf 7047274567) (lf 8855419052257054507084) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3391835) (lf 738671709728833556) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 102264245534736) (lf 8117540281008563880010) (lf 92487031301390908245950482)) (node (lf 5302214727) (lf 131954281152576) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 1004413777510744084) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840614172431630340) (lf 1134996725959720976) (lf 7969759141945038684196) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 981870486713761816) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 927851479636181036) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 882810541734133802) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 14631067738) (lf 8707691956389057855526) (lf 270363)) (node (lf 1564859) (lf 963882476215304216) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 7896107283534492270646) (lf 6241820749) (lf 6241820749)) (node (lf 9445859000902036996286) (lf 891820491177246788) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 7231925392399170682888) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 1135017068199903304) (lf 8117477220718175928376) (lf 90068884532267570048622626)) (node (lf 110514207752328) (lf 14362001452) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282160193960349040712) (lf 9150566962934502342742) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112160656195716) (lf 3228009) (lf 801722104512135188) (lf 112160656195716)) (node (lf 31339638579237) (lf 79170474704912) (lf 31339638579237) (lf 31339638579237)) (node (lf 647185) (lf 136353133035596) (lf 647185) (lf 647185)) (node (lf 17248952557) (lf 1004400584444756004) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642899) (lf 119859854393368) (lf 7969822192339821985828) (lf 14429642899)) (node (lf 136352328261812) (lf 16643981336) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973385289) (lf 138546787287084) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 1004410480989077554) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 119859854393388) (lf 828755793951522858) (lf 1826971)) (node (lf 1614019) (lf 1080981565829988376) (lf 1614019) (lf 1614019)) (node (lf 138553297944732) (lf 7600959380553625829434) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018049) (lf 1004418178912763974) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 909801896486076424) (lf 13355835527)) (node (lf 1351139265865949220) (lf 119852807913507) (lf 108858631045180) (lf 1351139265865949220)) (node (lf 120410416455883) (lf 112162266251316) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 1004410478170505224) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3539321) (lf 81370840268820) (lf 13892968591)) (node (lf 12148170901) (lf 7527172381168909221904) (lf 12148170901) (lf 12148170901)) (node (lf 133605361377491) (lf 131956025983066) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582643) (lf 1004423674189283364) (lf 16980582643) (lf 16980582643))) (node (node (lf 84628054252200188107194376) (lf 107212853379100) (lf 8117450188125295378468) (lf 84628054252200188107194376)) (node (lf 1126004372998013082) (lf 927840484519739416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16644776136) (lf 7379562419573154644020) (lf 16644776136) (lf 16644776136)) (node (lf 14020102025499227422780) (lf 122607895019576) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 532513) (lf 1135006073083625524) (lf 882798992432857130) (lf 532513)) (node (lf 1630279) (lf 810733698323677212) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 8855365002464456196160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457291) (lf 972892981051457618) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 666607515668217864) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1116999922454822970) (lf 1062947375842558002) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 8855301932278463594524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 1080973869248577608) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3211601) (lf 8117540244724680163336) (lf 1138699)) (node (lf 131954281660560) (lf 79170474541072) (lf 909834883848290372) (lf 131954281660560)) (node (lf 7315628109) (lf 113262180548666) (lf 7315628109) (lf 7315628109)) (node (lf 9298240007368016167116) (lf 860285395295158292) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 878301992559493136) (lf 747687702123823140) (lf 14161240211)) (node (lf 135801968320663) (lf 1134986279256752144) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 918836583665713196) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 1004418176765280294) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569877) (lf 13423108168) (lf 6789167522324991524902) (lf 51131384569877)) (node (lf 68723570810909) (lf 981890277923356696) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029675210) (lf 9298140896832749518900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 122608834625596) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 8707601867903835865096) (lf 2483101701)) (node (lf 819750800901554310) (lf 918844288233209928) (lf 990893079265771576) (lf 819750800901554310)) (node (lf 48933166948361) (lf 1134992876326518812) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 1135020364117213262) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537279627) (lf 3318163) (lf 8117315071340380995604) (lf 10537279627)) (node (lf 100617462112403) (lf 113259361976336) (lf 8117540285406610391122) (lf 100617462112403)) (node (lf 1071978770998051014) (lf 113263120072776) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 1004421474092253204) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626117) (lf 107214061027352) (lf 6789203550022498926628) (lf 99516339626117)) (node (lf 66524816023577) (lf 11677319192) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061571222) (lf 1117002666804314156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 1004413778987139114) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 221199) (lf 16644333688) (lf 990883183661121574) (lf 221199)) (node (lf 11806208975238779568160) (lf 1135019264605519896) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241755165) (lf 9150512902146787754038) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 945863686705791044) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 8707664918298619166728) (lf 1006706695)) (node (lf 129204361715851) (lf 981896882039767116) (lf 8117540271112959230008) (lf 129204361715851)) (node (lf 1663051) (lf 16912449580) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 860268901815189512) (lf 1925227) (lf 1925227))) (node (node (lf 5301723147) (lf 3178861) (lf 7453313349478921994260) (lf 5301723147)) (node (lf 29140480991253) (lf 7084360451406527102992) (lf 29140480991253) (lf 29140480991253)) (node (lf 630801) (lf 119860592590926) (lf 630801) (lf 630801)) (node (lf 8255332435) (lf 122606552842276) (lf 8255332435) (lf 8255332435))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 882795691481989156) (lf 963870385950048390)) (node (lf 33539064422427) (lf 105557411594264) (lf 33539064422427) (lf 33539064422427)) (node (lf 48933972287513) (lf 810743596075876398) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846315739) (lf 1004413779524010034) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 878301994572759086) (lf 8117396148228301717546) (lf 1564815)) (node (lf 1613893) (lf 10469343260) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1135009369000935482) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 1004423676470984774) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 74773770502152) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 136352529055828) (lf 111057654333500) (lf 11142328850567594852366)) (node (lf 129207314800843) (lf 119858847760436) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 1004413776705437704) (lf 1941613) (lf 1941613))) (node (node (lf 9731956873) (lf 3391869) (lf 8117450179329202356244) (lf 9731956873)) (node (lf 12148056213) (lf 8855337954478412857360) (lf 12148056213) (lf 12148056213)) (node (lf 1089990970752647314) (lf 138554572243056) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980582581) (lf 1062972118612672548) (lf 16980582581) (lf 16980582581))) (node (node (lf 6107127819) (lf 1080953531236483100) (lf 891802893152731172) (lf 6107127819)) (node (lf 35738222026781) (lf 1080962874132037656) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398278171) (lf 900818887158333492) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599005) (lf 1004411580903374904) (lf 16980599005) (lf 16980599005))) (node (node (lf 105563922071696) (lf 927848737836482614) (lf 909820590197129258) (lf 105563922071696)) (node (lf 56630687883271) (lf 1080949679992438812) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876163) (lf 9298239982621621616704) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 122609640210514) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 666607518621007880) (lf 1138823)) (node (lf 1026919682161262724) (lf 918839888039215168) (lf 8117513246216660074546) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 7600959364060951412764) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 8855419050058031251528) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033385995) (lf 3277139) (lf 6272631656766815633428) (lf 5033385995)) (node (lf 63225610018867) (lf 85771570872336) (lf 8117540277710028996676) (lf 63225610018867)) (node (lf 130306960629963) (lf 136351925076026) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413930598604) (lf 81368088805396) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004497941) (lf 900827137522073616) (lf 747687705076613156) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 10469212184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788950) (lf 1116994970222805036) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 1004423674323501094) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020038606868) (lf 13825761358) (lf 8707628905994274553894) (lf 10478164998020038606868)) (node (lf 95509714830349899919687708) (lf 927851479636181016) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9224371956382669815962) (lf 837769591886659638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 122609640030268) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 765686707470549000) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 109964249694280) (lf 7748515317645549535288) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 12080021548) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 9298140911126400680014) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758505093) (lf 3490145) (lf 8117333085738890510356) (lf 13758505093)) (node (lf 102816619585683) (lf 131951059927056) (lf 1062964968028962898) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 131954818023496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 122605479460884) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 98966046916740) (lf 109962102112280) (lf 7453286336677250744356) (lf 98966046916740)) (node (lf 106115288719541) (lf 12885426200) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 1080976068271767596) (lf 5973401685) (lf 5973401685)) (node (lf 141303956054201) (lf 1004423674591936554) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319067) (lf 98966985670700) (lf 7969876236634862157862) (lf 1319067)) (node (lf 11806492703664705568800) (lf 1117005965339246616) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718556701) (lf 7379562422871689527354) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 1004423676336767044) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 7453313342881852227592) (lf 4764852231)) (node (lf 1053944578863022218) (lf 113255335444515) (lf 1062950674377801784) (lf 1053944578863022218)) (node (lf 58829040082955) (lf 11677630510) (lf 58829040082955) (lf 58829040082955)) (node (lf 7181262891) (lf 860278797419986952) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 3285391) (lf 828743702276407316) (lf 9731956875)) (node (lf 33538661720085) (lf 810727103401459728) (lf 33538661720085) (lf 33538661720085)) (node (lf 925713) (lf 14362001492) (lf 925713) (lf 925713)) (node (lf 2056435) (lf 1004411579561197604) (lf 2056435) (lf 2056435))) (node (node (lf 48929945329673) (lf 837759151358033948) (lf 972867685371576356) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 136347495268376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901657) (lf 6863008549512073887796) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 1004421476105519154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2214830097) (lf 107214061338670) (lf 891806189405831210) (lf 2214830097)) (node (lf 97926681115941660810297348) (lf 105563585773596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 8043681241621995257920) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 1062972120894373958) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 7969876220142187741192) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 1080983770423492698) (lf 115455700910140) (lf 16040452267)) (node (lf 8634004080183119200394) (lf 105565330604086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 990896930509520904) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3359103) (lf 7969903248337021779988) (lf 1204243)) (node (lf 30239992635415) (lf 918813494458548240) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369429) (lf 837768490630152236) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461781422260) (lf 1004400584578973734) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10537361547) (lf 1335340) (lf 909817291662245924) (lf 10537361547)) (node (lf 68723570860085) (lf 864791188308672536) (lf 68723570860085) (lf 68723570860085)) (node (lf 50033349713947) (lf 918833285667848244) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224653533) (lf 1004418177973239864) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 417827) (lf 864793393975787578) (lf 8117540263416377835562) (lf 417827)) (node (lf 118211393167559) (lf 7379508363183486566428) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 8043699260418551283784) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 1004423677678944344) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 120959097700444) (lf 155653)) (node (lf 1351717) (lf 927843788759089210) (lf 1062942977796407338) (lf 1351717)) (node (lf 127007083520135) (lf 7084387479601361141788) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990851) (lf 7896134315027861192776) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3293511) (lf 891787499989942280) (lf 110510650499207)) (node (lf 16174817455) (lf 702640708586242064) (lf 120953259130940) (lf 16174817455)) (node (lf 6241755211) (lf 117659958689846) (lf 6241755211) (lf 6241755211)) (node (lf 139104396091627) (lf 1062972116733624328) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 107212047581200) (lf 8707836061681529323540) (lf 10134659219)) (node (lf 101717107957911) (lf 927820693713305616) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076821) (lf 963869282075574316) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 882810541465698342) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 13087703092) (lf 8707809048879858073636) (lf 12550627467)) (node (lf 35738221977629) (lf 102260219002904) (lf 35738221977629) (lf 35738221977629)) (node (lf 138003542139091) (lf 8855364995867386429492) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 105015709335608) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3326247) (lf 7231862342004387381256) (lf 1335435)) (node (lf 10847144912193109418018) (lf 963877535526600768) (lf 8707854092572713254962) (lf 10847144912193109418018)) (node (lf 4899528713) (lf 7600977378459460927516) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 9298086866831360507980) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3424599) (lf 7748371182666264117268) (lf 1400971)) (node (lf 63225878437907) (lf 9664036880) (lf 8117540278809540624454) (lf 63225878437907)) (node (lf 15906611405) (lf 12885590080) (lf 15906611405) (lf 15906611405)) (node (lf 7449960527) (lf 891817739512496148) (lf 7449960527) (lf 7449960527))) (node (node (lf 83417800140907063963435012) (lf 981891930814890000) (lf 7305676355290286866468) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 918820090991050776) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 1080969471201902636) (lf 135804250415303) (lf 135804250415303)) (node (lf 66527500640313) (lf 860285396771553322) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832378013) (lf 14362632278) (lf 7969822193439333613606) (lf 14832378013)) (node (lf 516151) (lf 1117002666804314136) (lf 516151) (lf 516151)) (node (lf 6241869853) (lf 7600923349557583544374) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 12818645052) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1220741) (lf 3424565) (lf 8707628889501600137224) (lf 1220741)) (node (lf 58827831894059) (lf 1080973874818842696) (lf 7969885253729721565240) (lf 58827831894059)) (node (lf 119310502109321) (lf 13690830892) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 1080983764853276756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112159850840196) (lf 3342691) (lf 7748434233061047418900) (lf 112159850840196)) (node (lf 8929061901273685835922) (lf 900799095143497744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583948873) (lf 117661435084876) (lf 7583948873) (lf 7583948873)) (node (lf 8657969257) (lf 860280998322323492) (lf 8657969257) (lf 8657969257))) (node (node (lf 5838675991) (lf 13086916632) (lf 8707664933691781955620) (lf 5838675991)) (node (lf 1116998273120780468) (lf 14362001432) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5973401625) (lf 1135020364117164076) (lf 5973401625) (lf 5973401625)) (node (lf 8255266907) (lf 105015306321970) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269911) (lf 112161125400620) (lf 8117540261217354580006) (lf 1269911)) (node (lf 581699) (lf 136347495596056) (lf 581699) (lf 581699)) (node (lf 139103053652125) (lf 9150449853951027707962) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050865) (lf 909835989198389318) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8707691939896383438856) (lf 11208302727)) (node (lf 59927477723173) (lf 1117005970372755534) (lf 107759119401020) (lf 59927477723173)) (node (lf 99740291179273090748661770) (lf 102266661453876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 105012487749640) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 3424633) (lf 945837291111677972) (lf 13892706443)) (node (lf 12416622771) (lf 9150404794865009737744) (lf 12416622771) (lf 12416622771)) (node (lf 63228026216531) (lf 119861129461846) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 972882533879054372) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 900827138327379996) (lf 7453367401470543560740) (lf 84628054252200188107210772)) (node (lf 855786745484361882) (lf 864790088797028376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16644776150) (lf 7084387492795500675124) (lf 16644776150) (lf 16644776150)) (node (lf 68726792364093) (lf 1062954527366152242) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270361) (lf 927848737702264884) (lf 7453367404769078444074) (lf 270361)) (node (lf 8412634141899923931268) (lf 131951865233436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843811) (lf 8855355995265201438784) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 111063493050442) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 129757338239080) (lf 155659)) (node (lf 10773348927599370608674) (lf 981886984287633466) (lf 972875381952970802) (lf 10773348927599370608674)) (node (lf 8486466157489772093634) (lf 9150422815860589019164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315726437) (lf 9298086864632337252424) (lf 7315726437) (lf 7315726437))) (node (node (lf 109960357789828) (lf 3244363) (lf 7969939270536971042824) (lf 109960357789828)) (node (lf 16107700398) (lf 864770297587499024) (lf 891820485338775620) (lf 16107700398)) (node (lf 59929625469003) (lf 105565599039546) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057823949) (lf 1004393986301149204) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 89619861700624) (lf 6272640672762163413028) (lf 12013723795)) (node (lf 100617327796375) (lf 9298086833846011674640) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200349672429731860) (lf 864791188308672556) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986667575) (lf 909832139229970470) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 13087752250) (lf 990882084955062308) (lf 1286173)) (node (lf 68723839311901) (lf 918839882200645656) (lf 68723839311901) (lf 68723839311901)) (node (lf 120410684874907) (lf 1135006070466052148) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889000144529899582) (lf 107764957872188) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7969732104954111623176) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 1116999922857476160) (lf 909828284765143096) (lf 100617059360903)) (node (lf 7047028805) (lf 963856087936303132) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 963883575726997582) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3490139) (lf 8707601874500905631764) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 105562780467216) (lf 972888577166475338) (lf 92487031319405306755432466)) (node (lf 7449731143) (lf 136352327729216) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 945860935041040404) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840616371454885892) (lf 107212852920344) (lf 8117333094534983532580) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 1080949679992307736) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 109956800512044) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070709319761976) (lf 1004410480452206634) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 270359) (lf 14631329882) (lf 882796790993616934) (lf 270359)) (node (lf 1564855) (lf 981896874993221656) (lf 1564855) (lf 1564855)) (node (lf 8389369941) (lf 918834385179476022) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 1004411581708681284) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3211577) (lf 7748434226463977652232) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 927853686511222860) (lf 8707773031077955321912) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 14630469676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196222757368004680) (lf 122606687084582) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3154255887) (lf 3309929) (lf 828743699323617300) (lf 3154255887)) (node (lf 31339638579221) (lf 1080943082922672144) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583948817) (lf 138552156323916) (lf 7583948817) (lf 7583948817)) (node (lf 140753663541484) (lf 860288694903832612) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159239) (lf 131954482479128) (lf 8117396144929766834212) (lf 12282159239)) (node (lf 1531963) (lf 16912449560) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1117010363385823276) (lf 8120901717) (lf 8120901717)) (node (lf 16980599019) (lf 891817741525762098) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 131952334995500) (lf 7231952432688632627242) (lf 1237135)) (node (lf 1630403) (lf 1117010363385823256) (lf 1630403) (lf 1630403)) (node (lf 1135028616763637916) (lf 9150485882748046737466) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17248952513) (lf 972886383981690950) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 945830694041911304) (lf 11208417415)) (node (lf 1433647) (lf 119859854393428) (lf 1062958370958917692) (lf 1433647)) (node (lf 129206509478091) (lf 113261777895476) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 891817738707189768) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 1062930883168141332) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 7600959357463881646096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954113218) (lf 136354072559706) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712097973) (lf 105014367158308) (lf 16712097973) (lf 16712097973))) (node (node (lf 1269787) (lf 963877533110681628) (lf 882795693897973796) (lf 1269787)) (node (lf 9224227823600260169882) (lf 98961684070424) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 7527136372163099492404) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 882810542673657912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805813393) (lf 878304194132918326) (lf 8707746001783609655338) (lf 10805813393)) (node (lf 47834058006599) (lf 837755296490553372) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 9150512907644345892928) (lf 1892581) (lf 1892581)) (node (lf 3522827) (lf 1004421478253002834) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 7231790284410349322248) (lf 1204357)) (node (lf 98967120789636) (lf 1135009371618508858) (lf 7969876243231931924530) (lf 98967120789636)) (node (lf 8486466157489704943750) (lf 9150449837458353291292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693605) (lf 1117002666804412488) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 3244369) (lf 972852293282758664) (lf 2885804043)) (node (lf 16107700368) (lf 963849490866044944) (lf 7969939303522319876164) (lf 16107700368)) (node (lf 59929625468997) (lf 12482936890) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 1004400583371014164) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 7453232293481722200100) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9298140877041540218896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 102260219002924) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 972882534013272102) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164982626875818004) (lf 13422362691) (lf 765703200144965670) (lf 10478164982626875818004)) (node (lf 68723570745373) (lf 1080969471201902616) (lf 68723570745373) (lf 68723570745373)) (node (lf 8191345281055680184474) (lf 7084387493895012302902) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 111063492804668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 6789149491433807593480) (lf 4630585349)) (node (lf 1035927981531652258) (lf 927851485340483656) (lf 101162049568824) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 8855419025868775440412) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8043744299713359953998) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758505099) (lf 3375457) (lf 6789167512429386874900) (lf 13758505099)) (node (lf 133602945179827) (lf 9664364560) (lf 972892975212986450) (lf 133602945179827)) (node (lf 999912930287337614) (lf 13422461000) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 990896931314827284) (lf 16040911055) (lf 16040911055))) (node (node (lf 810733704834072708) (lf 107214463729688) (lf 801730897652367396) (lf 810733704834072708)) (node (lf 11511056563710617616408) (lf 12080021528) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798002144061472918) (lf 1135017065582231596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 945860936517435434) (lf 17249018073) (lf 17249018073))) (node (node (lf 188431) (lf 16644595832) (lf 91266444918822) (lf 188431)) (node (lf 11806492703664705601592) (lf 113255335444504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369885) (lf 981884780365381686) (lf 8389369885) (lf 8389369885)) (node (lf 8658067521) (lf 1004418178778546244) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 828737102253850632) (lf 1543577607)) (node (lf 837765199679471754) (lf 1080976071694614604) (lf 972878681561825336) (lf 837765199679471754)) (node (lf 50033081294923) (lf 109962840309806) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 1004384089891045384) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154239495) (lf 3195245) (lf 7748461254658811691028) (lf 3154239495)) (node (lf 33538930286629) (lf 7379508356586416799760) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583932433) (lf 131955220676686) (lf 7583932433) (lf 7583932433)) (node (lf 8255332403) (lf 882810541331480612) (lf 8255332403) (lf 8255332403))) (node (node (lf 31337759301653) (lf 13087506460) (lf 891802890870947876) (lf 31337759301653)) (node (lf 32439015923739) (lf 109955994976280) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 7084369475098456277038) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846315707) (lf 945860937054306354) (lf 16846315707) (lf 16846315707))) (node (node (lf 8191210140627507527822) (lf 878304193596047406) (lf 828755796904312874) (lf 8191210140627507527822)) (node (lf 97926681115943860034904130) (lf 95667980976156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 761945) (lf 7527172407557188288576) (lf 761945) (lf 761945)) (node (lf 3219847) (lf 108864469794886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1062924286098374664) (lf 1122313)) (node (lf 11142328850567594819598) (lf 138551552344148) (lf 1062960569982206012) (lf 11142328850567594819598)) (node (lf 129206509461643) (lf 131953475846196) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930637) (lf 945860934235734024) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1187977) (lf 3416479) (lf 882786897804951572) (lf 1187977)) (node (lf 828761849185206420) (lf 9150485859658302554128) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8929206034056095482002) (lf 138555109113976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16711983285) (lf 860280998456541222) (lf 16711983285) (lf 16711983285))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 8707755005684329529380) (lf 6107389979)) (node (lf 68723839311931) (lf 1116991671687872536) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626206978123) (lf 7896107282434980642868) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180253) (lf 909832140437930040) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 303139) (lf 107214598209590) (lf 8707773023381373927466) (lf 303139)) (node (lf 98531217821735768226848834) (lf 1116978477548273692) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 7600977402648716738632) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 1062964973599031378) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 8707529810309797806088) (lf 1204359)) (node (lf 1368103) (lf 918841539252813888) (lf 945853785262669874) (lf 1368103)) (node (lf 57729259987013) (lf 900805693018800156) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 9150666034429723279432) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033517067) (lf 3391829) (lf 6567779561946705330196) (lf 5033517067)) (node (lf 32439150206995) (lf 6641530507245635469328) (lf 972885278631592004) (lf 32439150206995)) (node (lf 14832738507) (lf 138550948364346) (lf 14832738507) (lf 14832738507)) (node (lf 1135039063399366860) (lf 105013293056020) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 46731190542357) (lf 918841536031588368) (lf 8707610890496253411364) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 85764859985944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713690646) (lf 900825483422728236) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781943) (lf 105014501376038) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020239958036) (lf 13826023502) (lf 7231925408891845099558) (lf 10478164998020239958036)) (node (lf 95509714816837451367415836) (lf 109956800512024) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1810525) (lf 8855274924974350483510) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 118760074313788) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122437) (lf 3227955) (lf 7231889363602151653384) (lf 1122437)) (node (lf 1400875) (lf 963880282359513160) (lf 7969876246530466807864) (lf 1400875)) (node (lf 57730333745161) (lf 12214255660) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 9150666037728258162766) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758603409) (lf 3514795) (lf 8707628896098669903892) (lf 13758603409)) (node (lf 6863008549520194945170) (lf 136349106503696) (lf 990910672257384536) (lf 6863008549520194945170)) (node (lf 647245) (lf 136352864600136) (lf 647245) (lf 647245)) (node (lf 1974385) (lf 1062954525352886292) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 109964249595928) (lf 7748434241857140441124) (lf 810733704834072708)) (node (lf 136901614297269) (lf 13422362648) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 1135019264605519916) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 105014769811498) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1319063) (lf 102265520603180) (lf 8707745999584586399782) (lf 1319063)) (node (lf 12953526433) (lf 1135020364117164056) (lf 12953526433) (lf 12953526433)) (node (lf 105181121517887267174711324) (lf 7527136375461634375738) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056881) (lf 107764958167108) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764917767) (lf 3178813) (lf 7748461248061741924360) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 113262784577614) (lf 909834881834975292) (lf 8633913991695749628042)) (node (lf 50033081278475) (lf 117659421818926) (lf 50033081278475) (lf 50033081278475)) (node (lf 109412288176133265261412394) (lf 1004393985495842824) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956871) (lf 3482023) (lf 8707691946493453205524) (lf 9731956871)) (node (lf 11363464596172608782356) (lf 7896017190651223769104) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12396716463577138528272) (lf 14630469716) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1990867) (lf 909832139095752740) (lf 1990867) (lf 1990867))) (node (node (lf 48932092846101) (lf 878304192388087836) (lf 990882084149493796) (lf 48932092846101)) (node (lf 102816351084699) (lf 138546786959384) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426767385) (lf 7084369478396991160372) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 990896933328093234) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 963877534318641198) (lf 972870983906459690) (lf 4362346525)) (node (lf 97926681115943859833552900) (lf 109961632350236) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 8855337980866691924032) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 1004418179181199434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3342661) (lf 8117450172732132589576) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 1117012567442522202) (lf 1062964968028782652) (lf 11745419407)) (node (lf 8634058123378647646346) (lf 109963377180726) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623630630988) (lf 1004423672310235144) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3422724115) (lf 3383707) (lf 7969939277134040809492) (lf 3422724115)) (node (lf 65424633258023) (lf 7896125277042280857616) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 864790088797028396) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110080692) (lf 860288695038050342) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 12550643867) (lf 1597484) (lf 8707773020082839044132) (lf 12550643867)) (node (lf 33539064438813) (lf 927841584031383576) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388745191374874) (lf 8043699249423435006004) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980484317) (lf 972882535221231672) (lf 16980484317) (lf 16980484317))) (node (node (lf 1351843) (lf 878307492936286266) (lf 972870984980430890) (lf 1351843)) (node (lf 127007486189767) (lf 8855247889082935050268) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 8855355999663247949896) (lf 1892515) (lf 1892515)) (node (lf 3277083) (lf 118760074444888) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 122610311299164) (lf 548869)) (node (lf 29140078338053) (lf 102265520816186) (lf 828760191998033970) (lf 29140078338053)) (node (lf 127008023109831) (lf 7379535384781250838556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990819) (lf 8043708267617806041160) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3342663) (lf 8707754990291166740488) (lf 79174032212100)) (node (lf 16174669969) (lf 9663873040) (lf 1062970465587003452) (lf 16174669969)) (node (lf 7315497035) (lf 131953610063926) (lf 7315497035) (lf 7315497035)) (node (lf 132507057873101) (lf 860277698713649172) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403094675) (lf 878287698908119056) (lf 990873288862040084) (lf 10403094675)) (node (lf 135802102669491) (lf 7896134284241535614992) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 981883680853491756) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 1004410480183771174) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 12215148598) (lf 8117540260117842952228) (lf 14698111115)) (node (lf 68723839311925) (lf 963872580610506776) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733439131) (lf 963869282075836468) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 122607895380024) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3162411) (lf 7305649318299359805448) (lf 1597579)) (node (lf 10847144907794593103878) (lf 981891934036115520) (lf 1062947375842918450) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 8855355975473992138780) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 981896874993287244) (lf 7449944167) (lf 7449944167))) (node (node (lf 1663115) (lf 3539287) (lf 7969732111551181389844) (lf 1663115)) (node (lf 92484965266054652776169490) (lf 98965710602256) (lf 972886378143219782) (lf 92484965266054652776169490)) (node (lf 1062970472097464516) (lf 117660629778496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 1004411578487455764) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980732527781374738436) (lf 1080971122617221136) (lf 7453250307880231714852) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 85767544340504) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 1116998268757737516) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259286072) (lf 860288695306485802) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14832345237) (lf 14362001475) (lf 8117396146029278461990) (lf 14832345237)) (node (lf 516143) (lf 927853678659469336) (lf 516143) (lf 516143)) (node (lf 51133398294557) (lf 864791189650931766) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 14966128700) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1351813) (lf 3359031) (lf 6789203534629336137736) (lf 1351813)) (node (lf 58827831861259) (lf 1117002669690388552) (lf 8117459206319666413624) (lf 58827831861259)) (node (lf 118760746303684) (lf 13825065004) (lf 118760746303684) (lf 118760746303684)) (node (lf 108807751488355205487820872) (lf 1135026961187029076) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112160656195722) (lf 3178857) (lf 7969795161945964691476) (lf 112160656195722)) (node (lf 1482805) (lf 918813493921415184) (lf 1482805) (lf 1482805)) (node (lf 5302198289) (lf 119860458373196) (lf 5302198289) (lf 5302198289)) (node (lf 13577380161132323242088) (lf 1004396186398179364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838921751) (lf 117658683621400) (lf 828752495416639524) (lf 5838921751)) (node (lf 136351858475188) (lf 14630469656) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882121) (lf 119852807913516) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255266875) (lf 122607492366386) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269903) (lf 113260637044780) (lf 8707836071577133973542) (lf 1269903)) (node (lf 614467) (lf 138546787287064) (lf 614467) (lf 614467)) (node (lf 138553297944780) (lf 9298023806540972556346) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050817) (lf 1004413780866187334) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 882780298319200264) (lf 13355786375)) (node (lf 1351112876580225060) (lf 1135020368882270286) (lf 1062957271447273532) (lf 1351112876580225060)) (node (lf 99740291233316286277107722) (lf 105565196386356) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 122604673794056) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3449251) (lf 972858889278554132) (lf 11745222791)) (node (lf 99517816152213) (lf 7600896307069098344464) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 131955757547606) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1004421475165995044) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 927831143905607708) (lf 7748515306650433257508) (lf 84628054252196339615170568)) (node (lf 1126004372998078634) (lf 900818886352863256) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354006221000) (lf 7379535397975390371892) (lf 136354006221000) (lf 136354006221000)) (node (lf 14020102025499227553884) (lf 1062972119552196658) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 4362346513) (lf 963877534721294388) (lf 7969876238833885413418) (lf 4362346513)) (node (lf 1026930679425286276) (lf 136349911810076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942187) (lf 9150503900445091135552) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 122609103339594) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 6051198663690790535176) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 981891933633462330) (lf 990889780730888242) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 9297996768450533867548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258181) (lf 963880277192114248) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960827576454) (lf 3293515) (lf 8117513223126915891208) (lf 109960827576454)) (node (lf 16107552912) (lf 900799095143333904) (lf 7969903274725300846660) (lf 16107552912)) (node (lf 6241755205) (lf 109963645616186) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091597) (lf 860280997248581652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 6567788577942053109796) (lf 14161207443)) (node (lf 135801968418983) (lf 981863889644453904) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200349672429617172) (lf 1116992771199516716) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712130803) (lf 1004413778718703654) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 12886237248) (lf 8707854084876131860516) (lf 33537051025429)) (node (lf 33538661785629) (lf 927847081589604376) (lf 33538661785629) (lf 33538661785629)) (node (lf 138003407855771) (lf 8855401024664405458996) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 122608700391484) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3391789) (lf 8117306057544056471560) (lf 1089541)) (node (lf 127005875364007) (lf 1135014321366990912) (lf 945857082320977976) (lf 127005875364007)) (node (lf 4899512329) (lf 981870486714220572) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 981897974504915022) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624369291) (lf 3539291) (lf 6789149498030877360148) (lf 13624369291)) (node (lf 92487031319406406267060242) (lf 109960827043856) (lf 990902975675990090) (lf 92487031319406406267060242)) (node (lf 131405532717255) (lf 138551351017536) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 1004418175557320724) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840616371656237060) (lf 1335320) (lf 765702103586127908) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 1134992876326060056) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571270) (lf 981894675969933356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 891817740988891178) (lf 16712130777) (lf 16712130777))) (node (node (lf 270351) (lf 16107462768) (lf 891803990382575654) (lf 270351)) (node (lf 1564847) (lf 1080976068271767576) (lf 1564847) (lf 1564847)) (node (lf 6241820701) (lf 8043699250522946633782) (lf 6241820701) (lf 6241820701)) (node (lf 8658067577) (lf 909834889686761540) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 7969795155348894924808) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 112163272949836) (lf 7969939296925250109496) (lf 90068884532266470469812234)) (node (lf 118760746303624) (lf 16107044908) (lf 118760746303624) (lf 118760746303624)) (node (lf 13282196226605860044872) (lf 122608834625599) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5301739535) (lf 3342697) (lf 7231952420594004721684) (lf 5301739535)) (node (lf 33538661834789) (lf 1116971880478507024) (lf 33538661834789) (lf 33538661834789)) (node (lf 630857) (lf 13825114190) (lf 630857) (lf 630857)) (node (lf 1990771) (lf 1004403882979688484) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 136352529055768) (lf 828752498369429540) (lf 14429642887)) (node (lf 33539064487979) (lf 98959536521240) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 1135026961187029036) (lf 5973385241) (lf 5973385241)) (node (lf 16980599003) (lf 1004411580500721714) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564823) (lf 131954482479148) (lf 7453313361573549899818) (lf 1564823)) (node (lf 1663171) (lf 1135024762163740696) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 9298059835337991585850) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 1004421477447696454) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 972852292208787464) (lf 13355901063)) (node (lf 25841409253391) (lf 131952334995540) (lf 972888576092618812) (lf 25841409253391)) (node (lf 113813212455051) (lf 12080283700) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 1004411577682149384) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3219847) (lf 7748515297854340235284) (lf 1187857)) (node (lf 12416622757) (lf 900799095949033488) (lf 12416622757) (lf 12416622757)) (node (lf 981902380672499858) (lf 138553095848026) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980533429) (lf 122606553202724) (lf 16980533429) (lf 16980533429))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 8707745998485074772004) (lf 3959660571)) (node (lf 35738222026805) (lf 963869282075574296) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398278219) (lf 864790090139303988) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498287898684) (lf 1004410481391730744) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12953329821) (lf 878307492667850806) (lf 891806191687614506) (lf 12953329821)) (node (lf 56630687948871) (lf 900805692213264412) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925349) (lf 963875879145603136) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1004423677276291154) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 7748299118475156291592) (lf 1335429)) (node (lf 125355399856260) (lf 900825489529700416) (lf 8117450195821876772914) (lf 125355399856260)) (node (lf 1646665) (lf 9298023790048298139676) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 8855401035659521736776) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033287691) (lf 3162451) (lf 8707836055084459556872) (lf 5033287691)) (node (lf 1466419) (lf 1080943082922508304) (lf 8117513256112264724548) (lf 1466419)) (node (lf 130305886871749) (lf 117660227125306) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152652) (lf 860288693830090772) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 7748380198661611896868) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9150666003643397701648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788998) (lf 981886979388424236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577880279) (lf 1004421475300212774) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 13423370312) (lf 7231889380094826070054) (lf 85837127663781805736280084)) (node (lf 95507501207548606221221916) (lf 1116998268757737496) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9224371956933029675162) (lf 7379535399074901999670) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 122609103093820) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 747672308961034248) (lf 2483200005)) (node (lf 1035923583015338118) (lf 927851487487967304) (lf 1062950674377441336) (lf 1035923583015338118)) (node (lf 7047159881) (lf 9298140883638609985564) (lf 7047159881) (lf 7047159881)) (node (lf 16040911015) (lf 8855401038958056620110) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758603403) (lf 3408225) (lf 765693304540315668) (lf 13758603403)) (node (lf 102816485367955) (lf 117657408552976) (lf 8707836095766389784658) (lf 102816485367955)) (node (lf 1071978770998050958) (lf 117661166649416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 1004423673115541524) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771907383428) (lf 107214866432024) (lf 7231925407792333471780) (lf 85771907383428)) (node (lf 11511308765289750364184) (lf 12214255640) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076798001593970114710) (lf 927853678659469356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 972882534281707562) (lf 17249018041) (lf 17249018041))) (node (node (lf 516111) (lf 16912769148) (lf 1062940778772791334) (lf 516111)) (node (lf 96718788228421268288241696) (lf 963883575726948376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718556749) (lf 1116992771199762486) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034801) (lf 1004421477313478724) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 7231952413996934955016) (lf 2617319431)) (node (lf 1053944579064422562) (lf 1080976073842098252) (lf 8707836081472738623544) (lf 1053944579064422562)) (node (lf 58829174317131) (lf 112161863598126) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742763) (lf 860277697908342792) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723143) (lf 3244397) (lf 7969822183543728963604) (lf 5301723143)) (node (lf 33538930286613) (lf 7527082309176361648144) (lf 33538930286613) (lf 33538930286613)) (node (lf 925769) (lf 136353267253326) (lf 925769) (lf 925769)) (node (lf 7718199347) (lf 1004410480049553444) (lf 7718199347) (lf 7718199347))) (node (node (lf 31338296188949) (lf 878297595318222876) (lf 909817289648865316) (lf 31338296188949)) (node (lf 67623924949035) (lf 5637505048) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901705) (lf 864786791604420654) (lf 8120901705) (lf 8120901705)) (node (lf 16846250203) (lf 1004418177570586674) (lf 16846250203) (lf 16846250203))) (node (node (lf 1318945) (lf 878307492130979886) (lf 8707691958588081111082) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 98966515908636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1056861) (lf 7600959383852160712768) (lf 1056861) (lf 1056861)) (node (lf 3252619) (lf 122608834904134) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 7305793433487435923464) (lf 40133852274697)) (node (lf 11745452199) (lf 1080981571400237142) (lf 972892974139195452) (lf 11745452199)) (node (lf 8634058124478226456770) (lf 136351522422836) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930605) (lf 1004418174752014344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1319057) (lf 3506557) (lf 8707745989688981749780) (lf 1319057)) (node (lf 1499191) (lf 9298059812248247402512) (lf 1499191) (lf 1499191)) (node (lf 51133264076883) (lf 837765192095219756) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980418741) (lf 1004396186532397094) (lf 16980418741) (lf 16980418741))) (node (node (lf 85232590957988797898440714) (lf 1116999920441557020) (lf 7969903257133114802212) (lf 85232590957988797898440714)) (node (lf 33539064504365) (lf 1135006070465789976) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398212635) (lf 8855337974269622157364) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050861) (lf 1004413779926663224) (lf 17249050861) (lf 17249050861))) (node (node (lf 319523) (lf 981891933365026870) (lf 8117513241818613563434) (lf 319523)) (node (lf 98531217785703672605851654) (lf 6862999529118679597084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 918844280784126024) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 1062972121699680338) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 6272631650169745866760) (lf 1335431)) (node (lf 30239724199943) (lf 927847087293972544) (lf 8117540267814424346674) (lf 30239724199943)) (node (lf 40136939708425) (lf 8043681221830785957916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 9298239987019668127816) (lf 1876165) (lf 1876165))) (node (node (lf 9814001136677396004875) (lf 3424597) (lf 6789140490831622602772) (lf 9814001136677396004875)) (node (lf 63225878454323) (lf 7600761199080276983824) (lf 8707836088069808390212) (lf 63225878454323)) (node (lf 15906480331) (lf 109964048269376) (lf 15906480331) (lf 15906480331)) (node (lf 1957999) (lf 122605479100436) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 927848735286345744) (lf 6789167521225479897124) (lf 46730922074117)) (node (lf 1515577) (lf 837755296490422296) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 927847081589604396) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 122606687420454) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361557) (lf 1335380) (lf 8117369124431514189862) (lf 10537361557)) (node (lf 1564735) (lf 963880277192015896) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 9150422830154240180278) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 122610042732604) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 7305676339897124077576) (lf 10000343173)) (node (lf 32438747504683) (lf 963880284506996808) (lf 8117450199120411656248) (lf 32438747504683)) (node (lf 119310502125765) (lf 12482723884) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720617126) (lf 9298239990318203011150) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758603397) (lf 3539297) (lf 6789203541226405904404) (lf 13758603397)) (node (lf 8929061901273753084066) (lf 138548129792016) (lf 8707854113463434182744) (lf 8929061901273753084066)) (node (lf 7583948877) (lf 138551887888456) (lf 7583948877) (lf 7583948877)) (node (lf 70926084186217) (lf 1062972117538930708) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 98966516703364) (lf 112161125400600) (lf 7969795170742057713700) (lf 98966516703364)) (node (lf 136902151184567) (lf 13690830872) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 113255335444524) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 122606955855914) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 102259078152236) (lf 8117459196424061763622) (lf 1319055)) (node (lf 17248559289) (lf 117653516222488) (lf 17248559289) (lf 17248559289)) (node (lf 139103053766861) (lf 864793388674187322) (lf 139103053766861) (lf 139103053766861)) (node (lf 8657969217) (lf 122608700686404) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 7969822176946659196936) (lf 4765048839)) (node (lf 33538124898341) (lf 963883583041880142) (lf 945863679390810172) (lf 33538124898341)) (node (lf 58829174300683) (lf 131953073193006) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040960235) (lf 860280996443275272) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3539313) (lf 882786895388966932) (lf 11745239183)) (node (lf 11363464596172608667668) (lf 8043591143241168617488) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1728595) (lf 16107044948) (lf 1728595) (lf 1728595)) (node (lf 1990835) (lf 1004413778584485924) (lf 1990835) (lf 1990835))) (node (node (lf 31338296188937) (lf 864780749122306076) (lf 90166933291044) (lf 31338296188937)) (node (lf 138001260109995) (lf 864786790262095896) (lf 138001260109995) (lf 138001260109995)) (node (lf 136903762043081) (lf 7379517383576880857140) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732019293) (lf 1004423675128807474) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270365) (lf 1080971124630487086) (lf 990885382684377130) (lf 270365)) (node (lf 125907840344261) (lf 112160655638556) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 9298059838636526469184) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 972888583004946506) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143286557491204) (lf 3162439) (lf 882780300735184904) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 1117024662070427760) (lf 990910671452045372) (lf 16040452263)) (node (lf 8634058124478159274122) (lf 112162400469046) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 105012488110088) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570207763) (lf 3441023) (lf 8117513229723985657876) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 8043699229632225706000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995624981) (lf 900818886352863276) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355684057268) (lf 1004403883113906214) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 14698127515) (lf 11678277678) (lf 7969939285930133831716) (lf 14698127515)) (node (lf 68723570860077) (lf 100061195714584) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388745191309338) (lf 8855355988668131672116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606910172) (lf 1004421476508172344) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1368227) (lf 900822190994817082) (lf 8707836073776157229098) (lf 1368227)) (node (lf 113812943986823) (lf 7527091322972686172188) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 9150503904843137646664) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 122610042863704) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p37939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f042ec535789a24d5a9e8c7c10a9e16bc08e93bd26a64f429e9c37327a54f5e64f8b3d064e31f2278c3d109e14f561c493d38b5e4eea9e8c1dd06e605bc0cb53cf8f724f2427088a9115623f447a88b511464df40d6851aa79b1ee42a685af277a077c9e5c8bf032e20164388804a77707ac9dd53c982ea1d249e3c4e10af94f163a88366a7434e848b390a309fe45aa1f3c04307cd4f0e35586a90c114f060bc802ca77f22e4472c8e711c94ef60ef85af0bb14ed69da8b3b06522cda9dac333065631ea4c8c931066626429bfc065007e021a68dc62326fd30561e1803902564e041ed44f18dd213c2606d3b516952fd668d8c15181a0dc45fa44f1822a13c29ddc7c10bb24d1c3814dc5879e19bc3044d1b9b8a349c1b98d1aa773011404843e980920fa21b4c3ab06d14ede0208065010d4ed6656832719114ece08584f2a76300640108086a75f007404353ad8ba215929d5c06504714ea62e785d109d94e9631d86370f550aae0fd82aa9b8b0df41c48dc4a7470f4408584f0a4f34e8c284850124f14e8e9d193a4a74f1d441b453a5a4c649e422284fb24fd4e8e28284ff0326497c2229276a11b423484784fb2125423628284ff21194e869d090a509fa42a29d0c5090a02460299ec7c526794e7e3e383c0a73b0f44278539b8c3a085a9ccc62b00b2193403f9397919a1f9e45987e6a72b00fc0465393819a09d21b5c3ab06d54e461d5875106d54e3e33780b104b54e363d7876a843707f431082e9043535c60fb80570455358e307864c96f71adc359860887af0f0c1eb4b7596ea4a74214928a96eb10d420f92a696cb10d430783da96c32dec5b08b651aba0ccc6b14b65864e0cac6b84b6196f62dd45b0832916c94e2e3cc878f0e79223e1e3865b111e4e1a9c4c3ab0db61b7c1b3538783f20274127538383fa4e0a9c2c61307b921ee459887a8433188c02782188fe722cc3f95383808e086a9c0c87d0feb218c3fa537f809e085a5c0c63d170108c63cf879b04620a029bec54d0bb14dee3e3877e87731ecc1d081eb07160ee29bcc7b5076d4dde1ec86750c954db60fe82f326d94dd61e184910c260f629b9d3510f861eaa9b8c3cd0ba6174420a536f813a093241cc8ed10714db60258218a6d7045427a42ff874a0bfa03dc03507b201ec9b4c7e510e94d9e29d854517514d0e1d09342a6cb00d41ec5363879a01ac0758414846f07fc038827f046d4d861818b80a6bf14ec2a28bc6a6bb029c23c535b82fe05ec23c53598ba21a74016817903a94d5e26d84c915f14d56432883391fa20ca9a9c8b7100323d440053518e9a1d2c30440cb8cce1aea063c0c70026032a9a7c1ff046d4d36053847a970307fc5c0534b8e9e170c3bf44b78ba603ac25b5349814e11f29a3c86d117722f445d5345808e085a9a1c1eb07754d0602292f300594cfe3a4817506b14cf635487aaa677173c1d587590f554ce6374811505814cde36c86090e221bfa99ac61104214cce319805f07f14cc6107932f80fa4cb640a87e591de1f92995c0f5010d08560238214a6531d443d55327a632205a46bc8a111fa1fda3ebc8770d821f5c46b8680a64b1f444395323807a03d406253218d82495a98fc0c1033e068c0ea531d87b21a0c98dc8772633238446b53178d82192a989c61924ae4c4c310914b0c3e48f401d860b041e18848a58619262b495c13292308fbb21ec3ee881b041d4c4e40d87dd10f618848a5861f247a00ec1e1860b262612441ec53138c3e4c3c91e53118e3e054418c530f885a4952444c88911da21ca1f4c4a107d14c3638f81510a654c2e0ef81b90bb2201c47e88b4a61304b4983c8190fe3236c3f853058afe06e445588f5101123a63fd88bd11d104fe3a78596827304fc00a813881230294060408f8122004404752e5890e4b9297fc3cf25fd4c0e9798134a60319542468682a5ff19bc058847aa5fb029413b8258a5e7041c08281d4903f4bcc40f44b78d7212da97dc5d30d7212ea97cc2632259449e893826322ad0f8e1e583e2a5d701bc01652d584060bac96a52e5800e000c97548258ba612da3f0c7e1104922164598884904f4b9441352f791da222243fc3cb07d11f463e8887ea5eb21fc979c8ed118d4b8e1e592e2a5e3195c32a9126a5df23b4413489b9102222a428c7e110a11f663ec889aa5db001c00088c98c560fda3eac7d5119120fe3ec883e91031f5444052eb8caa1192974c1fd05da0852973c3cb07cd223e232888f10594b9647688d2904323bc41052e38c3e0fa2970c1fd04294b7e084813c911f1f74447421783fa085a41ec8ed103d20a641e88e110514b760fe821a8d3b052c0a7802c8d331a742f78698a5b705340a4802c972f1d3c0bf8596970301c411c41b78b9e11ac25b41b3836e06cc3a1835b0eda214c47e88f08e070e841dc46fd8e0617c437e4b7b97022e5c198832516f52e5e5c08da906462e5a5c0c32f06420cb45c04dc18a9e153429d8bcc9a47348c1c1836f1a2e167c68a4d23a5b637041bb859f1a4537062cf8dc0a5b7348496cc3771b7d4b5e96b84f70a0648ea96bd23d09fa493a96ac1090dbe0b02969c17b02fe11f2107c1f5041d4b463cb878f02fa0da2967d2350d8248da966c4db15d54b2e2698af2a58b012496252c9808a04f287fc4f90a0643fa963c3c30a0e0f5a962c49907d1) (ReplayFast.packedGroup 6 0xeaca225477a66a021aa3ad36f0bb151ce1c49458a8e319bc412546f8f8a51b6347945ea8d70ffc25a53ed83be153c08e93ed277951a634786cca8cf2e0422754658bde17fc37f5463914a22e2a30c3ff0971517e3bf879b0d99517608e8194a8b722ac45b54598e060664401886c85271af41495457a84e0f6aa2ac0b926b1514e0bc817b005951460d4944f8dba4e8aa26c17d27214fb69f6816aa897187c37f54498f221e643bf54478e2e1eaaa22c75506d21b8e37187aaa8871a9c139544180964b72a1fc64d287b1f5440a540f871a503aa1dc16f0e860d6aa1cc66504ad50de30f92e6a86b1c0ca19c76d2863230c433542f847e0d6aa16c74f280f05fca0348d58faa2352a15c04907c550a61089427903a21f2a12c74908aa15faa11c3b7270a05a2a10d2db0635507e3ac859aa83b1c340a3851ca8370114061480990022022a0cc76d282f201447c541582ea15faa09c065269d504630d83e0a81f1ed4381540d8c3a4e0aa05c17f0b31502631e8412a80f11ac2cc540588d612da0d9c7430eda06cc478883304e5500e235940183121d642cc53ff87f612d29fec11d032d4fee0ee93f98f7e1c0a435c6af0d9909ae381826b106221aa9fbc7c10e054fd625b828ea79f010496e53c7a6a606620dbc0e1036d4e660b78198a727029c06448df90de237a9c2c7fb10d94df60b88741278d4de635382748fb31f6443c53778bb21db49b7c8c3116d240e0a28902a6cb203c45a533d815202c4412533580c2018c0ea53318372230298fc6ad09714c7601e92fd81824b1e00d8086981b1ab43664b6580824b824dac5b50bb1264608a86e90585240e3fc8168920318349bb48ff808a4c7a47ec3c3263923ee38393ce91eb10a49cc407b878601ea479c033266123be3dc937c91db00d45b248e78e9a4cf2447c09d111d23864c889b491bb0e9c9c948dba76a3032468c3a126f123261e19384918b0f0c9b248bd8cb64dba459c3c5119122b60fa933488d3080497e42a783f60a9a105c1f504150eee1d083ba84e70e9c139424b83f2092a127c1f9049d09360fc824c878f0f1c23443f5878a0fd21fcc3c507f10c061d28300845307dc114422583ee0892113c1f7044d088e0fb8222845707dc1154275874e09d2232c3c708c908460fa8210841b07d4106424983f20922109c1f504250abe0fd82ae855b07ec15642a983f60aa21dbc3a1076d0ed61d083b487670e841d943d987860f62438c039258d0f561e183d487bb0f0c1ee44e78792139a1fbc3c507ed1ff643887fc813f21c404f486f90e221ba0dcc8bd0371200e45e880290c722f445647fb917a1fea007c863001d21864318860903b218c40e47e990c61fa2421c86310851f6e45987da8fbf23743ef483591ba20d2418c8dd1061227e473889e908b239c42248a591ce2292461c8f511e522ae47a88aa913b23d444e485591ea2152417c8f5105d203e47e880e8fd723f43f548a991fa22a2450c8fd1141214e47e8852908f23f4423417791b605da42fc8db10bd213e46d884e91632384458489591c22252446c8e11119224e4778892909b23bc426480d91da20323e7c8ed0f9d225e47688968f1b240c3c648c192021e32408c8ff0f19203e47d878c8cbb234432e45eb918617aa406c8c10bd5202e46285ea8373203c0dc4807901a06e23fec81103711fb640581b88fd7201c0dc41778ffa05da04fc7ed013d1f7e3f5809e801f1f7c00747db8fb6003a3e9c7d3001d1f3e3e7800e86b30e8c1ac435b87460d6a233c3c708cd118e1e3846289d30f2427450ff8a0e43fa9f4c20127d104fe2e7813ea7b307ac9ec53c587564f121f3c3cb07cd4e7e1d4939ea75707fc9d543e987960fa26e2c2011b894e9e1d593a6a7670f449d953618c7a4d8210ac1fd04294d0e3e09342a70f196c9c3423181ce08c29adc3cf26b54d761e7935ca6d71ba49b55349879e4d2299fc3a3267d4d361e7934ca6670f149994b978b862e5a974c04b25d10a061d782808977174c25d42558402095212cc20104b1095e1008256a58b0f3c96243e587960f922c9c5cf0b250f861e583e088ff0f3c23f4479879e11e223bc3cf08ed12d62e984b48967174c25944b98ba612e218bc3ad062d0c6e1d6831a863b0eb418e44ed87a213b21b6c3ab06d90d9e1d5836686cb0eac1b2423983fe08e211ac1ff046908ee0ff823a84b7080412d42bd84060af2160c203058113d61e884f489df0f44277423383fe08ca209c3cd082514de2e885368a6b174429a45338ba214ca18ac3ad06290c661d68318858b080c16242bf84060afa161c20305850976100825c882b0f3420a4411879a1042206c3cd0819103e1e6840e88f70f3c23d447d879e11f2279c3d109e514be2e8852e8a63174429843c187520f020dbc6ad036d166e2e7859a8b2f173c2cb45958b9e16522ccc5cf0b314b4e1e792d2a7cb0f349f253f38c3a4d129d4c3d127514e3e100938ea6db18849b6421983fa0862986c5d126194ce61019338a6230eb498853f1809a4b8a9f7c16527db22e43fcc8e70ff108de31e8236901320240dc53eb825a4e041ed484991ce21229f4c279015209629f3c6850d16182209fc187027d4f96038863d08294f8e10187510e960b129f0c0e701c600b29efd35327790f6e1e183daa7bb00642f98216a7b717ec010934ea7b3)) (q (ReplayFast.packedGroup 6 0x3bd677a83e69e1b1844a1f88ac9e134cb41074f0581b206e2780c8810fa52a2e545832915193bf636b880c9deb0eb41d78ec190fe00441194e8b875a0ebc31e80710475396e01b82d902b24c1a6e9c5f7003608ea6a8c6632691234e30d887e87cf374c7458f151e0a4fc478a8f052a1e3b0424084a31e421854a858f0107ce4bdc4698ef50d050f9e78a8f052a1e3b046a884a31e42542c0e48efd0f3e12642cc8f0d0066396c00184811e32374c745846508ce12ac2b78f091e2211049d985f107cd354678a8f051aa2128c790551188820f9a6a8cf151e0a3bf478c950f1d82354416384991e1a3c049808ef5aa26098477a53018c2a084c99393009e033bf478c87651e0151ee044801b01853c761d783a905153c5677e8f19091e3c5277ecdd31d16543c7608d51058e5444a3d8f050c2e00ec109881b10f63bf4a3d8f051e3a374c74584831e1a01140d39392a8f73c746e993f11d153c7678e84a11e093c762408f15aa22374c745950f1d82354416386170076084c40d887b1dfb0f6420b8419085e3c24a3d8e5a9df3160c9a44dd39ba65484a878ec1006e35441638efd1df23c64a99881b0fe616bc0924ef99dfa5484a878ec1006e54b46a882c72a2254cc409881b10721fcc0928f151e3a54a417287391e023be41b9838d055a177436795270df13c7678a8dd30bda187c30c8f1d1e0a3c842808f112a6a10d4a988e5aaa6b54cc40d887b2a1e3b0401b9374aa63105c20e8f090a3e019c20955299ba60464a878d511aaa54a2a97c09d0cb6119a78acdd31e2a141ca974efd9ba63bf478a85050a0e54c277ecefd075a0ea439c83489dfb374c08c950f1aa23bf40ac815d1cb63c54a7995299e0a1404788951f05e9374ea9095291e3254cc6a882c72a1e3b0401b881b0fe604b4a9a8dd31e42542c40b93192a2254b4780838d0d0635542488f049ba7543c76080372a42354416395291e3254cc40d87f3025a54b41d5877d1e020dcc1c68dd2aa6b543ca9a8ec0aa535484a878ec1006e354416395332a52206aa99d50f1d8200dca9995358c223c72a99d50f1d8235441639511042554a63f99529025954c67828d551e3154be7828d558c3e0fa25afc3ad075e0ea46aa832b16bd54b6a8883a918815446a888f00aa57128c43f552983263c02a93d50f1d82354416380370426205c98c8f0103263c643be83e91e423c14a85952589221a0aa91c6dd0df1548607f80fd1e223be4a8fc3ab075a547608a86e90589546e024887eaa17195ca858ef487cb128c1f2551980060014127882905595446a878ec104ca097ca8855178c42085aa8ac0f50515544e1d583af29e1343e69383271a1d5446790950d1de9543e3d48797075e0ea414693f30d9954361d583af2871542e1d583af0ca6195412e80b11e1954261d683a90e720d12a83c1a7259154163be86fcaa071b743be8700a60f04ac98388acaa0310a4315805907f153fe30f83e6a9fb00dca7dc12b260e0842a7cc41d0c56358aa7bc6d70206139aa7ac10b027553ce30f94e9888a0f9a6afc3ad0752357c5b383271ad5539e01f861f088a4b9a6a8cd5129ca3be26a8c2151d820eb41d494e7075a0ebca748d510756356c67c823f1dea53c60528254a9df005496e54e9875a0ea41a194e8852703bc14954e9a9d20ea477e94ed966a0c9c63354eb875a0ea41a154e9a9ca3be41d683a929d23b04a73c2cb29cd53a6a728ef9075a0ea49b68e8b059a539e1a18efca9cb0eac1d694e38dbe0afaa70c3ad075e019411954cf8a92533a579c3a30e86203a576caf309b613245764af395e6132c70446e38dce1b8a3b6c7430ed9537e01b820aa9bb10c46b154db80fe4cb410852eb83aa043c97554d983121d642cb54918f665242a6bc0db01ba00b21acc16f0e860d62a6ac71d0639534e3868147060150ee1ca823f287553462da8198a99f0514383851aa99b16d4671541987025062a65d2db005a0acc18c5341814a08049a04e1d9c3a135c2648e0aa993135c2618c2aa987132461054bf83be05c42d293c7a78e17626cbcd970c8a36725d2d4bf178a152c5d24b9f973e1564a6154c78cee1dbaa62c1510a6d2cbe2d18b2e9c3307940b44b9fa98a38642ad8b9ea98b150c2a28ba4a987155c2a08bcca9831c1c393410f8226043c0ea4e158ab2153c70a54bf8aae15345ce54bd83c60e1c3da832d076d52ee1d5817d03a9518607486ad28c152e60be836a9c7b16b42a793ba9c3b38742618e3ca8e30964358947096172c2c58b84cb1c792c2e26d84c9161552de35c80eb09714fde0f58855847e0dc43a4817527ee0d6c42a8866a96b0294a595481a9020f62a59c66504b152c69aa8272a95f07ac9fb54158e925052a16c5bf285952b625e84d3099e2bb2a55c17d274d52a636f86fea94f071c9f4836aa94b00f4060549ba936060c15e54a38c321beaa50c0570451527e0e6831ca9374ce4a4d82bea93b1d043b6549b8dce165aa4cc299267d524e2d681e52925525e08482bca92b054429a54938a9e52462ec936f0ed506ce11f81b2a91f0f441e78594a91b05f40d4447188e2061c2cc548b88d61e3c3c98599038e2092a0bd417033150660b7874328320662a44c7f90fd9521e02280c0a90b1f542f554838fb620b2a40c64d28ff1f5443a547d8a9e4f62a3dc067272951e6979813aa88b) (q (ReplayFast.packedGroup 6 0x538477e4f8187560eb408482c49dfb117c73dc48f1cf5357e02c807d099a0fda3a3c14529821a964748164813f0a7c5b18ed52a4e027c123465d8cc64d3222fc619075a0ebc3be95470df10d4630c82a58efa1be2123c3ad0752236c1a48ecc813f3a2c76c8eed075a0ebc04f94e11cae08cc11a82a3003600742fb85f91d920eac1d7825d1d8a07ec02c841d0c560f0c12388730fa20fdc1fc84a90a2211ec9ce8edd1dc2196c77e4247878623b417887391d0e141c772409f8e463a2c76c8eed0ce63b3437682a5083a18ac1e1803500b223d4a7c8159118e233474387d110721f9c17583f707f201f47648ed1019e14440fd93a31dc21b5c081880d055a1f3c352824708be1d1c1a8809f0cb92d8e14f8b632a4e3b547c08e8b1db23bb420e8d5f29c2555c39c8e571d0e3b94226815b16cd357e14f8b632a4e3a2ca708ed91daa3bb420e8ecd0896357a7e6d4ed18c53e061d683a916c20d147664f71807655241084d7580b201fa5b1c29f2a4e3a2caac8b63006e0a7ca938e8b078654f46ba8fd51f02084440d887b11da543428385091e5e3f347e88ff11ee13e0674595389aeb35d420e841f2ac135d6a9e8d752aba55826bac0fd00b23e046b38f851aea305428385091ffa40147f8c7392a0935d61d683a902b60d1439c8ffc9acf00dc0ac94da96c70a7ca938e8b2ab654f4aaf80751ace107c7c08eb91aea54247c28b632a1a3cf26bac1cf0f4a14d42268ffd1aea144ca278ff096c72d8c7d24f8180760f0c30c83ad0752553c108950b0efa205447687d529f21c8c1a286ff16c21b747c084fd1ef1359e03a953d0c32549c74583ab1faa10d4a868f2f1ee20c7ca8495532a9a11346b34f719d163dc47c88b6387560eb41d4834f1aca356c1938b62aabf3a2cab0955f2a715586a708e7eaabf5574aad4d67869e359aaaec41d2a5200ec1e1861903ea1e7c0e483ad075e0844409881b102a1f4443d87d507b253e439186fd0dfe1df42fc86cf0bfe1b7411d880d0b2e014400d806507ee11f422b8e70aab73a2caaccfab1f7a54ec31583ad075200cc2148211102a1f54326872316c20d147b6554f8c5618642148211102a1f54325864d0d7a1c8c34995438bfe1beaa93c2c72a86553c76a95271e91553eaa782c72a863b24aaa8ecd2aae3a1c1688ed0aaaf18647458ed929c2395c02c80351dda107431581cf0f4a542429a8ee52aa61df4774850307b621cc3e883f90a26513c770555585923b42aa7c2c72a7a0b3c16586192a9a553aaa9c3ad075e551c38055518022007409d554f80763a2c7d28f911ed21074a848f9d29c23994a8583db09f21c0436e8f98aa9b00ec745877d1f4a3e447b48fa1083a54247ce850307b6542caa5d4e11cc954f6aa18e8b2a7a3d84aa6803b2a96083aaa6d50d1e4a097c7a2554b883a186440d881510f61f541ed94f90e461bfc37e86dd0efa3d5427e8f5caa9320543ea94f8aa8b0a8c7a64e61a8ae0842151c3ab075a0ebcaa48232853f3a2c1d583ad075e0a7c1518e612a8a552600e82c52a8f17e411a5545875a0ebc119553580b2056403f4e619d160eb41d78f491e9a3b247b282332a8a17dc01d83ab075e006c032825d1cc23c94a9a8261041d55161d683af0469550e1d583ad075e0afc15e85f9003a08eaaa0c3ab075a538c7a4553d87560eb4a718f4c9f8b3f147d584292a753f1674584c1883a10d4a9c42a387560eb47de8fd51dda402c7b0803b2a3e1b7c15f82eb1fe20b1c75c8fa50a020994109881b10f610641ed429f853e3ef4776900b29c239fc7458fd5083e016401d83ad075e13047f2823507560ebc2fb86250546095c79e44c19d161ea40e983ad075e08d42fb84b926990a7e2608fc5053e54eea708e68853f0a7c7ecd4e11d050a7e14f9541287e54ec32b8fd8aa770a7caa0953d0dae54eaaa0d4e11ce154fe3ea864aaa7700ec74583ad075e08cc11a94e12a76006c2fb8e6d1cea1f4423e841d10e6160c1ec84951cf554f614f83c32a5207ec2f588812a773a2c1d683af046608d4a708051003617dc7368e7108f6107425488b2853f00ec1e1952903f6114c24586550ce254ec14f880b103a083aa94ce8b075a0ebc312862b0476019473646718f3e0eac3d483ad075e54a42fb86710476006c12a553b891600ec7458213103621ec1ec841d2a735384736429f87560eb414f829b1b3154a61d583af04c2095c7ecd4e11cbd3f1626082a5a9c2395a151c657078607ec1d583ad091602741ec8873101a1f3c15282a31b31130674584c11f563b647ec803b086a54a47e2848b07b221f440e88ad059e3e42a94c43500763a2ca1f8f2f04c254a410744c180ea3a2c3d487970852130476a8ef10d9a112c36084911bf954de2fb823aaa6b00d42149529903621ec9ba44c18c5610a402c8033098254a4a99c813103620543e887e70faa54c6459807d2a5b13343255529915a549e1678f8c8983542c21484c11189542e019862b085201641d783a910fa21d43f487d5052701f4149864a89831244019842900b2542c3e888b32a42206c3f384c100f9548645682cf1f51542e019862b085201641d683a90fc6204c463807f115a193416383310e460d147c4543f87560ebc33780b104b93bd61f383ad075e3bd4983c5ed04693c8624386809e3350f43254f158fe604b2788c65b08c9) (ReplayFast.packedGroup 6 0x84440d87e700f203d4734407980ae056403c42458442091440644c1875a4b521f3c5f10bfe1a6a149c3ab075e095a123c3ad25aa091c01d83ab075a0f9c36f82bf058e0b944568e97102a1f5426082931ca5130604f862d075a0ea421a93b51ac50f9e12383e70076027c456951f07560eb426086df057e0b947bc85b91cea015c21a8d668b7320543ea8293813e18b421682930c95130640d887b0a0210b41ed43e787560eb416394e2848f0a5c12382a5858e5502151c49f1aa1091e123820d2a2616e2123c2471cd20ebc1d4951485271af41d783a901ea0a42123c8150faa206c3f3809f0c5a0ebc1d48057006610ec149409f848e0f9c741809f007600cc260953a813f39c415283e70546027c251824710aa1844102809f09020f9ca9388ad1026206c40a87d10fce21ec3ea8e8b2a763e0621683d89d17091c42a861107ce3a2c7e892e51f553a0e12388550c223f647418033041e204c40d88150fa21f9c3ea8fd09d0739c412388550c22081404f83e71faa00dc7418fb3110e207410684a32a4d3a0e15283e7075a0ebc7b28e831d7a01947c085f904753f5642a8e711fb2108c15282470c22027c24083e7041e206c43d83d92a763f54151c2a31ec93f6615283e71d1655127e8c43b0c560164a984e718ce639c2797d3270d01356602c8d589d4b10a46ba42a5813e0a942518e718f521e5c36693009cdb18ac36084230c95397e03e8671a72e192a260c247013e0f9c25184990ce23f62152cfd107ce0a94260953b10aa0f9c7458fab0c56091c308842900b254cc10744c1854a3f4412388550c2213043ee92e489830a947e8824710aa18441f384c104260b3caa544c1848e2154308809f09020f9c745881b10f613041ec42a587ce53847e88fe507ce0a9412388550c22027c2408e8b1d4a0f6443992f71e5e39b472f82611d06127c738809d0cb612ac2324f2f90fa20741f382a51fa2091c42a8611040a3a2ca8588ad1e5e549c13095209fcb0f9c152824710aa1844102809f09023a2c7d58f2b04c23f0424f95271f5e22b404e865b095653b44094fd1848e0f9c01d80332a76027c1f384a31fa13ece1f38855048e00cca94803b0002027c7458fd51f56127c7d98fae9fab128c04f4fd1a9c2091c019803b10aa027c1f38e8b1cd239b474184230932226c7384fbd889e4b9a7d9c4231ab312ac1fb485587ce53841f38e8b1faa091c102809f0f3e0eac3d481d303920ebc1d48e7f0066536c7d9900b0946129424f95271f7a166425d8fe5085e112c97284ab1ab2381c6eb8dcb10fa07ac40e885504253ece12383e71f6609849764fb39cfe536c7d98fbd25ca21dc98c8fd1013e12041d783a90d021af41464fb39fa20f9c7458fd51cfe016404f848109323f9421284ab260e3cf404e846507ce0eb41d7888b11023ecc1fb54db848e081404f829f0c2a128c8055307854a0f9a976c2a51e794b961238033013e120421783d89fa3195c32a8f3d287e3f926afc34f2a31091e9838246913712ac972889b25d9091e6af82470002027c1f38e8b1dda3b6472b8fd108523b54a6d82a51d8954e644688caaa6f18ac32555058c1a18ac21186c10c96235434054eda5ee1192123c247013e0f9c74583ab075a0ebc119823529c2014400d85f704ba4c1c7768ed91cae3b1476a842929b7120424c84a31dba3bc432a84ab013a22cc9d1c89b08c92d8e00892e6848f0f9c1238b631dd9091e123930796c60f9a123c3af07ce0eb411a86250c1e027c2408e8b29c23a941ec88750faa4c0435e86470e46091a980c3af07520a32802c6dd27393ff63b293009fe30844a1383d89fa300ec01a8e569f930eac1d686df05893e4601a83db26d201f204fc3e716c6027a7a6c03510fa21d43f487d500fe0cac6b14ef586560ccc6864b63875a0ebc5b14ea5883a10d47364b63a60e2d8a6e9c5f70d352d8e1d683af0466004410b42a587560eb41d782571ba6095204fcef5013e0a7e14f86110c1e3b5214fcfbd0c2e3bb204fcef507ce027ca708e8b1faa3ef473f841f03a60eb41d783a9046608d400d85f7051a4c7c23d844b1fca12ac2418df4813f0f9c77a809f16c60a7ca938e8b075a0ebc15287230c321bcc7a68fab1f223a9421485f71cd2019411d4f4d807608447b888150faa3f2421a8f4d0ca13f2674583ad075e54a4736864900ca1af411d8fc58bee1a4a7d9c62504693a967458fab0c563a9434988150d7a1f5432442a587ce3bd47458fc505493e461f38e8b1dea3eac3158ea5102a1f543258f4d8d7a1a62752c3ad075e08440198e690d360194a9b42a587ce3bd404f829f2a4e0a94467881d0422083401d950d0b733cac12f8f8c854b0f9c77a8e8b054a3eac31585b90c95357ea7083e68b730f9c77a809f053e549c30c86bd16c6117c377877d1f1a1a5c7458fab078a07d43cf83ab03920eb41d785f70cc6199411d8faf0b323cac028801d00ca027412f84f3058a39a41068fb31e9200cc40981030f9d117e30c86f90bfe1a4a152c3e71dea027c5b1829f2a4e3a2c01d82111036206443d885f07b60f646af950d1e5e0a9475282eb08be3d347c88fd1069e097c2dc85b707390a9630c85010a123f247e886dd0549357e3158d5f0c953bf62f685f70d2d357e1f38ef5053e549c04f862b0076084440d887b07b21f9c40987d11abe)))) (q (q (ReplayFast.packedGroup 6 0x206c43d8f2508b650fca8683dd1ea2122c7b2418f84be1f6a0bbc03b0c2e0b1c10888172632206442f881310724bbc40e818f19f205dc12f882c82ef20b41a78177049609242f3800d055905de1a793871d520f0c1108ebd0cae05dc127800d054d08861d5849f0b02344c3be848f1d6905de04f822105fa0bec1378271069e07dc1cf8657049e202c04c86d502ee19fc1cc839d0f7e07749984177869e05dc15283968b03186424f86630d350a963da809f04420bf4138834f270e3aa40fb83ab073e195c3b28761049e202c75a88c101321b5c4318ead0b02160c68b417787560ea41524101869e217c1cb81e30f6a0eec43688650372203c08080990e8205da67cc45b04be1f7e1a787de900f0b1c1d583a9054a04923efc3ab187d116e28385090a0200ec30b82c70422205c98c881b10f6116ca8985070a12140430b8f351e723cdc36e87390fbe1be43ae877d1e82549432986551b363cc23efc617007617bc30c8d9b1e7a3d04798864989163e0222dc2652a263d0479a8f391e6e186436e877d0e721be20c7c2c70c2e00ec67c8649042203f416383c3013e07dc1cf83ad075e0ea4409881b0fe621ec09683dd0322063c6ca83731b4e355c17d82a10442087c40687cf08b603443ef88069b2b0eac64a46498756192267cc3ab2a263a3c324c34f19290a4e1d582930c923a4c1678d69069e20b2324c3ab07520b6c6b48d6f06e2340a149c2930c91300e21a807e8c933a4c2808f550dba14247ae82db0c2e00ec1088817102a4c643ea87db04be19245ffc75d0efa3d94447c6572a49192604f86fd0e021c8c30c8f611eca18b436086488fb7544c7924293813e0eac1d683a9059e1f6c41685010a12141c14982f919f10a4e5ff861700760eac1d4888f0526099432a848b0426205c98c868319f60dd467e4bffaa1a3cd479c88798c32540a149cf891fea40047a086dd0e7221e4149488f911e50fc1498fdf1eea17bc2ff8b5f8e721bfa447cf351e4e3ce479b8f310dba366c39c88798bde1bfa42ec7390df920b6a898e8e8fb70b3c1d587ee827b01e47648ed516be1f6c09e8e871da20b441d5882c827b01e476a8b5f0fb63b447668ec9075a0ea442e95091dca04f443c829906de369a43cced52a123b9409e8ed107560ea46df83831a2904f602284f90a063b84774810b034e04f242ec3ab1da201e47648ed516be1f6c416d5131d8a1fbe1a78c648fb71f6c74382f11d991f6e1638ed11d9a3b240e081c902322ffc0c681a9007203f43ed8ee50a0e04b43f787f1107221e4a898ec5069e0ab42ee842b07b51f6e39c87db2a263b141318ef10efa36523edc85d0eba368c6ca8ef10c2600e407e83c3013e07dc1a7865718061be42f685ef1dda18b442186d71dc2366c76e848b013a4e1c447882d095221ec3ed83d900a2017c20b84111db1366e24e8ef890870ab4421880a980700e407e8c029b2b00e407e950d0c323b1437c834f18071b3c36e82ad1dc221042808f1490bb03f46018ef12a1a18643be8ec50df20d3c367839d055a20e442e4c0381fa124460186530cae36e2601c613007239fc47e8501082e36547704bff9da22ffc2848c031dd136562b3851f08323b626adc7bb0e4e3436475886f077530263dd83ba98070eaca898ec5069e30fc1318c030efa3bc25ffced107560ea4a898ec5069e2ffc60483891b7d300e1d583a91806303c1c58c0498070eac1d48389072a371a5ffc3ab1a292d7e6cd8b5f1d92027c17c83ab075a0ea476895131d8a0d3c6ca8da10716342a5afcb5f1d92027c17c831f07560eb41d48ed11a1a0bd45ff86f31dc2367c6d484fd06e63ba40d38c029a1b0b2404f82f907560eb41d48cf99ab635741b88cf897ff3b4476483ab075a0bd43798d9f17fe0d3ca868ec496f3042c09b4b5f9d92027c17c8b7906662d7c1d683a907563654a898d0d047e3b125bccec9013e0be45bc4da39d8a0a4c6cec5ef1b3317fc37c4b7987560eb4768951316f23b125ffcef10f3e1e5c0e4810b0dba13cc5ff8ee90b3250fc762877f07560eb47688765069e36825ffc6dd021613cc77883ab0f521e5c1d681a70b063b742458ed117fe16fc37c85ef05263bb43668ec50d820d3c6ce4bff87560eb41d48bff1b460dcc6cc4db985263b126dbc77d07ce1be25bcc34f16f1366e764809f05f20eac1d683a92aaa394c6b08da71b360ccc6db86f31da20dd46dc4e53813e0be41d68b7e9aa31f8443e407987560eb4a8f80791ca639d476a8ee129ca0b1c17586df1d0e0b146a88501002a008c74180c1013e03bc07a8e57085e015c7c84e839d0618647438039038207240c681a9025a1df425287f110f20f7434d866309063b72741ce871da2544c7628ef10cae098c2488e7f80720eac1d483dd10fa21dc3fa9319025a1a0c1c683811b7d39a60ac8e689ceb0eac1d686df05d20afa738c83d044d39a621a8c149ca701e4729860f07560eb436f82bf05d23bb2729c2971daa0ba4aa04079840a0a7c03c8f1c9acf005401180c490ab195c34047d9803603122dcc03d28f513061ee931b0d010a961c68c8c848f1f6427340798982091c75c8855054a091c04f803b01de0b64108881b0fce01e42dc4d5181f63f2242ac2471f0a0eac1d686df05ca0afa2dcc0f51cfd0a962608ea11e3a03bc14b82a5006e027caa082e51eda) (ReplayFast.packedGroup 6 0x2eb654a8b251cfe3aec25080d71c6a3efa06bca95164a1e9c3ca84a50d9a035a5d4c5d10ba6105c219840f00ce3a025b8c32504492a5622a875d164a173c2e3445596e211545928a950b9e2e245d68ba909c22f2a5c4d00d17122ece6aa8fbe9727173c2e9847908ee004c2f7887e97132c1c2458fe696e3115459287a70f2a2dc475d86cd01ae38d42508fbe81af174c5da84c91785034e06980d70f9d2dc654a85cf1cfe3fcc5b88bd109c22f1a5b8cb71164a1714379813896e32a542e885651ffe37045c444558b9e174c5b88db91fce2e4c5e88bbd08aa2eca5c9c77d16492e262a18bc496e31294592cb25200e173c5b84769a8621da25b8c5a31d792c9680385cf164a3ad45e84b2f8ba2173c7294b2780761f741ee4b25964e1e743ca8fa70efe2dc45928045281a3bbc1678f631657042409d4b25964e1e743ca8b710efe3e9c80385d10386072c2e785d31d7606a40c982db05a22cac4968eef1ec616849b58b251fe61a242b7821b1fce004c23f4b27965e401c0e181cb05e206a45934b2fa00e173c7508b7117122c9c59785a50b6a2f42593c5d10b9e1bcc37793a90aca3fcc7ff84f7178216945934b899d422dc4803879d0f2a17440e181cb0b9e3e9c1e081a905d639fc1b48ff317121bcc3bf856505463ffc7f384f70ade2f025c4c5cf1d722e4c5c4837517a13af62d68bc09d73168c75ac59f178d2dc680385cf16e2167c5b64ea19f0e3a847778ead85aa3e9a750c2c71f0e18847508e929d531b7c3804ea1858e1884a204e9d858e0852749cebb27063a4a74bc0d928853a4e16c8eee9d1f4db47774e8b888636a2724d381024d388606c86a729612c1e2e785d326b92bf62e885d31c422bf425e8b069c4317442e984cb09a6388271ac50117973a0c7f94bc98ba2173c2e98e49099238d25dbc7bf07692a562e885d3176e2d6454a84c917952a5674585d10ba62edc2e78bc90f4e1e5436684cb0ce61a3c54a8bcf0512168c5c881eb07163682745c5d30ba22edc2e78bc926ba2eac22a8fe69d0f3c240414e7f8ba2173c73f4e838dba4ea273fc10b09dd395e39c85649ca70f449b54e2780824e6a6dfc61d288136e62e785d31b6f198c23b4da980ce103a3b7c7b30edd369e38381450f760ccc1dd88690ff2229447281690a3a10a43954c2f8b4630ba6d1c75903120daa6d0c7b50e8250d2260c6550c2613026cfc0712811366e2d68d9591de4efc3934d5da992530c60d4b2f965e2caa6acc7c90e79355e3e293289aa751fc3254d17821e4e72685c05f044d33e62ff825a99ef1e843664bff89ce002c1fc49bf8e9e164a480c56f1c4d21e63328696909f09dca59482d8c961af434b480b8e461592403c66308f51fbe2fb934e8fb719bc23e47638c1a39b4a1e820e8ec315ac3b087c90f551d862b587130ac51b5632a86c11e411b46315842900b20fda33fc62b08523562324c3030471177631694a088b718ac214864c873f10ec98b43578fea04aa1aac71f29890cde206841500ce1142152c03b0425091608182cf055a0914109424f854a1774106881325de20e412742a58552546441f881904150a8617594a885273e841678f5c84e3208440a426f8dba160c9d9424f85520a9c2f3800d049d091641c881284431fac432418f83ba51620bbc1030dae13a2080c13d00f204047a28f8d1d3a00ec30b82d30422206c43d818f1f5205dc24888c882ef05dca898f2882ef3a742808f990dba141c7ce818f1f5200ec30b8f4505a6084440a87d5102e4c6440d887b10264bbc40e83c3013e07dc1d682610cae54943ae817705ea1ce437c85ef04423e947ca862d270e122c40589010d020a843228c8882ef195c13085011f321b742838f9d0076185c1698211102e4c6440c884f10264bdc977881d0786027c0fb839f075a0ea438086fd0bde1c8c39c82211f4a3da47ca862d05f2027445e9387091605dc4058d5d066e09c41aa835708ca1ed436881e302aa3c14460418f8076185c7a28e9d05a6084440983c32a1a3ca40c782450a0214247cc88791f41092e3be82498c321c02122c09f03ee0eac1d683af1ac235a46a982a10489063e74e8f4505a60eb41d482f5031e0d22110c5010a123e646cd8fa0831f00ec04f87230e723e747d2862d115a50f4a6e4177891619543414101827a01e40bb810100f23d2416783ab2a261fbc79541019d4200dc7a482cf05ea09241498fc10c2a099410888131036206440b92ef10721fcc98c822110be0c7c07e809f073e0d3c32b818f055a0a9c125824f0ec61d8436882fb04e209bc04c88c1100e06e40ec8100852703f401b809f03ee0eac1d683af2a1a3cac12f834f0b0226fc6858cf71f5e087c04e9483270d092675083ab038207243ae82491f8254343be8f2b1f7206a412f834f03262fb2124c037059e185413282111026206440b92ef1072217c98c818f0443544c795419182b601fa0c7c0fd013e0e7c1a786570496093c1568399073a0a9c33f827104de026436886d50f7e064417d933082ef00ec30b8293058e0bd4108881b102e21ec98c81771d26063c11082490a0214242838f551eba3d6436e8739054a2ffc37c42a58bde18646cd8f611eca19247a8424987b60f74240824909223d9430c8db71d2607040e48f5d0352064c5f842498e723d642188f60844300ec30b82c70422)) (q (ReplayFast.packedGroup 6 0x17449f28fad095631b222cce4702ef3a340258e890c221f5c75f84591db23a8c01d85e910fa2074416817704213a560328e91807a4caa416c04b0bae3a3474487d71d7e11643088ed91d4600ec2f488750faa1c8c32641778b9e0a8c7558ed91d46184422c803b0bd221cc44b882d094a3adc74886dd0dbe3abc0bb8e949d230b1c30c86fe905b184422c8ed91d4600ec2f488750faa21f440e8619105a3a44107825f1d3d17a62e782a31d560f642448ea11d6d116620b85e91d460f9630d804907c9115e2e785d308b2115c6c1482d8c22175c332882c9d4f0a1c06247d780961f5c2f48ea70c3e3a8a3ebceb30fad3b462e785d31dd93ace32a86571d562c947484ea7882e17a47518e8180924b9a3ebce810ce63a34744804b0f4e1e542e785d30fae3a8c6aa8eb71d7a3aac2b786cd0d8238e470d84ab0baa3a9c21f8eb29d7b173c2e9849926b91f5e30885cf0ba600ec75e8eab164a4d74748848104c21f5c1ec4ebd8c22175c01d848b07b221d43ea93169d7719cc2534ead918a51fc1cf405b8f4e1e542e885d31c0a1b3402d4e93884e10747db4e8f9fd215bc7fb4e8d808e545a421c1030dae210a0bbc56f09fa05da745c023002604da6a2c4cb1a893a067418eae9ca351fc6b148af8ba2174c316862b115d38d602b88f28bd317a420e8ea69b730b1c09d4db19dc63ed473b862329d1320e2558db0985b20e41544bff807e4ebc09d4bb3886a23125d4c62d00ae089a5c4c611041d29ae3078f80915f3f6c9f28f22913710d47a647cf8846226a3c6c5cf0efa171a3a2c4170ac51b4e316862b0d873b0c9f28eda8cb33104317c1eb0f820eec9a393d88bd317442e98417086a103c0338e548baf17442e9862d0c563a349f28ea68aff173c2e984230956381a2bdc5d10ac515e62558e2e8aef17442e9862d0c563c3c9f28fc68aeb179c2ef8bfe8ae717442e98e8a8ae317442e9862d0c56145678393e51f5912b62bb8575266111e62e885d31e2e4f947e7445d807e019404643f38ba2174c316862b1e364f947e943f18cca1a521f7c56f02ed0a9636f810905d60b0a0b9d2d51ecd035e7cb82cf1e1e3ddc7a9830325a9026e30b82a481332394408405b8ba2132470b404b80b63ffc02585d5200d012e0258bb280b7012c7df805b1aaa401a02dc04b1f7e016c75d93f1090217442b1843f1fae3e9c30f8e831fe61e743ca859d1db24b14806877f1fce1d942558edc80b7012c7df80d70ba253cc2b28e810e7205647c3404b9f4e016c777861700763a0c7f9804b09f23ffc2e885650e723e1c27e900717520b5404c900d04ca084c40d887b07b212045c440999d063fcc02584fd1d42401a02dc04b1c6a3af2025c05b009600e401d8e8f1d75016e30586130c2e4034777805b012f0bbc9c1405b83a21e540e187a31f0e016c18c83c101ae025665283271905016e174940c80972ea47418ff30ba20f6c43e881d1dd2159439c8f8700b603ec07f81031d763d8c175813b00963bbc756821080b73ba45d483db10e611747eb85d10a72225c7418ff30792173c2e9805b1c5e29ac72084e901a60fc436987cf012a025c04c809b0bd1025e7418ff30b9e1744720851501ae05142e98e2f03ca39443fe84ad0bae1e3204ac0d70b9e174472081450ba638bc0f28e51200e02543fe88bf27b2132c2648df1161e0a2472240958b9e174c04d8fe700bb12749ae405b9dd22ea41ed887308ba3f5c7418ff300b601742b9857b200e3f9c7688b0680bb17442b287391f0e12ac06b81e5112e1f447418ff3079239447f38b251e7e07e4069809509ce178436786d707f23d8c04b86d300ba4c1204bc5d10b4616947218c2d0de21bcca268d87058604247494095879213941f7405b9dd22ea41ed887308ba3f5c06b81e50ba214e443b931925ee1f4443e8e831fe60f2472887a70f2a173c2e98e2d14b6051428a805b0f9e0fdc04981730bbe18bc04b8fe7164a11fc23c8f3f0cc6025480686cd037238c424e86c3200e15c4460409782e6035c0f28e831fe60f2472884830af215bc04b90070ffa3a843c6900d0f7a1ecc33e405b9d063fcc2e985d11c5a145427280d7028a296c0f283c91ca2016c1f9880d0ca636e43fe81b9117e22bc2bf856f0caa401c2ec900d0f661df4719457f8e8a39447f3857f164a175c79f8659118136e62e785d30ae615ec8038fe71da211da2f4c5e91fcd36c602f863307ed11762e880d70aca1ce47c38ba91dc207443d185d327ca110c78f831b1d02056402b8f911d76132c96a8db91b610fbe2e785d307e20fbc3e7880d01261174329847f1fcd3bb6053847e9dd33ffc06b85450ba2336a770c0d70ba2158c70785451ffd2ea62e884171752158c7ff4edd8b9e174c71d8e250ade12647f34ed98092186ca954ed18af612747f345e9964a3cfa04bc09700b611942f4800e9d9305140f285450f663b169f785d89d7b4db475d4eb980ce4dc275ac655091a15bc2314c338ba2174c6194ba99752106c7eb4dd38bda374a750c5cf0efa12942e34e4789464fc26dcc2f91ec530ce0338441081d2f4602792dc97970f74a1382a4978717fc27a4bbd804613ba1abc35710f92eb62e78c330b4a391a592c5cf0ba602c4337847e952b1b7c16144558036030206bcbad1fe6173c59284550eba172c54a84a1034e035c7df85011d75) (q (ReplayFast.packedGroup 6 0x34e315862d1c960564315862d08f21fcc2b88435006a055c2ed85e30bca173c2e98e83275a139c391850101fe0f6c5da8bc110e621f443a80d30fea1fa43ea812700fe19440b885a500aa1ef498547f38c5618b431287f310762cbe7258841825618ac746822b05aa3e4a3f9c5d10ba610fc20645d785de08620abc5d10ba6393c9f28e4c825718ac316812b08f220ec0ab42ab9e160194324412b8c5618b40958e8309cd04ae1f985d10bae04ac2a28d868257175c597861f07e60aac0958bd1045504ae316862b115e10f430f83f30a72176c31280330422206c3f987e700fe39bc005812b02ee01347de42ab82ae18ac31685e10c4a30cc78593ab00ca192417b82191e9e08ac08182ab10821fcc095817727e24dfc75bc0bd027104ae01b812a8baf2cbc1f981570c5618b42ed82ef05e208ac2eb803701fe53ec0ad88af1866010c759cf0b1cd301949954e618f4e1e543664b2f8ae20fcc2ed8e8d165e08aa6c0c877263219f260ac2f108af069c09c43f38c5618b474183f309ce13e42b843f38c5618b474184e709ee0fca0abc62b0c5a055c23c845709ce305427b84f91d6d3056316862b1c96055c23c87250f461e5439e8ce0979b069c2e44b2f807610c4730445788ae39fc0bb44e99e9e4f9477d445782ae18ac31684791c9605743d187950e7a1c942e88bcd0a762f120abc62d0c56392c2ed8eb3165e055c457845702b2139c07f84e90ae2305472d8b6d05d208aa60ac4ff07e513a607f85011cd1139e2e885d31e264f947e5445788ae05da0abceb3165e18ac2b98fcb08ae175c76e8ebf0c5a392c2ed85d129e615c40ab881b10f61d141ed4157965e18ac2b98fcb1dba3afc07f8e4f0a7218a42ed85e10bc617942bd841707b63054439887d02ae055444b87f509d2139c096851d02e2229c3fe80d31b020ba4108822a9b03174c6c04ee18c420ba49e74edd8a0253cc2b84ebf9d1a00dc1154eb38c5a18ac72584570bae3acc78581d10f460c6431293ab0c5a18ac72584570bae22bc0ac8eb3168618ac7418fcb0a0213fc75bc57107e735541f94eb38c5a176c31285d10b9e174c9f2840d26e215cc77d8e5d082e10fc00e80fd02b215c460a850109de3c4a737c5d10ba610349b8841700a201fa457c5d10ba639bc9f28e5c88af18ac08c8e8d045617449d685630e46105c22b88af1d6600ec0198571087e539c7374eb3882e176c10888150faa1b043284eaf8ba2174c755d3e51e05392e2e885d31ee64f9477f4daf9cfe3c4a6b8c2e31655240641e87e28da70b8c2f4c1090aff011409d445980763982115c5d10ba61b4a06bc1771d1a012c2e78e7f01ae3b8c1518e471d423b7c76b8eeb0c1e122427e83d510e620f444b83ef1d960a9496a845906063b0c316822b0f3a072ca5a836a8aef029412c422ba5aa0c0c76182f7040609b46b8822b1cb2014407a93b11b0511660bb92d5054a1e740e881cb0f460c6c1b582258cca11a206bc1770096115c06b8ea1044a3e0c16a8fa2844b391c7508fbb007639fc7f7861110763fec27c83db10e620f475083f30f3a072c7d182cf1ebe0a9496a836b05ee0c0c33280a504b2089478d40d788ae012c30881770b9e116415185e90afe15dc7d8803b09fa0f6c439887d107a207448080d71f2e0b3c1078f5304be4b5479982f70cca0294112825892030b547cb45e98b9e0a8c2ce804b0c2239fc7da85e900760f64439883d1202012c73f879d03963e6c1678f57054a4b541b582f7060619940528f1304b218b4112c26d044924067bd82d51f3520ee39c93ac8aff15bc22c804b0c2205dc2e885cf0ba620ec4808daf1c0e15fc2078e3b00a217547db8e7909963e422bfc56f0baa15fc7e74e3b8ba2174c6d44daf808a111c22880672655360e022879d03960424152802d014a0daa480c4fd120120ee22b8177008a0b1c9d68739027604243c6c78d05960b547a3478d9ed60b3c7a1445782ee012c22b878d0e4639fc2e782a31c8e3a847d88fb51f7615bc41d8d831cfe3ed42b781d10ba21e8c2e785d3090a12ac6be8fad05d60bc49f28f4b063a3dbc78382f91b5d360e2e782a31f6215bc2b88611090212ac7d6864d118e233c97b8897103a084400180050066119c73585e70ae613a4480c4f71f6d20ee2e785d31b061bcc416ce2f0b5a38ea3c6c4570e46012c2e782a30f19208627e848912011e3601d86110422206c40a887b0faa0f6432684810aee1e3424483f288af012c30881771cfe173c22b803b04220a8c40d887b07b20f6c240878d0bd213f43ebc4831fc5115e22b81770096391c3088e7f03a21e8c2b88fb51e0e1f5c18d8f6f25aa3d2c36b810305f20aac41d883f10422064114800104211f5e17893ad18ee3edc2e886cf8a86156c5b7445782ee39fc36784571c8e3ed222bc5d30ba24f94367845702ee173c2e982a31c8e3ec47b78fad0fae12947dd856f0956334a3ebce471f5a173c1518fb100961e347dd856f0fae4eb47db47d78ba2173c39285131c951b3e025861102ee39fc2e7803b04220a8c40d887b07b20f6c240878d0bd213f427c93ad1ff517a67f784891fb9115e025861102ee39fc30c85cf05e2116415185e9078600ec1088813103621ec1ec83db09021e3437f86cf08ae122427e8fdc88af18440fa83f31fc6115c40645e98b9e0a8c1788fb10ba6) (ReplayFast.packedGroup 6 0x9947cb46498c3e53cc74180410b9e174c73b864902ee391c1f48ebd1cc23a1473e8e730d8212ac2b78e388c9353cc02084e71db23a1473086c10ba638c42558ebd1ce517ae66784c919bd179674a8e6a8af713245f045759142238a2b8c2d90421158602083d3024e0fac2bd8e95089513963dc94be88f311e476582db1e8d11e616982d11da5118671884cb1621109e052827704a90f0e43a87d51cd9049e02083c501a607443d184271e2e118474681771d8639fc0fa86111e26049c41d831b25aa3bec36b84791e0e10742b880d704223c8c40983c3101911e623081771cfe3c4c3d387950b9e3af46aa8ed91e1e1b3478d8f230ade1b04675412783a21e8c41d8eff06360b2c093446189ce01042308f07083a15c430783db10ea1f542138f17275a1c8ca7c44619d063c4c2f284e7084e3c5c02094f31cba00c475e8f0f001e183476c8f22801f01641e280d30ba2173c2e984ab14b638b471786d109ca221c440800f08c217aa213c041084e15842ba8f070c92139ca7f84791cb919262e885d302ee39fc75e8f131e1e144c2558e048aeb1584020842701a6183c2b886491d1a05dc76181f51b5e0f142e8851309f228f451f83db10e61f4444b857507f2203402886d71b063bea324c5610082109c2e884e71d063c4c2898e0e8bcb17442e780ff01fa3c4c7298efa8ae300ec7468ec28ac3158402083eb0a72111a2b0c5d51aaa3c6a273c4e70c923a0c2b082db05b215c47da8f6f09f620ec7db45719d0614047cd45619d06192427380410ac215c47da84fb0bca3eda2b8ce83006e18442e885070a023fb472b85708ac33a0c3248611008217442b085070a023fb44058f708ac33a0c32480370c22139c02080d303a217443d18f071f6a13fc27d8fbb1f6e20ec10888150faa210439185610fe6105c18c864b0dbe1b043614841902a1f5430880d3084619323f9c06501a617442b084170c9608e436085f90d870d447e146498c92139c0208e831f6a3b8c30780390a0e18847f68097042e15c67bd85711ced025e31080968c93139c020850109f63b5c7db84e90bcb0fac2e8844b0ac5178e31082ef16bd15c69d681590e4623d2274c621042d139e30f84e729d20fa42b844e78082139c1f485711d0613a427f8ee31cee1844019842900b2178c03f815910763dea2f1c7e30fd21f4446786d11cda12ac7fb8fdd092e2e4a274c5711dd639f430884290bc61fa44678e6d09d1178e41d85e28ae33a0c2b844e780820fac02792e709ce113a2b8c5710a0a13fc7f645719fde13ec7fd44e780823a0c273804f25ce105c10283d30bae35542e885650e46034c32688cd0fce15c427f85e39f06145473e45719b623dec28ac0312a69139e30684e71aaa13a676c900889cf3a0c27f8ed91fed138e9cd86cc8983188c0278fbc88f3056c5ce404180823a340ab43f38bda4d120abc5d10ba61b0a020c15702ee010473f84e68787194c32a8ed11e1d01061e4815707e605dc02285d10ba601042608e470c3e3af41f492e71cc20f0c9f2843f1e36175423c43c38b9e3f6c1e18fc70ade1b04722404182ae0fcc02088af0c22034c2e885d3086a23b406b88750faa138c9f2839f1fb5138e02088af0c22034c1cf8f22898317442e9851487e705dc3088041115e034c2e885cf0ba639fc27383f327ca138c7d6843509fa035c7e984c11fb5138e0bb8e7f09ce174c2e8861107e64f941e48041115e07d406983d31c8e3af41e18fdb1f8e39842b7865517920e7c271948487e705dc73f84e7008a010445780d30b9e0fcc783843509fa035c78d8f230983069c2e484811d590fce785861f07d24b9c78d843f09ee11e20abc5d10ba60fcc23c81571d06139c28084ff07864f94783843f0c3e2d8c20743c39f5a35547e9415782ae0fcc23c8041115e396c260415781fe03f41e184e70dd2055a260c83b1c950fce02088af02b61744095cb450a762d0a020c04102550f0e2e885cf01f603fc27a84e6808317442e993e507863b0c02083f30d824e6c79143f38ba617449f283c31d8630cc783857308f213040bb85071c76105c307803907b621d43ea83f30bda034c32387251c960bbc9e743c39d0603d4260817709ce174c2e893e518663c1c2b984790a0e38ec20b860f00720f6c43b931910fa1fd443983f30bee05dc07f81f525ee00e430783c301a63b44787848309d23bdc32d809d101a119c272856f15fa3c6c2528f2304c21b52274c0a5294a063409682db1e0513062e985d127ca38ec20b8c331e0e15cc23c83f30bee046473f8e8d01ae139c7618f2309f23b4401d84910d823c3c26082651e05085e020821687e73ae409542ab85de2d92115c03d01ea022a095c03d1d65034e312862d0c5604ac06988af1d723a3411582ab07e6055a155c6250c5a18ac06988af1d722cbc75c82aa81a718b431584e91e16034c0ab812b1d1a08ac1678eae89d318b431580d302ae04ac2e885d327ca3a3411583f3859e3e4a069c0d307e614e4315862d0f2a1e8c2748e4b0e7a05843928bc489d313a409582c70dbe15c416d8215045515c6316862b02560b1c31285d10ba63aac78583030582007432444e982ee04240228db90255055e2e885d309d1034e315862d08f220ec315862d025607442e887a30ba6392c0698e8d02ee08ac165884127ca0c6c093d2d51df5))))) (q (q (q (ReplayFast.packedGroup 6 0x36142658ae09ebb2aec2648ab29e1f120c7874f5780da08e27a9cb4919560c9c6434f51a32240cc21a916e9e9f078ca114f4d93220c727a3cb3d02362f727a2cb490a9e337a7a0c6770cf2380279fcf3d087210ac8124f3da05a10bc8b44f3983120db2246c48d22fa45bc244918e9e6b01c49a74deb898637aa799c73906953cc69b480829e2b01b478a4f2d8cee19e46664f2980ae3ba2792c62d1752385640f864a96132c2425e8b00974b38545d24f2391ca1c9a790c70902864cc278fc06500c60c7222ac01108a93c761968c4096b3150c5ac4f17866230ea6a6cb5b0a8a3532442c823110a4cca78ac30904713c4e24590289e1f4d348be4b5186522d42785c03120493c261958c3c9e0f30f4628832b16613c169ec93471c6d3c0e9cb807c9dff1d249b24efb8046030277cc10f09e92fc60908bf09def1ce42b54eef96621514625448d9dde45ac24691649ddf122c24a91789dd300d47744eed89963502774c07d1dbb4da44624ec382fa0da275fc49d2699026604c872a9d670d3c91348e3814a0312423c84711c53abe1828ead821a0b02755c36b297206140644901806a10d402b8ba9120201f2747c03d01893a166278cc90cf633ca73fc42d26e9354e6a983d89cf332bc1ca8bda9b4f314c5e9838d1881238e47187269087006c12c43c98792210a122c6d70489345e7418d168e8f15243a348fd8c2623f21f7c4fd07dd0e7e306839e8a8f151c6d34d018f5e340273bc60f1ee139be3d894c69cdb077ca684e618f66524a47dc54311f522660ef88988a7b185c29e4e5d81ea52922b8c0370ae1355e1d58d569cb70bc4a754e4f8c1a39b236ac60d0da939361d38f049c2b156c70a4e4b82ea5092722c5a726f938be30b8e2e9c730e249fd4b8980662e221acc38106b107760ee940e917b1704a0341f983f222f271bc7c1076938c6070931e972f173c5cb4e2f80760f625d9c60f176538b602484992725385e2658cc09c1f10cc28383da9b73167ca3e4db188de039425a4daf80ce110c9ca4d9b8c1e361e01d82109b071c7ca4a4d758dbe0b9437f4d018a9a366a17fc70905fd2f465e48aec979b05fc2cb4b7596ea420c20c907a9797199c23f4bc989b2135c2618b08978b17042794b938c6a10425b2c7a90f4217440a7853516c701ac0ea4af9899e13642618af896bf136426b84cf16012cbe2a5855917692c4658890c7059e429a588c2db05a244fa52dc1ed01ba075251eca5b162228f4211907e96232c4452dc42f14b52c4651e907695fb18b41134ac19582132c6804a5b887610949464a3d885a1064842494985c606a24a3c5d301c2075247ac1e302c922c60ff83cd0c7a4d4244cc5a50bb116f64a389490c11049e2a1812687df12242b783ef0b7a22c444c48ed8a9e16bc88148af85320b72443c66f016217142e1847c8e4b1ac430446498f3620922bcc1df0f8251ca2b0c6df0df114f601d8bca89cf029412d445d83de0f021e1c4fb0a0e1922093c7b92981016e4379342801f016c30f8e83001e01046aa81272a35091e30f951a824f3af43d387950ba2174c25186cd0baa3fbc7f190090d8212ac2898e36801f016c6aa8ebd1d06003c02085cf0ba63f847fd8fed0ade3b6473090030d8212ac71c405b801e01041e280d30b9e174c74985610c1e139c746817701ae39fc1e1805b1dce400c7f68f5b03ea00ec36b8127101a21cc1ec848109164d747f041278ca619547688fe080b70f0c27381771cfe003c0208e9301ae15841f584471d1a05dc2bc80411d26049c1e2845d00b63b2c77188870a261b5c08184f9048d016e0bb860f00761c94439887d10ea225c3f487d529f2016c6ba8e771cc6144ca7b405b8a7a016a392c5cf07b20f6c2408bcd0e4915e630780411d26049c1e285790ab61174a7c88cd10f6221c01d854f07b5221e72c8ee309f223b2392c4f90a063fba1e1c04107d6003c749856109ce3a3406b8177024e4b541818e7f088e1e8c3ca873d0c1e3a4c3928ee7200600ec1e193748e4b1e9c3ca85d30d9a221c3928e1c910f1e9c3ca86cd0ba23dec7c5851310831b0470b480b85ca0b023a2c4c91a55139e2738e95024d139e2b084e7001e0104749860f00720f6c43a87d510fa1fa443983eb0ba211343a2880b0a8a383a405c7d10072183c00780411fa239e23a2c00f00820fac22684e71d262e722b0c5610c933a0c7da45618ac201040078fb70a26139c74985d11c1e15e602083eb088d15860078fb700823a340bb8ed71cfe3ed428986111f6e0104749812707d6174474a8e6b089a00cc707854f0a9a23d2007c5d10ac215e43248fc3001e1d1406b46c38dbe1bea2f2c03726120842007c5611d1a15e476b80371d063ed407f84e70c923f0c30881270082173c1518fb10bca3a0c0078fb48c93158474685791dae01042e785d30c921f3c7d88b251da24d74796865309020984a8246498ec609947c7457980821e9c3ca85d30c9210a402c86c309ce00c42bc86730c1a1b3473686c1119a38c43f387f3899601f22bcc6c30c3e3a0c27380410b9e174c1f48ebd1db240247f48e8f0af11b0e020864900b210a430f8e8d1d06173c2e980d71cc21b0c779803307d23af48048fe91d1e12ac3688e39110e136c3f4807c8d871924746860d008239b446388cf0fa2207436884ab0c1a3af476f8033041e) (ReplayFast.packedGroup 6 0x10bc8f54dd78992375a9e5d3cb0bb123b608e88ecaa4320bc1344de59bca133c6ee551983b25172363c7bf0d8d545623584b4aa170e241b98d18aa1308fc8e55507889611447ba8564977f156c2a68bbeaa074a6c93f92bd23f6461c307842d04be06b29d3c0b501764b6a9b2d3c526ca4e9a28bc7070a2d2d565aa811d1a594976a81848f090a4972a81d2710906498aa7dc3cd07961122a7cc6ef16f53dd631a8f74a9db211445754eb8a9a16b4a48422182860882a73c99106a9539602f8228a7fb16ec9fe49b58f5e156c4da54e18662156c8b154dd89c243f2a6dd0cd240e0b4c8a354c5a98a00b208ac11509e52b4e56994db15d20cc454654db865a0cbc54c4ad398ee2b4c1998a8895d752b457c8aeaa7df0ac49f7836895cb00f40444a8b95ca2a2c199832b15c52b965748a99064e2b92a68c40900e553261e58b751431531e0de831a946728cc51b84cf14993fde3cd87a11fed4eae26b93aa9fe716d47f954c58f521e9c0868f70a98717f430186baa6630f3499854b18c6a1052a4ac3fb0ac9524e36f82c0a6630f3c998948981c212d2a42c035006600c4851548381ba01caa3ed18b253e185ca3e547f80664cbc1055083a8fe10ec2119082a8ff425421292a6a8fb425c8c58e35238d2c860f581df03ca2c82a3dd47b086210f4833547ba4ca10cc8395475a502498421a906ea8e716942d78e10a127424c21d92bca8b3360c5cf544380460b0a805c635081936ae0a281431b5529e677a900a947f29e42ab8543147d38166fc84bd1c0929e653c8541149128ce26184bd146550d63098ee8a66317ec9984fcb814602840ea4ab39f9650d4559544180920302a1ac4bd156150962618ab2a84701ac20854178cd20962a07cc6d097a31aaa04c5b31985501e05681d4977f150c5df53fb85624e9c9f7c1c506314f3e008801b01914f3625e8a20a78301140648023026d4efe3d7855b0b6217629b8c3330ab616cc7825305823a16ec3d9854f26094c2e3a1837f1cc11556199855526e13bfe77f88988f0f1ee43c34fbd8b4a05c49854e6d8b6a3ef47364197871204742d38196a5cb0514383855506624b92600c11b024230029dac11d18dd4eae2648b9aa753011c0484f23888a129a761d07703623c8a15cc2b91d853c8e08e93cc9c6f0cac2ad87b9108e0e0c4348e36908f1c2479142ff908e0bfa9ccc20306390cde19b84469387153c2a58b549383270c4e08608a71b513461f53298f664ca29c2c4d915894e0600f8410a6ff0424a834fed8b5a3fb29bec5f90bfe1aea0cbc1d9032e0eda9b8c11d03c60e342dd88d1032f21a443687f91006065a352c1430e121a929b5c32d18ed2fb62758b9697d72fb45f5837319f52fb61c2836f17d94da618c8317029a4d3a9b2c18504b1458e3d9811b0b6a4c127bbd1631eee2d6a9a3c14320ed4c063d781df26014cc630086ba879307ec1e4532983ca153c09085ad1d8934060f28d00a64f197c34a531f8c6a112a98bc17d05620da2984c1ff04060c5a983c6690aed4c061c99300a60b07642ec88b9116e1fe44008197832e0592980c5b50f0f1e1c2ec52ed87d60f4c22651018cbe1a5a87bc033265e2e22392c6b50e49352688084f921ed34ce00c80270191154e3d487a725e604da2a8c5511a662d6c2a98d488aa315442ae85551a5915465aa855116ad4b9609086a4a5bb011409b52278a6614bc0a784109deb0f441e6852e9a1f3bd468751638a9a3ddc5ab5085856a0c6283bc54f03ca04749f793bca0531054037831c883f45cc20f916ca01b19146274bf197e22d3c5ab81231639402e34e85348e5b1b7437f47298e5a1e0c394500782fe13ca801c0ed03a91436091850c9fff16ac2d68d3c958b2b242618ac48f0f22e445b88e511861c9c3c3938c9f4314d47d0852e9ff702a412c4d2f9a5234446958e4b1a5d3fde2cd81c50a6d3fd60908be29e9f05147a74ba7974e12f42678b9a974f2e642618ba69fe751d43b64fef817a2f727f6c3871e093f967f284cf098634da7f3cfe706660cbc5a74fe796a60cc467e4fe59a5612f46944ec982423b227f0c5b103ca30c27eec5c50efd3f6e08e819a9fb3170ca0546a58d4a1c9a7ebc023003a03b27eac2b126213f3e0a8831c9f97134c70b4fc9a8263cd42254d8b83b21ebc2da855b186351d43b74147828e146a5fecd8b18622ff26c5c11b023a362a618c12118612fc67e48bf117d53f2608d811d1a053b262d68ec89f8f136c2648ac89f7f129434c4fbda6a617627dcc7b919e13ece2a28ce89f5f019c25a4fab8f6616b42ec4fa983da251a46bc8d702d13e9e2da838d1e093e860a584f29f330ac49d34f97838a0c727cac14305fd3e4e0ef837d27313e2e2cc859303064e727c4d38511e93e1e383851c9f0b050c0b24f83814617d42f980b927813e0621a842922c50f7601d83dc9e07016478195369ef74bcc0a94f7986ba075269ccd4b0b6234e27bbc54f0ab63522743c0331d0d3dd61fd86ba9ee752240b24f71822207527b7c43b23c13db628885689ecf06240c084f29ecb00cc5c4842900b24cba474c16911d21c9a7b1c15106353d8600e8088835b00ec0d64d0b8c66342a7afc55b1a991f7608784f2835b1f7471741ab82e2505ca4e419d897a33220cdc19b035606720b5c037041d059e0b581ad02cd065e0d881969b0b)) (q (ReplayFast.packedGroup 6 0x18d447e8a17260e28fca9e86090ca60a341d881f1273e03c42a990c905ca4f141cc8a3b2046409480790332aa6407a51dd54f1a310e661cc8a43006a291a1ccc033073238bc30b942887330e64308861525410e660199561235a465c1cc919c942f112c1e686f30dde1ae41419545003e00a410194b1026e13cc50b48fd846e112a065c6f72a3628d406581a103da1bdc37986ef032e1ea422588fd147628fe3019506947715941e680b3017207b420180f126b123f61e687a90f4e1ae406f8b7b03aa007c29394b081971bdc35d8a352a6634ccaa293070dde1c949e793451476065c20b875d058e03bc3cd844b0c6a52c430480cb0a3e54d42e486532782166c2b681bb01460a3406483b1273e00bc1728a3f1a32408c8129033203e357447e4d199a32185c7f88d5d890612448454d19a0ce420481e904b0c2a0e661a78398947f28fc5218a47948e2e9e309860f2321291e5238ba700ae3ba4241849122f92e9e88a911d221a120c47e4a47a142456428085ea9487454c89b916d22de448c1a786c104c6346251fca3f1483184430a8617254128feab0932f04220024409881b25ee21ec51f8e2f26ea120c8e14a3fa37246f42438466947718dc51d81ed2ac928ee0ff8d33279e55145194a358d765502519c637269d1aee37b81972202128c22886f701ee065c32f910109464d1435d86b9051a4e7c1a095068d77128c0cb844b0c6a0f3407880bb017a197c35d82830dde1bcc304801f040652c42a9851f142f424c17a46bb8cbe4c7c35d4963a35609848c9493b892250d2470c5370ac9222662784d1188921064448464881b184471a4197948e28cc05e840d05121aac354879b0f261dfc37b86ef0de616fc2508841147a27042b588410de62e9450b8ddd11c22924a64893d147625940cb8a4090831ab41e68b93003e3772206c40d0dee4d12394cb8b0a9e3762206c40d127628cc05d80b5017a291c07b80f101de1e6c3c987a10efe1bdc37786f30b7e432439482830d661adc2b594f9244e28fa394c7930f361dfc25085bf0b3a1bcc37788410f424c1c14694c3273e37fc5d2831f2aaa29e439448418c6e5592394d47d1c3a35743dc81df0bb222e4472872929822102206c93b148e03dc3cd87930efe1bbc6aa8a3d079a18d42068b931bfe007caa2828c927728cc05d80b5017a291c07b80f10f521e6c3d386b928e24cc414686f7273e37fc9bd953d25ce0c7c1a085bf1dee2e940ea8141146a290c49d8a3912c61ef483b4a35aac63cfcaaf826509ae2732519cba71b921ab45198ddd146a12f45184ddd8dee1bbc9e14dc9974e1ab4355879b148e03dc3c9877f0dde50acab3840d1479365e1b9953a9a5f295451884d11485295626784d714a92e9e379942b174e1ae4141827b2ace291c3cd8793174a55ac9a5944d0efe1bbcaaa859d16ea34bc6ee4ba7aace291c07b80ef0f361e4c3d09331260e0a3437b939f26f60f8418f83410676167437782e5174a4f14ab494c3174e4d2c05c80b32aaa29e45ba8e1d1b9a38146fb8dfb11f637225d3cba51fca38745d38d5d0f7207942ec88b9116e239440087290e4e3e4c3848d96aad30a349cf8341174a1bbc37b934507c24c1c35886b52a7a5594ab489c11462290c33c947caadb4eec620556b9a6654ccaa241978f76065aa81c6b126925222849c7a11aea0d241aa8151046e0c7277bc02904064f140c54e09997613246594dcd89a212f47044a6f9962134465d4a478de629ba51fcdcd147e2dec523854d1471373635b89c11dee532451d93d512c929be76c8dcd0d2229bc05e956729f228f413d84a527e62e942409092a9f31ae41e68b93003e53e2537d5671b9a129405e869109023b64364865f27e603dc9839331051a4e7c3778341174a29bc8494e139c2613247015093aa0632d42d78bdc94df28f484986350c12135c53785af12e555a626b89aeaacf1bcc2b54ef78d6e27045bd8a179472285c9ea89629bff3bdc9cf4dcd8d92197c37b869696cb37dc2a68dfe881b10345c98dcd2aaa161c5b2556584fe0a3411a833b273d37563178dd4a1eb43d4217901aaa4b549481e842d2085549621d95248733084440c885f04be0e62ab1d56320e610b48335563887610bc9324b7d86522df2ab0c057265d557602b955caabf4b0421d9096aabb1854997555ba14e05648a5532f80664cbc1085559a2de47b412f92669e63231401a8f30a8fb462c8ff947d2aaf097c94154c584065312aaacb931b9a00742795553807223f613188fc822b1ba408a554f8076553601b9014a3331854108511ba23609848cc554ba0ea4a248b09267006a2ecca1388acaa9340e41309020aa8f47341309148aa8b1bdca7c4bef97de304468e837d1b7554f637b953caa831e6c3c9877eaa7b1bbc3924de59bca134426b8dd4980f20cc74b4bef97de0e241b98d1097df2fbc1b88c06aa7705bc0c755358f361e4c6d185c90efd343e1958da496a3343c5a88b5a8d4b0cac352550b9c5216bc6134c0b8f521e9c277c10f09dd2fcea858bf306e2302aa99c017004a03226eecdd509a237726e6c7a10c6a489c8054d2f83d64eec3e093d9116a22fc454886f1a5e0eec1b88b8306663732864c7a90f4e1f726f5c2f92191375e6f58dd71bb937ae26b8deaaa631efc1dd552b8c2e06b2a94c4c91be9549e29a8b9eaa4b) (q (ReplayFast.packedGroup 6 0x120c4628873107a2ea40254b25964a3cea768d5b11fa63ae42fb8fa31da23f8a7d1d5b11fa6012c75c86252b5e56a47dd86170076120ca768a6b10ea1f5432586c12012035c16d8fa2ab633cec007805f009656bcad48fbb00762c947f18483095629ac99288b2ab5f56a4ad58fbaab5b10d402555ab885a012aad4ced9279340241328fa29e774f2479d48418906210471754ed8ba2174c2418dff082e10642178fd31b5239f29e4c25f1f4530c63d98c30a78f18445c4943d08b522ae3e686cc86b30a641ac8123114753b442b47838b6a077ca4847818b3e36e4a2d93c88bd352ac0be85e9035115f63c1878109c2146c2be88ab11451ade1d786b70f550a860ef93c6830f0a849884183830e060aad3c7c50e9e1dfaad2c6190d25568e19f845c88e71d4c30484730b31568636d86dd1799567e0c4875906d123e647c886f0e0550cea198446ab3b1864366559b889615aaac5c5f50c0e1be2ac3c3cf0c32561aa19d58b10fd060e0c1802c8c9307140e686490b350edea1983b6977b2ef43045599896612d43d081cd0a6d565e3a7859aa83f0624a0f475786820f023a9c7530eae1822acac6ad1049564e07084b8ab230134973558f802e00a409b558d84ee3cd2ac5c043089d562602380c0ab0f198c3044895912a220aac2c6c90f55560e07a808e9127224c44555818d5a55fe3e486ccaafb029c991557981ea55e2abdc01d026d55e62209330aaef004c0435575814e01140625573893e55c605380c4aadf069ca43556b84da0a3aab4c06704555596052802ca95b02840538824a67b128c0634df5821600b2616c65508cd226e316805710e6226c41e94a0849f1ab499e94b284170be4105824f1026179c6164aeb95d652b42658df4aabf1bac3788724aaab0eb438a87aa8fb702c43ed555380e255527c0c017004a031220fd5531f02107aaaac63d0821554e8189025083a409aaa7c6e3057d1b8637286e10f55551644a8876aa7b1b6c36c87aa83b7076c1ca8198aa770e2c3815535826204cc9f0537983ce0dc43814f7f81b24de27becf7f1efa0752a94c1eb1ab5541e388870f0c1153e633284e6a9931f2c1a0845ca9871bac9f3472b8e0e1524395547d90d24d0a6adc7071ab53e1e0a285491f0d35be07586b91ade12da686c74f0e961e642af86f11f4210049a841278f720cbc6868126a8f70feca5b4bed86664d0a5dec02508f9138e07a8bbd01c21ab44128e310ba61f140f680bd01720a24a6184e30ba61ab4a3d87c50d9a0a8c35687c50d9a0f94080868b079a2e5ca3e8bed0a3e532420393e6a9930eb472d8d591326236c6e454c38f4a18e4a6192d326920754a2b8b96a9871f1433186cc977b1ab43e28bbd0d9951ee3e288e70f561d3c9a44bbd8d0a1ab434780e1104a2ef45cb9348977b38c41e683fd0d16530c9a886850c121f14356868f07f6038441285d30dc21eaca3d8bbd08f9530e3568e310d1e0384412868507f6009423e8b970c0e00a49ce547b9c620feca3d868b1db251f65cb9345289e0402a3dc6ad28eb1f1436654578a5a01bc20940838e2614d2040c083000202029c0c6390f554b6631192e69b3307fc1404d6fa71e0a026b4c06b081d348630c8d990d29345636e84ec9a0734846b48d0306de34526b4c38306e235a2690cd2125b235ba6bcc5fd270135aea2b8d6b071635e2a2bc3830722377aa1ac5ed0bee1a52a14c08b00c2019c25c5393a3224d9e897826322bd4cc6033808aa63f076c1ca81aa9e9b198434a4e218f361e3c366412f82a2360c9868f351e9904a671094ae801f003c0254005825e00140944df38f7a1ecc6f94c358b5e167c61a4e0f8062383a47dc59f11f52e9e30b8ba6a10b1c648424f9586563e52975c03311590ae63aa82b89fb31d3c7ec4f638e3e3d8a79ac63d1e693d7e1e692ea9a9b1ae4356828c96b335347af8b58a4731ee42ec43d5a6360f528e7c48724712d5e5ab85591a59470e24e9392a37b34dc2648d3aa3732f7c6488373194146b626b84cf0986388a8ced2611bfe456a7f8c065146537fe30b803b1fe106760ce84d11bfd032e07a80caa32f18bc5ed513785c20c7231bc63704691b1e3639530a22b327c65e832918f9432664f8cbd06662cf27d9c55b1f65424e15893c49b833704825cb430ab633827f2d14f04c247527e4c6550cae473a3a2c7451a613c46308842900b24cba77bcb3f19420c9c63f4e1d98822cc41998c50920341948d592431202496a702ce05189d06760ce8cd49c0b13246234dff899233026e4cba51a4b417c21d925491bf51eca3a46c791be1b1a68ccc9f18860e245ee4ba399e232ac1998b48948f108c8214a43a7562e8a2a3c1e30a8d28fea948dfc947702747884a3597e6349209fc13f100d285e0f8939e8d77186c8804399879a0f2c22542218136185c01d9456832f4d9c66240cb832e032c3cd87930d7603c407b82890732088247ecb3f19960ccc65042218f421ea43d386af0d5a1aac2288fc908960f343798ddd003e080ca58852703aa0c740b688db125e263c4cd897f130e078c1d0934301b2088235dc6c90195154e04d94271c5d032e3cd87930d76032c1cccd550efd032e0658451032d032e35d879b0f26032c1cc84a10efd0e660cb80cb017602f435d84810dee4d1420b875d058e03bc51a85bf093a1bbc379844b079a) (ReplayFast.packedGroup 6 0x41e494391df04c2457283cd07925f2463a83ec3cb07a24acc94d8501220541e612f8265240540663e2945ea02f24b420b802107960064483808900ee405c83c907d0a02406283cc4ff09fa405280bc3cb07a2405c847850920f1523e0bf948eab671ab425949498f8e07bc4a455b18ab61514ad88a730e2629a2ad4c3cd07a2050c0a295a8ab6314e42a28ef514d14bee07592faab5f0dac1b2878f1293252422e55ad856230caad4c9f506aa29a2ad1d0e321d215bc872557782f204c40d446e58dca13b247ac1ef035114660a287f9114a23d427f85189fab0cf47ea55758c321a5a3bdc77b0eea1eaaaa2d54509b955965ef8fa71999550e158834a85430df4150551f815e11faa87c5b10b56338aa76c32d064631eaa73c65f0cc21eaa801cfcb200553861988c66a9bf0e4ca7054cf999e12f46614f798a9e3de2a4bc6dd0e013de62d68c30861b0c347bc504b8a9a412a596cbfd165a048c5b9544799be2d244768be4a72f0bc41a552c98f861cf2949cf7d169140065988c4117a63144629855b1f4d1a0e25b86829ddb3bb45664ff98bde550a7f5c4cb19a93f7e8b4917f0a02429a7eec2d90a0e1162728c14b1ca113ce36e84f2974f1e843c9873c88eb039423a4a4194822e9c8b7860d22d93f3e37586f10c113e762698ae09e771f2c79d4f7d99e20cc463a4f59967e156c6654f378e261c7c1a34ee584b20954758c66d06d139d61008067079a00f4ab24e5b8922121c9494e518e2614ca32ec49f0cb938ee85582d12285364e2b082f488f700e41ec40db81c2036c23d4d8d8c1e18b46a948d78c32158223ac4751049116630b8458911f132c5dc485f8a92051446b8f86907f1ab4a58482b81c25652413cc43154a01dc59848198e3e3f3a3f8c4351ca22eca3efc3fb2b251a0e71d93e48b074e5c326439d8cd6162423e42f3816219bc12c42a78dc213ca137c61f0e01086636e858309e5082e1318683104e4e1a0ccc16f070206620d5c5a903550706a739310825b1f1c7ee410b8bde17fc38040799f3a01e459281c1039204b475882130216064c10542139aaa06a2085c10b17ae04b475882db05a23b9473a8f58825b042c03c8b25025a0864772412d80f22c94096820b9aaa3fe2096c079164a187c1d5810b075a525c7ac82cf0f3e07242ce820b025a1d947239000841701e4592879f0f2e391c3bf412d8b3a1c046c686dd0b3e165c6c9410b84163d6408582eb1d61042e1058f59021639d4772410b84163d64a8f8feb04263fe427f8f9d032603fc1638037025a1fc440c810b29bd084e03c8d551649082e44794cf1f3a1f7c085c26504be084c800407980f240049f9810b1dca511c7ac8f9d059e01e480086190076185c1e9809f039e074c0e081c9075e0404a5a8f37069e097c122820b1fd63df436e82f10e01042e77294471eb23e74167803b0c2e01e480083d3013e073c0e981c103920ebc3ae8101296a084479b8819069e097c42f824504160e747f58f7d031a042c17892c88427543479b407987a6084c03c8f588427544c79b826f105620fc1098ee51d3a3e741a7809f039e074c0e081c9042a0bcc1778eb11efa03f417c82a6842709bc97788132a263cdc309803b04c2396c109426f84de223ea878ee484df544c79b82610c2600ec72d8213102e4c641e982050202223c1308f9d069e1d9412293871ff23fac1378fde9cb70f4c1028101039e074c0e081c90596396c7be54cfaa263cdaa23c3d300f1501e2e89446a7931b8c16246938be21a4a9aec27d269d4b660f681a8a56f0fec2248499291137d601f8df48fdf09dc3f784688ffb0e940a187fc913b07141b4450f8bb2143c44e88b6856b1c6418d831d056a0d2a94ccd1b0895493e3a8937aa0131f2c7f1c1f107813f4e1fd94888eaf1f2c3ab4fc18bda17e43804843846a08cc2fb88429f771f2c22e4fa38f96568a7c6c17f1fb2170c9a581a91ef7127caba47dd81d61b843ee4f7184aa02a4a034f4986763d8a79dc33f0e2a1cf2795cc6b0662332a775c11506a9250650e8a1b005924fe4a0893f00592da65b4936b17612da6197833316d13b5627094ce9da3198c23e4d5b83c6356a6e8cf7b03a934f630185f50d35344e6e88d3d06ea344a6e8c38b06e237423e7c7cf18813af630b8611248139f691e924f0a02435a6ccc2011b3138ee9868b809c6b360c79a8f629a930eb40a48f7118671c5418c4b5185660c52592cb2500f23d24a898f2b069e3e32592c3ab187e3e34a878ed504ca097c7e0950d1e551f5e316864a8f9f0ec45a847638ec6441494f8501256d1d8e6a4850709f64a620d6c6570d0500060008e8d1dd5013e02792d88003012c59281ad1f761d8c7e98c331cfa0104308843b0002136c71a4763809618443eb81ad1f762c942e98763082e00043609009094613448de4763809606b47dd8ebd1fc62c941f290090f9e1d8a3ebced10d7a1f5c0258001835a3eec75e8fe3164a034c32588c7119e1f4440e820f1712000473e8c331fa612ac45947d7835a3eec3d38795082e0f9436641ad8fae38ec73e95ad0c2e2c940d647d78b9e174c3eb4e3b8c2e00ec59285cf0ba6012c107881b10f638ec1ec87d789024d743eb4e3b882e107471d8fd29e37006cabb4ed18c22012a592d3c91e7652d41368b251fc63b4473e95af2b523eec30b82771e36)))) (q (q (ReplayFast.packedGroup 6 0xf3c06786a18b8a129a067c59f0ece23ec3dc95d10e920e8c2de83cd07a2033c87d896912da0d544ac89772b6e255c353880f116a23bc0f2892c819f16f406793d32b6d033e2de876711f65744877894f03be1d9c3dc81750e920e8c06782890d41033e2de8767279a22fc0ef817511ee27644e980cf0ffa24ca47bc7670f720e8c2de83cd07a203347de814111ee27743538eff0e0a238247bc5bd279a22fc0ef87b902ea0e8c38487fd1dfe1a9c4a146a1923e243c48980d90d4e3c8448243298ece0f341e783d12b8e23dc3508a7114f623ec2cf8a7706aa27e448e83292b6e277c353959914c50ca62de83291e0a0dc44e7491d879a0f4447d8a7706aa27e438487490b3e0e8c2de8eff101e25d445a88ef03d202f449346a191ee1a842648a611456136c492414789c2051a350c7670b7a136c48e8a2b12521a843518a5d13b223ec2cf95b713df27744bbc3290c5d24a6ae384db123a132451583a30ece16f452e88fb13ba1c2477f80bd12d124763b383cd079e0f4449088fb12461324acc891e91ef24a447b8a5709b6247247bc767079a0f3c1e884bd11ee13445388a7b11f6566453b494fa7a612ea494ca2b11ee12f42648a5691ef298c2688a4c8ecf24a43b38a59079a23dc71884bd14c924a6494876709a629623b3c76711ef29fc26d8929099228ac53247678b7a0f3c1e88767283e28b45098a830f6623dc2e0897703be0e040b78e6c91ef1d9c5168a830f660f441e7941f142616f41e5948f12ee077c1c08ebb1fe51d9eae88a6514e616f41e583cf14fa167c4a789ef15061ecc3a084a70ce61d9c47b88bb277a132c4bb80bd12511d9e3d98766a8b707bc0be95ae93df27bc4a7ca7d28b617144bb8a730b3e574453285bd129e4f6425d84cb051224a24a7c17103be29cc2cf88b71002253c0ca545baba229942e580bd28b54dbe3d9838b27b24dbca4e545b899624a24a7c11d129d4ff6ae284ba9237246c522c4cb09b628dcae88a44a79b1ee444c53bf811225024eac3a3074e27529c3c9051456250a953c1d903c2241a946c08d147923ae0f293be80b7016c47549f38f9a11724eec3cd07a227cc1aa8a5e92270f341e8891293a70f341e889d306aa277287dc3cd07a21c1c38495c0a1df16f44a080271cb941f65f684ba9fef13ec94b4f2f89ee43ba534c3cd079e1324a448a3694930f2c1e689fd81ea28f2414c6d7105124f621b928c8b7b3cbc2de85392b7629a449e89fd0ab6292249ec3cb079a111c49e4a698ab214e4add8557129d16f653486050be618042fd85bc9e5f14ecad889448b7b153c2de476b8e821ed43b54ef583961eaa512c3cb07a2289483e84ff0a124a52512c3cb079e0f4487890fb21fa440c2b784fd14493b764a080f52761361e30b8d869c8b03d414a4b278e2a0c5a579d5b713b520a6081834f055a20a49c34a7582fa0d92517c419085a4a9a513c617164d289653695bf291e405c53a4a23a9122972510c019090257324f2c7b31f7924464888a2b13c927f61e583cd088d083e01986151e5e083a4ebc7b31cd90fb64d483ed133925061e583cd16ea25024b0c2b1062e0c543cc889c928353ec4cb4939a64a0f6a48ccedd00fd23062b7952e8c6718cca72457d874a0e9c4e944bb923256dc4eb83a7005600840138019145628849e680d91282391425d80bd12c2077c2be8a251182288c40489388afb12ec4fe88b50af912ee25d8a2f004200640158027123228ac9e68941145a289c2d28af28afb24e42a28145004200640158027123228ac9e689411c8a12ec5178a2d144e17642be8a2293fb008400c802b004e246451593cd12823914adb89d7144203641d389fd0fd5391625d8a2f145a289c48c817115e702f44b04a2d8b7e56fa515c3cd079e52224fec145127124664fe891893df1a3c4f74a1d879e0f44acb49fd89b6132c51595d1144112ee50e89fd145612ec4b095d11442132c05e8918943b28744fe8a2b2ba24f3250cc56d0b8d06ce1bf81b293fb27f41e683cf0992573a4fec4db123127be1e583cf094d23061e683d106aa27bc0a189388977286425d8a2d0f5e56e4adb89d7074e0f3c1e881df0b6a27f42ec88b511762304579945e943356dc4eb83cd079e1a7c35384b3144127f62ad8938897716d40ef87b3079e0f445118e45283e27f40b783810976289429d85d9116e20049fe44bb87a20f3c1e687131fee14dc77a81cd0abe12ec50c84c31441391651185b5031a1d7401583cb00320f3451385cb1c8a28943898ef5127204dc2af811d21f243cc20c8a189c8b16d40ef87b30a763914a2d85d8aba30f341e795b2ab9f522451055b7ab6e0a0c97c8a212b6e0a1c2648a2aab9b009c062545d861608e2404c80928b91db633b876c9227244c1aa8922ab9706ec1e055c9920a241c83b8920ab8716bc2cf8907291e2492adbd5c32b6d571e3dc87bd14fd57160f7939eab870a1497c83cb079a4ec42258bd0ab8325641aa896cab7f0f3c1e889bea02f16d42d6896a92cb25ac80b8964a7fb4ff449c55bd8abe56ee3898ef4ab730f341e887090e0e27bc1aa8a24ab6f4be451084cb123156d693d928509fa499297cc6b925f1517e4fe8741283e289a97cc3cd079e03ac25d52b9838a06f40d452a3879a0f44883841d2546140487c5107a57214048835203879a0f3c35684baa11f) (q (ReplayFast.packedGroup 6 0x33c2de802b0992136c1d081451c321fe445c85d9079e532480b95c91456285c53343cf82d224420b3c167079d0f4604481e5028e009c2de934307da136c26488690056240c1d04089828e02242649386879f16f476e4399a296495c17fc26123a105a60b4857d028e0bfc26d802b12420f441cc4169828e13242be83cd079e522451b802b073229742ce859f02d229821ccc147079a0f3c26484db270e0e841cc8a2312410e8652f8a2b12450e660a387bd004e16f40f2814502423b1217fca69123505a6adf82c705fd059e39c80ce811303bc9d88399148a006401080ef011602220a3c16902ce26c44c4814712160e844cb84c70a350e860b38169136226241d08147874a009c2de83cd1c620a1c4ce898101b20fb401589a9126205143868e1903ca26843fb87f911421fac45c814702da3eac4d68a1d13710fb61e6802107960064946899687a31674ae1416980ea0e640b4423b80ea0e620b4c99700ea02220b3c0cf047600642de802102ce023439c894082cf033c11d833f09760cf41e683d106aa009c2de8167128a24d47f6862f12a216742cf95bf1295059e1e583cd0896078c01385bd00ea0fb443487f902ce05a40a295a90242279a1f6c027268508ee1e683d106aa009c2de823b07da253453b814514e21f0431790770b3a167c4ba948f14f50fb630080cf0bf6075c9ed92f9079a0f441aa83ec8bf70f341e88355039a480c1f6c3a12762009c1e689311216265c1f685fa8c03249452489968bf701dc82c423b819e08ec25d45f3aa9241922bec41700420f2c00c83cd2519146eae8899c87430f2c1e693b108950ca63be869a804f009c498408987960f3451e4027804e146c194851b0b7a02244a083cd07a20e841aa8562874315f41d084ba8afb009c14489b08a3702241cc432989ae29a2044c0f5004f4ec4013402bab7a033a013c5bd1282009c067855f00560c7c2de83d10112146c25d898d135226849e8878112aa26b4a478b970b3a0ca44dc451b819e0ec411dc7cb2b6e08ea20cc1bd0781022618f80cf074256dc25d8fbb01110e861938988811300ac01380cf0abe4a9c4ea898d121626a44d0898112aa0514066816f0b5e2022013c027005618041d0825d0042006404483cb079a26344858997130225f403b823f207e106481e43a1a5f2267448584c7132d0a864268814805700ac193898900560cb44c2802b03c6033c18f871527f60f441e7941f0b7a26b44dc87410b4625f41c5949080570c7c06795b709761f2c1e081f1054200ac48580cd13010a8606787cb04770f040de93db03ad00ae18f95b709760a8406787cb08ba00ac4b5857d13ea050c1e883cf283e26e42de89e51359075e38a831a80bf1ecc2ec402b863e0a8406784bb0f9656dc1e883cf283e1c8c0158021079617ec00c83cd026e0e8416383c1123e172c0de81d7023a43cc87c91072546183c31595ad047642cc02f864d1cee231c854883d05d237ac11441d78b7a00ac00c813705420f441e7941f0976172c51280cf0f960f040f881d72b6e25e44ab8971121e241c7d5855f117222d44b688a5106613840a2851b0f161c3446e8959043a258217fc60505fd0e86302831f05420bfe2f987008543033c25d87cb2b6e009c3008751078206ec12c836a819f1d9c48280cf066623ea067c3d1079e033ca0f82a1120a07943b387b90b7a0bfc4b590fb123e365217fc9a1019e1a84a5582970ea20f441e7941f120a07943b385bd05fe22a498b83a113ee21b42cf88bb11dd22a630285f30dfd0e86067817d0d4252ac3a8890511ee1d9c98b89f10b8a252483e42ff8f721c240a182fe819f0a8448281e50ece1ee435088f7019e16f45048a0312ba0e8451685c5141e167c47788b90ff223944898165023228942b2851111521c243934913920a1a843b3831f06664ff2150c7670f72241435088f7019e16f41508a0914064ef451688b9141e22941d0907706563b5445443a1920a033c0a1814511510a861e883cf283e1d9c48282a10666244c3b38905066616f453685a50c5d0a861e883cf283e1d9c3dc89050b7a56dc47d8913074229b4ad489db1f7a033406c82a092271d9c3dc89050b7a0f2c1e693ed00ea566c4a048fbab6e24140678767063e0cac198898927b623ea482c913120a24961e583cd123b03d42254905819e24dc350891d004e1804a26825925f224142658942923f167c2d78970923b009c00c80c0923300d448c4913922615ac8774913922602f447b802b0042009c00c893e922716f401080190ad64efa487c02b003204dc4b248fb931a25844c243a187420e9c57946a18c0a1a823fec7090ff923de2de8a2101ea25041e683cb2b3522a61e683d114160d544f647fd86563402350c5f30df10ca61ba93ba819f18142f980cf0df10a8652e8a2b1241033e0678a2d07a22e5c69940cf8ece0ca406789cb0f7216f41e583cf0d42294c34795d114c2132c49280bd094e25c42ce816f05411a8635084d312491a861e68e31097a2982067c329019e1a8425d8289019e009c00c80c48d431ff42de93d9116a22a447b8e4b2ba21a8247bc7fd0ece16f41e683d1149e23ec528835512ee27c23fec59f0b42293a350c7670b7a297447d89ee819f0ca43b385bd019e1a844b593cd0b4a22dc4008f9313911a8634783cb079e1a82067c68f0796) (ReplayFast.packedGroup 6 0x138c4cd41b989a62664012808b0f8a00ac2e2946c826b02f4015408b85fa04d4077808b03721e2c10181fd0bea07fc10089af03b625ec11f91952392448410f829913061fdc4d9892f23c21844322932f207613442ad8dff23ba53a48ec41db81161e2c0ed823f12f5076e01580250f8e261c2fd81b90052005c4c1813b03b506e60158203040200949e281b90f0a02f413a83710e56138c404427585f606e401580bd004a09d450d84e3097a287a17dc019037200ac05e8785004a080c10093c50c0e17d430185fd05121f1c34b872b26960ddc5de82fb01961db40ce4809940a12f450047ed89a226623c2c1b900561e1405e89c48f0b00ac01281b909a212f44e684e3138d1db607088248e5728442688a0085f727a426889e284eb28a42688a1a83731e2c4048909004a00acae2831f026a1f140f78f8d01161e2c1d380cd12f626ac11f837702ea260c2fd87f7125e261c4d981e1028606e43f6883704e61e142ad884684870cac42388b883b7080c0fe820100ef472403b9120831f52bc9aa8274805700ac4bd4135aad61e2a015c02b0f1608fc045402b92f600ac045c203040200949e2898a8057254c1be872b0f1609b4015828d131e52bc9fb8865135620cc74b899b036e54ca015c95306fa1cac012828903e24e7c18f802b040207f48908203239200a400b89870676260c09a807785a642da015c20106fa080c8e481ff232a0bec4d787bd125e41dc4cf40258f1609b403b828b031e009401589b712f601dc3c581db0eda08fc04582428edb16d44ad41db8b6a257a045c9b7031e009447b876d0056022c0ed897a8edb063ca994243831e00ac04589b712f601dc2fa860304021a548f186770ed9076e3c594af10ca20cc4298e97036e2814a1d8966831f063c05e88a8831f1e2c4bd818f047e022c1008d3d23c6076c7c0418f805626dc01285ad140d009601589b712f601dc3c5826d031e216c012867b140202f41454025831e022c10181fd004a07fc00b82431a7a458490991b7250e069c7c0932321da03bc83a82d30a364b8c93342438f1625ec47d8241048601dc015885b13f6063c04589b703fa23c48ae9287250a128c24f80bd24c649c448a842d0996210247dc0770056216c4fd818f011626dc10091df23c634f4478c5c1141a07ac6d0485b831e022c4bd878b040208fc8ef885b23c6129469e485b8f1601dc136828b03b725ec4db867b017a26620c7c9530056022c4db897b00ee1e2c100890313f608fc0b7943b23be216c42c8853100620d447881db0e1a245c51488fb031d240e015808b136e25ec3c581fd03ba21b44328867100620cc429882f2876240c4828261033654cc8ae84a1140e454c28393ba920b26dc0ee88671186022c3b748fb802e23ea481c02b011625ec3c5820123be3a5c5028269005626dc4bd8025002e19dc50880c111f7470c415418f9d2e287a015c20304020d940be802b136e063c47bc5b511f5063e101820106ca05f447b89b70f6a05b4045818f12a523ee2d1896e91ef01dc4c748dd911a28ea454c0770f162026136828a8fd7153c31742fd8f1609b414642458dae357c122407792f623742fa860300ee0a2434a82fd136e19dc40488f685fb1fac46e85f50c0601dc1448695136e080c10083670e7e29d4015878b0d461ec433b88090f160e9c10181ff236e484c17e89ab12a6203c2d488f129391fae3f588a9130d1fae4bd89b70bea180c03b82890d2a237433b88f70fd61fdcac548f78f1608048f1823f1315237603b8289135d22a610181ff04020d9c1b287991f2d21368ca911304c246da40fc37f09cb08fc8f140778f1609b4147897b00ee007c00b89b7109a262c04388a8811720244db40779212080c10081e9136e202449780770fee26cc2ad808b131600ac53a89ab09ca254a045c74329d6267a03bc97b136e202403b84170d7a1e2c10181fd03fe08044c1808b0e4621344c5823f232a472489091e1053208242ee881f0ca1213610180250402005c53a80c08117181c2fa86fa80ef264c045890900ee24ba045c84d002e009446e808b0181237630385f50c0617f448684d91381022e101820114ea005c00f808b115227fc26c891491531e2c100837f047e40ea426c92b09b2292a404c203040225ec1ca837f131629d44a947f7a992080c0fe83412b1e0bd23f5c7eb137627841bf89ea8fd71fac1bd839113791fae4e8837714291e2e4bf87eb0f16132c48447eb8ece0a1c4cd84c9135d1e2e3b3899a8f0f15347d547818f8a51a23b6ca290f822a0450889730b6a365a3b3c0eb0d723662395c025002e0302386c7b10ed900ae0c4802a8d431acc14046058ab61e1a300c17d0ea24e44a5a937a8bf70cec22e45bd8f321e44ae583688afb006405c94528aeb05d43a4835b04d220c442c42a984521784154451b8c2e10bcab044c786d20d9425dc66d0aed0fb639585751f0d0f465b9867716ed0f3e39787350f550f360d380a728350f2e2ef8d8087434c941ec423b8a12140492841698c5a184432640cf8072033a0b3c4db09a22b1a0a3c7110c7d033e72483da8113010c045402b840608043ac836c804f2f8c6528fa719c50086144834880330fb411d93dd02d2009c067872300420f2c00c83cd02ce00ac046905720b2408473b90628057059c1e884bb011207940a387bd004e))) (q (ReplayFast.packedGroup 6 0xb1c42cce9f0386115c000478d9d1a1e3242bd4ef05811e36007878d063e211a3c6c31f0f46074410e831b063e4b543c68ecb05923b4a0d6c2610359211e42388571d320b5474f485785b20b6c7b548479d9e3a2416b8ed286af057401c835710e11a9e30b82d90d4d20d659e832d193d09161a7824490632f0c23f47a79d2617442e98fb71f5a10f46d48e6a8a27144c99946a787ba509c6c345bd9cce056c7cf41c38f4e16f435387810386174c2f541c38f3a1a9c3ca859d03861dfa2d3c89b1765070e35385bd0d1e070c2d385cf099230d2353c1c310621a9c5d648318b3e173c2d785ad186d169e41885a70b9e174c2d78c289063173c2e9859f18511a9e0e185cf0b6a30ba0c7c0371e19004e00980230275036606c86a7031d20b66a585a31a8d1f762d6859f1a9d070e0e185bd017a174c3ee859f0b4638cc2658b128fbb173c2e987d3099620b23e9cb0f0b5a2c520e1c1cb0b3a16f405e81c303521e743ca877f0d1e174c5e487d28fb32da46f38b8d066235b22dec5cf0b7a330c2cf8cc68fa7046406b47499c56167c71447178bfe17c434b45bd960e12142de848f1f6116f676c85bc8083015c02c80408c0300443ec45bd892612147f445a98a9a4ef220cc6b90ba60ebc3ee4319867616f49f783190f1e10622bac7cb083230ca2aec6cb2b09114e343868d0c110d6e344869112490bae1a08a1685bf00f4a3b429d8dea1bb43044273a09633842a78b4a84bb0a2446d42079e6a360a0dace0b0ab62e6a0d7c717029614c20bac2730f1250ba0b1c5491e9d050688190ff21e503460378b6280ef16a498f405b80b6334403b84bd198901de068805b0996334202dc14119ca01dc6538c4b126e016c4d28163198a02f455b8175192e52aca26817d035202fc05b81bf168a136465b947104a252dc1fe83ff005a006415d82b719d2321471b8c7082eb2adc65387c118964fdc9bc8c5d10da218c25b8453127e50520b1c4d3156e138c4a441418e9e05fc49b805b25b22adc26584d319a222f466240d5854611f4335877e81a302f455b405ba89e2e5c6728077194e016c3798c7119b6167c5a2832d0fd5016e6748077168a37049cb8077194e07ac3e081190d4a3214199805b0e4e1c1406887f9108a05940a08319052e0bac63882dd0706312a068c07728fa329a02dc07700b6329a03bd5c5063e211c4a58ce501a22adc03b811901aa325c1d1817502c606bc6428b451f4607844a08c5d019a37047b98141033e250a0d7c8a32931035603b80d1156e03543a8944d26f601147bd88e3296a1a3c67384b7035d058e0b1884680ef035442381ef035205f464b807702c70ddc625407783de03540d4817d02f61f1c0b1877f0e9a211c4a582c702f22a543cd874b09ea06d412e8c5d192e312c163823f042a01da0dac1ef035205f464b817b02f2071c67282c7134a312c10a84e706ee0a040da8299190a08b401680bf009233149a4848d05a6568a0dad1c9226a0984909416383de03540d4817d192e034455b894b19ca211cae287c7075219cc3b894f918960ddc2ba823f18ba0a1467381630d7206be2668cd082c7072c0e3953d10120a0431d873106161c82068c0d101ab17144a38cc481a30a24673828318ba1a8c62580ef1296339442382c72b8a07bc1d48601192e05d43a48377047e0d6c42b88590ff22114418883504e63a5c0d781b501aa034466885d302c604640d492b902f23dc454a826705a647220b1c377063e268c4d388af05ba0b7c642829d040e3e8c3e98ce9168a1f940b281630aba01f24a5c1ef02fe2e5c2e19450928f13442698ce705122ada423cc71108e33144a3894989a2339a4a3c847198a0a242698ab6908f57142e281ef2aee1d5c67487c70bf632145a2831f03ca3ecc3dc8847117248e43778cdb273a167c5cb8ce492870d340f787c71286171405e8f8d016e339462583771282317412a823f127e477a4a2c0e90059250e66281ef0752134c55b8289128e06724a0c283156e0a1426d8ce6927f167c66d49378b8a331426984bd09a22adc66884e319cd24d679a84b72aa524ce05294b51d4e21e238bc52f1b061c5c160493189324d342f792c4910b536475f941e901f1d042d1880f116a017a29fc121065a14fc0a28f890765194602694f48c672214319464f8ca2176c32741918062064231ac6352701006600c8fce925f00646fa4473803211ca3a9c0190ea5060e00c8182925b0064a2a492b8032514a494c0191a19249e00c94c2924b0064a834923803254d2490c0192841247e00c955e92370064a6249178032377248ac019274d1c9600c872492270064a6b49118032532a487c0192681243600c8b7a921700649f3490980324f0a483c01926e5241600c93589207006499b48fb80324d423b7c01925b51a7600c869c805b006401646098032182224dd4310edd00a624d8db6802f00a400b813a91ef11ac3b648f1974e55fa454c5a50af1216e4b19110906f1c4c2af8d589013072477a47f78aca113a3c2c1df13ad1c361bf870c8e572be457545718c2215c2301c14916a117d63e08df288eb1ac423a42fd803209b43c593e085f71ecc7f04275aa06564a10fc4172709076e3dc8ec283730e4c8b141358dba345a045c1d9136900ae309867c804b06e40128135121100960dc8999097a2424045802b004a) (q (ReplayFast.packedGroup 6 0xe2c5f4496d80fa3ba43f185db1ce125ae25589698da2225644a84dc8653186419449678eee19324b2c049094603124b1c2b50691257e1ca8dde92bb149c207495b8c1e354a4acc0570c5a397a4abc6cf018925562418dfe92a7356430c892492a30424016494f81ee03c409545178a7623bca318516929b01847d7494b8c3e525a4a4c94912962a240918a84929704740908a9c92932a4c56d811b1541251e0e381cd022d087e10f8ac492871a7429b4941803a13d22c9c7530b2524fe0868152927337b41938db2843f087c2658d2a926f1e7c2cc490f8a82151459e49078b9e0b0247fc59111cf19ac23f458f8b1e2022105c6570415233e55784cb196523063a7818a917b0b4c16c9208915f16d42d18c1e830b06140c0802c91471364a12489b8bc24f3a3f2c149022d1ac6ac9942886330ac418c43dd8c2e0f7228ac2fd0501130613b82f280db01b4034812a897f071c9ad92d30d6212e2027d0ed20ea49b402c842907861f8c3f487e50fa221f44678815116615c48b084bf24ce013c26044bfa0ea10a45d9860f097e54da1e1c05908520f0a027c623009e53a483a404f8c46013c20b843f251249b402c85150fc61f4445984ab258a49d21e1c159006201fa042c063010a01841e140f981f204aa44bc19f025521c624488c090c71ab441284b71ff52166056812a8f071d0c1c08782908f211c6988d290cea34d2423cf411bfa19ec70f483b8c32092408586d90db6157434a47ab8e26157c39e40d181a21eac0b0815b213d1eae810815d201d0346aad902c8003000406847a7800251da16fc00105bd18d600086348abb00042ae43cf80020f3a3d1c0012a9d1e7600090028f2b0004a7342a780020a9a3bdc0010ef50c36000830c8f1b00046e84761800251e2371c0011ee11b8600093c88d6f000435b46d780023522277c00109dd1b3e0008fca8c9b0004a9e45e7800255522f0c00114b5174e0008d568ba300043b045cf80021b8a2dec0011ebd160e00094ba8ae70004487410f8002043a22bc0012889106e00093348787000447f42998002239a0eac00127490746000890683870004981417780024bca0abc0010f5504ae00081d481af00043708ef881a714ec5c840b18256153c2a28cda80bb12dca38404b800203442084041800207fc3b887770d124e94304400f80024e3c179866f016208040248499269238b447192ff01b653640c481ed1ebe52da000c00f008200f40e1800101ea0a64995400f801e05da014c5e70bc2119400483f6801f07440ab8039038600042e7800f26ea012c53584810906171c02e877d1fd1003e20d872310ea1f5443987d101ae07440ab8041038600042e885cf0ba6012c069860f0c961b0422b8ef3001e00a476f8c831db615cc1e1445789d2010221ec3332a51106e43a87d503a2055c02580d31ac50f0e6e08ee683a356ac0ab40d782ae56ac06b81571b0e206c43d803926ea37fc0e8848300ba3fa20e8c1c31d4200020c7c03d01ea05ce96380c482af174420d804102e620ec7db8157173e105c1558ed70386000460a8ea3006e0f0c7418fb501fe035c02580d30c22063c10894fd0d9e204c2a482e5112e53dc7a541578836070c0008173182a3a8c41d815682e7106c02e8fb10082070c00085d103a23edc75093ad0ae6158c7e187231f5a012c00784170c1a034c32692f51905055e20d8fb7009605cc069804101ae1e543d187230e7a063c1558ed6808301740e180011aaa3a3406b81571ce63ec476f842f0c2e012c069804125d637fc997881509aa54fa02ec1c30002173c2e9805c82af070c0008d550096034c74684571cb23b5c01a842f087a120c30783d910e621d43e8883d25ee1f54a968e8d1cb2034c3688a3b02ae3b1c5d480a5073e09b4a598ef288af035c22b8483085a37fa22bc61101a6035c735845708764bac40a87d509b6192a22bce8d01ae39ac76b804108764cba21ec60f085a120c0208ee8855b1b5c15643db80663c3214cc01b2add07463ca85d10f4614e439e8dc0839714ec5b74173882e10c43d340d7858e070c00080d702e60b6c14c4173801e012c06b861103a220ec74185d11f36218c7cf803709f6106c7c7843107b621d43ea8bbf02d1035e74e81d101ae20ec77381cb1d961b7c16384571d06003c02581c30002092c20d8ed7086205ca20dc1c31aaa00020b9cef30c1a3b8c41d8ee709f6034c76b817300720f6c75c88750bda1f546ba87230d82191a0b9cee31db63bcc76b841b0a26184c01c893881af3a740e582c70386000406b8e671cb2398c16d937f1ca9035e06b81d103960b1c0e1800102e610f40bb883b26fe3d6a21ec1d10ba20b6c72b8f9e82e73a740e885d11cae3b9a06bc04b1d3a072c16381c30002035c76584570dbe046412585830c1a3bca06bc04b087a003c06981cb058e18442c1811910b2035c2de864d118e233c41e881d0bba2e2417b826502e516f62e88bbe8b07012c21e804101a617440bb8191177e160a23cc02304b507463c681cb1e8607443d1800f043a0c6c96a88470f1a072c7a186df058e1e8c0e8800f043a0c6c160801525c1072e16381cb05a2115e0e180010533115c0bb41cb852e1e343ce81cb10c63dac23c83691d060aac7cd8e670062012c00780d300ae20ec7cf85bd09f610f403f87e3107a528414c8b8490c7) (ReplayFast.packedGroup 6 0xa48be456f89024ac496184ab14fa15bc7b392ba94c308f4448844b14d128962bb85f7135e53c4052823d112203bc534844b0092298446d915124b613763088aea879353c41a685770bfe17dc32989af05e60294100889101ee03c4077903309ba4264024862b0c222c5453b894f0b060d7483a8a2520a60f247b39090962b419453088da805f1f243e28287005e3a3458a4b63806a256258acaf3148f291c130826523b5291e892826322a900be35e82871c621f143e480f515e6291c077802f1a362c3e4988af9160a25a48934b0584c21854587402f8d7a0a1c1448e310f221e3c3cb87c50f9203d45828097005d2c262438892805f1af414382891c621e3c3e287c901ea1e443cb8a4715e62c14584844b01de29045b18969224e029c0179367162a454c24888c510e61f441a489eb2a023db48ad402f804a03bc4a7836b16d229dc5159113005e25648af4b6986120d225b1c261161f099457591e09613025c57ccaf9203e098c8114b0595e6291c0778b0516122c3c68d896916a324c48934969890e224c2558969225d2c4e0bb92dc961f291c57980ef160a2c247468a470896009402c80ef160a2904587894f16262c564af817d14552c4e8a984911dd12c3e077844b161e551c4cf914e961f44540a88b0713d615a4248916896132c24131901f1a36112c56d4b099612346c8114b09889641548119115042a0ba45014b07922a23f2582c61515f2016499782c70df92be6132826120752bce6ce857695d700cc7814a898c2a29fe019895894d332cc62a8c9f151232fa186c235061a4da2530c20126d20c344904a47882e28f40248d1b084a29842bb4425884a291c1308a7e948f40fc21d91ee884b10941308a68884b1094523496b890e25aa56dca2b2972257a562cb4119ae2a861998ca2933b0ac41738a2b13392a762f685f90df12a2674b9355077129fe8b9843b204d29a62118425206129862f792e691232244954843b210d224621184252131177e12f907489bb29fc53443f7885e2982157c6171e5100a625582f71de2137444887d110724bdc1fb80291476177c898846529e20c34006834d055e4512541d55723fd2a0692e825f20f2123c8f64a7f9aba4202449c4ab09ba224c51d4a69a10e4204534908a94fb1374449846294f7121c44a4a778ede0d22539c4030059225664184ab112904a613081292ab929c62408f0e94d7196c5354a6da21a098c8894a6b813a12ac9d18c8294d312acaa28e2e94cf475c12f923694cb466c12f91b694c703d48224a6180ae24ea522cdf90a8a2e6212bc66d04ad28b65168a45180a0dfc60b4a5f80b2015c8d74a5d875a18244e485cf26d1296e336815694b32d0c52bcb3b27aa2c6a094cc9f196631541c18128920f0eac1ae890694a72cf42a28cb692bb00044ae812a94a31c7c0a8831b05c220624f4c96f13d10d8e1d681510e3e04ac1b18156949f2cd459d832f1695293663c8b4d066233d2524c22d005929161b8838b181d28de6898dbd06fe37a2514ca2b14520da2516c389072a0df46e34a2b9456377c1bf8dba94570e2c1b88dce945335ac4af82b703da02e44898582944b0e0c1c78391182d288e342868b11f627ea338c671010128861958aa8921f243c5a24a1f93920c724d5c9ab20c9287659e8bdd11da32d250dc0bd016634f44964a158f2a1a52509c0b31259241e095810d120d28463ac8f38941f18647fc8694941b1a4434489c894171934a514a0995520c8c543446f88de2092503c1e50c092816292856494074d142f693689403000420949ff80da08ca4fdc9c902ad27d64fa844a93f317e49ce49f7974e0a741a149f588a2157ca5849f18f86179a4f6c9ed150d27be357826d0f160ebc3e4892502ad27b61938aa893d714e4a2c49e997d232bc5a68cf526e233324f3c1d50471278e0ab81d5139208e24f0c30b02ad06be99c81ae93bf37c42d08de093bb19843aa860893b7501c38d860893b3168c9b740d381a62d0c2a28dee93af100431f40d38a9e034a4eac1e51ef11f4e3e9859f0b462c4a4e9c1e5151927461d7863526c5273e2648b04930f261c80e815d212d27369c78f22939718d420849c98e3a1c6430449c7a086098481849c58ea627060c18598937b14949f249bb84b617fc16249b9a6ae26e2335c66b02ad26e62698b08936f1cc439b8156936b0a7433083ce9367199430449b1a2d2429c28491868a5345248a68509213d054e29481528e771ccc39d8156935f15dc2f79344935b149439049ab885e490a4d4c0cb264d269e31a890a934b304c1be8dc293472c9473284351f49268687f927f0a12439a4cfc0350c1e3c0a3a5c69b0e9618224cdc99f133641ca4cfc99b084a49aa4cec04f246d266e211843b20d1266691a843b20a9265e41295531479264e91484832459263e225852708a126360528ee49317028c06049898c7651724c3c16102b244124c2c21d013e173c18787950c112606a5693e4809f013c944497fa71e4b4c22b8dc492fb08e4495876f025525ee49592d892f3184c2489545118925de819843b232125d60e38973837e06a24b8c971204a10ec8b64971885a10bc818495f92e2257c608497187160e24611496d834a06840954191806a015c4b640cf8a0e056c70780cf10fa002c3f48190910b0294337938f110a11fa4b7ce790712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10948d5925b20ca2d8c921485b9ec60c6c490806f014e20ac20a42ff8252105c14c80f5050e00a479a82890d7a03bc17f885b11b63d8c6e0896914c215944ae496b950212324aed18b12ba471a4b4c565212d216e2f9915110b6496c4aec0330adf18444ac42ff850e00a479a86d105120bfc01288db1ec60c6c583806f0cf620fc36687c5195e33d41998b4c85ff03d414380291e6a04a420b82990d7a03bc2f98fe50c1a216c02b8959127600ccaa3843f04e6452a094c0f50da20a1c0148f350d7a03bc09480110036007c03782ff1a3608549a2860b004224842b7825d2356496c832924313562d8a010d137004115be17f93450c1604a40088d1b003e006c14c80f50da20a1c0148f350d7a03bc490825d081e1096212856f125a098c8c98b63239924b68d08b63245115be8ea82632469109681c826320a9103e212843b085e49021b6c97705ce10ec50142ff85120bfc1a586d1005204a403782871e6a0db41a44301860210ec9b3430184c209947b742ff8252007c00d8011053203d4368828700523cd435e80ef124209742f982ff22a246ac4ae925a85ff03d414c8129003e0a1c0148f3500221b4400d892104ba17cc14486bd01de3f94306843b197a2cf464f8c7d03c61eec1dd81430e1221a43fc8849174a0594180803112b104a674686d1050e00a479a828902520d241a582ff06db0b9418e42ff851204a41a48299005207141828151029220fc20784130d9a52b42fe878f0f8a00b41b68569173e02e451691dd22b609849414129853203d4368828700523cd435e80ef025212a4606882b0f2e0bfc4a7831b04ba17cc4968a410ade26ac8a891ab14fe496a496c4991c5a3e0c1f0456f8ade551a17fc0f5050e00a479a8129181a2e9441580a70f8a0a6436882890d7a03bc49684130ad217f417f918b2582471c84b895d8c2200cc4b442ff85fe236c4908b07122a02e433d89e8925b0a6414380291e6a3d8c293825d07310bfe17f914a825303d414380291e6a0a6407b80f1051203bc6bc8b93081e1b347b187970f8a09745d285f3025225742be896f061b472c8a38261246d04a692b8d25229604a48d2429981ee03c407a86d1050e00a479a82890d7a03bca89857729e226bc14c896b082e24b4037830d0b060d2412e896f228e48d48d0923715124152496c96b050e15dc2fb80f1014a51c4a89820101ee03d436880291e6a0a2420a8979125a0c341a4492d850e53c4a8980f5040202944b585770bee03c4a388029082a25e44a7835d01ee24b42b984170da20a644d78f35051203bc7b1825d12de536c8a391a1246e557482a49798d3a01244c7496b850e15dc36894f12a260a642fb80f1014a51c411e80f701ea00a479a82890822012c037817d061a0d2412e896f133229a24b4c43b12b122460fe8621053a4e0a368c79119ed15be2178978884b415c2169062879317dc20a430d8dc609ae18d9543063900a6144828700521b343cd80f5260e09ac44883c9061a45d468d82150896032c56d926c861b4c1c18643c99d1a03d4135889100521b3414393070d5238c435e80ef07920f1c212856f0da213748be8893090a35548c7442581de44c453184dd24090f2607a826b112200a436682870d5238c435e80ef08962904212805907921374315916f14e22ecc03d887310ea1f443ea95010c8e14442a287230ad2462a1e4d30714820f24368c99d232110969838891148215bc1e4c0ef2262298c575920484d73a3401486cd050e4c1c52380f500521b341439307084a38c435e80ef161e03bc35e80f500521b341439307084a0f241448e310d5209ac519801b0f5203dc0368af909ba112c368934d179602f40c48bef133e454a368c96b09ba449a1e4c6bd050e00a436680f5260e109407789c7160a4d9a135d307084a03bc587826b260e109407783c909ba267c2efd12304c6454a1e4d30715f109ae983842501de271c88d826b078e0f241308a7b23e50f264b4917a878f12649a6426ba60e446c4e380ef04d609849b3426b87ee47aa027c03b1b1900be0128018805338c414482870d7a1eb43c8878f0f2e1f143e480f5005e2244014804f04d645d468d8215135e112c17083c924d909ae84392a9112203dc07880ef006618444ac91c116d20c34a78858312de49b206cca691966315464f825f01b1013e0148891009e45d494c826a809f421c954889101ee03c407780330c2225648e0804f061b47c412f926c809f15dca7885f7061900a644880ef0052013c2ef8d1b144a1374898893122c245f432d84ab112602743688481090a220c83c888d14320f1a135cc9f197e07ac1c5826a944b346c53045df912203bc2ef809701de298426e8a2494c34644501d205133b097c94445df8896016444885df042a4d1430585ef14c229f44ce8a0294fb44544cf924294c34a84774848109064d3495845df9482177c8c88a25933e45ba2efc05915d6496c9978cbd065e327a027c029208a013c68d856f8bbe40ca027d0990c5600a4448844b2102013c1739033042a0b8483a83c986ce28aa173c5df2089013e84c9065222a0f24819821514060ac41738a2b009d0f2601d8cb3097a256a014c89101ee03c40778201014a0bcc2bb94f1135e194c2fb85ff079201645128a61009229dc4a785830302032401684810942520c11a856f09ba) (ReplayFast.packedGroup 6 0xad43cc86d10ef6114c331861d0d3525ae2ae87950c321dc434d492780060a1c4938c3892bf000c29c89379ab21c4c7774927843a3cd47bf8e31188d0f5630983d50d01212619988489127314461e8b3118a61ff46244849988231445988d5b1895203e6208b31064e30f23cfc6a90d560a723c6c21d046a075604f81d48ef71f1471889a718191a7e40c8f3506a919c63668c0d1795081e10388188afb000c5ac41839ffe34e206cd1c5257a461c027929a800703649f980028203419c914815921bd036614480030d7a03bc143810109021a3c0c1849f094602f425294b501ea20ac0e7895f0afa087479a80d92242455444991568afb15f40e4ccbf0b6a2f720c1c00302021a3c14480bd12de03bc0808481082e000c25184a501ea0a1c2258f350afa02f434783bb00060404347868d093e128c05d84a501ea03dc078844b08a21a1c01281c9030615920e4c401080627120c1c1c90abe20ec14e8135080a060c2ca41c9839224da2bed1b324c64574157907087770eec242d4cd17c50eee2cf85ad19dd0dc6495878c8203000c76c8100853f00942be81a8827b0df45fc410182020eb407a80030d920a1c1448025027a1a1434589c90ba61574a1c874f039e0a7c09e8101075a000c34280250d1627242ae874f054620ac07880f70d921dec14385d328721b2c51180f50512114422585391e6a10141dd879f237212144da8bf50ce20dc41c48333163d1216242869e8f3f02cc05c89d6890b123c242916504be47921ddd25d18ae328464893f7198d0eae15884c6827b000c01286cb0202374c1f389e9075a267c124410180060404a0883ab000604f4342810101ea0a1c1448025296a073c9eb89f7136a4f5c63e8c9f18aa2cf465e81e30f760eec43488491f2a0a5c9b28a03191d0eae1448349027a1bcc1a1429f991e327c62a93f7197104f6001810107ca000c07a82871ba608d409e810105121af407794b5039e32fc64f93d7071648a482a9147246a185c49641cfaac6203c4b8413d820203d40018289004a03bc1a182c7075607243cf81cf013e54341f2813d053e249c51495611cc9249e4d1880f84be54921d5c003004a1b2c6e98289069209741a14293997e0e2c64f425d8e62203a080c25d000654344c989f7135e1e7c1d58289004a236c41b89270de617e44b58ed90efa0afc32e8b25020204f47c593b3281e533c14982cb09fa3d524c9c0f500060a244c949af80063b644d749f79ed23c9c12f8ecc935f000c12e80ef01ea2c9414f8101027a0f9c04f841704924f0416381a72ac239ec6ff499386923b644fb429986c20444162425d81ea097414c8993089e000c1438025136a26bc34586850d961b2450c87991d8218fa50dc37107122fda50cc02502ae276c2b249b58d161a1449287710ab9264e00186cb132626ba14cc25d01ea000c0128451089626d414c89ae94070dc4a8449b58d96249c4c9c7710c6909760018ed9000603d450186c9051211442258539136a097407b80f10aca1f7c2018a1b0cba25bc4c9802e936b03d400184511ba60f9c3648249004a26d2501c28906920d0c37982890692000c3648a030c361a6c33089b694070a241a480f513ef1ce422849e98c321be24ebc3ad0ede00b409581110639271e2218146935f1a2c36586c9004a23ec48586d902ad26ae30c83a6900f008c403499f8e2a203a4cecbdd167a32fc0dc8c6892f32cf465f8c7d18d232d40a1932892d70ff4718493d8f664dda498cbc10b462f1a407c79505391f960bb81368e1716bc2d68be88d3f18bc6508671897a328a212c42517be16ac5f144258b5e5022211c539089e27aa210c01b08290e9e32686f886db263c2b24299880215920fbc1f7145e4a2c211929c83ef10ac210893c8253010cabc404b8e36275a017d565194100a61d5812a800f0acc3f240039d1a0a1c09487c90d9a4c1c35586a9181a0a6407b80f500523cd414486bd01de00bc02580030d7a0a2401482871e6a03d407b829902521f2460686cd0d564c1c354802f00960124077836d000e25bc05e92e2800f2984212861122c1000e49880250d3e1c8c4ae8af912ee07dc180860d0c5a193c33889591e4a231c4658003000e00cc1d3883d25ee4c645a892f10bba121c233880d05ee1c2c33e89f703ca1ecc29c880e80971e6c0778a410096267405e94b926b6067c0d0897906da10944b58a3692f3257457c897912ee52144ac499d948226741b6896f084926764ae8af912f225dc4ac896f006a00cc8a9404b800227d40254979aac6098ca924977a6ce09944bb46718c1a19c24bbd36704c24782338c62d0ce11096530885b22c229fc83a42ff915e51cc61142998f2e1ea436641298da20a1c0148f3505120bfc1a4834b025207f49a28047004229442f6806f14ee105441f94ac82530a2417f834b058e0d2417b8129082e0a6407a828700523cd4077842505ce298442d80570bba208c41e87e7102601f49758031272e42b242dca6522390b9e1739032884b0a2417f834905ee04a420b8299050e00a479a86bd084a216c306895d12d318b470a85dc92bb29b413082652329216e212828905fe0d2c1638129082e0a6414380291e6a03bc88d955d26cd109614c80f515f10bfe0948417053203d4368828700523cd435e80ef05fe07f468d9345008e17b4305885b04ba)) (q (ReplayFast.packedGroup 6 0x2d8c72247db8fb612da44ec2b1113a09aa5b9c4b707911d6e343875b0ab92dbe72185a31c812da62658d1e951b2a342658b8e96c7019c0018b5d807a021a5adc6cb0c3219344b583a70e3a267a5acc4b727c9298e2618d40911f298c26d888e82e700f40b94b579ea6132451646838d063cd25a9cc7718c60cac59a4b199632132c71f4b5180724faa51ac4bd1a8118ce34e8533088614da086c10d0c6526965f989a514692cbe4e186988097012c47d4b25894e12e4a8f47978f4a1e5c39e4b1f9e562cfa58ecb3706422cea58acc6906622cf2587c6190f2a1dc434a4b0799c6153c5a6458f8b1e0a9a582d4930dbe00a6088810d00520afa580c7ab01612bae333847c95b70c8c6444ad998a23c5c5984ad7973a35cc08d8c1c95972e3c2648b9487671f1c1d9466ba6fa1932333c6670cd52b1e65a84d719bd2a8e53784d719912a5e66f84db15692a4626b8df69487290c9d584c317712a269ab8b010996388a540c4d309a22aea51fd1ad147d29fe6c284db09922b6253ecf1d166129c663684c918e9293e5278a7114f70ccc9b54a71a9c232b2536c5e713cd29a637881d094cb12dc50c4a63952e13245484a619e3e0d0a52fc66d0cd226da528c77d141d291e1d687150f2929166bf84db15ad28de2f68fc493f70eb44fd4a2fab3e1f6a0b3c1671a7528b65a08c81064e328a0b1c025010e058c3044a29a4c2154c8ad42898f860a2212ec73704b928962f8869494474a6c2a9918691af235c17a4a1b9856132c5514a199eba3fac26d8f5c94071c9425c49f79992136c55849db984e132461249c38c321ddc3ca8696935f27243bd46938bfe1a4a4d4c015275d269e4d382db059e432a4d3d21105a643aa219cacb099634fa067c433019d021600d808480831a44020400fa87e003a286c5bb0a1913764d38bea885310a426e49a78706286a4d1c003135106b630a81ac90171b7c40545a98f7216a22bac33f0ae9114e0128452879b12741e642998dce0a624cfc68b0d0a009430441d5843a07524cdc00305150d661c08358887b152421e412f8e3e04ba093c1eb024d244698489109333009448b4993958e132c69b4971a47a120c924495f921218fa493d1fb254a471453592aa924303b4095490b834a129a468c4910906493241ac835219e13ec91d48659b46394a424d29f09264a6a41ac4f90a0e4352415c32318fd1f0647e802e8f7720d463446e98dd23d9c4c8477ba61224823b4c5392a4d18ce088812a812b02545a1457d856e0d921dbc7b5076d151e58890e722b60b4c9064541a502456c8378f1124d114fe3da876911a10a9e08782a68a3314e45978b9b1c0623b460d44e3948a15042ac8baa881b1c4c96443b5870e314a1d5cfe716b64dac69343858d161f1448588fb280d0dce4ed815686df2d4c5ae8fa716390d8e3e2877e86a71abc31b4289924a1dc40ab428780da4d3a0c1c0b3017200b20a2c14f142500864e18b568007060c00182891882008459883ab18a61f140a28bd306e60e1461f8c3b21261d447cc80cb0376071c4f8836318a215f4424414580060eac629828918820a1c61c802109c6311c0a28c3b06de0cb461f9343289a1034432414580060a2462083ab18a605145f686f318a1051600183ab18a6032c3e282891882078c0c183ad10da219445d883306a60514625871f02ae1d3c6268db918910eae0c18003051231041438021070e0e341ba8c3b17a630fc0be83aa8307000c61e8b3102860a24620832703c61f049a1886d10ca20cc0c1835317a641dc624435380060a1c61c802109c6311c74b8e4d047a0d4c9c6418380060a24620802118a60e345e98c3d16620c9c1da8182881b08f460343b38e9e055a170c6ab0031060e001862f017a060a0dbc131026600b20b1c065028d00860018b3100060a24620816318a21eec01080f50d7a03bc0f183330e06415491a899910ca20cc49391a105c2015c68d90f7228d058e3e480031056000c1448c411662078c010895f004a20dcab68c4b189214fc2d58e3d18763114629879f0f01008618f80f500060a246208b3103c60ecc432883310a6249c28c8c510692156c0108c431336151c4b88c4b0e3e149c40c826b052e30fc99f8c4d0006130c2678c47036e3112010c289063e000c598851906960b1c1a482f718a2058c62081e307662194419892710d2229407a8287187203bc20b8021081a346c21f8e3114be311ca3f8f7f22aa18cc28887f6881b112c1f58f870ef5008620b800316620c7c28c8c510ab60a2462081e307662194419892701ea03bc2278021081914663e480030a3220ae62180f52ac6000c26184cf188e31144158497181925c6837843b25011466001828918820c7c59881e307662194419892701ea03bc20b85191a3625c439c840da0de4a048d8840d22b525c6001892d876a2cc228ccc4103c60ecc434844b08a20fac29c855f2ada312c28c8c4882c7000c1448c41063e2cc40f183b310ca20cc4938c5106920d2c3dd81630ef7312c1f9c2e510310ed62a78c4885c348d491490550c1e24b215ac7bb076900861438f3505120d241a58a51056a00840a683f308290086144834b05c20a1c79a834914a20084a6a86d1082a00449cd42b585120d241438f35004a1ab41fe9461056a052402394ad00590ad6415828906920eb41a580250042) (q (ReplayFast.packedGroup 6 0x5684675467ba6264e0c33d95c5101a452a33dd255141e4c822f4c13921ad152e14d8272864b571458d42fb85f62d2c1928b3685f70cc456d429b824e105c3918ba7271608542a5829b14fa495482f914b17124f1c40a92450faa05a48d28b811e7627c43c48c408537152c10a8ba70e46049c20b829b0d7a000c6ac870f0e221c5434182fb18d62cd42a88fcd0bd21e5c63c45e98cf617a41ca89f317ad154692a905f2296193ca1e92ea85f7049c5d3829b1ab21c3c38886830e2a000c2a58551162a0bec3cbd5c5018d0bee0018a0903d22c5417d838f072227cc5f442fb85f62d3459f867b0b6230c217dc323191631fc33d82fa8aa3356438a870f0d7a085420b925520be452c3088551051609b47929467234915468a58b1d0aa11a0e229957e8aa34c4c380429b8a9608549c58ba7024e0a6c59a8c7503ca15443418c671f9a27c42f38c790cee0e2c4ec8c3105f631cc2ce8c6b291629c2341cb350f2e2e9c3e5864d0d0631e4ae28c6f17ae04e4476811d01a2092c8738265130d1a0e33b85e9072a3eec5eb45e983ca30c42d68c6e8aa3260c10a8723082e495482f914b07b630a431591a5248a1a0c5c0429b8a9608549c58ba70aa20a6c4f88b152b8a04e42f48b4316360e3c09190e68bd327c458a95c502720c8c0688c0105aa439a14dc5510a96049c5ad899d16922cec5a68677053627642ce85b5168e17a4ad08b1a933b0cb46558caf0cee0e444ce4b5b8f2e2e9c09387cb0c9a17a613784508aa3152c10a914b0aa22c7414a923107060e3c1bb82db17b6323486b80f7034e17a258ed5c5101b04e486b87fb85b648c22a8c55124620e0c1c88cae8aa34c4c3cb8ba70f961934380454b901a24b4093854b106e02c22a5c1270ff6152c58e8b5b16922cec5a683830772219c461855096b70cb4580c54f19491fee3e18b008a972d6c3fd8b5b1e8a153c0938bf90a9619dc671454ba0ca056c14a854b21b92fe6512824896b7049c58ec7cb16012c56a768b1c933b27546524995814a212e13d9416901b2cd42a78c6e8ff72d2459d863b16991e2661d8c531fda3122341d38b174e3cec38a89f105163564116827d052a03dc36b844f08a2060c4a58e2d0d051b1e895826322b51926392876c8c774d0c43388c3071615462ea8e6e8a97114475b93f0824f049c42585508a5f000c0fac4d7189d049e0fa8ba5024e31a4692852f1339049e0fa8ba5042a049c60a8d24824f2e9458a8cbd167a4c4c8a587b903ca049c65b94a90c7514be0018c0e83eb2d6c0fa429b87064eea104cbf918d107d62a58d250a964c4c9c1914b03ea1c8c297859d004a31a44ca8b3d041207943178c9f0f9649543fd8f3b0e7a05a43168c7d124a231c329829b1019152e2a58c06876f19dc3638789076d14be425852f0aa3154456c8c1320bd14be425852f0c9226740018c0f109619242978c15933a30540018c24982b000c1988a6d89b22af24cecc1709ae3df2324c52f10963722297c84b162a212c5d2852f24a518ee98888bd0d4a31f2093cb3d03ca32f43dc8c692626049c3a38c9f1e8e22f4ae286c28a5f31a465e93130c7632dc29786fd0f8e327c299c383246114be03c86ff196a17e436c86dd0c9a167c913852f0a6612bc3248cb88c772cf40f287b925ca32d2298d30d170214bc298863b1ead212e60a8b5b0e4608545d3938b10961af43e48d59004a179c4ce931320be452c92a892503ea31a44ca8b3d18fa1844327865303ca231c3fd8f250c5a09b4406828b05370a6c90492d521ae11747a3499d9ab21c4c529484b982a2d6c3918215184e417c8a59255167a32ec0f28c290ff61f2c3e18295133a02f453747fba34a31a43cb938b174e1cf42f3871318fa32dc6d594d314da212c00e87fb292622f40b24c29806605a402b88cd0fce136c03e4c27982a301a611c7131ab130565ad8d2516b610e421b9062851b0ea41464b5b984630546078c1516b6309626c8a8696b74e2c5d3832d184a53b45ad87c90bcd309679d84d91411305660a8c238f7631a459e83231e7631f260ac003182a135c63a4c158006305460bc4d716913056191832d00062d6c79d84d7190d304e4138c511886000c8069254981f13645534b15962a32f2603cb3d0a9e32d22a5c5590a962d0a5fccb3d064631f253eca7d0f96179c61d8bf796620c8c61e4bf582220daa5f9d09720de2fae132902c979f04341614bc7a0123eec0634a7d94fa30ea5e1cf2d1d092f0639284b2977f136c55e416382c60a361d7828b851a0a2a0a0d0ff028214147974141a1fe3fdc0a04b6fa1e243f427e9102934326849304931926215145b74b6389fe4a520b1c1632b052d7667f84d71a1128962ff8a2496b7135c655416396c63914001828b02c60d241a582e516b6000c3688f1f16b92d6e5b18e4500060a2c0b183490d5e1864365864d16b61abc012868708a62724117863e94c34a0c360928082c71ce439884470086187c04381630dda1b7c5304163810e01944d482fd004a24344db82810cda058a5dec37f12792ee601e8e950a292c663478294961b2c6426484db16192eb629d854f179d020e2af8082975720fc3664b9d851621ac14a428d80060a325cac0f517212e4e90a9295251e20a48f34b9180ce2d725c6c50709f243925c2d35f1c852dee4d3915e96ef1ddc3b889fa96c7) (ReplayFast.packedGroup 6 0xe66163905f2296495492b839925d621a440a91a50faa18b41cf49858c2e55824c0c99d253d1a0e35c8a4c81b30364012805b1ab21e7c37a870f0e222604024868310fd260604a80d91d1a016c6ac87150e221c3c0018723058e11444c086d111ce114c9eb94c9018d260635e8d250aa1239e4739095085a41ea473c43b085e4a722ccc32b18fd0366746805b01b221a40018095058e1664473828b0d5e09f44c289811412432426788fc941334944cbccb11307134c557498187ca120424f89972192243a473c59900b6036400180950f9a0a1422e88e706323cd422a80c7146622ac339868f093e420c25989831302323c65f81c917ba07943dc94189303382c2658af4921f452c6ff923c8b33036400180250b320a2c3578a090d96114430d8965121e2602504c0d900b621a44c2c0950d8f1b1c541826504c24772363c6c7231516661428f35089d03664c2809501b20a2c2cc83e500922822526c0eb05012826357826d0d7a1b4450490c911b6420c4ec877b014a0a02504d05f2296469469292550c223c922ccc0d9051609b44c2809500061af42cc90c909b2262e5438abd06662ab22ccd05f2296469469292551d7a3c9206cc9850006025403c87cd08ba1154063848101b20f940248e2d0942262c0488e21181a16644e5908317ba51cc4934987930e099406840d980b602544c282c700061f3422e80c70902282414283c1037a03643d086ad260e0c6c45381cf18fa0cac65e40d989021af43c086cd296a12940e781c901b1282682f914b247a10bc6ff498588a2025402d82c7130a000c0248a090516236c357860305fa0a0405289650da21dea504c003004a025403c805b0f9a117499e8455018e0f7c36688431332364a4eccf63039a4d8c38e831a933b09949304985882e1af482f914b234a495430892eb0c5a3c624c1ca8f09962e6a4c0c01b089e20fc4c0490f889e10045c089852621025604a827291db0a0414548e78006117414284550465229e54384cb168121a613b879705160c64a784845814e239a421c045020e04c405b802c901b262c1b54095812a356438980b08ff7294c2ac890e8f2f09dc421478982ae18d43904747802255ea37dc28f20120a2a33dcf8b03151946145829501be0a0231dc26304ca447a2f4c035007240422a5c4b3096e18da299c28d020f4b747458107020a253ca4343b994ce45420b0c04501220a340b042dd83de0a5214dc10d05890a5e251869882c303dc0788b12824f532405e8294812b09cc02d81271e8a1bcc0588b070e2619dc39e87cb012a2d0c59d85ad07720e2c24d40958de62c1c2a7816102ba02546528fd526220e2c1529012824f016c37980b11e8a1c4c39e87cb160e18ec5808b3a80b70a6c16e8ad90a960a5c82f805b00061af40938417154a49545c48611102a1f54a9b864b248a18b48d28f35087b114426584d3188e311424c84b6864b132c6a142dd887a0b7402d80030536049c5438b35169607a43dc8451089e14cc1e983eb149e0bec1428e35168a2d0c192850f0a2e048c26f84e10dfa2c6c5cb8b46864b293c2d685af064a2932299c43d05ba016c0018a87024e14cc228454d850a3cd221ec2dd00b60a6c093843d089e15342f484cb1b820fec5da45e980062a4a21ec2dd05362d2a16ec29b05ba016c0018127087a0cc455385e900060cc45538b53089e114452787cd004a0f7c265828518da1ab41fe8c0d0d0e2972302d5c50df910f6093829b05ba016c0018abd087a17a62698f2a8a6327cc063443d80062af463b8adb089e114452787cd004a0f7c2658cd70d5a0ff460684970d0e12dc52e42dd824e0a6c02d854b052e0b7482f92550c2200cc00186bd082e11442278533154e256421e91a50a62194486b8121156914ce269853300061b242518965295a385a299d315052d10f61f580030d7a2adc4ac8f87234a229c79a886f050a2fb455642dd98ee000c55e844f0996134c66b8ccb0d5a0fec3c08ce919c23b2467a405b80b62cc402d8c4f0536016c56c812705ba417c14b92551712314461d88130fa210f46259501248a0fec702443d83ca1edc9728c4885bb0a6c02d8f76856b571414a4297a6264e0c8a541879a36114202dc29b00b64a4c0c38297149e1f1c94983c103e2136c5534297966a4a4c5268c7703b62f5c26d8aa709a202f479541db8cee0e546c541878536016c527854b030e0a5cae28b1b071e08540ed82d922b50a5e52683910cee283c94141878536016c527854b0662061cae28be7071e046c0edc13921cd061e1988a4d072219dc4ea8ce080b70a6c09381db0516016c63b8b3518ce10f4538947b18e1016e2a581db26264e0c14d805b19e22d2465587b907060ad42998869108a239430294c105ba339c14b931080b7152c0ed829500b6134459f80bd14b1016e14d854b03b60a5414585e90f7a4c4c9c186fd0a66181486b818700b5181698993830ff6452a02dc1e50f7a435c3a3805b027114ce0f2914b0ff61a942998c7a8bd31ef4656934309a213244368ccb19ae22ec05e940517ce226467641db8a960a6c0ed8b350c0a57145eb8c6f023a17a2302cc750c0a31e20edc1db0cf6571458d838f246119ee5a48b4d0c0b19dc507925683b719ec67886052b8a2f941c781db19bd181667881e5262633cc1c893010c0a2f942ce85a30df6)))) (q (q (ReplayFast.packedGroup 6 0x1c1215cc9670ee218d44cf4251800612046b380c70896114436586c9004a0a3414587070d160ae41288a4d1565115e3078f2484a353e412894ab02fa115c16042b9804a0ae414081c7037e248c3be81a885731a2c01294f904a2174c15c863913591c1e9f984810e0e282a39ed2352452183c44247078006031c01287070502248c46b47078cca567434d47058a1614c4382844b0d961b24146828b0e7a1c1c5054383902232bc1c18c788e7b000c342868b0d1e2acc1fe8a4d12fe12da383c6bd082e142c9f987070a621cf46228ca10716333239ec50b27e614c414687050896009446b81a3033e00044214705882e000c35e80c70d1e4fcc39e453180061c1424085308e0b142c36586c9082e000c1e0845d037e031c24f88250e0a234600186cb08ba4fcc36480c7050a52d41d481070d7a1c1c468864d04be114c8a4914f0c4a17a44ad48d591b6258452743d594422af21cfc8d11216098c32b83d52482415c8d1860d0c5a1a0446a839e91a347548e688d12325242e92d9243235623462f48d8c912748d482a922923421eae01a8d8c8a17142c22587cd05161e4c3c887ab11b6293c7b189d912c20c6c140938f029a2dcc27347ab9d1a1eaa442d23520aa3c948d0480f8a3a2ad23d5c4170a161e4c3e287cd05161eac225805b0006203ca4a8ab2901f1f3414587c50f22009405f80b70ef6203c2b2481187220e2c633480f851a51ec201851f101e0c34449480f816e02fc13c8885121624123d5c0030d7a031c240873d2752562407182808e7b40044b78707a28e48d4914804f2341142e02d850b0ac90c5e366844b000220fa128c25113f627241af83168a173d8c38388db050a000c17d845d018e1b349838c0d1c4212041468107058e105c1e0899903760dac7468f070202190c28543cb87b20f2c4ad470780062e7400182850d9a30349838e8d061a1c161928aa48ceb07a40ef8a84887b10f454c4643872a0dfc5ec4641a30a14048564101914e04046ff902302b2428231dc39517ad14762658cce8a1f48fc6ff914c8a172afc1dcc4cb19b10c361dc863b061910f62658bba874714e402d40c38d9e030a17dc2fb16a50ce658a8fcc854323448e79242850f313c62986751889094e19c82a1042108360ea828683eb129406341558f9a303208fc61f2a450346116828a80f3094c140405b80b601e406c843d041a07d46248b310de6314c2d68c4f0f7a1c8c16383a3188218bc4078187082e07946298fab1172227c45285ad189e1ef422883d30a1e142c08c811f02b2055426f80d1212a4c347868c4b0c5618a428e43a3989207943798c531f5622e445285ad1e7653243e58c3d17a61cf43d58143023a1c14625850f25da1472106c43d00f20e8c70e905f1826061c02d807901b210f41d18e1d18a2417c62784db24aa190c320900d058e452c1068937102a1f543838e0509a20e7c25b8c45092e495a383c4d1121d0e8e06c807918a207d403c8b3101b2313c3de805b13023c2418c8c3f074624b450b828318a630e471a87430d46312c3838811114a3e1c1f5844e9303105c06c8079189e10f402d82c720be4954321892d01de0a0c49b8187229524deab08f65234a3cd4922492d80f2036437acc4f09b62a922a8c3fb189510f603c892c81b301e402d82c701b210f439187c9174e4e2c2f385510dea203a2a8c0030d7a417c4138417030e15423c1cbd318a61e0c61f443d80f2000c06c86f51c3a417c413828b087a2a9237ac00300f21bd446fcc4309b22a9237ac7cd08ba000c03c8451267a000c552858f981a0c962658c4681b301e449b80d884e34f944e886a083eb07d46214191864a2b3a093c58f0255036603c8f76812b1b04327407983223b64138805b0de6064468d80950dea036403c804911be355443f8127020e511c804896f14c11beea5b8a18832309c406c809500b60b1c0c886f30d3212049f984a508a2239c65f8cb50b5a461c6ff929a8323025402d819110d209c437a93450d8d064604a80d904e21c8c02d86f313021bd49a288e70df606445f94981a0be495492b91a5247a18b45e184810fe1064637982c7032212045e38bc3052a471c8c580ef130906461638dff0322462a37dc98122d1064637d826d0d8e0b1c01a8dff0c26456c88c88c500ae064443e80ef0fd20a5403f94c92772261a33dc87922020a021ccc4810d3109c61388ed900b60e6404a827101b219ec43493f3229624fe8e8893384be48c21ccc27101b20e64024861b0946440434c89330ca2571450b80c68733016c163809501b209c49f983990cf7282404a80d911ce1144301caaf09b632ea1ccd05f229649548d280570c224bac409883d15fa09b414780ef1a4a5582138ce8d04e10c56037869d127d09c604a805b133a016c04a80d90732237c504804900f20b1c52c8ba30516236c1368f630c061e2c138867911fa02d405e8499094224543bd894f210a0c543cc82b10cf5296646f8a170506025457986c6941311444738cbb167a432465e8a17197e13440ed8fef1961237e04a805b11be267643486c691bf0364147826d052a016c04a8399058e09c450488df0932299246fc0d9012a0a5402d82c7133a237c1328f3c84e34b0484b91c723164bac1388ba8933b2824240919d133a2faa504c0c72b8a2f0a4ced19d04ca45a48c485a72231) (q (ReplayFast.packedGroup 6 0x25aa4e4cfc71dd913b650d84db09da286a4dcc6890c1126d61c9838f18a526b61bc8c3e89bb0e3c26e837718090afe1608bf5057d13d60d4817902fe13d24d0c1050a6d267e332936528711f6e6b380c7289a0b1223cc47902ad1eee3ed868282cf059c26984d115990d865eb8c3b06fa3192075c6b901d60d8233ac1e50ce9044616082bf02224e4209ec4dd1aca04f467e47ab8f561eea4cec0451ace04ea4c3c5f90e324da239ec7910e79261656984d30fb126064ee836a92ff043415e41d383a61ea4412455987fa1ad425944378ab210dc6bb408980ca02222a5cb810a95242e25b8f35121525ce072872510490dc65af8370802b00547b0496b81ca12e2474c709028623a22acc4d709b22b822abc5570ab22ec2237c02d01ca11ba4b0d0df02b6419a1aac355068d255e1d685cf293e2092385c4b9097e25ca242c70b0909224667a85b517cd0dc644884d1259504ce09983708e4f1ee4393494596b2112a49bcb77069124b601a8039201d24866e68a3e921f1cec2b2490b896a12cc0748a3291db01b4184892091cf147c9f248d793722a2246ac01302761dbc084831c885710ac47348d1860a0c1c1b0c361101204aa110d15f04424992460ce1f09923832453c4d909ae2aea451ca8113ed0396072894491232d7c9668dfc90cb21944c846e1821a1b82403c14113411e0e51487830aa62e4a276c4c9153d04fe09f8db6887313b49ce88071f1510de26d8ad4885710e4215843720fd221619f856a86ab159440c879f06a921665c0823713f5210e2d5859f1bc50d860958361179d20de3b7831c8dcb1d3c372406b8d3a062c016853700d604aa025c79b009520a690b91e9252e20a494847bb9b1216846bd47ab8b56167c6be47a589a2330a3cfc1151b4626423c1d17f225645dc414913e8eb70d040b1473d8f321e843d28372805300a41604707a96e2e0434146ed8676058a31dc68317024bea2e9c6350c11166652284d11f39049e0a8871f024e0d522cac1a312ad0bee17d8680846708d40ea8751043a027c11a823313fe075400d801d118111e6336835f08f21b822c0c7cd051511d61368f2488af13645584421807200d480944058b5e18ba1cfcc6d09962a9a054c0a910b10e0e00a8efa86eb14943c443179996166459f42b19456347468883751a690a4e1498c4283af11d421041498ac6272c29b4101875220ea06cc10101b20e0c59381d70e2a052454a86df073e092406c83830f9204040eb81bd078205340e28f63075a0ac45d58317147a1eea1c1c2b1020203641c1802506720ea44da883a8707040415880d906721f2422e800308aa0ce41d487c90d9a30344fa870704110ac608080d905621af438a8b270f92075c0a48a95073e06f41e08382873f0b842e942b181b2009415883b501b20d64158c2b10202036435e838309022f1a1c1c28b070609b49149055246a10d439e42b185620404a0680d90f920ac436686a90d562242158c0d9004a0ac41cf83b5851a26d21cfc0d906b20ac2170c0250d520b82158c10105621af43c18383870630ec1da8c408563036401283a9056226d41acc7c9004a1bac37889090d990ac635e878301b21f2422e8531075204e441d80d90f920f040dd845d050a1af43c182b10f36103c983839f061a0dac61e8c3f18a60d645e942b1aafe0362080c10101b22c9c3e4871503ae06f415880250f3e07341e0884911d90406146810087471e7c36642b787fa101c2b14299904a2f040748412828f0e2c71e410191aa03643e483a301b2000c012879f02021bb446a82990d0e114c4a98147080a158c20382b6880b0364012879f028e0ff400182b6874725ac397805a856f28b426588848533235414c80d900060094379879f07461af42c087ab079e158c330829d0c76051a14cc0d911aa1f24228872f12d600943cf83cf0cc20a7437981010dda20dc14c844b080a210c9f982f485330a64278828b04da103c35e8581094a115c2ca875b07760d7c15b80bf0a29224eacf85c68f0748d49149055086a224a080c8d501b2532402d828500060094379879f0f920e8c397896b11a2040461e8b3118a61e0c5e98aa518720e940a1933b019a2794626410181b2000c012879f00b60f3c330829d028e04042b1863b880e0f52080c0d9000600943cf805b079e198414e81470f921cbc4b584810e7e532437982c7082e0ff445388a327e6041c31d810091a3120406c94c90de6234461e8b3117a6312462981430f6641da468c40f11a1235606c80250f3e55fa173caf905cd228e55f8a9b156a0e54730488593da2ab20a7c14f01d25342424d51314b6139a408c6ad29591eae207905f234a48f492a89710f551c1e7108a3d181a272a128c849091e124495f40d984a215ac06c43d59146233a17dd31b07b1094617d825100060f54285c4d313150f5617d80030a161b2c22e8481018d0bee1ea82510a161b2c0128b1f149e0bec343868d07822724a63463b89961c121eac50b27e6142c128844b0d9218ec1ea828b11b623544ec94f905010f5636586c900060f0422e81bd037e031c22a849f104a105431c88a706360f542658cd706563202382cbe1072a336231dc28d0a16112c3648003004a100c1fd863b11ae210c559463b804a10041c24531987618ec63c4457a47e49648308457234d0946298850b04a2) (ReplayFast.packedGroup 6 0x4cc3f240298b9e00a2516c66314592bbe0018c4e8d471a8c7fa8bd68d47046c9da41b38d4619dc0d94ae180062b2e5d184d111f927c60018aca938f2d242648b408f231e6c4e3938a846b1e643c881d504691986252865f8efa0ca41f38dd30cbe19841a8479784ee11a4434879709764c1c08589f128c9198630c8661079d1d2e57784d31bed1986330874a8df71bec1474ab18c3e3a02040c57102b20202534c1831d1502069968080941f18647a69327136e283a516c61b092e1a5a513c61b29d108ae032822a81f30cfc14540f381e603e2503c157079e519448148d186962342385c70b269926861a58f990691241626c8afa91a3293c6e0856526251456244925c891b1d443bf4489891a28b483c825f04ca12248fa43af8a2a0a3a12ac25b04aa17dc33483af03a1051601281448f531e843d489c32a81222612f8cfa83870ea402281c28053234401444fb89f6141c50344fba2ce13ec85148218d8210b417d4733a6725364a4d43e1a8660f822f0d22d245e48cc41092288a5f160c513421d83de0ea407a82de813f087404f81ff14d1106e274805a85db000c04742e38cc655d209bc0f1029207c41d48045026e023601282ed05060b8c1a0808d008a07c41d480030262060c059819f017a106c00085e11dca1a746e085650a5e1b1c444452f80063b6434c8449019625ac57043e3800638120fbc7bd1f7104de09b80f102ed041e0d38106829301140f883a90ec1023604684170ad6023439983410f9607dc1418417008a07c41d495510276158c0098017027253d44828105134203840a492e90a5e508c33685ed2b22073a0fbc08d082e4e545589550811b105c02283e3011a105c1f1842a811b023403381f687c701141d48a9f07c52bce2978c4295c3000c7044adb80062d7256cc33f02c5250e389894295ab4b5c91f925109f2494a567c08f00b52b3603080ec822f071c08b4235861608d2558c3410ad52ab63178caa850f2f0c1434aa38ad6425254fc0bd020d19b6336825895332c8c60f8db918392a064bf802902fa1d54540836a952726340be94f0951f0294a384a89a86a0fc44c04a8588562a146ff91bb2ac241ea542d16922323ca48164a7194e24b0a1e4c303005103761828a5b0255036e06e80e10792036a513cbcf0639148e2918d169283250420a42298c5a08a2449d4ab112520d641a8e7c8dc73fec75886e293a74b243804829944e31a2404d23f24c6485c164882886bb274c55140af815e0d744044a839dd64c42540c577131a17fc0144a7d8ee21ddc3c44a3f8ef21dcc40449ad83fe01c4016436186c228fc4d68bd294e346341309200941338b45044301860210ec9444a618c3e56424c0c025130126ee91f823b21b116461a682a486bb164423e40ad815a04341ae89ba93c309fc4f04a5b815a0d7467c8bce948b187c6ba49d7a732275a110cb7b044128d661084d1183128b612f826523d9289e621838f17b9285624a8a2693f73c4c819499f933e0fc24d3c9a71c762dea4f7ca5b0a6120c66cf82810d06402a2c6c1130b1913763cc878f161d04f626e813c8b1b02bc2c6883093a7133c537467b931219ea2e9d1bd09a228d20f5c1eb0ba5045e0e6811701c926d61bb8391193926ae4da8bd2907f20fc2254939a6760c1cacf47378c72105238fc26123b110e66a28ad0835f360c0d7413f887204fa38ec0570445174e0f489d28b2b0094016893901810d5606380450b2909c61468a14820309c401286190e721cdc39881010ee21bac223828d0f2a174a080c2710e721864228875b0e02042c36d8a2513de266c3ad810084e326ac147828d0c3229c43b88777004a28b41a3871d06aa111c13885ff0c9a1c6436f86dd10b21ae44fd42718e3a186448695870c1225e40ab84b70e3e09c21aaca4513560a54147802508860d5453e4a2d948a29845388777004a26ac1478a45088628b453ed4b711ad291653887770ee226ac2288619004a112c1468295051e29141a38d750dfe15942ff8859103129163b887770c6a1864377833b0c1224345224a719a4226ae36489aa907f1e8440c831d029a20fa4d5c6cb051a186401289ab0d0a1a3c3b882b906e61594a1949ab851a1b2c4d54a6b851a0dca533c179035129865c8844694bb15942284a5b936a0e445f44a5987064b72526c7431779291633083750f2926e631a89b88e3b1c7435b4a3f871e0ddc5ec4355877e28b430c8347141e1a245bb827b04fe0d52516c6191a421dc434486ef0c12159438d86b69457004400e89ca94532df45c74a1b89fe48ea505c019124a1ada504c43f0969281e27c90a493f74c3481449a1827653d44d049478502251c28a49f787fa280a055c0ab140527d62258f3501b1179607f84ff0bc927964f290e893db22b43088f1893cb4574169920e88bf117cad287350e5e1e5249cc92b022d226e44d860086670ccc49c49df8662281a122c25f048924868d68920828314e40a049cf80061a5a4d9c0e928d50ece1d483b281c71ed4a9d407981c601e247fc0af11fd2546101895092f308044d947c19eb21f02104c20912f125f60ff897c853f07b414f43578a0e0d5a06ac0a701a909161678244927710bc49d48439086277a23cc84b08f1118623084db139d277635c89d9939611ba4e8d24b248e474c53591a686670ccc68749cb87fe))) (q (ReplayFast.packedGroup 6 0x28be5a18a299636048c59a445f851a1df422f4333866628a45dd4a138c1e520207ec0fd024907563b9877903a9261e0ff89090d5e261c1a949b98c32254c48483ce9347147c80248659c5e0f64307914e835f06bc432496192c2099412f90bc92c342b4131909a92b31f24435406b80d655623aacdf71732153c6ea426f8eaa1d44137474581ca12d21d2c163077a1e9a04cc3a50e12026238fc00316911afe00180c68cdf10d46c6466b81ea3c6a2efc0fd16a1092687a843b049113161a7820a898710bc46243e38cde28bc27343a99a36437a1d3c057006a10d44ac86791dd10dd60018744854f09948554257808e0322025c09704ae0a0c02582a7021615da153c3bf00960a0c12b83a906824c1c2bb85ef074d095e18f800307c6131450580bd009613245a48be519be33cc119c395260901ae2ef82650e3d012e001819d05060efc30183750efe493c12b84c307521d3c0f8954101e20a9c07a9449004a02f405a80bb0466012c0358e5686eb00943b98a0b0b8a0dd407a8d55016a02ec26182330896012c5398e5686eb120400183bf07520a0c335860301de03d498385771aaa1e5c4db9465148209cc163833b06ea15ac542423387c6180c36380b10c060f8c36384c301ea09cc012892926f63554228404b83e203c41d4810f021a0efc00182830cd6180c39c85650d3e0d1c11980cb0dee012c250877306e9012e012804b0efd16d605e819c898b16d404b84c48b6b000c66a867719b219e466087bd050631645a081370c0603d405e8be10d7e16d4649823f0d8247822dacda3249e4f146698d55022a52fc4b08b8d199d13165a081e5000633543de828318b2180c07a82e7026e067405e84c502b643b485e825f215913165f085b5098a1afe1be838f192631b417293c4898b52fc8f18cd3047e13122dacbe10e0a3364a5f85b5149a334c262cda31925130e00184c30d7e3352261c003098632ec00184c51c111afe26b8cb28c07180c4d183bf09464fcc07a80f9004a0a0c00183a90d7e3824225866b141e137430c89b893470cec1a083bf0c06128c9f980f501f20a0c00183a90cd6137430c89a30d7e0dd470446bf839e0fb2301c0f51db21afc3014a0b800606721bac157133e0dd42254913804a04240228913029127c66e08546939702cc0cf876f129d270e30488fb0f2a1dfa2e9c5d30006264a10dc047043526fe0d2852312d9229e2438e5b092635549574107851a041a1aac28d06a9007e00f88a6933f03d4228495781ea4ada2b9c28d0ae511de2d684768837025c20d457d80d24d720c0c1810af924de07c88e28d6719949f440798d6601e207cc00301f123b602280c1112f068c146889691ab071c59243ad875a23b21e5c60d07950a6639282988e331c644ab485983fe216200bc01711a90bee30982fa918307b450948a78022272a15cc7c5057122860a08b6e910327c4546485f8c322dda23bc1e50a9e017a054c0a904b102ae23e80ab08ed12f626884bd18551afe00186990cba3f649e78efd01ea2484228844b082a147c3be89be8c070a3400186031242114422580030d32270c3978a048c07000c151828d0d3203c441287a1138517f62648dca8acf20dc1a343738eda248207cc0f50c32199410083f101f20dcc2b3827b050624da2b3c3730c320fc407c8d75133d0dce2fe861907e203e43bb87712a1a1994100896702ae0dcc4bc863900b61fdc2b345fd8c320fc43bb8fe304f60a2a07cc6f3040218643e186650ee2282c4cf82590046524c07c8581942e0a2a205c771141506ce3d881b287db135c53143db9182130c26b8e3e8493406c216901483a7160435a83ed0966101c205876d0ab2074c453860283a7160435a84b3080e15640e986bf14a64ab20e9c5f70d6a20942598559080e22041f685810bda074c2fe82890952228442f87230c4a17e41248a53058e42241ed9176914317dc9f487230c4a1fec85c912b208200c478682db23b9217e39185f70bda1a6c34a84810d7a28eca9c864e8d7f1ad42598581104a101c2ac84a90bee294c8c493e923fa027432d884107ca4a722c0c3ed0d6a12cc440840b080e1564215876d096e0f94453828e87db1ad425984070ab22e7c5ac86b5104a12cc203840b0eda156425b828f063e0fac1f68b3d155e32dc65e81e51f0e134c4508cb1116a1e0491c85810d7e07221f6cb5b14da309442f843b0f720fb242fc1e510bd2d6e26c8ab696b3220402d4b53a1be246621690ea914f1f245d548818d6a1db42ac808e8b0316045d546bf894a25d2352c8a70c05191e23085ad1619177601e80f52ae5150e02b80350c262ecc21a862d10e6363477489190fe220f435f81e10d4a17721fac62b11021f541fa85430c8d2d361428162968f00f4ab8482380ae1844019843b104620f43f3887b118e01f446284d50fad27b602c8f012a01174635685d0927b18b44f645b995ca16e4030806312d91d063a085a312792d1636e85229063367c3418d691061257e346895f08a52cee3cd8bcd17952cde4f9828e964f5124aa081d0963f3b640804b1d807e03d40478b15810e02161468084875f2c3c22e89f30f260eba587c29505161abc14044fb89f63f7a564c4fb05b20b2c86184f92189264e4c984d3097a2b22583c5c51acd2c0630d845095eb0c2c11a828306911f96065864c8267) (q (ReplayFast.packedGroup 6 0x2b614680ac91970a3452d4523851a148a460c28d14f922a614689e091370a344bf40eb851a03aa23cc28d08f1030e14680c2824f0a3409346e1851a1b8215cc28d057120ee146896c841b0a341064789851a1e22411c28d15d50436146810c902b0a3446044dd851a13723f9c28d14bd1fc61468d168ccf0a3433347e7851a2cba1c2c28d07090a26146828884bb0a3412e47d9851a28023ebc28d13cd1e9e14689b68e770a3439d47a3851a27fa3cec28d12cd01b6146806c8f2b0a3444d4775851a25f23b0c28d129d1b3e146883a81af0a3406b4041851a0102000c28d00011b1614687a685bf0a3416f4635851a18d22aec28d0ab90f3e14683ce8cf30a343d14661851a1e7232ec28d0f29193e146876089df0a34277464d851a1b3a314c28d0c99173e14685ce8b7b0a342de410f851a043a0e8c28d03a105de146817682af0a340ab412b851a04aa313c27f1fe118960b888a88c470a344f145a7851a067c0db81a3000115be2278e808aaf228441a81592119152621f84a686f30de400745438e720f0229ec22f051510c62188fdc81db0a34aa880ed0ec114ae49080030e55147e0ec8f84895f04e4256c38f0237046c00744958dde1bdc30444758aae2d92233c4950a7904d6146851f0269116e1468a0e8877128c49b43a981f2031a198d4b70515003e00790ea80a71264ab8400f88ea43a41d490a108b6404c019805321da18541e590df0d8210ec249833117124bac13082c7216e003c8718655095a231c46688cb25ee1f9c98c867d0eba252c87295a31d6a119c00487f2895b0ea4850845b20260cc45c4805321da098485b843b0d82185472787d709590cc61d4845b00a643b480990a108ea43a4249843b0d82185440b881526321f541948e4f0fae0cc2256d0e12b1a42c223ac475095a438c1e590df02be0124ab844ad80a643b436083a908b6404c85083cb21be057c32a8487041e098485b804911c511d61e584a121bd116e1e590df08b6128487483cb21be11d422285d521cd11d61e594ff21bd116e1e590df00864b8a1d4c3a9079743ac02990ed0d8210b424883cb202610a4032861308ea4284717887726320ca422d44758796404c214815f276d116e3f790b688530f2c80984e92162014c87690a1123243ac210c49108e90f2e1e58e8d21410f2e01a805321da184c87584350842098485b8429176621cc43e88750fa21fa43ea83cb21ce116c870958d216211d6360804e879743ac2148bb310ea1f5421a8dff058e014c876842104c242dc01a815f0a72150c858827708d20a3c35e83cb0c9e1d743918ff88853014c876842104c242dc87584350c26122c33c90e309820bcc23a90b0884343ac21a805321da1244a95439980ea016a194c26110a9057e0af8e8d01ea404c8508033082e03bc02990ed21d61b042b784292162438457782610651057e07a815e82d3188c10b415fa026000c02990ed21d610ec3608cba80a7014c809815f008605a424088d282bf05a40af90de866342c48708329ab1a42da0b4c053202605a4252818e82d3014c80985dd21c603d401e90eb1c4e428430883290946437c5a9803b07b221cc41e92f702d20cc485b8a3b09564cc4870433180a6404c07a90eb044a52d4858826d15ca014457e41698652128c5a990eb00a6404c71390a10c22437c01d83d910ea1f5443e881d10e64bdc41e85dd007a12bc8668d9b058e0b2c30c90c10dbe0cc411294b512f242c4136862516e205a2198d0e3004a42dca978a3b0ada568c25589911ca643842018401030a2602194c053031e404a029ced921be01d487593f32142014c8588823175209b419490cd01b216041cc85a686534fcc85090df21d6014c8588823175209b4a5a90b700ea10d4257852b1886120c11f90e3191e368c151405380ea4fcc87590df086a183c02984af02be32c4210849f1dd224d402c90e082bf1204247848321d2438c02ac6630651014e1468075004a016c0298481091e197c8744053851a01d402d90cd044a42dc9f990a1006a43ac21a860f1d3600942618dff10e621f443a842105961f4497b87e90faa3ba4798866121823f4402a80530662057c87486df21c21fc4327863d0c52189c362958721c612b4a97445baa023a942a4845a8b0316041474421a1420f4c80984212162169c86684af0a55108680990a11c5e21f440e92eb01de21d43ea887325ee185c21083d3044a42dc32e864f12b654dc31290e100e21dd4252849f21d2438c4388a3b21ca12a4473845108211dd611290b7004a031c3ba84a91476438c33182a32b0e0ca4ad0477580e21c8c16384110202433419887d913e62eba32ed0b70d7a197487184cd1475197624f82e28a57404c5d9842110e64bdc41e84350cde2ea4157826d1962133424f94b521c628ec85b44af895e247408044af895e040407a841721be197429590ea8cbb197453190a08cbb437c20b810101ea404c07c90b701de0abc71790b110e64bdc252849f21d2438c4388a3b21ca12a447384508a57000c171828d00061c5c34c8efd0c1e404c462887325ee03e485b90e32a5e28ec2b684a90efa2cbcad1852b128112be08090df095e120c87144af851a000c240869901ea198c34b8b01091e43a432e877507f612bc48740a9851a02a2536c2d505920b5c84e4a6385de5032529d44b0895) (ReplayFast.packedGroup 6 0x35e3b887770156055c2ae8619220202fc05b80bd004a091414a828f03de0f0413f8566815702ac36c8025048a035c0d1819f008a0a6c0788761017a0a340a28efd0e410a6e06b8e4705720a8c05586d90f42009430c8771048a0a6c34487a50e7a12cc2b2844717a10a6e06b804505720a8c05586d9004a18646b3897311ad035e15c82a30f421ddc14d81ed0eda035c30183c081af1e8430c80ab01ae21e43b88777048a0a7c15fc65106b20a2a14fc29b0efa0a7c00e86190156035c43c944d0db21e8412293450b02194411682c505ea1bfa14dc0ab01ae18643be89750eee0a5430081ef078219ec14740d78efa25d415c80ab0db21e8401286190eee1a245068041017a02fc39e80d7057e523414d84e7128e0a3a15fc0ab017a0b7206bc2dd01ad0ae636c87a1004a1df47ec8b972b0e198c31c871b289e127c385413f81e22052055c6d90f42009430c868505721cf401286850d1e000c30c87710eee1df41228565015600947ec8f8d027e06fc50140ab800602acad994330e550916378812f0ee200941228685124a1572122c12f004a1dc43be86eb0de21bcc3e1875d031a1bd43d381571232179cae2840d0e2224941ad89792b0e194ca2682bf1fb2345476c8321042a0912190c321069e0c9c6df83ee869f065c1e983271b7e49746818ad509f2486c8fb918105920d3c44443efa4c620248b5825f23d10c863d588431a46178419083ef0a0613dc92f43ef9b5a16846da4245848a1eac691927724c249bc1f7920c848b49fc94d9187257a4acc90f91fb0c1e0912193c0d30282340c19385e08deb04bc37586f102920a3c05e91008853009448441cb8a9e072a0a4c26d0f162432097c6eb0de21bcc3e18025025e1d44a2681491232243498341498f8604bc24685c5289a1d44052932310961e9c02d412f825e05240d180452b8a1bcc144829501e2193a0a4c6f51d2a04bcae28429029204bc00180250dd61bc43e1858100b62434397815703a21dcc118829e8deb052409795c5004a1bac378842900061604486865088530a2414a4149825e009437586f10de61f0ca7884e7014a24342fb874d1232247402d85c52645033e36382e700d6033c4b08428825f1ce439887c3004a1bac37886f3025e4e0c1448149121a074442486c70e7e0a0c37a474b89b6313a39fc343045e19420a4c2890de61bc49c1812f0e7253c4145828f0d8e3e8c05c80bd01ea03c4a71887f029211442a38ada825f02c439c87310f864d2c01286eb0de21bcc09783430e7e247c486890900960a3a39fc7390dd61f0c9a587311f421bcc3788025025e0d0c0ab81d11252101c025873f05120a3a39fc28517a104be7d08151025e4c34486811502ae22c418e470f891a212232ed18f0a1242b229fc6ef0dee1c921bac72b0d1e2f421acc8a906910cde3a584cf12090a661ba821e85130d640f3c0250512079c37586850ee2259a0f3c2890c3200940f38d5912a62e9c38787110e26198c3438ed9066e52b414c932308a10cde19b852a83cf0a2401287c90e5e197444c89670c321a6c0f3803d1d2a114c001802512be1e4499841e780060a240f382850f921cbc32e86190d36127c76c80d913ea242c1ea41e78512000c01287c90e5e197444c89670c321a6c2298ed9133614fc06c822f03cd14fe04782939d2a1e420f3c6190f921cbc32e869b0006009444c828912ce1cfc2298ed90ce6036431e844b147a0a4c65f8c9f155e079c9eb853e91331cbc36d855c851322643e487310cba186401286eb12120a2244cc89906821b3a44cc7c90e721cc432e86190d36127c0018ed902021b3c145875b096e10ac46740e9802203a4ab98824912f10fca1b48358cc655cc24f89ce8cbf009432f47a58c321ddc34486350c111cee26e8733a64e0f3c69046e980c6018444b42a985f20b2c15446c581c22052338d2891d66481231fc83509f62b2416588bd218d1636136832c8adf15bc226432d8b1a000c6248c5b19be0cb41c48be3017a1e92196c00319be1e940018cdf1686078c9fc886d1176135c65a87bf0bd602f45f1947b280a02c444c8cdc864f0c9c5bf832116d90c9e19683271ac118ce03687d68b1b32941418c5a838b2da45614173a89218fc4b64127838a1b12061c0f502c6030c19d808f088a040478d8163077e0ef401e8e9505be031498e81c702fe05f40d08f230ce24e3c147870717960a02061c0f502c60efc0478443088a040406194b7181a0a3a061c163077a00f416f8087038a071c4be80c302c60ef416f81c7011e110c1df8173067e049c2b2417382c60ef416f808f088a04041a3873b11fe3c8c0b940c382c60ef416f81c7038a00f4043808f088a040478d89a9004a1e844bf86331e3e0d1c2af86e9181616340bf80c28dd300f4043808f1e3605cc7918b3b08a918ce3d081c5007a111408086e90c66159456c82bd0e6605f45e580c39e46030a4bfc163077a0b7c0e381c5007a021c4bec83b08a90a3614689ca92db0a344e14967851a26e24a7c28d137d0e9614683a485370a3414d4941851a2d1249bc28d1f51174614685d082670a34099491d851a2c9a3f2c28d0fc916e614685b892330a3450340f3851a03ca32fc28d0cbd14be146852e921f0a3454f4145851a051206ec28d01b900a6146802891a70a3458948cd851a2a02371c28d0dc5))))) (q (q (q (ReplayFast.packedGroup 6 0x59c4e48217229607e498a443b8956118c8d28883190507e623e81670946235a0b3c39920be1104a5b847d051d02261cc905f0112389c8a581f9247a010c0b3843b127d059e04481f9247a128c04481f9247a11f40b389648113022492b847d0732417c2408487168e4922044d25524ae1b040fc923d08fa0e6482f8327249212f403280890fde04a420b91d11612491225ec1f9247a0c9c924925524ae1b041cc905f262646947409511082e225492241f9a4aa0e6482f930f0c1e0fc40fc92570d8212f48a58e2f084221dc8d2931900ca0ca619487ef23a112f61cc905f2626085a0fcc3f10732417c98981f9091b085c8a543f187a611f41cc905f09022d1c4b841f988fa0e6482f9313007a20d492482cf23a20fc435e956b040a4c3c01d886510e64bbc49981f887e30e6482f930f24aa013c74a91a4859f0e6482f847d04924c4c9879255059e469402786bd01ae0fc223ec39901ea417a0b3c9931022059a193c32700a508ee4dd823b143511e601d892c88e700e401b8f0a88cb2ff409c800e85bf03d416f41138226401a216cab32b66228a1fac43f28550fb601b826505b63ff21d4c4cf13050d3e4b78da684c31f744164225a17642a4130910880a701240294201832e00ba02ac04b1fc5005600a90cf1db20054867861f002a433ca8d8015219e436c24c84a1069e3a0200ac3ed21ba4fcc1d484d107da437486d909f00aa0054808842f1c5e21cc41e8225040242d2112c015202252d4112826d175242ba1f6c3a90d82436a1d4c3d307520fb486d43a9885a42d41e98015044a03641fa84810906123c1d4869921a6221c86c43f5802a10b485a8225215e0fd486d442d885a427c100842d213e00ec30b805521ba124432b882121b5015684f8015202210bca9584810906123c869805521b110b62329011002a43741e990db01ea4edc216446588ca4fcc86e82632199119602384650922120c86e90d30c3a20d2232d0db0c1e2ecc43b931910aa4fcc86e442da19e42bc21084e9213d0fb686e8e8d07d90fd680885e90cdd0fb68678491085a1b04306909f084238bc857887726320ca485a84c121a60fb436a434fa1b2437424090d3094e0fd48688441069d0fd63608655082e18342558463110619fc45990110012111423290d707ea222a231c655111a4c6423185a30cf91086216842088df1ddc0ab42cf81f23c6c4274015a1b6005485a8ed9219e389c84f8473085a54ac100c25f2199005676c90cf1c4e427c10080f90cca11cc86690db085a37fc16382cf0c3242fc01e80a5044a26bc8579493002a436c84f803b0c5a105c2398e2f12b637fc50988730d7a1f4423c90d708864344641846e88f31c8c1638a510baa4362239c48308df177486943ef83de52321f6c26521990c8633f84ab11ba220a188c31106422c8a14cc3ed053107fe31e80710ee9036e24c8049014e01c431e81ff1c5a031409f80f701b61dd2199c4cb06650d662b2805a81a3091418f95c506b2034452785c52b8a02fc0558011016e2442068c31f2b8a034428588fc815702aca2443a7834202e4059876f0ec1034618f80032b8a2b2a00dc7730ef2055a008c011003603443bd4359863e571446d423f8f8a1d3c9a580ab02ad05d60b7823f02e90d3e21f805a864f03d402d4321823a048c5b34311823a04845fd420d921616242c5820c83ab07547e043078d4628ba16ec44d0c3e15ba067ca41019d0b06012846e813318c404c42b98066553215ac92b0cc109ee3a9859709d611ca124c0a5294904463a8836704f6055a054c2e501ba2c12014c4bd13b5008e17286df00460ef41418111067e512c01183bd05ca1f1c36f80a90052012a054c249056a008c1de828302220c0c18282e5042a182c2f780a912261e7c07a829e8493008c1de8283022209246244203a63606b2014c2030e4a038401442b580460ef41418111060e1f1c36f82030c321dc4301872502ad0926181824882230b9436f8ead02220d1c3f980a884930b9448986df060e0c1419f83bd049203c4297424981ea2fc45e982490006310c6278b311876012c6288a530f6e0764972855080470b94011834a853f03bc03581cf05ce0a8c14f8f9100ae216a14fc29f0c810a8e4ae83a712ed0a7e14f815f0a0249f214fc96104be14048fc425592ba216a011c2e50dbe1bc439887c30406008c181828b0292037c2f382810ea2510c12a402385820444011847885371b7c03086f70c3e0a6c4c882c3053e2c1c2f78b9700460a8c2538d66854711f42e295410f020a5214fc6df058605e415281ef160e06a214dc17d0ea25134030861f0dee17bc12286df053626841a3937b060a4fa441d429bab8a234414a828b04ee03647b189a90581018614d87c5048a0184a248363053e123415292b912ea0a8ca71951d27c60b94011847913522c3c02d8b8111c10a8e030829b0f8a123415292b90dbe080ca24896d053e091437f82e50a7a0c6a030c6df04060a6c48487c5048a1dcc0d283e91aea1bfc0ab82a306220acc187883b0c9a0364030803d00590a8e0d281a10b8a1f1431980d9007a238c3ed429f848a07bc3e38d7507810a6e1228d750569035e3b887770156055c2ae8619220202f4251829b01ae0404ae28b1885371b7c0a4828e81af1dc43bb80ab02ae157430c9101017a009406b853f17a1) (ReplayFast.packedGroup 6 0x2a3c63080bb036606ac64d8ced11ee11ac50889b3123504be08b8195112233d45f3812f08e233b20cacc51022e2f9c25c819519e22efc0f4819503ee33c408b8be703be08fc45f85d9099214e45d28dc1062a335a11fcb4b100a21bc71c8cad0f8e3f8c025828301c22a3c9c8816d2a3233820f4c19503ee045c5f381df193605bc67085af18a20df45a58273023a4f2a0cac003157a07a40ca4117847e33c40018abd09a6132c6658cd70d5a045c3c08cf4822f08fc6788003157a134c6658117071a32b211fc1170d7a08fc14a4117847e2efc08b448d8ce6303208bccf1022e27ca1c6c38d091908fe0018cf109a202f466541b185160a54357823e822f000c55e8117032b134c6654117863e0654656934310da22ec0018117157906560f4828518a233d467086fd16960b949858c9b02fa131a08bc27319c22d2c18f847709b633d467887c5022e16ac2cf8ccb19da1a3c9a5411789b633c43178cad09a6332c34785c5022d059645c88b70ff220040b281b1032912e62d78ce0891b338471e8b4a871b07a467a838b18a107a634787c500062af42658c0d19ad04be0018abd03d20e34097447180062af42388cf5071a4eec26c84cb197a335c356846b09660fec6e044718d1e16fcad3446f99e233d46568be7071a224426d8abd09a24eec3e08539174a3704264895719ad11265a48b4b0c8a2cf218ac0e101ea0fec9ff8e2d089109d605980b901c207c46d1858314ea09d43b7831488c720ac635432995ea1f9a03cc61b051e0a5434c8a2d096e0ca434b807912c911660529440887703d406343cb85b20b541e54249807a0924374808288231c4c2af802514f2019c016440b8962009431481d10e010dde01287448603009450142a38c3e1b7c21441759066214c0ba429f83ce15aa138c72f0e6a09c2106c58d0515070e51986cc832710442af841482d31c543bd415d8d5e1ab47eb414f908e158c3b1412f8f6a23e43b54087812e021a067c2351216083424e8822810f2bcc043828300960384547408781ea0a7c141804b01c2021c0ae8137025e12e43b6816912c2033c71681c2819f07c4067412f8006053c05e942b025d053e14f8137029e2584141804b01c2021c0ae8003038650ac250908f2a82064c0e484d717c9070e17380ef00d629040e781c305462cf45ee8f4700ae047422c911c829f0f940e7830117ba053c1ca80cb197d0c063cd8003017a52e434c8c8f01960ddc634429f8506012c070808702ba000c09b800f053e1e8418083e5039e102c05e87e688172cf45ee811d19690c0600782e7109a015c20581c3285612848479541060207220e1c2e701de070a205c2e70f360a0c07780bd297250ac0358a41039e0a8c62a84e5191d0fa65d286c6853f0a0c02580e1010e057409b800f03e212e43b6816905ce213402b83e9019f063405e942b14820a7c09a80ce87d30b9c0778e2d038701ac52081cf1f222cf408e8bdc82d3000c1f2849f025d057679a86370971021e02580e1067603d404383e5039e05740a78025000602f405983a725b205fc34c8ed10f521db20aec33b004a07c4022828d0385053e63488291e8e003a043c04b050603c419f800303e20cec0438ba50d8e15a40a88f37029e19344eb80bb009204be0e78a6e810f0cfc184830b1e6a1da404341179c424dea043c8850d8d020e01293b9014a067c0d18951005a263413c817680cb560c03280f500862c52032c1690c3e0fa4ac1844100ca010c043861f025e00940ae840b022e28b4aa08082822f2f0425a86dd0dbe045a205c0432b060194043844502ba1104007861f025e03d476c9449081610ec03082f5059a29fa205c61f025e4b8c012872d05ea0454278874f08e229e20aec61f25c651bc097cd930df9021e76c95830882019400784451aaa187c5d380f52afe4b142598087025e223c323923302ba49fa043c0f50815020e515932a80cb560c032844101ea010c04380630106175c3ad8bff074a26a42228ad908c605f415e846f129a02c42a3839e88fb1414498446f893212fa231c0f500864bf2032c27308c6560c22284170bae0b1c220928122b603d4021932b00ca46c437d86bd127a00dc042800e88c7291402180f5004a187ca328903010e3c7c1a3443b81ea13b493c846088171184276811d111d0fc639a87792a450b3600794db05b20b3489a42a7801e0a9c8854399a73e06fc3e3802507320a3c35c83f10c321dc43ce840b10be29ac46094b688171994331890b0d410fc614783990f8e0fc43328663148e18ea1f8c28f0f8e009430c840a87330c9c50c4329864e235c147827f0f8e18a402043278c06285a167c77108dd09863418bd0842f098449341f9934a135c5f7416786222b5a044c13917e20eac00a404f8732417c989925502ce48f4027925701124694210848c8113495402792570d82059c91e83f10c1e4c3c1cc905f2626019410b914b1c5e21dc98c8328809f0e6482f8e9502ce48f41f8930f011249541cc905f234a389c8a5804f099a059c91e83f1261e38bc43992f70732417c989803d106a0b3c9248a3b23a1059e1cc905f262612340fc81670d7a0e6482f804308fa49549898611064e03144b292490902128492b92531d02544420b92451d2a10ea0fcc47d07323c6c82f4167a6260e6482f804325ce11f41cc905f2626)) (q (ReplayFast.packedGroup 6 0x16c2b2849f1fa5022605e820c8063008c07a805b00461df42b2820d0d121a44012873d0a2203d407c800309ba1ddc167825d02721bfc04486dd0dbe4e2409e9311001e2d84919923520aa48bc90391cb006213fc07f81fb065a09b41208f75071a48aa106c0031db203d4228844b0c3213743f39101079e2812020c6a31451008e10687710efa1ddc07a80f90006008c2288a2d09461ea43d3876d057d008e106802500461dc43bb86190e720ad416e86890082097436e834b068e1594141869e85bb000c19442b58e720834012877d0ee21ddc30c80f900060ad43d4871705c6192415fc327057d0ad639c802500461dc43bb86190d1209741a38915143d09760658a6b0ac9083630c8003004a0834a1a8a2504ba1be2106c00308b508268d8926122b6146c83741dd9b82013a0ebc61910be1a520e6c0bd1fa60fec25f893683630cac474419b8656147a0ccc1650b510516223810f0895045e30881168157066c2ce81452a1e0664ae281710f8e120406a81b1048e02aa0d8c14501ae543a055c0ab2a82497404b870f0911066e2ce81452a1e0664ae281710b4231320ccc1452a1e16ac2d08cdd041a06c20b8c1ef02fe004c0d4414589021092099c3bf02c5017e2ce8133027631142df8c53189204ec6228bd303be051455284d909b60c946218c4f08d656cc1f583fb189614ec02f88b9116e22fc452889f100221bca0e819903ba30f461f8c410632507c61d84df0a1905166298c49027631145e981df00062cc46278e05023a153c23b84d708d603840b288b718864ffc07a831f1002016c0cd856520120d3a09dc4d309a22bbc552413397a616746268133154a2cc46248003189e1ef40b8854f277a22dc400951882671d2c2e485cb0d1e1f142c740ed8ee6172a046c0250569005e2fb81d6802703b40cf81a3008a35c40098017299215d43e594f50c9e04ecaa882df1ca209147e08731011a11442158208811b298430f82dd0816105200bc1a30026011417882451f821cc432783430afa005a009c0130696004c012819f008a04c404680bd0166060c53b8794811b052c14a8013802602340a586a5002602340d1819f05be0cec0a5804501da009422785a70002028405b80a702664ffc46b40138346011432780f1068e068c022864f0026052c6b88025034e1bf40558145106d052e00182f1133a068c02282f10c9e04ec0ae81cd0026067c6b8814b2afe068c0cf80451ae20bc4009864f039a052c09d815d11560d2a0a5c003004a079c343868d093e0d2c1a38a1f12160a141d64101848e112a076ce5701da052c178857e81db011407682f129e903b6022819f0ec2068c326812b004a03b44a185370ad62c7c08089230da20a3a130c433211e14743e9410181da3cdc29b40ed833e1d841aa81a30c9a00940d385250b4e12e41df80ed0ad610fc080854907f6199c23f8f8d10b903b625c8045033e1d840d1800101061934095855f08e203b4142826081db00942d381a3008a03b414784b1091912e6022819f1ae2068c32680250b4e04ac2388819068512360f3957e88e309f479a446f8c5618b48df43a3804a1f240f383a288af0044488441382fe23521e2c99928e904463e3811085831ab41604127837a049a15cc0350cdd02be33380ae853703d498e427b8bda09ea11fc0d70535071e01d82b8815b071c05641e9838e08fa00fc1cd03d1007600e801e82bb000c0ae43a9a97205f43738364826704cc327438d878a27b21bec60f10410cde371812a8667241c370427b8bf227da127c1cd128102b60dd80ac847f06ec46541e9837a148a0cac76713b9053e1998a8a828b09f4147412f88d6242a087c619025e1ceca79810f02c6051407a8100828b021c047410f825e03d4087412f831e000c0128e950c321a3c343808f0d961b24221862912be114c4928a9c822f3c642b8410f87320a52082c9970752115a066c1170006033429585d50b3a06540bf81ed021e04bcac98145020a29545258a390b6e28c2082c1ed00021674a15893701c2000c362856308261fc451b82510306041407a842b029e37da0a2c5f90be2181c13d87d8825f16742ea80cd022e0654087817f285614ac49b80030f361ad45e69457028a1a4c275856304a203d45ba812e828b07b429580e1126e05143f8410f82fe14ac49b81ed01c2000c5cb810f03d21ea4ac941e98a5a27e4a2b4195822e000c0ca85b3099e28d20cac11700062f7ca8585af152105d63149586822f14ac1b886ad022e0cdc2d785ab17be035ca3a4117822e1364269812f9c0216b46fb4117822e16c42678af6822f2c0c2d68afa819b045c00180cd099e135c3a44117819a133c26c8aff0b3e2bea066c0cd1bf6167c6fb40cd89a613442d08af10006386a03bc117032a01dc656846f025e000c66584d3157901de0ca8cf5022e2f9c0f48cf100062af4628839511220a1463080cd00ee326c7c981750ffd01de12781e919e2000c55e84cb19ae1f34142823f03d233c40ca8cf5022e2f9c0018abd18a2132c66b87cd0f662844676848d00ed093e0f48cf1032a33d408b8be700062af462884cb19ae1f342698ccb09b232f435687b30b9e3034339845300ee15642358cec847f093c60641e9832a33d408b8be718a20e543d9889103be19dc2688bbf09ae132466581f1197a335c05a828301c2) (q (ReplayFast.packedGroup 6 0x5ec0bf8ed106e5046e0118087004a000c08d80bd0d321ea406583a70685046e01180871a9a298c0b180f90006046c0928299028f128c0e741258d761a643d481cf00bd046e00180231c11046614580f904da1e2c25b86631a9a075c3834105820a000c1ae40fd8726046a079c3fb020101fe05980b90d3a073201cc23f295500a6a3d828a801b12dc145400b90961b32002c7f5000a00e407e800d0a0e00a4005881d09d2361c89f402980161fd4002803901fa003409280fb0a02051c40e8e950052043c80289a30a2201fc10c84e90072361c1e98a412286443c89d9139228a122c20e83a1266501fe01c92252446467c90c841d26661f444399374805348746cd84e92279002e3fa8005007203f40068125001614043f4814b0fd2207401c87f501fa051c00285070a02049400580fb001a03cc014807f209e44fc97592208053106c31081fd09e6161480286dd07e214840ab8725085200a42af8a4280531b74310842903fa1c94a9185bf0b8600a2079d21f20a2486c36e89a3243203cc8a085e324160f0c91140f3a5d6488a006c21b0fd220743fa8147000a140401c8125001603ec079800d023201fe4d183d31b0e107c03f4119801a03cc01c87f5024a03ec00580050a02051c40e87e91b0e066403f400d8fea00142808507103a003420d8d8722fd003607980390fea049407d800d000a2074279856d0a0e046410d81d50432361c8bb81e105ca016a0f0d02d0dbe0f4c125918b0c26122c61692f710e63cfc46241d587a6361c4d840f380721fd409280fb000a141c0a3881d02320f4c77081d509e603cc0f089b1013600f407a927f04ca097c95f91fb29f255cca0041e18dbe03d40c78bc5263903ce40e8d8707a63b840878a4100721fd409280fb03aa268c00290050a22002c0a3811901e645c48c6865d0c5610741fc87d110e6124423d40f38fea00e409280fb03aa13cc2c382190dbe007c4d180f316362f1421641d59dc200e43fa812501f6002c00285010a0e051c430881d0fc207ec8bf918101863b848c1810f230a1b7c0ea911715fa08a413682f705160b141d8834d22b20e5c1cd8b1b0cee27cc5a441d58c4e3b84087918503c2524c54a81d52826083418782770dfa28fc9c8420d821e0f3c3b98b4f12b20f420f0cee12306043c8c281e110d2456489482630cae0df20fdc1fb041a043c6cd92ba841b366c95a41fb813609946cd927a83c312448c24199a05610d48c1407f807201fc818902f2056183c10c900513461444813862b07f21f4443988c708f6192c24089fb0d7a117a0a5d04d180648720a3c5090009050e24c84b2827b14c44f789aa81172cc461d8c4918a604f461f408980aa0a144f98fa303de022c0f381a10f46022405294172afd022602a8e8d03ce02240a18e21297102260d082df00aa052c0f387c905ce0954246879b028e52e4044414780aa000c3568ab3073e120425089a7057201aa0a1cb311876312461f813d18a604ec2e28c44811707bc7d189f3050a05c405587c90112000c0f38e8d029653c46068245073e022c00789e510ba098428285468157004c1f74089811219e2045c9b518a60dec61f405581162d2466f80ab190e050c02a8c7506464ca2055c0ab189d04f63a1837b1cc102ae5a4808b00aa31d466f8477117e21bca5e8cab116e20042d6839113be02ac03b8fa317c901560458b4919be313c02a8147261632ac18c8c9880ab313c0458b4919be04f403b80551ea653245f28477072a4d4c0554055827a01dc02a81990529066e00993b88333313c0458b4919be53241198be4827b321c0458b490ffa337a055c5bb1fb5022e0458b4919be33cc0558be5023a015455d81e11e8a16bc09e81bb03321bcc03b88ef117222dc3fc88010336321c7cc8c9902de54620ccccf301562f940cc8b48827b33cc0558be50f8e2d241e0813d00ee1d5c0cccc7508ca0e3c627413d863e33cc0558be519be16bc7a28b49023a015455d81e1033102ae66f8055027a07bc3e38f8d19d6167c7a28abb1692078445186a51432171414794b7015610641f58ce709c2145c959854300ed04f67a280d119be015455d8aad09a6167c6648a19285a33aa055d47b1431022e14a805580aa2f9409e8cf303f632ac38f8c4f0156402403b828329be156c0458c5f18ea22e445a88e510a650ec64c8319190e1c241958726815704f4679805517ca313c1ca871f063e4c1466f405583f632ac02a828318be1c7c80480770ab607946278fe30f1e04f467980bd016602e40788cc9050e02ac4758a4d116a32644198eab047a51c474b8cd480ab07ec6558087004604f4679802505060efc02a8c5f189e02f40708287151e09d440f8c98827b1c7c0fd8cab027a31d46278cdf024208343e395c5050604dc043809700aa03c4547800f00462582106cbe5071e11920fdccdf0e3e153c10681fb17c9083638f820d01a233cc0a38c4e841b083405585af199202f45f2420d8fd61c7a0fdd3d5189d05763d7808b0ab6090a09ec0cb004a285c17587c70096021c19d80f12b261f7c3f2827b0f121d3424a40ff882e27f40478a3c81130af40ae889a80633ddc0274023800600c46908031004603d4001805b0c3209c2018c031004a02243e1820d0d12000c1ad801909ba1adc145408980464022018c0890046083407a8031064e) (ReplayFast.packedGroup 6 0x3e43598079014a2654124808311da03a4ab1806f028a2bb2000d15f0c2a0294022824912a241cc02880330422204c41e800101de4cbcab1890f048d0006052804512a24ee40d1819f000201b493591b51a1609b459b828a80d302948af82c7036201140bd9235059648444a881e925aa05343b093b911da08fc9f4806902d23fe20d8c2c722be003c4d382d903d248d436f81b11d5e1d820d8c2d9246a0b1c0d893e90fe651920d8c995014a19cc05483bd036212ec12c82910f4e51d47fc41b181520ef40bd800f132a029430a826d04ee46d40d88d55034a49941c194a50922524c54a907303d6354426141b1814a19cc942849303624994a20861f047e3aa20d8d285014a0f4c28483dd10e620f40d884a7271e0d7c3d3834503d7342c93582f70576088c73a805720e506c66b38e8f292641cc17b871c82eb1b7c9f485ef0fe61bfa041c0450105049613b82350495038e3539234810b080c464403f858e154c43489768063009401e8091024900460088031007e02144f98a4e810b00440278273007f0034478401193e60bb422183310062000c0568011007e29ec569843d09960cbc5b5403f800607ac01f8011010a038c433882f07160bb42228e95135209c41458793177208f41348267245248d421091a0810b02b400182ed006211140ba8985010a0a5c71284cb160505d6056817500621bf20bac00d1c4205d2008c075000614e405682bd0f7222040f580110466132c0d88da4846706c457140ad8f9209c201fc53900620034001803f2b0255fc21982e1087227cc0f581c5015a0e1c56040ad8f6a1c0c43688bb1f5500fe4f9803f001a388405681758b8a0d8a056c003015a00c41d581eb02e9004600686d100223a42056c2ed08860cc201fc2ed001a110c2e98155066100c601f83a313e600c417680ad13e6000c0f5803f07463a542b28f630f9e00a40bac1c5032210cc21c8c0910da22ec3c340ad801a0f1201fc03f13e63a540ba8f630746236a01fc2bf05da013c22280851d1a00fa042c481046500fe056803f05da021499540ad85da05d44f9802905da05d474a8f63057e013c222800d002a105c16380030d7a0bd418680ad05be0694287880f0a52142401b82a124810186006800300c2158215fc003004a05d429c8f1b001a00f4995869d00ce0afa119c00d000608cc7474175801a0e8c2b28dc10da2013c4f9800302e900c670e8030857f1b4429a42bd95d2132c6f642b5801a1b42153c2a712ee140495d42ad807a55a435842a1927a468a14fc00d181905d601e8174852f1f14138c003001a2e7212ec03d082e4cc407f41dd804a2704a0584548327004c2994175949e236c78d8456802f2564006c19302ea005c12e800d03ba289c1f041dd802e00340a24193802e0974006810082eb005c006861b0289005e14f8270801b07740ba825d07ce023c00b800d1ba6110c21f80d900e2064c4f44175801a000c1ea400d802e043c00686ad052e18f4365802502ea24d214bc6cb011e0364123849705590036365808f002e10fc06c83fd0d5a00942a681750019077600b8025011e1a2c34787c50d0a0fd40ee86ad052e036403888b10c450a5e087801683bb005c34783f5011e077408780d883bb005c34589bd1162157200bc025052e0a8400b83b5011e03440ee401784e2000c12e86c9056a005ca568e8e802f09c414b825d00062c04228869b002e259215ac27104ba374c0478297082a019c02d42adab2a06fc1e0800c854309c412e86be852f09c40128401052e1b241c2429784e209741f3808f184627a212ec6cb0d9218a434384a304ba023c06c8025028a110c4a9868f13d1097625181450d961a1c34680250c7a216436d860880f301e414b837106ea125c9fa4079852e097403c4299890a2742138c003011e2b3a131c2cd14da005416d82d1226509865d68b8481bf4af4050c64500ed01366d7804d01420a2c06f8262814301340788260809b009400982710142169c026829504eb57147dd86fc809b36bc4f9828b04fa0364026889684e309841458daf04c709b43c581a3033e01140bb8001025600b40c185730a4e02dc0538b0f1062091c4a2426183de004c0cf8fbb0256149c2b2425d8d1e008c04783991631040e08182ac849303d4124424b814a2654145866d077e055a005c7cd0015090e0218e688483135c5ee423b89ba18643994233814e0a82114c0490189086e2318b3e841b53c436341fd92c2003a0fdc0a72b11079e11d801483c311cc85141d5942e23f20e9c591208d07362b1804e833304e407e41858e9e4dea0a5cb5517a5051e08e800e81af1a6406b80c6824b06141b5411986820222047c08f02322c7a047c105093e046446f814b024a1b2c00681050d0e218c485808f0d92298c0a3819903ce1a3c03b8b3d197e31f43fe8cb4833356cc19d8719067e114c203856903a605ee0098138829704641ea408f8232023a092c11902372f449fa849f0209046601180870236000c07c8651024a0464aa94125800603e40118087023619440bd8349051603bc0b18a63024a052c163822d033227ac0fc856b0a810666181802501f2000c1b29093030a02ec34c417b8006046c26e87a68297000c07c8023010e046c328834306160b3c5fc4125817a07b401180870516037c00180f90236194477e8f150256)))) (q (q (ReplayFast.packedGroup 6 0x26c76c9074813740ec1028af90cae030400086110d821a0446c881d2a0a05ac0249069001e225c04d40c18926355483840a9807612441be409d824a2be204dc19300b50266000800f013241bc2188d5520cd026601b82d9000222b440d887b0c2200046aa90672ac639fc1ec90750902197a042c00d1c41017e3e2800300be0a7c1ea407d8536016a02fc08505360214001807d018e0034250844b28ea26543e2886b053e0e0c2df84f314b2120474686bd1e6a017c03582e704aa203c15c82a6810b01f42e2818f05120a5c142808500fa17140018601004a024c3568917146614ac6aa823f107e0d1a042c00d2b8a02141454093801a51d2042c6af28e901f6006901880f702dc0f9864c80f3211425340758a72000c6278e051dde135c18a8c4280cb03d42078065248501a6292873680cb03d407790651e5246aa030c0030efa3efa02ccc330ac9015e379821480a3091409c4033851a04e200fc0cd039202eca1b84a70a66003c0b386f3174a03bc07a8533001e052c0b382c72ace1b1c260820880033a348af803300ca4994000803d00b2007c94485dd24e6014406081f50122024c94291e10236196c20b8841095212ac93584432502140c2304051803e4a24030923500b20144068869880a300cc00f92890bba49cc02891e10cb6027403292650906018491a803d1d1a457c01d86170002009425280b7250a046c20b83d9108221cc25592f724d621c4033844324f600b4940892f01f6003c1e5835680a300cc00f92890bba016403292651d1a457c00080e9296a12dc5e48056803f01840288033007a01949328e8d22be0004248897711c60244124800f01c61404284850724f64a1494086dd0b8206940d0894f003e045413c833680c301640288e8d22be00cc03292650c2e0004047931d02c64a2412e828f163a06340f7897700d209e400780c3250202a428385df242101660288033007a3a34000800d251225dc0528091001600445a6828a80a300cc746915f00ca499401d800104ba016402886bd001a1b44944849105f6154c32b83cb23c248d45a6824a80b32c74019405180660194000825d1d1a457c932800f00a248d404780c325124a0424885070aa60884163805902ea02a41de816280b300cc032800104ba4994746915f0076014491a808f25124dd443987d10922154c163800f01864a04283822100b249ac22381af045649ec28991b480b32e5401940519d1a457c019806524ca000412e83cb0aa6120424880d7251100ce000803300a24a2403c956324ca3a34047923522be015c0228f7b24e6255416382cb24221b3c11f92de80af023c91a8001079637fc24080d680a301440198001051e014c53240519d1a0142019ce8d001a4a240198051a4ca558c248807a8067003494480010066195403a403380020034944805100fa3a3483980592422457c30a86bd006601a40308049042209b44ac886b04ee238c409881700ee1eb48da84a1107a4c6402b92850cfa088c11382730ebe0be404c407d801a4a2435e8e8d22be41cc8f089770cae083a030c0011526116202cce8d001a4a24000805912ee11644ca80a500a655fc114800b051612dc1ea83df00c10166000800d2512014402c807580a649ca02cce8d22be003494486bd20e61954107405180a6229a01fc00d00f100060048d1b0012000401183e48003457c94480f701e200fc007817700a225dc000857300261d1a028c61500120194839804901de009403a88f300a229a4016403fa2be1854004804900fa25dc034803f0012019483980ef265e558402c91b52b1a49aa03ec6150012019483980ef00ea3a1c479815b00b24a04935843f188501d60048049007f105ca1b4009807e01d400480030d321df40a2928480eb49942179289092201d403dd15f2a56040c6ff4075801249942488b3f012e053491a928502b2041c0074009807e01ec8af800924ca01d4217807d026a4a2203ed1b500ae00d4217848101de023c01192351e5201f42ed87e30fd220f443e936d29420f5c00780bd05f20c44174921080f700248da848124ca03bc07a90732ac60aba004c009007f03d4839400980f649cc01f808524ca10bc004928901f2478432d809d10824fcc8af4085895212acaa9926a80f701ec01fc0f5007e41ca03dc0f5093e41cc0429288807f008c9448009a4ca10bc03a86730012129c485803f126a026a01fd265133e112c47381071e6a49ec007826d0a020cb2004d2650c2612442618877263221f440e887325de01d4077808508963cd413680bb093a4a1401f958d00f647840048657049a545c4bb408580ea026c042849d2509026e932907301de49ac02c893a807f02f493284910ce6167425384c123c23a348af8977035a00fc5e98199013502160429552826b184c248907301de3ca48da40858ce6167407880f7017a129cab1926520e600d424880ef08d611b42ea9281115e0bfcab38135042a56d48af808507ee478423491b4829b124c59f8097246a05649b6800e8237003408d4145819a003401180d6820701a44bb4001800203a49444001a2be09248398033008a18540a2827729e20d3403482110002204c9088a931072040c5bc927a828b457c1249073006646d402b915f0c2a48d403482110002204c908883d10720be411182a904da0d34a7840e9801a) (q (ReplayFast.packedGroup 6 0x23c07a877f2a821d3447d87df0032187c52e40238006015401d8e05004615ec01f890f028e17aa01fc4c9007d00ee02e828b096e11b4145800300aa00ec3b380e1001209ec24a801906950176590802f00060154004831f17d2314c65785f509ae132407886252686007c66c8cef10da545445d83fb090a09842ec402f8eba1214017404b80960022017c009005e029402e828305e6505c3b6804a80bb1d74001805500c201d4268805d012901d6001805500120c7c26480610d8219dc060865880bb000c02a802f047a2c843ae834f099202943d8807517b6328c0d580f100ba11ac654407580120c7c9a1862f10ce548403a4061800600ec02a402f80060154017803b89ae007a017c0f5005e105c3ae800300aa002404780ef012e1344025803b00c20b9c84785cd093a128448580bb948201ac794825480c3002418f807516622f4c0dc8c3b06760d0461e815d00ed00ee004813705061d7400180551b4600ec03080bb0c860e0461f40bb81ea00ac05d815e80c301845e9403b80762cc205dc009063e4c140ad878502de3252017c02f051502560018009063e06743e082010abe0c52017c00300aa13243ae8009063e03d41a7802f0a7201d433b844f012a02ea017c00300aa134426487b10eba002418f802f0c5e2f6c65194bf0d0604bc65440c18eba0d3c590800300aa002418f853900ea0edc0698315194502ee06983fb1945026e07a84510856007e001801f00a9025624d8bb6803f0024043831f0006007c5218dd703c61efca98886d117613242958003017a306c04a81b5277a384a04ac52b000602541ed80bd0012021c6eb8a430136381c6dc8e028137306c004831f0b7e1bcc70181390a32101204ac003148611dc70940218a72081c5cf401f804a0024043831f09a2007c05e80b9016603346ea853908ea0304271401f8f7a00240438003004237946088097012a169400f8dda812b0254004808717163044590831f0bb2059408e8dd8812b00240438728804313440048087063e0254004831f01362f4c01084051a59026e0048097016a02ec070831f0192026c23588f70f36007c31780d10af205b42cd80f70b790346591854f1839007e0048087011e000c2ce940303f2007a064c009063e4d0c43688bb1532002418f934310da200c1c48625174251cc7ed8e10818304fc389840914f1027e201813e81370384a8a40998276311202cc4e70cd2212201fc57b0712328a004c00300aa002401f84d7167900fe00180550136002412080f500b614e426b8059007e2b1a02ccc430006015404d8241072a346450b8cbe807f1ef42d780c8801303d4004809b007e038402d8a0908960fec8048564807f000c2f580090506008c0018055013615ec70280f500b614e426487bd0b5e4ef445b88011fb6160438240238006271a004c009016a02ec04d800300aa03d402d85390046381407880f7007e15ec2f58a57023a234c00a403f851609b43c5800316ae00fc36b8a4902d100fe001805500ee13245508b408047026c07080f500b6282422583fb0aca03d404d80e100b6282422583fb07fa002405d80f711a60a2c6a6826d1b3212dca028195065a11b424e84ef0dae079c14e8338801303dc001819d00120264a56400980060414011809b048e015412b8a410012016404f84d1007d027e04d809f17be402406040c9a7be3f6a060cc45167e000c02a807703aa076c666409f8006134402a4059820a008c52080f50006067402a805b05163534328826d096e1eec9c7875900b20f3c5704059804603d40778901007e1b0424892408013026c064804504ae041407a8101000606741fd83fd279e016c123934f047208dc141800900b20c3c04f405981ea016c02c8313013f027c2b2405981ea016402d4009820a008c20b809b000601541a7828701ea4b3c004802a813703d40f680c1017a026c08280b9016607fc08040c1800603842da409da5a2117204dc00300aa03d402d80bd020a091c0ce802308960ffc02687ed00ca3a3452084d1007e3bdc10d94c9062d02663c983c11a990256066875481031fec0e6400981de0024007808122c1019605c83a712f501865f48bd503662f6201fc023082e03d407780650d82418c8d48f29248100ee59981b3167100de09183788067063414d402b80563a34811402b806600ac01d803700c200fc00086110092238c4ca845900be066c250957f031a003c838861f2a4641b42f282c705a61b0c824403780c200fc0008033005600ec83a86c1040a313c02480a511c61164029819b013a12840078975206e41c401b805d012a139c2ff87f3179224f4163944a812b00e43234061800200cc015803b20ea1b0402a8033005600ec3689055007e0124052899500a6002cabf828b04ee12dc3bd814e807f00cc0158001007641d4360800300a900ee07c803e805700cc01290672ac600ac83a808f001a018433290551bfe0b2c1e5904925aa186436f81d7029252d2015d0670076558c01980010d8210842488e7f206e21f443a887704ee20743ea93190aee194c015875d012a466439182c71ff100ce00082052076026c8339563007600cc83a82e70d82195c24882fa80670094047800d20aa01846ff82c705960f2c824804525aa0a9426e803329722032030c08f20aa123c241907120d6026403083cc8137) (ReplayFast.packedGroup 6 0x1cbc09180bb032a06fc04982b70601024e14480f0804b048c04986f1004a1cbc09180bb079e1ce4149802502460f3c3a7872f059e53cc00c80e300f22482071c12305590096379819100325504379819100321bac37887c301c604a4121802481c7091437980e302721e9c15587c315b21d4433c95830de6064400c81bd082e0324372880702821d8c27d88a1162209441328a230aa62d8a071c6f10dd6006437989d30322512200cc6eb0de2071400c81bd0de6091409c800f165a04e400784db01c5006600c81238dd61bc40a484290131025629d854f170d00663b981bd0de609143e181570f4e0f3c38981390032013c00a81cb0246073200cc7730f86055c38981bd0de6091400c81cb039a0e3c7774019803216fc379824502721f0c3b9805f0de20f3c2f386eb02760b5c16a82c9039100663b987c30de6091409c805f0de2055c38983cf0bce06f43758d15038e07440e581d50032138404a84db1b1d006600c84db1b21075609c90fd01c6136c59641d185ae0b54164838f0392073629d854f1651071e379824502721f0c3b981570e260f3c2f386eb0de2071c16b82d505923bbc0e4d0c710ae429a0e3cd150de609140de81391a0e2fc477794dd1a090146379805082971f0c0a541c58852024a0dec05f020106e63609286836f05549bd412d82aa04b20dac155269506be00686cc833306f4127419782aa1f1c9a5416583b205920cac7c30a85063e192808a82d300a42e8415582d20554047807c82ab063c006815502fa18645444155801a02640c7800d144a06440ca815529920d420cac191031e53e4006808f0c324c9c0b4815503de55dc5dc805a82d3063c0b4408d83de4ae404641918d9e063e006808f0332026a0b4c00d04750556006809a829709c404d413f888652da06dc5ad0075035e0d881910296065c1b7855517a50136006802900220364228844b131e239c31e958d0afa0134746883b061a079c0a5402981ae00a435680db08a20044a568e5c81b7035c35680db008600442208135027d036e06b802900b5035e014800d02aa058c22784512b021ab400e834b0692003436886ad295a012401680b505660c7406d890a804f009c08e9196805300340aa958100521592057c279107501ee05786f300f61592012d541004902be37986ef0dee01ec6e0818f0dda02bc3b9877902d250cc03386350f12065420a40af807a091c17286ef05e20bbc163807b011e5504a24825101ae058c21d86c702ea04cc0d781ef09ea02bc3c1418f848e017c228835c80f7063c02f807a833b22a43eb40f388f2071c0f0407b86ba03cc0ce4003800601ea01cc0030071020e00180828063000c0184191800606420d9c00303b906c60018438835f000c12e41ad800607ea0d5c0030451069600188de811b000c046419b80061162029c00300a506660018398832f000c0e24173800608fa012c02502e5049e0018126832b009429f4183804a06da0bbc00311d905d600183a482df000c1d7416d800651020b5c025123905a600185b882cf009441b415f80062b320aec003073d053e0018594829b000c407414b800610ca0a3c02513b105160018436827f00944b540e5804a039209dc0030b3104de00186a4826b000c1c1412f800619d208dc0030c01045600183d4821b000c559410780061152082c0031315040e0018b0c8203000c54b40ff800613b207dc003135103e600188a281ef00944e240f580062882078c003143103be012859281d3000c10f40e380062522070c0250539035e00188e281a7000c1e640d18006209a067c0032add0336012892a8197000c6b340c9804a24a2063c025124503160128a788183000c5e840bd80062c2a05dc02503a102e601288fa8123000c04840b5804a1dba059c0250d3902c600180c4813f000c063409b80060a5204cc003051d02560018adc805b0094016408b80062a92043c003156d01fe0018aa680eb000c554406580062a6a030c00315a101760018aaa8097000c573403f80062bda01dc003156900be0018a868047000c55f401f80062c5a00cc00315bd002655c800380c2007c2408003033a002400c801f0902009401f803b016200ba004c0190e72002200cc025003e120400c80f5048e040404d809f0ac9007e00c80030046007c025856300ba34bc295942b0d8a102407f404b803202f4025405d817a0062025c0232856026a011c019017a282c012803b032e0024011803f0e7200ba01fc01903da02cc05c80e10516353425b94b7003a07fc0c18683021a0f8a017c009003207b404b80e1011e0a0ca64833f151e233412286c714ea022a011c009011e3d640118283005e03845478097004a00ec2b286c7013100ee03f8018805f012c011ca0b0012006400983491a9a009400e8064803300642128003003206740708105005e0154004808f012e02640118283026e2a3c1df908f09a2333459f8bdf095a31ac06587df0012032c19d83410fca1db4a569593073a1e22011c00300aa134400c810500060674004831f194218bc29c8315032d00660178009004607c414180870096105c1df80190076314c0708a8f0012025c05a8481011e03d407782e7211e128406780ba8077008c0258009077e121400cc0250012021c07a8019093a12843b68fd308a2247c2b240198012021c070802504f6))) (q (ReplayFast.packedGroup 6 0x15626d800280a3000c26d8064809f0284001404d893a1de402681b5013d013602685c902e6034c03d8e8d05e9013600c94652691000e00180548087000c62740418006112201bc00303ed00d600182868057000c4e340298006040a013c0030201008600180fe803f000c07c401d800603c200bc00301790056001801e8023000c04c400d8006026a005c1370007000cac18e8d0016000c74880630052005c335815f00ce03ec01e84110f9206bc4ca8ff10d52105c02f800d1cba05dc0588271002220ec2408175018605c4a8f80150d8e07f423e908e802b3bbc10b400b8006002c008829a8017025c04282b5000619ac0148417007a017c0068e9102c604cc0ba8e9500ce0a1400581af26463974a5c86a9090205fc0d0847f094e3c8c00e820d042d001e0ce82808007000c3e4802704e1000e00a8097000e000c228800d006a00dc181812500561f34142829f00421b1c074402b810a005401b8125006a0c0c001800708a210ac1b3809700be0034158802b07d2034201bc015004e0d2c01a82f7001a001c04b8a41000610ac04282b508a2017c44e86bd056200045d28040804f001c0018451004d00d600a8007000611441a480278f9a0a7c08a40038006021401381690a55009e0368003810a010c00a8035024a025c29c8007063e017c00680290896063c5c0854d00e2239c9b08309029a064c001814f017e07f4242802714ad00d60268029082e12040068007002a025c52082b500be1af401b82850496063c03582e704aa00d41ec8d8d1e5221f40008977077220741c88d87232100de00a80371e66005419e83f30ac90136042804382d20452003c0150092010c003804f00a2091c24c80b7006e0134016828b016a039c1168073087e0452028c05700a201b6014810c80af0144021804f002a001c02480b7056a113c016803704e226b403781670f92258c13582e5058501460218015000e0124a158499009a0452027c7cd053e043415a8015050a092c3e681af053e010c02981ef0026175c024805f001a128405b897525720234027805106a607fc2fd842300ae03a442e844e80af21743634051801a01cc0c78273022a1524363404f8d7a0462003c01302f2001c0f780cb094206a2003c0ad02f2004c02f83490696047c003404d81ca5652021c049013e024404284a11c5a00542eb8107036604d4160805f07760034847818e806f02b41a4401580b600543e48017010a06bc1d18995006e03644fa8f350f1a158c0e08da3150500de00a83a3042a1f240d789950d56017c085829f056a005c02d86bd009235541238ab10546187c44b894b078e120420b9369130e03bc0ae8037011209c201bc00d02720eec18389d1044a2fda00ac03700a2013c1458e8d009a01240298d55048e12dc05b8043016a015c13b827d0029015e15a831a802b1abc02d8281002a08b4117843f07be03dc54187f6809b013c14580d904ee00dc7468359009a005470e81cf219100560068015061a0342026c02900860132028c05b0ad60144027828b006e3a3402d805f00ae112c024824707be02dc3fb8d930166031c0bb405180be1bf2027c9f3006f020c01b804f00b6017c028806d00520202041c10703361fbc06c40818a72035a036ce8d009e00341864057887e2e0406c4051806e0a2c02880d904ee013c746800d061a0692028c135020e027c02482c1022900de027809f090204d4083805f001a1f3414281c301b201240cd8053006e0b0408a805b082e10fc14c404f813e120409a810700b614cc746805f001a1af402787cd050a070c06c80490336014c01b82c1022a105c21f818f090a0894538846f022e40bc8b8912d064245e2027c0430052432426c8104808704142658ac4808300ac4b491b0806f128404f4025814a06aa00ec129008619ac0628dc0802b009482b8ed920ca013c82d804120c200ac30f801d002a0fb49a29020803b009482b8ed9006e0104027906520c61b04306905b20c200ac3b28a6126da4084132801d207213140e9820a803b26540418c4f003a017c0d8404f804a014c82b4041804a355482b4037804a415c76c9065090e014c82d4025804a05548324025806e4184020936d204200ac1328a1500824db4810802b04ca0f4c012403789220f4c01b404187a63a34810804104ca00aa020d02120ae005402090610a12015c2334041a0ae124401bc0370ce6415c020905701a6005474684c120420b9c03640419d1a418c339902100821e5c2f940418f2e0102012d05720c600dc012906100a2020400a848109161404065905b04324172012c5090a0613f400a804f20ba011429986dd0332068ca7a864d00490206831905700a20054036c40f0aa6015e16d802a80a3033c06980a500833f240544037a06a418c82b84211d1a4082012c11300da060a00cc0250126016c040814b00321bcc0498191249e3ceca71805100ae06f412287c30e6255043bf83b3019200dc0e5804118e62f5c2d29102806f151c0e68037012902060a580190de606440c280810de23a02040c14b00321bcc0498191249e3ceca71805100ae0a2437586f101021cc40b580bb0a8e1fec7d08407018102ee14486f302890206028802500ae03cc3798093032229040a58019249e3ceca7183b1037a1c8c20680811a2a4e8431f855704a5024e0a586eb0de2) (q (ReplayFast.packedGroup 6 0x1dc2ad8a4d00360172003c003006200ea000c0010006136c0114005800200140098c52800b00bc005801f00aa0794001808b0cee0e54008801d28f6501404380090a8a1d02000c01f000e0004016800c800300340008007005e01441a0803706760c7c00184db004e4d1c03a40018032001400a800d000601f40008038800f003400d8155005e000c007812d042a00643a680770ab6139c0038038802b0054621400f860e04e41b0800e8027063400a8033004a005c228800d0026027c00b81550336128401081fd0d8e423c2828b42804b00cc00a8017030d008636382e702b607f2003c03d0d8d001620b8005000e560c0108417002a0342010cba51545005e0068001803600042b28019007a14e40978027002200d40148fab0b5a22dc46180030e1a132426d804a800300f4000805900410006000801128f600aa000c1df0abe00f429c80110002005c012811d0b5e23bc00184db01ea059200bc017002100060008f49095e018a00bd47b002d005600a8010807b00f413a803f10b900f61638013009200447468015007a03cc20b826d02aa0004520804300d60954173804109020f646ff8873107a2ea49c94043a992006c01f80a51b3a096a020c011003600d4086403f8022005402984b7021a055402985c50092129a01ac0011add00c633b839113a90096a3d814c802b003400081150d0612dc00d938e800f1c8c027400589ae136400a400180623a34002808f001a0efc1de8011024a064c00d827f04fa07f431480351d2a0b9c000802506820cec5c080070d8e11340ad8041170625dc3384007800a001c00680250676152c1638e8d006204940478e950002006c021852b0902559c001803f00ae552c1bf85fc80870014006802506762e0474a8031089500960028e950062001c0128b810a960d1c39c844d022900960028193001a0ef4008827d04fe3a340318031024a023c0fe8007067e08b4184830b0c9a04ac021809f004a20ec09085151985010e02180bf0199010e00d813503160ecc37e403585ca0f22002c00d0036109c00680131d1a010c36f8e9500620554520801b076201ac18681fd006a1204173800102b2231443e8851008a0b1c002818d026a0b1417b8334808b006c54a94e3026a3e8c302404385ea098c0314035801a3a3474a8155002607f4186804305cd0006173806b086a25dc000920504be3d42018c03100923a5402d40319aaa3b647468125211e0124363803503fa141474a82e702b62d0a003c007008a346c006801104fe09f40aa80a7093a4db40239345035a00c42f781ef03fe104a022c155000e127424c80350982017c013403580260032003c4c1001a004413f827d008a0efc053809f0236262400380351045011600684c11d1a0554186957d00260b9c0fe804382b2009201ac39d02e100c60d688f5001900960338b3e8027004c0bd82750271004e29980131f7604c4008819f002607bc02282fd163a04ac02d804906da15aa00dc025003614cc02281ef00263eec04e81a70aca00440848b2b28b60bf405280b30b05006e01a80250e72006c2b280248037002c00d80250abe1bf401a803107de07bc0088043017e02dc0598583015e060417e40438022006c01280cb0236010c2e3403580620fbc0128049001600f400d8fbb08ba36743c794a706da20ea018c135013e0094005803d006200d2021c3bd077e01b201cc4db011500d60058025009200f422580110036027c0aa801d28f60ff425b849d08da00d40708564806b04f40008003077606e2018c0490896268ca0f849d29b10096012817d014639740b684510015006e00c801a804b009402d821d00fa00960128031003600d417286fc806b131c13c8364804b025c012803502c21b4c1b24035804a00c400d83bd025600d418c830502a227c40314035853604d4405959f06d20d940cd845101da0eec5d28a1d01be000a012c025042a018c01c8013015607bc0188347006a20ec06e815113e100d613c8010804b00e40088279015600e44ca8025093a209400e40258072004c018801b02aa032c01282e52b3e13cc01a8cc30006135401d403994ea0b94018801b0df900c63e58031067e0d0401c81ef01560b7c008804314ea52e41d4879904de3ab4075806e8087004416f817b042a018c052899504f20ccc41d85470426224c05f80b308a21fea01cc031068205ec0318019007200bc2568050805f00bc001403980862f4c017804301fa136c03040318f96117403e402f89b600ba00dc75102aa00e4083937b009a35540088071006212dc9cf807d037615ac9c8844b132a01a400d407182aa1d449bd804d002212dc14d810703263554037856b089601a408882e500c600ac0c784ad004101be228811480db368c3ac8189132a09e40ab893902a604aa033c4d3005d0166a3d8010805b07bc2e28155025a1f1c37b8039289255dc05f80b90022016405b82310059018e00184db00fd00d601a876280bf07f40358509211d00f60068011021e030c02f8e95007a049c07d829b05fa07bc0b7883b0b06273202fc10d027e0042029c00d032e57140f78155009a06dcaa0805f00a602fc009807914ce051a02fc1970f8e0352024cab1048e10fc00e8499094201240a18db106ee52dc25a879302da0a2c0df897508ba55dc0bd4057807e19dc001403f807e) (ReplayFast.packedGroup 1 0x6136c00080db0002001401781e5001a000c02a8065011619dc00380632992)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37939 : (runProg 6 (evenMask 217) (s37939,get4 s37939 0) p37939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h40 h48 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z6682,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4478,(R Z7483 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,(R Z5120 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2535 113),Z5760,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3644,Z6846,(R Z166 u20 20)⟩,⟨Z1181,Z4726,(R (R Z7724 u94 94) u116 116),Z1181⟩,⟨Z1924,(R (R Z5239 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2776,(R Z6020 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z423 1),Z3885,Z7161,(R u1 Z423 1)⟩,⟨Z1366,Z4873,Z1366,Z1366⟩,⟨Z2145,(R Z5332 u86 86),Z2145,Z2145⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z6250 u94 94),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4196 u20 20) u84 84),Z7279,(R u79 Z656 79)⟩,⟨Z1510,(R Z4989 u76 76),Z1510,Z1510⟩,⟨(R Z2321 u47 47),(R Z5559 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3232 63),Z6478,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3500,Z6752,(R u65 Z27 65)⟩,⟨Z935,Z4524,(R Z7624 u116 116),Z935⟩,⟨(R u40 Z1823 40),Z5154,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z5790,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3716,(R Z7042 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1248,(R Z4761 u106 106),(R Z7766 u116 116),Z1248⟩,⟨(R u70 Z1968 70),(R (R Z5259 u20 20) u84 84),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u63 Z2814 63),Z6130,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z475,(R Z4024 u106 106),(R Z7191 u94 94),Z475⟩,⟨Z1395,(R Z4910 u76 76),Z1395,Z1395⟩,⟨Z2218,(R (R Z5366 u86 86) u106 106),Z2218,Z2218⟩,⟨Z3068,Z6286,Z3068,Z3068⟩⟩,⟨⟨(R u70 Z706 70),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7332 u94 94),(R u70 Z706 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5016 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2350 48),Z5597,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3257 127),(R Z6518 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,Z6788,(R u65 Z64 65)⟩,⟨Z1026,Z4572,(R Z7649 u116 116),Z1026⟩,⟨Z1848,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1848,Z1848⟩,⟨Z2652,(R Z5838 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3765,(R Z7096 u94 94),(R (R u70 Z294 70) u86 86)⟩,⟨Z1285,(R Z4785 u86 86),(R Z7846 u116 116),Z1285⟩,⟨(R u40 Z2034 40),(R (R Z5277 u20 20) u84 84),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2871 40),Z6170,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z512,(R Z4088 u76 76),Z7223,Z512⟩,⟨Z1433,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1433,Z1433⟩,⟨(R u48 Z2247 48),(R Z5394 u86 86),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3127 63),Z6342,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4274 u86 86),Z7368,(R u79 Z745 79)⟩,⟨(R Z1655 u94 94),(R (R Z5037 u76 76) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2383,Z5658,Z2383,Z2383⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6562,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3604,Z6825,(R u65 Z115 65)⟩,⟨Z1083,Z4632,(R Z7692 u94 94),Z1083⟩,⟨Z1891,(R (R Z5220 u20 20) u84 84),Z1891,Z1891⟩,⟨(R u113 Z2731 113),Z5978,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R Z7119 u94 94),(R u79 Z335 79)⟩,⟨Z1316,Z4823,Z1316,Z1316⟩,⟨Z2084,(R (R (R Z5296 u20 20) u84 84) u106 106),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6210,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z585,Z4148,(R Z7246 u94 94),Z585⟩,⟨Z1492,(R Z4966 u76 76),Z1492,Z1492⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5514 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3186,(R Z6438 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z763 15),Z4374,(R (R Z7441 u94 94) u116 116),(R u15 Z763 15)⟩,⟨(R Z1759 u106 106),(R (R Z5065 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2515 49),(R Z5718 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,Z6612,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6696,(R u1 Z8 1)⟩,⟨Z882,(R Z4488 u106 106),Z7573,Z882⟩,⟨Z1809,(R Z5131 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2540 113),Z5765,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3661,Z6858,(R Z189 u76 76)⟩,⟨(R u88 Z1228 88),(R Z4737 u76 76),(R (R Z7730 u94 94) u116 116),(R u88 Z1228 88)⟩,⟨Z1929,(R (R Z5245 u20 20) u84 84),Z1929,Z1929⟩,⟨Z2787,Z6104,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3982 u20 20) u84 84),Z7168,(R u65 Z440 65)⟩,⟨Z1375,Z4880,Z1375,Z1375⟩,⟨Z2154,(R Z5337 u86 86),Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z6258,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4204 u20 20) u84 84),(R Z7284 u116 116),(R u79 Z660 79)⟩,⟨Z1514,(R Z4997 u76 76),Z1514,Z1514⟩,⟨Z2329,(R Z5567 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z6486,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z6756,(R u65 Z31 65)⟩,⟨(R Z941 u20 20),Z4542,(R Z7633 u94 94),(R Z941 u20 20)⟩,⟨Z1828,Z5167,Z1828,Z1828⟩,⟨(R u49 Z2596 49),(R Z5799 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,Z7049,(R u65 Z232 65)⟩,⟨Z1257,(R (R Z4771 u20 20) u84 84),(R Z7794 u116 116),Z1257⟩,⟨Z1977,(R (R Z5263 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6138,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z482,Z4044,Z7196,Z482⟩,⟨Z1401,(R Z4915 u76 76),Z1401,Z1401⟩,⟨Z2225,(R Z5373 u86 86),Z2225,Z2225⟩,⟨(R Z3095 u58 58),(R Z6306 u94 94),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4232 u20 20) u84 84),(R Z7340 u116 116),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5022 u76 76) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2358,Z5606,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R Z6526 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3575,(R Z6807 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1044,Z4584,Z7662,Z1044⟩,⟨(R Z1866 u104 104),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2669 u20 20),Z5854,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3794,Z7103,(R (R u70 Z298 70) u86 86)⟩,⟨Z1289,(R Z4791 u86 86),Z1289,Z1289⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5282 u20 20) u84 84),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u88 Z2889 88),Z6182,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4100 u76 76),Z7228,(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2252,(R (R Z5401 u86 86) u106 106),Z2252,Z2252⟩,⟨(R u63 Z3140 63),Z6410,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4288 u86 86) u106 106),(R Z7412 u94 94),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),Z5663,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3295 127),Z6578,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R Z6830 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4652 u106 106),(R Z7700 u94 94),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1897,(R (R Z5225 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z5990,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,(R Z7124 u94 94),(R u79 Z344 79)⟩,⟨(R u122 Z1323 122),Z4857,(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2108,(R (R Z5301 u20 20) u84 84),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6218,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z590,Z4160,Z7252,Z590⟩,⟨(R Z1496 u94 94),(R Z4970 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5525 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3199 u58 58),(R Z6450 u94 94),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4410,Z7449,(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1763 u106 106),(R (R Z5072 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2520 49),Z5724,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3359,Z6624,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z6736,(R u65 Z19 65)⟩,⟨(R Z888 u20 20),Z4502,(R (R Z7585 u94 94) u116 116),(R Z888 u20 20)⟩,⟨Z1814,Z5138,Z1814,Z1814⟩,⟨(R u49 Z2545 49),(R Z5769 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3689,Z6872,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4743 u76 76),Z7744,(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z1936 40),(R (R Z5249 u20 20) u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2796,Z6112,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z449 65),Z3996,Z7176,(R u65 Z449 65)⟩,⟨Z1383,(R Z4886 u106 106),Z1383,Z1383⟩,⟨Z2189,(R Z5353 u86 86),Z2189,Z2189⟩,⟨(R u127 Z3049 127),Z6270,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z683,(R (R Z4212 u20 20) u84 84),(R Z7290 u116 116),Z683⟩,⟨Z1518,(R Z5006 u76 76),Z1518,Z1518⟩,⟨Z2341,Z5578,Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R Z6498 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R Z6761 u116 116),(R u1 Z37 1)⟩,⟨Z962,Z4554,(R Z7638 u94 94),Z962⟩,⟨Z1832,(R Z5175 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2607 49),(R Z5820 u106 106),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R Z7057 u94 94),(R u65 Z239 65)⟩,⟨Z1262,(R (R Z4775 u20 20) u84 84),(R Z7815 u116 116),Z1262⟩,⟨Z2022,(R (R Z5268 u20 20) u84 84),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6150,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z491,(R (R (R Z4056 u20 20) u76 76) u84 84),Z7200,Z491⟩,⟨Z1410,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),Z1410,Z1410⟩,⟨Z2237,(R Z5379 u86 86),Z2237,Z2237⟩,⟨(R u122 Z3101 122),Z6318,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4244 u20 20) u84 84),(R Z7348 u94 94),(R u15 Z731 15)⟩,⟨Z1606,(R Z5027 u76 76),Z1606,Z1606⟩,⟨(R u48 Z2362 48),(R Z5625 u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3266 63),Z6540,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3587,Z6814,Z88⟩,⟨Z1064,Z4600,Z7674,Z1064⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5206 u20 20) u84 84) u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R Z5942 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u15 Z314 15),Z3809,Z7109,(R u15 Z314 15)⟩,⟨Z1294,(R Z4798 u86 86),Z1294,Z1294⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5286 u20 20) u84 84),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u49 Z2927 49),(R Z6190 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4120 u76 76),Z7236,(R u79 Z557 79)⟩,⟨Z1453,(R (R Z4939 u76 76) u86 86),Z1453,Z1453⟩,⟨Z2256,Z5418,Z2256,Z2256⟩,⟨(R u127 Z3154 127),Z6418,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4310 u86 86),Z7429,(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5050 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5679,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6586,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z6835 u94 94),(R u65 Z130 65)⟩,⟨Z1142,(R Z4664 u106 106),(R Z7708 u94 94),Z1142⟩,⟨Z1906,(R (R Z5229 u20 20) u84 84),Z1906,Z1906⟩,⟨Z2750,Z5998,Z2750,Z2750⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3873,Z7132,(R u88 (R u70 Z382 70) 88)⟩,⟨(R u122 Z1330 122),Z4863,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R Z2133 u106 106),(R (R Z5310 u20 20) u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u122 Z3002 122),Z6226,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,Z7261,(R u15 Z622 15)⟩,⟨Z1502,(R Z4974 u76 76),Z1502,Z1502⟩,⟨Z2301,Z5540,Z2301,Z2301⟩,⟨(R u122 Z3208 122),Z6458,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z792 79),Z4436,Z7459,(R u79 Z792 79)⟩,⟨Z1783,(R (R Z5081 u86 86) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2527 113),(R Z5733 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R Z6662 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z6744,(R u65 Z23 65)⟩,⟨(R Z914 u84 84),Z4516,Z7601,(R Z914 u84 84)⟩,⟨(R u40 Z1819 40),Z5148,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z5777,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩⟩,⟨⟨(R u1 Z211 1),Z3701,(R Z6881 u116 116),(R u1 Z211 1)⟩,⟨Z1236,(R Z4749 u76 76),Z7757,Z1236⟩,⟨(R u70 Z1957 70),(R (R Z5255 u20 20) u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R Z2803 u86 86),Z6124,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z459,Z4008,Z7183,Z459⟩,⟨Z1390,Z4902,Z1390,Z1390⟩,⟨(R Z2211 u47 47),(R Z5360 u86 86),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3057 127),Z6278,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4218 u20 20) u84 84),(R Z7304 u116 116),(R Z695 u6 6)⟩,⟨Z1522,(R Z5012 u76 76),Z1522,Z1522⟩,⟨Z2345,Z5589,Z2345,Z2345⟩,⟨(R u127 Z3253 127),(R Z6510 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z6781,(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z4562 u106 106),Z7644,(R Z967 u84 84)⟩,⟨(R u40 Z1836 40),(R (R (R Z5193 u20 20) u84 84) u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2634 113),Z5829,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3760,Z7077,(R u70 Z284 70)⟩,⟨Z1268,(R (R Z4779 u20 20) u84 84),(R Z7837 u116 116),Z1268⟩,⟨(R Z2028 u104 104),(R (R Z5272 u20 20) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6158 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4080 u76 76),Z7218,(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1420 u20 20),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2242,(R (R Z5383 u86 86) u106 106),Z2242,Z2242⟩,⟨(R u122 Z3113 122),Z6334,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4252 u20 20) u84 84),Z7354,(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1630 u24 24),(R Z5033 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2366,(R Z5637 u106 106),Z2366,Z2366⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6554,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,Z6820,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),Z4616,(R Z7682 u116 116),(R Z1072 u86 86)⟩,⟨Z1879,(R (R Z5214 u20 20) u84 84),Z1879,Z1879⟩,⟨(R u49 Z2713 49),Z5964,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,Z7114,(R u15 Z320 15)⟩,⟨Z1302,Z4818,Z1302,Z1302⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z5291 u20 20) u84 84),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6198,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z579,Z4140,(R Z7242 u94 94),Z579⟩,⟨Z1470,(R (R Z4946 u76 76) u86 86),Z1470,Z1470⟩,⟨(R u48 Z2260 48),Z5465,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3166 127),Z6430,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4340,(R Z7434 u94 94),(R u15 Z759 15)⟩,⟨Z1735,(R (R Z5061 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5710 u106 106),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3324,Z6594,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3637,Z6842,(R Z162 u20 20)⟩,⟨(R u88 Z1158 88),Z4688,(R Z7719 u94 94),(R u88 Z1158 88)⟩,⟨Z1919,(R (R Z5234 u20 20) u84 84),Z1919,Z1919⟩,⟨Z2769,Z6012,Z2769,Z2769⟩⟩,⟨⟨(R u88 Z396 88),Z3879,Z7141,(R u88 Z396 88)⟩,⟨Z1343,Z4868,Z1343,Z1343⟩,⟨Z2138,(R Z5327 u86 86),Z2138,Z2138⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6242,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4188,Z7268,(R u79 Z645 79)⟩,⟨Z1506,(R Z4979 u76 76),Z1506,Z1506⟩,⟨Z2312,Z5550,Z2312,Z2312⟩,⟨(R u122 Z3215 122),Z6470,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4460,Z7477,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1789,Z5104,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z5755,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,Z6674,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z6684,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4480,Z7484,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,Z5125,Z1800,Z1800⟩,⟨(R u113 Z2536 113),(R Z5761 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3645,Z6851,(R Z167 u20 20)⟩,⟨(R u88 Z1216 88),Z4732,(R Z7725 u94 94),(R u88 Z1216 88)⟩,⟨(R u40 Z1925 40),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2778,Z6022,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z426 1),Z3886,Z7163,(R u1 Z426 1)⟩,⟨Z1369,Z4875,Z1369,Z1369⟩,⟨Z2147,(R (R Z5333 u86 86) u106 106),Z2147,Z2147⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z6252 u94 94),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4198 u20 20) u84 84),(R Z7280 u116 116),(R u79 Z657 79)⟩,⟨Z1511,(R Z4992 u76 76),Z1511,Z1511⟩,⟨Z2326,Z5561,Z2326,Z2326⟩,⟨(R u63 Z3233 63),Z6480,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R Z6753 u94 94),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z4528 u106 106),(R Z7627 u116 116),(R Z938 u20 20)⟩,⟨(R u40 Z1824 40),Z5156,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2577 113),Z5793,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3718,Z7043,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1251,Z4765,Z7783,Z1251⟩,⟨(R u70 Z1969 70),(R (R Z5260 u20 20) u84 84),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u63 Z2815 63),Z6132,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z478,Z4028,Z7192,Z478⟩,⟨Z1397,(R Z4911 u76 76),Z1397,Z1397⟩,⟨Z2219,(R Z5368 u86 86),Z2219,Z2219⟩,⟨Z3071,Z6288,Z3071,Z3071⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4229 u20 20) u84 84),Z7333,(R u70 Z708 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5018 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2351 48),Z5599,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),(R Z6520 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R Z6790 u116 116),(R u65 Z65 65)⟩,⟨Z1027,Z4578,Z7650,Z1027⟩,⟨Z1853,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1853,Z1853⟩,⟨Z2658,(R Z5842 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u70 Z295 70),Z3767,Z7097,(R u70 Z295 70)⟩,⟨Z1286,(R Z4788 u86 86),(R Z7849 u116 116),Z1286⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R (R Z5278 u20 20) u84 84) u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u40 Z2873 40),Z6172,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4092 u76 76),(R Z7224 u116 116),(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 Z2248 48),(R Z5395 u86 86),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3128 63),Z6404,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4276 u86 86),Z7375,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5039 u76 76) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2384,Z5660,Z2384,Z2384⟩,⟨(R u127 Z3291 127),Z6564,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z6826 u116 116),(R u65 Z116 65)⟩,⟨Z1085,Z4640,(R Z7693 u94 94),Z1085⟩,⟨Z1892,(R (R Z5222 u20 20) u84 84),Z1892,Z1892⟩,⟨(R u113 Z2732 113),Z5980,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R Z7120 u94 94),(R u79 Z340 79)⟩,⟨Z1317,Z4827,Z1317,Z1317⟩,⟨Z2086,(R (R (R Z5297 u20 20) u84 84) u106 106),Z2086,Z2086⟩,⟨(R u113 Z2953 113),Z6212,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z586,Z4150,Z7248,Z586⟩,⟨Z1493,(R Z4967 u76 76),Z1493,Z1493⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5519,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3192,(R Z6440 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z764 15),Z4386,(R Z7442 u94 94),(R u15 Z764 15)⟩,⟨(R Z1760 u106 106),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2516 49),Z5720,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3351,Z6616,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R Z6702 u116 116),(R u1 Z9 1)⟩,⟨(R Z885 u20 20),Z4492,Z7574,(R Z885 u20 20)⟩,⟨Z1810,Z5135,Z1810,Z1810⟩,⟨Z2541,Z5766,Z2541,Z2541⟩⟩,⟨⟨(R Z190 u84 84),Z3663,Z6861,(R Z190 u84 84)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4738 u76 76),Z7736,(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1930,(R (R Z5246 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2790,Z6106,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3984 u20 20) u84 84),(R Z7170 u116 116),(R u65 Z441 65)⟩,⟨Z1376,Z4881,Z1376,Z1376⟩,⟨(R Z2157 u58 58),(R Z5340 u86 86),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u63 Z3031 63),Z6260,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z669,(R (R Z4206 u20 20) u84 84),Z7285,Z669⟩,⟨Z1515,(R Z5002 u76 76),Z1515,Z1515⟩,⟨Z2330,(R Z5569 u106 106),Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6488,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z6758,(R u65 Z32 65)⟩,⟨Z943,Z4544,(R Z7634 u94 94),Z943⟩,⟨(R u40 Z1829 40),Z5169,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2597 49),Z5808,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R Z7050 u116 116),(R u65 Z233 65)⟩,⟨Z1259,(R (R Z4772 u20 20) u84 84),Z7808,Z1259⟩,⟨(R u40 Z1978 40),(R (R Z5265 u20 20) u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2837 127),Z6140,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z483,Z4046,Z7197,Z483⟩,⟨Z1404,(R Z4916 u76 76),Z1404,Z1404⟩,⟨Z2229,(R Z5374 u86 86),Z2229,Z2229⟩,⟨Z3096,Z6310,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4234 u20 20) u84 84),Z7341,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5023 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2359 48),Z5611,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3263 127),Z6534,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z6808,(R u65 Z69 65)⟩,⟨Z1045,Z4586,Z7663,Z1045⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z5202 u20 20) u84 84) u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2670 u20 20),Z5855,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3795,(R Z7104 u116 116),(R (R u70 Z299 70) u86 86)⟩,⟨Z1290,(R (R Z4792 u86 86) u106 106),Z1290,Z1290⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z5283 u20 20) u84 84),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u88 Z2900 88),Z6184,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4104 u76 76),Z7233,(R u79 Z551 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 Z2253 48),(R (R Z5402 u86 86) u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3151 127),Z6412,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4296 u86 86),(R Z7423 u94 94),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5044 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5664,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),Z6580,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z6831 u94 94),(R u65 Z127 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R Z4653 u106 106),(R (R Z7702 u94 94) u116 116),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1899,(R (R Z5226 u20 20) u84 84),Z1899,Z1899⟩,⟨(R u113 Z2743 113),Z5992,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R (R Z7125 u94 94) u116 116),(R u79 Z346 79)⟩,⟨(R u122 Z1324 122),Z4859,(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2121,(R (R Z5304 u20 20) u84 84),Z2121,Z2121⟩,⟨(R u122 Z2992 122),Z6220,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z591,(R Z4164 u106 106),Z7253,Z591⟩,⟨(R Z1497 u94 94),(R Z4971 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5532,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R Z3200 u58 58),(R Z6452 u94 94),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4418,(R Z7450 u116 116),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1765,(R Z5074 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z5729,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3366,Z6654,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z6737 u94 94),(R u65 Z20 65)⟩,⟨Z889,Z4508,(R Z7586 u94 94),Z889⟩,⟨Z1815,Z5145,Z1815,Z1815⟩,⟨(R u49 Z2547 49),(R Z5771 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z194,Z3690,Z6874,Z194⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4744 u76 76) u106 106),(R Z7745 u116 116),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z1938 40),(R (R Z5250 u20 20) u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2800,Z6118,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),Z4000,(R Z7177 u94 94),(R u65 Z450 65)⟩,⟨Z1387,(R Z4888 u106 106),Z1387,Z1387⟩,⟨Z2191,(R Z5354 u86 86),Z2191,Z2191⟩,⟨(R u127 Z3050 127),Z6272,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z690,(R (R Z4214 u20 20) u84 84),Z7295,Z690⟩,⟨Z1519,(R Z5007 u76 76),Z1519,Z1519⟩,⟨Z2342,Z5580,Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z6500 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z6762,(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4556,(R Z7639 u94 94),(R Z964 u84 84)⟩,⟨Z1833,(R Z5177 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2610 49),(R Z5822 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3756,Z7064,(R u70 Z275 70)⟩,⟨Z1264,(R (R Z4776 u20 20) u84 84),Z7833,Z1264⟩,⟨(R Z2024 u104 104),(R (R Z5269 u20 20) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),Z6152,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z502,(R Z4064 u76 76),Z7215,Z502⟩,⟨Z1413,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1413,Z1413⟩,⟨Z2238,(R Z5380 u86 86),Z2238,Z2238⟩,⟨Z3107,Z6320,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4246 u20 20) u84 84),(R Z7349 u94 94),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5028 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2363 48),Z5630,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6546,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z6816,(R u1 Z89 1)⟩,⟨Z1065,Z4604,Z7678,Z1065⟩,⟨Z1871,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1871,Z1871⟩,⟨Z2700,Z5958,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z315 15),Z3810,Z7110,(R u15 Z315 15)⟩,⟨Z1296,Z4815,Z1296,Z1296⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z5287 u20 20) u84 84),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u49 Z2929 49),(R Z6192 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4122 u20 20) u84 84),(R Z7238 u94 94),(R Z562 u76 76)⟩,⟨Z1455,(R (R Z4941 u76 76) u86 86),Z1455,Z1455⟩,⟨Z2257,(R Z5424 u106 106),Z2257,Z2257⟩,⟨(R u127 Z3162 127),Z6420,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4320,Z7430,(R u79 Z754 79)⟩,⟨Z1712,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5692 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z6588,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R (R Z6836 u94 94) u116 116),Z139⟩,⟨(R Z1153 u24 24),(R Z4668 u106 106),(R (R Z7709 u94 94) u116 116),(R Z1153 u24 24)⟩,⟨Z1911,(R (R Z5230 u20 20) u84 84),Z1911,Z1911⟩,⟨Z2753,Z6000,Z2753,Z2753⟩⟩,⟨⟨(R u88 Z385 88),Z3874,Z7133,(R u88 Z385 88)⟩,⟨(R u122 Z1334 122),Z4865,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R Z2134 u106 106),(R (R Z5311 u20 20) u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 Z3004 122),Z6228,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u15 Z633 15),Z4178,(R Z7262 u116 116),(R u15 Z633 15)⟩,⟨Z1503,(R Z4976 u76 76),Z1503,Z1503⟩,⟨Z2302,(R Z5544 u106 106),Z2302,Z2302⟩,⟨(R u122 Z3209 122),Z6460,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4440,(R Z7465 u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1785,(R Z5085 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2528 113),Z5751,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R Z6664 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R Z6745 u116 116),(R u65 Z24 65)⟩,⟨(R Z915 u86 86),Z4518,Z7619,(R Z915 u86 86)⟩,⟨Z1820,Z5149,Z1820,Z1820⟩,⟨(R u113 Z2573 113),Z5780,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3703,Z7038,(R u1 Z212 1)⟩,⟨Z1239,(R (R Z4751 u20 20) u84 84),Z7759,Z1239⟩,⟨Z1958,(R (R Z5256 u20 20) u84 84),Z1958,Z1958⟩,⟨(R Z2804 u86 86),(R Z6125 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z471,Z4012,(R Z7185 u116 116),Z471⟩,⟨Z1392,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1392,Z1392⟩,⟨(R Z2212 u47 47),(R Z5361 u86 86),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3061 127),Z6280,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4222 u20 20) u84 84),Z7305,(R Z696 u6 6)⟩,⟨Z1523,(R Z5013 u76 76),Z1523,Z1523⟩,⟨Z2347,(R Z5591 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3254 127),(R Z6512 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R Z6782 u94 94),(R u1 Z45 1)⟩,⟨Z969,(R Z4564 u106 106),Z7646,Z969⟩,⟨(R u40 Z1837 40),(R (R (R Z5194 u20 20) u84 84) u86 86),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2635 113),Z5831,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3762,Z7078,(R u70 Z286 70)⟩,⟨Z1273,(R (R Z4781 u20 20) u84 84),(R Z7840 u116 116),Z1273⟩,⟨Z2029,(R (R Z5274 u20 20) u84 84),Z2029,Z2029⟩,⟨Z2855,(R Z6160 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4082 u76 76),Z7219,(R (R Z509 u76 76) u106 106)⟩,⟨Z1421,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1421,Z1421⟩,⟨(R u48 Z2243 48),(R Z5387 u86 86),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3116,Z6336,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z742 79),(R Z4258 u86 86),Z7357,(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),(R Z5034 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2367,Z5653,Z2367,Z2367⟩,⟨(R u63 Z3271 63),Z6556,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,Z6821,(R u1 Z101 1)⟩,⟨(R Z1074 u86 86),(R Z4621 u106 106),(R Z7685 u116 116),(R Z1074 u86 86)⟩,⟨Z1881,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1881,Z1881⟩,⟨(R u49 Z2719 49),Z5966,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R Z7115 u116 116),(R u79 Z328 79)⟩,⟨Z1305,(R Z4819 u106 106),Z1305,Z1305⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6200,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z580,Z4142,(R Z7243 u94 94),Z580⟩,⟨Z1471,(R (R Z4950 u76 76) u86 86),Z1471,Z1471⟩,⟨(R u48 Z2261 48),Z5509,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,Z6432,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z760 15),(R Z4344 u106 106),(R Z7435 u94 94),(R u15 Z760 15)⟩,⟨Z1736,(R (R Z5062 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2509 49),Z5712,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,Z6596,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z163,Z3639,Z6843,Z163⟩,⟨(R u88 Z1159 88),Z4700,(R (R Z7720 u94 94) u116 116),(R u88 Z1159 88)⟩,⟨Z1920,(R (R Z5236 u20 20) u84 84),Z1920,Z1920⟩,⟨Z2773,Z6014,Z2773,Z2773⟩⟩,⟨⟨Z406,Z3880,Z7147,Z406⟩,⟨Z1355,(R Z4869 u106 106),Z1355,Z1355⟩,⟨Z2140,(R Z5328 u86 86),Z2140,Z2140⟩,⟨(R u122 Z3013 122),Z6244,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7269 u116 116),(R u79 Z646 79)⟩,⟨Z1507,(R Z4980 u76 76),Z1507,Z1507⟩,⟨Z2313,(R Z5552 u106 106),Z2313,Z2313⟩,⟨Z3217,Z6472,Z3217,Z3217⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4470,Z7479,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1796,Z5105,Z1796,Z1796⟩,⟨(R u113 Z2532 113),Z5756,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,Z6676,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R Z6690 u116 116),(R u1 Z5 1)⟩,⟨Z864,Z4482,(R Z7486 u116 116),Z864⟩,⟨Z1801,Z5127,Z1801,Z1801⟩,⟨(R u113 Z2537 113),Z5762,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z174,Z3649,(R Z6853 u116 116),Z174⟩,⟨(R u88 Z1217 88),(R Z4733 u76 76),(R (R Z7727 u94 94) u116 116),(R u88 Z1217 88)⟩,⟨(R u40 Z1926 40),(R (R Z5241 u20 20) u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2781,Z6024,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),(R Z3976 u76 76),Z7165,(R u65 Z434 65)⟩,⟨Z1370,(R Z4876 u106 106),Z1370,Z1370⟩,⟨Z2149,(R Z5334 u86 86),Z2149,Z2149⟩,⟨Z3018,Z6254,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4200 u20 20) u84 84),Z7281,(R u79 Z658 79)⟩,⟨Z1512,(R (R Z4995 u76 76) u106 106),Z1512,Z1512⟩,⟨Z2327,Z5563,Z2327,Z2327⟩,⟨(R u63 Z3234 63),(R Z6482 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z6754,(R u65 Z29 65)⟩,⟨(R Z939 u20 20),Z4532,Z7628,(R Z939 u20 20)⟩,⟨(R u40 Z1825 40),Z5157,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2594,Z5795,Z2594,Z2594⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3719,Z7047,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1254,(R (R (R Z4768 u20 20) u84 84) u86 86),Z7787,Z1254⟩,⟨(R u70 Z1970 70),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u63 Z2820 63),Z6134,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z480,Z4032,Z7193,Z480⟩,⟨Z1398,(R Z4912 u76 76),Z1398,Z1398⟩,⟨Z2223,(R Z5370 u86 86),Z2223,Z2223⟩,⟨Z3091,Z6298,Z3091,Z3091⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4230 u20 20) u84 84),Z7338,(R u70 Z712 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5019 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2352 48),Z5600,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,Z6791,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1038,Z4580,Z7655,Z1038⟩,⟨Z1859,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1859,Z1859⟩,⟨Z2664,(R Z5844 u106 106),Z2664,Z2664⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3774,Z7101,(R (R u70 Z296 70) u86 86)⟩,⟨Z1287,(R Z4789 u86 86),Z1287,Z1287⟩,⟨(R u40 Z2036 40),(R (R Z5279 u20 20) u84 84),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u40 Z2876 40),Z6174,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4096 u76 76) u106 106),Z7225,(R u15 Z519 15)⟩,⟨(R Z1443 u76 76),(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u48 Z2249 48),(R Z5396 u86 86),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3138 63),(R Z6406 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4278 u86 86),Z7388,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5040 u76 76) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2394,Z5661,Z2394,Z2394⟩,⟨(R u127 Z3292 127),Z6570,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z6827,(R u65 Z117 65)⟩,⟨Z1094,Z4644,(R (R Z7694 u94 94) u116 116),Z1094⟩,⟨Z1894,(R (R Z5223 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R Z5986 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,(R Z7122 u94 94),(R u79 Z341 79)⟩,⟨(R u122 Z1318 122),Z4836,(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2095,(R (R Z5298 u20 20) u84 84),Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6214,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z588,Z4152,Z7249,Z588⟩,⟨(R Z1494 u94 94),(R Z4968 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5521,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3197,Z6442,Z3197,Z3197⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4392,Z7445,(R u48 (R u15 Z765 15) 48)⟩,⟨Z1761,(R (R Z5070 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2517 49),Z5722,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3352,(R Z6618 u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R Z6704 u116 116),(R u1 Z12 1)⟩,⟨(R Z886 u20 20),Z4494,(R Z7583 u94 94),(R Z886 u20 20)⟩,⟨Z1812,Z5136,Z1812,Z1812⟩,⟨(R u49 Z2542 49),Z5767,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3665,Z6869,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4740 u76 76),(R Z7738 u116 116),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1932,(R (R Z5247 u20 20) u84 84),Z1932,Z1932⟩,⟨Z2791,Z6108,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z446 65),(R Z3986 u86 86),Z7173,(R u65 Z446 65)⟩,⟨Z1381,Z4882,Z1381,Z1381⟩,⟨(R Z2159 u58 58),(R Z5341 u86 86),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3037 63),Z6262,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z671,(R (R Z4208 u20 20) u84 84),(R Z7287 u116 116),Z671⟩,⟨Z1516,(R Z5003 u76 76),Z1516,Z1516⟩,⟨Z2339,(R Z5571 u106 106),Z2339,Z2339⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6494 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,Z6759,(R u65 Z34 65)⟩,⟨Z960,Z4548,(R Z7635 u94 94),Z960⟩,⟨(R u40 Z1830 40),(R Z5172 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2598 49),(R Z5817 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,Z7051,(R u65 Z237 65)⟩,⟨Z1260,(R (R Z4773 u20 20) u84 84),(R Z7809 u116 116),Z1260⟩,⟨(R u40 Z1983 40),(R (R Z5266 u20 20) u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2840 127),Z6146,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z484,(R Z4052 u76 76),Z7198,Z484⟩,⟨Z1406,(R Z4918 u76 76),Z1406,Z1406⟩,⟨Z2230,(R (R Z5375 u86 86) u106 106),Z2230,Z2230⟩,⟨(R Z3097 u58 58),Z6312,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4236 u20 20) u84 84),(R Z7343 u94 94),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5024 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2360 48),(R Z5618 u106 106),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,Z6536,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3582,Z6812,(R u65 Z70 65)⟩,⟨Z1046,Z4592,Z7665,Z1046⟩,⟨(R Z1868 u116 116),(R (R (R Z5203 u20 20) u84 84) u86 86),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2671 u20 20),Z5890,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R Z7107 u94 94),(R u15 Z308 15)⟩,⟨Z1291,(R Z4796 u86 86),Z1291,Z1291⟩,⟨(R u40 Z2040 40),(R (R Z5284 u20 20) u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6186,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4112 u76 76),Z7234,(R u79 Z555 79)⟩,⟨Z1447,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1447,Z1447⟩,⟨(R u48 Z2254 48),(R Z5406 u86 86),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3152 127),Z6414,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4302 u86 86),Z7424,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5045 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2398 u112 112),Z5670,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3299 127),Z6582,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z6833 u94 94),(R u65 Z128 65)⟩,⟨Z1129,(R Z4656 u106 106),(R Z7703 u94 94),Z1129⟩,⟨Z1900,(R (R Z5227 u20 20) u84 84),Z1900,Z1900⟩,⟨(R u113 Z2744 113),Z5994,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3866,(R Z7126 u94 94),Z349⟩,⟨Z1328,Z4860,Z1328,Z1328⟩,⟨(R Z2130 u106 106),(R (R Z5305 u20 20) u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u122 Z2995 122),(R Z6222 u116 116),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z618,Z4168,(R Z7254 u116 116),Z618⟩,⟨Z1499,(R (R Z4972 u76 76) u106 106),Z1499,Z1499⟩,⟨Z2295,Z5533,Z2295,Z2295⟩,⟨Z3201,Z6454,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z786 79),Z4424,Z7451,(R u79 Z786 79)⟩,⟨Z1770,(R Z5076 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2525 113),Z5730,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3370,Z6656,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z6738,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4510,Z7592,(R (R Z911 u84 84) u86 86)⟩,⟨Z1817,Z5146,Z1817,Z1817⟩,⟨(R u49 Z2548 49),(R Z5772 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3691,(R Z6875 u116 116),(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4745 u76 76),Z7754,(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1941,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1941,Z1941⟩,⟨(R Z2801 u86 86),Z6120,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,Z7180,(R u65 Z452 65)⟩,⟨Z1388,Z4897,Z1388,Z1388⟩,⟨Z2203,(R (R Z5356 u86 86) u106 106),Z2203,Z2203⟩,⟨(R u127 Z3051 127),Z6274,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4215 u20 20) u84 84),(R Z7296 u94 94),(R Z693 u6 6)⟩,⟨Z1520,(R Z5009 u76 76),Z1520,Z1520⟩,⟨Z2343,Z5587,Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z6502 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z6767,(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4558,(R (R Z7640 u94 94) u116 116),(R Z965 u84 84)⟩,⟨Z1834,Z5184,Z1834,Z1834⟩,⟨(R u113 Z2632 113),Z5823,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3758,Z7070,(R u70 Z277 70)⟩,⟨Z1265,(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z7834 u116 116),Z1265⟩,⟨(R Z2025 u104 104),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z6154,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4068 u76 76),(R Z7216 u94 94),(R Z506 u76 76)⟩,⟨(R Z1415 u20 20),(R (R (R Z4923 u20 20) u76 76) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2240,(R Z5381 u86 86),Z2240,Z2240⟩,⟨(R u122 Z3109 122),Z6326,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4248 u20 20) u84 84),(R (R Z7350 u94 94) u116 116),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R (R Z5029 u76 76) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 Z2364 48),(R Z5633 u106 106),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3268 63),Z6548,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R Z6818 u94 94),(R u1 Z90 1)⟩,⟨(R Z1070 u86 86),Z4610,(R Z7679 u116 116),(R Z1070 u86 86)⟩,⟨Z1873,(R (R Z5212 u20 20) u84 84),Z1873,Z1873⟩,⟨(R u49 Z2706 49),Z5960,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3811,Z7112,(R u15 Z317 15)⟩,⟨Z1299,Z4816,Z1299,Z1299⟩,⟨(R u40 Z2046 40),(R (R Z5289 u20 20) u84 84),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2930 49),Z6194,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z568,(R (R Z4124 u20 20) u84 84),(R Z7239 u94 94),Z568⟩,⟨Z1464,(R (R Z4942 u76 76) u86 86),Z1464,Z1464⟩,⟨Z2258,Z5432,Z2258,Z2258⟩,⟨(R u127 Z3163 127),Z6426,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4324,(R Z7431 u116 116),(R u79 Z757 79)⟩,⟨Z1733,(R (R Z5058 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u48 (R u40 Z2465 40) 48),Z5708,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3320,(R Z6590 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z6837 u94 94),Z141⟩,⟨(R Z1154 u24 24),(R Z4672 u106 106),(R Z7710 u94 94),(R Z1154 u24 24)⟩,⟨Z1913,(R (R Z5232 u20 20) u84 84),Z1913,Z1913⟩,⟨Z2767,Z6006,Z2767,Z2767⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3875,(R Z7134 u116 116),(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1335 u94 94),Z4866,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2135,(R (R Z5312 u20 20) u84 84),Z2135,Z2135⟩,⟨(R u122 Z3006 122),Z6234,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4180,Z7263,(R u15 Z634 15)⟩,⟨Z1504,(R Z4977 u76 76),Z1504,Z1504⟩,⟨Z2303,Z5545,Z2303,Z2303⟩,⟨Z3211,Z6462,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4444 u106 106),Z7466,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,(R Z5086 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2529 113),Z5753,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,Z6666,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z6746,(R u65 Z25 65)⟩,⟨Z917,Z4520,(R Z7620 u116 116),Z917⟩,⟨Z1821,(R Z5150 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2574 113),Z5786,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3708,Z7040,(R u1 Z213 1)⟩,⟨Z1241,Z4754,(R Z7760 u116 116),Z1241⟩,⟨(R u70 Z1959 70),(R (R Z5257 u20 20) u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R Z2805 u86 86),(R Z6126 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z472,Z4016,Z7186,Z472⟩,⟨Z1393,(R (R Z4905 u76 76) u86 86),Z1393,Z1393⟩,⟨(R Z2214 u47 47),(R Z5363 u86 86),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3062 127),(R Z6282 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4224 u20 20) u84 84),Z7322,(R Z697 u6 6)⟩,⟨Z1525,(R (R Z5014 u76 76) u106 106),Z1525,Z1525⟩,⟨Z2348,Z5595,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z6514 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3557,Z6783,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1023,Z4566,Z7647,Z1023⟩,⟨Z1838,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1838,Z1838⟩,⟨(R u113 Z2636 113),Z5835,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 Z288 70),Z3763,Z7080,(R u70 Z288 70)⟩,⟨Z1282,(R (R Z4782 u20 20) u84 84),(R Z7843 u116 116),Z1282⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5275 u20 20) u84 84),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2859,Z6162,Z2859,Z2859⟩⟩,⟨⟨(R Z510 u106 106),(R Z4084 u76 76),Z7221,(R Z510 u106 106)⟩,⟨Z1424,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1424,Z1424⟩,⟨Z2245,(R Z5389 u86 86),Z2245,Z2245⟩,⟨(R Z3122 u116 116),(R Z6338 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4266 u86 86),Z7360,(R u79 Z743 79)⟩,⟨(R u88 Z1649 88),(R Z5035 u76 76),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2373,Z5654,Z2373,Z2373⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6558 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3598,Z6823,(R u1 Z103 1)⟩,⟨Z1075,(R Z4624 u106 106),(R Z7689 u94 94),Z1075⟩,⟨Z1886,(R (R Z5216 u20 20) u84 84),Z1886,Z1886⟩,⟨Z2724,Z5968,Z2724,Z2724⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z7116,(R u79 Z331 79)⟩,⟨(R Z1311 u58 58),Z4820,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u40 Z2053 40),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6202,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z581,Z4144,(R Z7244 u94 94),Z581⟩,⟨Z1490,(R (R Z4951 u76 76) u86 86),Z1490,Z1490⟩,⟨Z2262,Z5510,Z2262,Z2262⟩,⟨Z3177,Z6434,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z761 15),Z4348,(R Z7439 u94 94),(R u15 Z761 15)⟩,⟨Z1737,(R (R Z5063 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u49 Z2511 49),Z5714,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3641,Z6844,(R Z164 u20 20)⟩,⟨(R u88 Z1161 88),Z4704,(R Z7721 u94 94),(R u88 Z1161 88)⟩,⟨Z1922,(R (R Z5237 u20 20) u84 84),Z1922,Z1922⟩,⟨Z2774,Z6016,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z414 1),Z3881,Z7158,(R u1 Z414 1)⟩,⟨Z1356,Z4870,Z1356,Z1356⟩,⟨Z2141,(R Z5329 u86 86),Z2141,Z2141⟩,⟨(R u122 (R Z3014 u106 106) 122),Z6246,(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4192 u20 20) u84 84) u86 86),Z7270,(R u79 Z647 79)⟩,⟨Z1508,(R Z4983 u76 76),Z1508,Z1508⟩,⟨(R Z2318 u47 47),Z5554,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u122 Z3220 122),Z6474,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4472,(R Z7480 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1797,Z5112,Z1797,Z1797⟩,⟨(R u113 Z2533 113),Z5758,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3446,(R Z6678 u116 116),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R Z6692 u116 116),(R u1 Z7 1)⟩,⟨Z881,(R Z4486 u106 106),(R Z7567 u94 94),Z881⟩,⟨Z1808,Z5128,Z1808,Z1808⟩,⟨(R u113 Z2538 113),Z5763,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3651,Z6854,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7728 u94 94),(R u88 Z1218 88)⟩,⟨(R u40 Z1927 40),(R (R Z5244 u20 20) u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2782,Z6102,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z437 65),Z3980,(R Z7167 u116 116),(R u65 Z437 65)⟩,⟨Z1371,Z4877,Z1371,Z1371⟩,⟨Z2151,(R Z5335 u86 86),Z2151,Z2151⟩,⟨(R u63 Z3024 63),Z6256,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4202 u20 20) u84 84),Z7283,(R u79 Z659 79)⟩,⟨Z1513,(R Z4996 u76 76),Z1513,Z1513⟩,⟨Z2328,(R Z5566 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z6484 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z6755,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4536,(R Z7630 u116 116),(R Z940 u20 20)⟩,⟨Z1826,Z5162,Z1826,Z1826⟩,⟨(R u49 Z2595 49),(R Z5797 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3724,Z7048,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1256,(R (R Z4770 u20 20) u84 84),(R Z7788 u116 116),Z1256⟩,⟨(R Z1971 u104 104),(R (R Z5262 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),Z6136,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z481,Z4040,Z7194,Z481⟩,⟨Z1400,(R (R Z4914 u76 76) u106 106),Z1400,Z1400⟩,⟨Z2224,(R Z5371 u86 86),Z2224,Z2224⟩,⟨(R Z3094 u58 58),Z6302,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4231 u20 20) u84 84),Z7339,(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5021 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2355,(R Z5601 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R (R Z6524 u94 94) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3572,Z6806,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1043,Z4582,Z7656,Z1043⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5200 u20 20) u84 84) u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2668,(R Z5846 u106 106),Z2668,Z2668⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3793,Z7102,(R (R u70 Z297 70) u86 86)⟩,⟨Z1288,(R Z4790 u86 86),Z1288,Z1288⟩,⟨(R u40 Z2037 40),(R (R Z5280 u20 20) u84 84),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2881 u24 24),Z6176,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4098 u76 76),(R Z7227 u94 94),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2250,(R (R Z5398 u86 86) u106 106),Z2250,Z2250⟩,⟨(R u63 Z3139 63),(R Z6408 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4282 u86 86),Z7390,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5041 u76 76) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2395 u106 106) u112 112),Z5662,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z6572,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R Z6829 u94 94),(R u65 Z118 65)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4648,(R Z7695 u94 94),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1896,(R (R Z5224 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z5988 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,(R Z7123 u94 94),(R u79 Z343 79)⟩,⟨Z1322,Z4841,Z1322,Z1322⟩,⟨Z2107,(R (R Z5300 u20 20) u84 84),Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6216,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z589,Z4158,Z7251,Z589⟩,⟨(R Z1495 u94 94),(R Z4969 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5522,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3198 u58 58),Z6444,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z766 15),Z4400,Z7448,(R u15 Z766 15)⟩,⟨(R Z1762 u106 106),(R (R Z5071 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2518 49),Z5723,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6620 u116 116),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z6731,(R u1 Z18 1)⟩,⟨(R Z887 u20 20),Z4496,(R Z7584 u94 94),(R Z887 u20 20)⟩,⟨Z1813,Z5137,Z1813,Z1813⟩,⟨(R u49 Z2544 49),(R Z5768 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3668,Z6870,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4741 u76 76),Z7743,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z1935 40),(R (R Z5248 u20 20) u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2793,Z6110,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z447 65),Z3992,Z7175,(R u65 Z447 65)⟩,⟨Z1382,(R Z4884 u106 106),Z1382,Z1382⟩,⟨(R Z2162 u58 58),(R Z5350 u86 86),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3045 127),Z6264,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,(R (R Z4210 u20 20) u84 84),Z7288,Z677⟩,⟨Z1517,(R Z5004 u76 76),Z1517,Z1517⟩,⟨Z2340,Z5574,Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z6496 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z6760,Z35⟩,⟨Z961,Z4552,(R Z7637 u94 94),Z961⟩,⟨(R u40 Z1831 40),(R Z5173 u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2606 49),(R Z5818 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3741,Z7056,(R u65 Z238 65)⟩,⟨Z1261,(R (R Z4774 u20 20) u84 84),(R Z7812 u116 116),Z1261⟩,⟨Z2015,(R (R Z5267 u20 20) u84 84),Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6148,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z485,(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7199 u116 116),Z485⟩,⟨Z1407,(R Z4920 u76 76),Z1407,Z1407⟩,⟨Z2236,(R Z5377 u86 86),Z2236,Z2236⟩,⟨(R u122 Z3100 122),Z6314,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4242 u20 20) u84 84),(R Z7344 u94 94),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5026 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2361 48),Z5620,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3265 63),Z6538,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z6813,(R u65 Z71 65)⟩,⟨Z1048,(R Z4596 u106 106),Z7673,Z1048⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z5205 u20 20) u84 84) u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2672 u20 20),Z5918,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u15 Z309 15),Z3800,Z7108,(R u15 Z309 15)⟩,⟨Z1293,(R Z4797 u86 86),Z1293,Z1293⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2912,Z6188,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),(R Z4116 u76 76),(R Z7235 u116 116),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z4938 u76 76) u86 86),Z1452,Z1452⟩,⟨(R u48 Z2255 48),(R Z5411 u86 86),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3153 127),Z6416,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4304 u86 86),Z7426,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5671,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6584,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R Z6834 u94 94),(R u65 Z129 65)⟩,⟨Z1141,(R Z4662 u106 106),(R Z7707 u94 94),Z1141⟩,⟨Z1901,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1901,Z1901⟩,⟨(R u113 Z2745 113),Z5996,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3868,Z7131,Z353⟩,⟨(R u122 Z1329 122),(R Z4861 u106 106),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R Z2131 u106 106),(R (R Z5306 u20 20) u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u122 Z2998 122),(R Z6224 u116 116),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,Z7255,(R u15 Z621 15)⟩,⟨Z1501,(R Z4973 u76 76),Z1501,Z1501⟩,⟨Z2300,(R Z5535 u106 106),Z2300,Z2300⟩,⟨(R Z3203 u58 58),Z6456,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z787 79),Z4428,(R Z7458 u116 116),(R u79 Z787 79)⟩,⟨Z1782,(R Z5078 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2526 113),(R Z5732 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,Z6660,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z6742,(R u65 Z22 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4514,Z7593,(R (R Z913 u84 84) u86 86)⟩,⟨Z1818,Z5147,Z1818,Z1818⟩,⟨(R u49 Z2551 49),Z5776,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3697,Z6876,(R u1 Z207 1)⟩,⟨Z1235,(R Z4748 u76 76),Z7755,Z1235⟩,⟨Z1956,(R (R Z5252 u20 20) u84 84),Z1956,Z1956⟩,⟨(R Z2802 u86 86),Z6122,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z455,Z4006,Z7182,Z455⟩,⟨Z1389,Z4901,Z1389,Z1389⟩,⟨(R Z2210 u47 47),(R Z5358 u86 86),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3056 127),Z6276,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z694,(R (R Z4216 u20 20) u84 84),Z7297,Z694⟩,⟨Z1521,(R Z5010 u76 76),Z1521,Z1521⟩,⟨Z2344,Z5588,Z2344,Z2344⟩,⟨(R u127 Z3252 127),(R Z6504 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R Z6768 u94 94),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4560,(R Z7641 u94 94),(R Z966 u84 84)⟩,⟨(R u40 Z1835 40),Z5186,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2633 113),Z5825,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3759,(R Z7071 u94 94),(R u70 Z282 70)⟩,⟨Z1267,(R (R Z4778 u20 20) u84 84),Z7835,Z1267⟩,⟨(R Z2027 u104 104),(R (R Z5271 u20 20) u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),Z6156,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4076 u76 76),Z7217,(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1418 u20 20),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2241,(R Z5382 u86 86),Z2241,Z2241⟩,⟨(R u122 Z3110 122),Z6330,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4250 u20 20) u84 84),(R Z7351 u94 94),(R u15 Z738 15)⟩,⟨Z1629,(R Z5030 u76 76),Z1629,Z1629⟩,⟨Z2365,(R Z5636 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3269 63),Z6552,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z6819,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),Z4612,Z7680,(R Z1071 u86 86)⟩,⟨Z1874,(R (R Z5213 u20 20) u84 84),Z1874,Z1874⟩,⟨(R u49 Z2707 49),Z5962,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,Z7113,(R u15 Z318 15)⟩,⟨Z1300,Z4817,Z1300,Z1300⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z5290 u20 20) u84 84),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u49 Z2932 49),Z6196,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z577,Z4132,(R Z7240 u94 94),Z577⟩,⟨Z1465,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1465,Z1465⟩,⟨(R u48 Z2259 48),(R Z5457 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3164 127),Z6428,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z758,Z4328,Z7432,Z758⟩,⟨Z1734,(R (R Z5059 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u48 (R u40 Z2468 40) 48),Z5709,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3322,(R Z6592 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z6839,Z159⟩,⟨(R u88 Z1156 88),Z4684,(R Z7718 u94 94),(R u88 Z1156 88)⟩,⟨Z1918,(R (R Z5233 u20 20) u84 84),Z1918,Z1918⟩,⟨Z2768,Z6008,Z2768,Z2768⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3878,Z7135,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1341,Z4867,Z1341,Z1341⟩,⟨Z2137,(R Z5315 u86 86),Z2137,Z2137⟩,⟨(R u122 Z3009 122),Z6236,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨Z643,Z4184,Z7267,Z643⟩,⟨Z1505,(R Z4978 u76 76),Z1505,Z1505⟩,⟨Z2304,Z5548,Z2304,Z2304⟩,⟨(R u122 Z3214 122),Z6464,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,Z7475,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1788,Z5103,Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R Z5754 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z6668,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z6749,(R u65 Z26 65)⟩,⟨Z934,Z4522,Z7623,Z934⟩,⟨Z1822,Z5152,Z1822,Z1822⟩,⟨(R u122 (R u113 Z2575 113) 122),Z5787,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R Z218 u6 6),Z3710,Z7041,(R Z218 u6 6)⟩,⟨Z1242,Z4760,Z7761,Z1242⟩,⟨(R u70 Z1960 70),(R (R Z5258 u20 20) u84 84),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2806,(R Z6128 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z474,Z4020,Z7190,Z474⟩,⟨Z1394,(R Z4909 u76 76),Z1394,Z1394⟩,⟨Z2217,(R Z5365 u86 86),Z2217,Z2217⟩,⟨(R u127 Z3063 127),(R Z6284 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4226 u20 20) u84 84) u106 106),Z7328,(R u70 Z702 70)⟩,⟨Z1553,(R Z5015 u76 76),Z1553,Z1553⟩,⟨(R u48 Z2349 48),Z5596,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3256 127),(R Z6516 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z6784,(R u65 Z63 65)⟩,⟨Z1025,Z4568,Z7648,Z1025⟩,⟨Z1846,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1846,Z1846⟩,⟨(R Z2645 u116 116),Z5836,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u70 Z291 70),Z3764,Z7095,(R u70 Z291 70)⟩,⟨Z1283,(R (R Z4783 u20 20) u84 84),Z7844,Z1283⟩,⟨(R u40 Z2033 40),(R (R Z5276 u20 20) u84 84),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2870,Z6164,Z2870,Z2870⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4086 u76 76),Z7222,(R (R Z511 u76 76) u106 106)⟩,⟨Z1427,(R (R (R Z4928 u20 20) u76 76) u84 84),Z1427,Z1427⟩,⟨Z2246,(R (R Z5390 u86 86) u106 106),Z2246,Z2246⟩,⟨Z3124,(R Z6340 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),(R Z4267 u86 86),Z7366,(R u79 Z744 79)⟩,⟨(R u88 Z1650 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2382,(R Z5656 u106 106),Z2382,Z2382⟩,⟨(R u63 Z3273 63),(R Z6560 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,Z6824,(R u1 Z104 1)⟩,⟨Z1081,Z4628,(R Z7691 u94 94),Z1081⟩,⟨Z1887,(R (R Z5219 u20 20) u84 84),Z1887,Z1887⟩,⟨(R u113 Z2727 113),Z5970,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R Z7118 u94 94),(R u79 Z334 79)⟩,⟨(R Z1314 u58 58),Z4821,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2083,(R (R (R Z5295 u20 20) u84 84) u106 106),Z2083,Z2083⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6204,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z582,Z4146,(R (R Z7245 u94 94) u116 116),Z582⟩,⟨Z1491,(R Z4955 u76 76),Z1491,Z1491⟩,⟨Z2276,Z5511,Z2276,Z2276⟩,⟨Z3185,Z6436,Z3185,Z3185⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4360,(R Z7440 u94 94),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1750,(R (R Z5064 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u49 Z2514 49),Z5716,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,Z6610,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3642,(R Z6845 u116 116),(R Z165 u20 20)⟩,⟨(R u88 Z1162 88),Z4724,(R Z7723 u94 94),(R u88 Z1162 88)⟩,⟨Z1923,(R (R Z5238 u20 20) u84 84),Z1923,Z1923⟩,⟨Z2775,(R Z6018 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z415 1),Z3883,Z7159,(R u1 Z415 1)⟩,⟨Z1364,Z4871,Z1364,Z1364⟩,⟨Z2143,(R Z5330 u86 86),Z2143,Z2143⟩,⟨(R u122 (R Z3015 u106 106) 122),Z6248,(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4194 u20 20) u84 84),Z7278,(R u79 Z648 79)⟩,⟨Z1509,(R (R Z4984 u76 76) u106 106),Z1509,Z1509⟩,⟨(R Z2319 u47 47),Z5556,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3227 u94 94),Z6476,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4474,Z7481,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1798,Z5118,Z1798,Z1798⟩,⟨(R u113 Z2534 113),Z5759,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3451,(R Z6680 u116 116),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37939 ok37939)
