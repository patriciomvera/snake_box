import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 778273) (lf 131954482479180) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 963870381587398710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314408012) (lf 103365502009386) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 102264782405656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 1080987063388209228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 14497235026) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940489) (lf 1335363) (lf 9731940489) (lf 9731940489)) (node (lf 12685090995) (lf 1134992876326354972) (lf 12685090995) (lf 12685090995)) (node (lf 51133398294557) (lf 81372987424776) (lf 51133398294557) (lf 51133398294557)) (lf 8389615707)) (node (node (lf 10330428900450345598996) (lf 13826023502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232307) (lf 16912449600) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 9002902897670079692812) (lf 7852564517) (lf 7852564517)) (lf 8658034785))) (node (node (node (lf 1204363) (lf 3326259) (lf 1204363) (lf 1204363)) (node (lf 1826967) (lf 1080983770423492698) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 123151745351744) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 127555295051826) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 1908873) (lf 8264961083723387158552) (lf 1908873) (lf 1908873)) (node (lf 1761367) (lf 9396019212) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 118760544108614) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1008913528579162128) (lf 10403094675) (lf 10403094675)) (node (lf 12684927125) (lf 8265123215508996046876) (lf 12684927125) (lf 12684927125)) (node (lf 105181121531399715726983196) (lf 972878683709046792) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 70926889558125)) (node (node (lf 7969822186296669536392) (lf 878301994572759086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001260044443) (lf 16643981388) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577798375) (lf 9932865556) (lf 16577798375) (lf 16577798375)) (lf 3227907))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 10805780625) (lf 102264245534736) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688525) (lf 1135026961187029056) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792662171752) (lf 7748524324844804292664) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 702640716170477700) (lf 3285391) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 12348809272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528440295481)) (node (node (lf 10182981046451145187332) (lf 10940022812) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821465) (lf 891787499184635912) (lf 17248821465) (lf 17248821465)) (lf 9445872513900345131196)) (node (node (lf 14698111115) (lf 107214598209590) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 136353804124246) (lf 16980091067) (lf 16980091067)) (node (lf 13282196226605860044900) (lf 846766896073637924) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440913))) (node (node (node (lf 13356032135) (lf 3359055) (lf 13356032135) (lf 13356032135)) (node (lf 1315106069256880132) (lf 79170474967056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16175079631) (lf 138546787287112) (lf 16175079631) (lf 16175079631)) (node (lf 2105585) (lf 118759873019964) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 3473785) (lf 11745222795) (lf 11745222795)) (node (lf 16174669969) (lf 9297942725255005323292) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357895706) (lf 15838576703) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303956283577)) (node (node (lf 12282175639) (lf 13087653934) (lf 12282175639) (lf 12282175639)) (node (lf 1405158271937331224) (lf 113262180548666) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925351) (lf 93467883945996) (lf 1925351) (lf 1925351)) (lf 2105567)) (node (node (lf 86322065875085) (lf 13086851136) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 95662612480046) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 8707908128071660404772) (lf 7181262891) (lf 7181262891)) (lf 3490077)))) (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 778255) (lf 981897981551394894) (lf 778255) (lf 778255)) (node (lf 127007486173319) (lf 8265069186607118663734) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104396091621) (lf 11409260586) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 1368201) (lf 113259898847256) (lf 1368201) (lf 1368201)) (node (lf 1089990970954113218) (lf 1008919572671791182) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681428) (lf 134154512400466) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1187977) (lf 10939924496) (lf 1187977) (lf 1187977)) (node (lf 12685041829) (lf 1008892084880998428) (lf 12685041829) (lf 12685041829)) (node (lf 53332555767885) (lf 972867688592605192) (lf 53332555767885) (lf 53332555767885)) (lf 16980599027)) (node (node (lf 119307280507017) (lf 14362894422) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550665754) (lf 14362001480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676901) (lf 91269397528596) (lf 15906676901) (lf 15906676901)) (lf 8657838145))) (node (node (node (lf 1597587) (lf 3277113) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 1135039060579942512) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 113254932774976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 972880885953560632) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 58827831894059) (lf 83567984508952) (lf 58827831894059) (lf 58827831894059)) (node (lf 12618104422856248573974) (lf 860288694903832612) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 127557845188700) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 10939990040) (lf 14161207443) (lf 14161207443)) (node (lf 846777896962130068) (lf 9150666010240467468316) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 778327) (lf 846751502910849032) (lf 778327) (lf 778327)) (lf 68727329235005)) (node (node (lf 3959660571) (lf 927848737299611694) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 123159127523406) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 891794096254402580) (lf 16040911015) (lf 16040911015)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 113259361976336) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1135039055815114816) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 1098979471933538360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85771571798148) (lf 3457393) (lf 85771571798148) (lf 85771571798148)) (node (lf 11142328850567594852390) (lf 10469572636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 123709622509721) (lf 13288333382) (lf 123709622509721) (lf 123709622509721)) (lf 13872528070710259515496)) (node (node (lf 86321931657349) (lf 878301993364799516) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 12214403126) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 118756383358984) (lf 843877) (lf 843877)) (lf 1153060609204256956)) (node (node (lf 33537051025429) (lf 1008913531129298998) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860028488) (lf 115459727441956) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178773))) (node (node (node (lf 40133315338247) (lf 3490127) (lf 40133315338247) (lf 40133315338247)) (node (lf 15369281669) (lf 8265123208911926280208) (lf 15369281669) (lf 15369281669)) (node (lf 16107962574) (lf 1117024657037197384) (lf 16107962574) (lf 16107962574)) (node (lf 7986896947) (lf 1062952873400959036) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 3219847) (lf 13892968591) (lf 13892968591)) (node (lf 32439284424723) (lf 8264961085922410414108) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407790235) (lf 16375513183) (lf 138003407790235) (lf 138003407790235)) (lf 141303956185305)) (node (node (lf 12282159239) (lf 12483584058) (lf 12282159239) (lf 12282159239)) (node (lf 1515703) (lf 131953878499386) (lf 1515703) (lf 1515703)) (node (lf 1990891) (lf 828739303424589836) (lf 1990891) (lf 1990891)) (lf 2056383)) (node (node (lf 103914654638229) (lf 117660831105096) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 1116988373153153070) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 101166210285606) (lf 15906726059) (lf 15906726059)) (lf 3440927)))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 1138821) (lf 1138821)) (node (lf 1319055) (lf 119859854393428) (lf 1319055) (lf 1319055)) (node (lf 1035941177349128326) (lf 102260219052090) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 138554573168874) (lf 118758665060394) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5033287691) (lf 3539291) (lf 5033287691) (lf 5033287691)) (node (lf 15637733513) (lf 123155503644696) (lf 15637733513) (lf 15637733513)) (node (lf 8929206034056095482002) (lf 1135026961187029076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 16376332404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1812111379) (lf 837759150552727568) (lf 1812111379) (lf 1812111379)) (node (lf 16443138213) (lf 981870486714155036) (lf 16443138213) (lf 16443138213)) (node (lf 53332555702301) (lf 972870987127537672) (lf 53332555702301) (lf 53332555702301)) (lf 16846315739)) (node (node (lf 101715094446217) (lf 15033983072) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399648923) (lf 16643981384) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449944167) (lf 101165002326036) (lf 7449944167) (lf 7449944167)) (lf 17249018097))) (node (node (node (lf 1409359877) (lf 3178813) (lf 1409359877) (lf 1409359877)) (node (lf 4362346521) (lf 684626313297985552) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 131948912148544) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 108863999754296) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 83568521445400) (lf 102816082649227) (lf 102816082649227)) (node (lf 135804250415303) (lf 12819152934) (lf 135804250415303) (lf 135804250415303)) (lf 16577880279)) (node (node (lf 7748434236364146507923) (lf 89620398833688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675118133396) (lf 11677466670) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1827031) (lf 115457848393736) (lf 1827031) (lf 1827031)) (lf 139105067245805)) (node (node (lf 85232590957988797898440714) (lf 1008913530592428078) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 14362001492) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266164902) (lf 6936804524210208047140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 1351843) (lf 131951059927056) (lf 1351843) (lf 1351843)) (node (lf 13893198023) (lf 119852807848008) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 115461338054716) (lf 1974511) (lf 1974511))) (node (node (lf 3154255887) (lf 3178869) (lf 3154255887) (lf 3154255887)) (node (lf 11745452175) (lf 117658213859356) (lf 11745452175) (lf 11745452175)) (node (lf 123159866687640) (lf 14093639762) (lf 123159866687640) (lf 123159866687640)) (lf 13872528070710125199416)) (node (node (lf 702645114753925252) (lf 107212853379100) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925142) (lf 117659958689846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 6051198665889813790732) (lf 942183) (lf 942183)) (lf 1007735)) (node (node (lf 33537319477269) (lf 107214866546746) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 138553498501216) (lf 516143) (lf 516143)) (node (lf 16712016101) (lf 129753378816036) (lf 16712016101) (lf 16712016101)) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 40133852274697) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 702645109048705048) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131956429406352) (lf 123151745450060) (lf 131956429406352) (lf 131956429406352)) (node (lf 16846332147) (lf 13288308806) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143082815497) (lf 3539325) (lf 18143082815497) (lf 18143082815497)) (node (lf 11289920813158002606098) (lf 85766739329052) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1126021967331803290) (lf 6051162634893771505672) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 9445854497302812360888)) (node (node (lf 1253401) (lf 548928) (lf 1253401) (lf 1253401)) (node (lf 16711622839) (lf 622656) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 108861046964236) (lf 1990819) (lf 1990819)) (lf 1958079)) (node (node (lf 720662262378037388) (lf 131954482479176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 100060390490166) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 115459861659686) (lf 16846250155) (lf 16846250155)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 1138823) (lf 1138823)) (node (lf 1564827) (lf 981902379597906006) (lf 1564827) (lf 1564827)) (node (lf 180324806475784) (lf 5100863552) (lf 180324806475784) (lf 180324806475784)) (node (lf 7584211051) (lf 108863597101106) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403029131) (lf 3342685) (lf 10403029131) (lf 10403029131)) (node (lf 12416491657) (lf 783709902878392344) (lf 12416491657) (lf 12416491657)) (node (lf 64327672045589) (lf 1564767) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980582645) (lf 129757942218856) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 927848735286345744) (lf 3422773267) (lf 3422773267)) (node (lf 16443220153) (lf 981870486714220572) (lf 16443220153) (lf 16443220153)) (node (lf 68725718556701) (lf 801715506637062152) (lf 68725718556701) (lf 68725718556701)) (lf 16846119099)) (node (node (lf 119309428072601) (lf 16643981379) (lf 119309428072601) (lf 119309428072601)) (node (lf 138001394393243) (lf 14362001484) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449927719) (lf 108861583835156) (lf 7449927719) (lf 7449927719)) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 131948912214080) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946281) (lf 12348784696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797112474236461060) (lf 3342697) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1053944579064422562) (lf 1116976278525280280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 118211661586583) (lf 12819251250) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 10182728842672787832836) (lf 981891931351760920) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772698647) (lf 11677630510) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348640) (lf 129751499767816) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 141304224719037)) (node (node (lf 14698127515) (lf 878304194132918326) (lf 14698127515) (lf 14698127515)) (node (lf 1423205656265465914) (lf 16643981396) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 66527500755017) (lf 8560118002699601379364) (lf 66527500755017) (lf 66527500755017)) (lf 3293453))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 1351717) (lf 9297978747454954586128) (lf 1351717) (lf 1351717)) (node (lf 13893165199) (lf 138546787221576) (lf 13893165199) (lf 13893165199)) (node (lf 17248952557) (lf 129754989428796) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3252619) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 136349911810076) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354476007576) (lf 778332) (lf 136354476007576) (lf 136354476007576)) (lf 136905775456473)) (node (node (lf 3691175955) (lf 1080971123422527516) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (lf 115457138689183988937637950)) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222010401) (lf 837765192497971246) (lf 35738222010401) (lf 35738222010401)) (node (lf 7449976939) (lf 1044953871812460580) (lf 7449976939) (lf 7449976939)) (lf 3244315))) (node (node (node (lf 9740205143287027277830) (lf 3391829) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419399) (lf 8855139800492854706200) (lf 11745419399) (lf 11745419399)) (node (lf 63227757764691) (lf 1008923970718318668) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880243) (lf 14497169482) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 3441023) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16308953267) (lf 963856087936139292) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057755) (lf 630578720796672008) (lf 68725987057755) (lf 68725987057755)) (lf 9445854496202495295672)) (node (node (lf 31337759285257) (lf 1597512) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622809) (lf 14630469696) (lf 16711622809) (lf 16711622809)) (node (lf 7852597349) (lf 127552744914956) (lf 7852597349) (lf 7852597349)) (lf 8658067569)) (node (node (lf 846764701413179532) (lf 117660831105100) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56630687899719) (lf 100060658991158) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722712141) (lf 129753513033766) (lf 62129722712141) (lf 62129722712141)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 221207) (lf 138551552344140) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 1080963973643862070) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590604) (lf 108863060230186) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268844169) (lf 3473751) (lf 10268844169) (lf 10268844169)) (node (lf 1368229) (lf 10201071640) (lf 1368229) (lf 1368229)) (node (lf 102158438002440724053245970) (lf 1117024657037197388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 14093615186) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 107214597963811) (lf 10805715085) (lf 10805715085)) (node (lf 12416606373) (lf 85767007830044) (lf 12416606373) (lf 12416606373)) (node (lf 68725718605901) (lf 666607517815701512) (lf 68725718605901) (lf 68725718605901)) (lf 8389615675)) (node (node (lf 10330428900450345598984) (lf 1335380) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064422427) (lf 622664) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906709733) (lf 118756651794444) (lf 15906709733) (lf 15906709733)) (lf 8658034753))) (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 131948912115776) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 129754318340146) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3473761) (lf 11476885643) (lf 11476885643)) (node (lf 1044936279761125512) (lf 8855256894083166552088) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12618104422856248672326) (lf 1098983321835044876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 1044953874362597450) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 12013707411) (lf 12013707411)) (node (lf 16443220133) (lf 9298140883638609985564) (lf 16443220133) (lf 16443220133)) (node (lf 105181121531399715726917660) (lf 828737104401334280) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889492541)) (node (node (lf 7969822190145161576584) (lf 878304193596047406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7010609527555859234970) (lf 16912449612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863)) (lf 3260675))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 15100813465) (lf 9664200720) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710733) (lf 1080987063388209216) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 891813887463702584) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 79174300680324) (lf 3375473) (lf 79174300680324) (lf 79174300680324)) (node (lf 25841409253391) (lf 100066027552796) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061472918) (lf 12819333180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 70926621122617)) (node (node (lf 86321931657363) (lf 10469531676) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272225) (lf 909801897694150664) (lf 15101272225) (lf 15101272225)) (lf 1153060609606975676)) (node (node (lf 14698373275) (lf 963877534855512118) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 138552827412566) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282160193960349040712) (lf 8707709969688055742500) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457297))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 963849490866470928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101190289) (lf 1008926169741606984) (lf 15101190289) (lf 15101190289)) (node (lf 1990771) (lf 1044953873423073340) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3506553) (lf 13892706443) (lf 13892706443)) (node (lf 1974417) (lf 819740898383806492) (lf 1974417) (lf 1974417)) (node (lf 138003407855819) (lf 15839256684) (lf 138003407855819) (lf 138003407855819)) (lf 136905641238745)) (node (node (lf 14429659287) (lf 12215148598) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058732695606) (lf 12482936890) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1990887) (lf 97865930522636) (lf 1990887) (lf 1990887)) (lf 2105535)) (node (node (lf 103914386186389) (lf 138546787147840) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 927837185985019950) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 93469628776486) (lf 16040960235) (lf 16040960235)) (lf 3522845)))) (node (node (node (node (lf 155659) (lf 3244331) (lf 155659) (lf 155659)) (node (lf 86441664369572614215221262) (lf 1008919579315667022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023044231) (lf 1080963973643927606) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399416036) (lf 127554758180906) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 1908903) (lf 10201235480) (lf 1908903) (lf 1908903)) (node (lf 981902380672499858) (lf 1135020364117213262) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724918087124272316500) (lf 1769564) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1319057) (lf 13087408144) (lf 1319057) (lf 1319057)) (node (lf 12685041813) (lf 1134992876326420508) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057749) (lf 8560027915313891016712) (lf 68725987057749) (lf 68725987057749)) (lf 16980599019)) (node (node (lf 119309428007063) (lf 14631067738) (lf 119309428007063) (lf 119309428007063)) (node (lf 94905178124558541550600218) (lf 14630469704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547813) (lf 93468420816916) (lf 16443547813) (lf 16443547813)) (lf 17249050873))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 5756068777307456864272) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 5637767232) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 846777891189915704) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 10994736881380318601250) (lf 1008889885857677336) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311441748167) (lf 12819136548) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 129756868477020) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 10201096216) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901284) (lf 9298239962830412316700) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 778319) (lf 8707709954294892953608) (lf 778319) (lf 778319)) (lf 68726792364093)) (node (node (lf 6107144219) (lf 107214061338670) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 131955220676686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 118757188665364) (lf 16577781959) (lf 16577781959)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 9664364560) (lf 319523) (lf 319523)) (node (lf 12322920488879339946054) (lf 113254932774984) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194349) (lf 9003074058645175894072) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 10469605404) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136903762043033) (lf 13557555274) (lf 136903762043033) (lf 136903762043033)) (lf 13872528070710259515448)) (node (node (lf 10537345173) (lf 107212853280796) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418983) (lf 12214435894) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 1062968268442927112) (lf 876645) (lf 876645)) (lf 1056887)) (node (node (lf 33537051025421) (lf 1080971125167358006) (lf 33537051025421) (lf 33537051025421)) (node (lf 532543) (lf 138553095848026) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 14496858148) (lf 16175145191) (lf 16175145191)) (lf 3277077))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 9298275985030361579536) (lf 1368103) (lf 1368103)) (node (lf 15034073232) (lf 113255335444556) (lf 15034073232) (lf 15034073232)) (node (lf 8255332403) (lf 8707908141265799938108) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 9150404801462079504412) (lf 63225878470707) (lf 63225878470707)) (node (lf 1126021967331868874) (lf 1098993770618060882) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 141303956054201)) (node (node (lf 14429642887) (lf 12482797626) (lf 14429642887) (lf 14429642887)) (node (lf 12416639129) (lf 136351925076026) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 103363488743436) (lf 1925315) (lf 1925315)) (lf 2023663)) (node (node (lf 103914654638221) (lf 119859854393416) (lf 103914654638221) (lf 103914654638221)) (node (lf 614467) (lf 963865983540887598) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 103365233573926) (lf 16040943819) (lf 16040943819)) (lf 3473695)))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1204357) (lf 1204357)) (node (lf 1564833) (lf 123158389325908) (lf 1564833) (lf 1564833)) (node (lf 1035945575395639430) (lf 963872580610555962) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371817700) (lf 6936804531906789441586) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885902347) (lf 3178845) (lf 2885902347) (lf 2885902347)) (node (lf 1515685) (lf 131951596797976) (lf 1515685) (lf 1515685)) (node (lf 64327672045651) (lf 1080987063388209236) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114419) (lf 15570108508) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 1008892084881031196) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057693) (lf 765686709618032648) (lf 68725987057693) (lf 68725987057693)) (lf 16846315707)) (node (node (lf 119307280490633) (lf 16107462768) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393267) (lf 16912449608) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986815079) (lf 828743701471100948) (lf 7986815079) (lf 7986815079)) (lf 17249018081))) (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (node (lf 6509830169) (lf 8264825971336519286800) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 136347495530560) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 111063023042616) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797105876965343236) (lf 3178857) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167055019) (lf 1008889885857742872) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311441649815) (lf 11140849702) (lf 119311441649815) (lf 119311441649815)) (lf 16577880247)) (node (node (lf 1220629) (lf 107212584878104) (lf 1220629) (lf 1220629)) (node (lf 1098981675520786580) (lf 11677532206) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1827023) (lf 14496628744) (lf 1827023) (lf 1827023)) (lf 139105067245757)) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 14630469716) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 101166076067876) (lf 1908841) (lf 1908841)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3539273) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 136349106503696) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 123151745384520) (lf 16040714443) (lf 16040714443)) (node (lf 16175177961) (lf 14497054780) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 16040452267) (lf 119857237147676) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570648) (lf 1769663) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905775554793)) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 6789068428839538032652) (lf 942187) (lf 942187)) (lf 1007727)) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 136355548954736) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 134151425392676) (lf 16712081641) (lf 16712081641)) (lf 3473689))) (node (node (node (lf 9739988966106397196292) (lf 3277139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 702645109585575960) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16107962512) (lf 131948912214092) (lf 16107962512) (lf 16107962512)) (node (lf 16443662547) (lf 127556637229126) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11289920815357025861650) (lf 85767007764508) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956382669815962) (lf 6936606350433440595976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854497302812229816)) (node (node (lf 31337759301653) (lf 1597504) (lf 31337759301653) (lf 31337759301653)) (node (lf 136901614297241) (lf 13825065024) (lf 136901614297241) (lf 136901614297241)) (node (lf 8929278100447367282850) (lf 111060070252556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9445859000902036996286)) (node (node (lf 846764701413228692) (lf 138551552344136) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728707) (lf 100060658925622) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 14496874534) (lf 15772246187) (lf 15772246187)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 1826971) (lf 1080981571400237142) (lf 1826971) (lf 1826971)) (node (lf 180326886875144) (lf 113254932742208) (lf 180326886875144) (lf 180326886875144)) (node (lf 7584211047) (lf 115460666966066) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 15637717129) (lf 9297942723055982067736) (lf 15637717129) (lf 15637717129)) (node (lf 1531287651155091538) (lf 12818907144) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16712114405) (lf 134155988795496) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 107212048072720) (lf 5570256915) (lf 5570256915)) (node (lf 12416491669) (lf 1008892084881096732) (lf 12416491669) (lf 12416491669)) (node (lf 68725718491165) (lf 9002812823478508863496) (lf 68725718491165) (lf 68725718491165)) (lf 9298289549712696230074)) (node (node (lf 6789122479188201341064) (lf 16644595832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 14630469708) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798631) (lf 111060607123476) (lf 7986798631) (lf 7986798631)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 10805813401) (lf 702640711002193936) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173196812426) (lf 136347495596096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186217) (lf 127555697705016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321394720907) (lf 3244397) (lf 86321394720907) (lf 86321394720907)) (node (lf 1053937981793255562) (lf 1080947480969510936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804116066455) (lf 11946156082) (lf 135804116066455) (lf 135804116066455)) (lf 9150697582724241866934)) (node (node (lf 10182981046451145187346) (lf 1008913529116033048) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 30239992635415) (lf 117659421818926) (lf 30239992635415) (lf 30239992635415)) (node (lf 12987084341976450695200) (lf 134149546344456) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224653501)) (node (node (lf 12550627475) (lf 107214598111286) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114716) (lf 16912449620) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 62129454227529) (lf 8707691955289546227748) (lf 62129454227529) (lf 62129454227529)) (lf 3326221))) (node (node (node (lf 13355835527) (lf 3260747) (lf 13355835527) (lf 13355835527)) (node (lf 160531180961796) (lf 79169937997840) (lf 160531180961796) (lf 160531180961796)) (node (lf 16040714383) (lf 1008919572671742024) (lf 16040714383) (lf 16040714383)) (node (lf 1974509) (lf 134153036005436) (lf 1974509) (lf 1974509))) (node (node (lf 9731956875) (lf 3375481) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 138548935098396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 15570108479) (lf 1794139) (lf 1794139)) (lf 136905775325369)) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023607) (lf 12482773050) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 738667310877016076) (lf 1990885) (lf 1990885)) (lf 2105595)) (node (node (lf 85835946946058649289785356) (lf 1080971125435793466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862534689) (lf 95662343979054) (lf 70922862534689) (lf 70922862534689)) (node (lf 8255283307) (lf 1062968270321975332) (lf 8255283307) (lf 8255283307)) (lf 3277083))) (node (node (node (lf 9740205143287027277828) (lf 3424597) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15503581351) (lf 9150287705672744402968) (lf 15503581351) (lf 15503581351)) (node (lf 47834460741651) (lf 1135024762163740748) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 13556744266) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 981870486714056732) (lf 12550824083) (lf 12550824083)) (node (lf 53332555816989) (lf 8559919828922833928200) (lf 53332555816989) (lf 53332555816989)) (lf 2056315)) (node (node (lf 31338296188937) (lf 1335372) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622809) (lf 15033172032) (lf 16711622809) (lf 16711622809)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149)) (lf 8658067553)) (node (node (lf 270363) (lf 119859854393420) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 100061195862070) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930637) (lf 134151559610406) (lf 68727060930637) (lf 68727060930637)) (lf 3326245))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 221199) (lf 113262784577614) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1116992771199696950) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358860) (lf 111062083518506) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 684626317392527492) (lf 3490135) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637733541) (lf 10201137176) (lf 15637733541) (lf 15637733541)) (node (lf 102158438020455122562727954) (lf 1135039055815114828) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 127557442535506) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805715085) (lf 878285499884830736) (lf 10805715085) (lf 10805715085)) (node (lf 12416606357) (lf 85767544700956) (lf 12416606357) (lf 12416606357)) (node (lf 51133398229021) (lf 6789140484234552836104) (lf 51133398229021) (lf 51133398229021)) (lf 8255332411)) (node (node (lf 84122774184073) (lf 1597524) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 13825065032) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443580645) (lf 1044912086343974924) (lf 16443580645) (lf 16443580645)) (lf 8657969249))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385855918146) (lf 136347495497792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194343) (lf 118759201931314) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 3490145) (lf 13624369291) (lf 13624369291)) (node (lf 1400875) (lf 837753097870065688) (lf 1400875) (lf 1400875)) (node (lf 12617996332616565440534) (lf 12819005460) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147447) (lf 118761349414994) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 8855446047466539712540) (lf 16443220117) (lf 16443220117)) (node (lf 794719) (lf 103363220307976) (lf 794719) (lf 794719)) (lf 68727329366109)) (node (node (lf 7969822190145161560200) (lf 107214061240366) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227824150620029098) (lf 13825114190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831)) (lf 3285391))) (node (node (node (lf 738671712145571973) (lf 3162439) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15100813457) (lf 9664266256) (lf 15100813457) (lf 15100813457)) (node (lf 59929625468941) (lf 1117015860944044096) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 1044936275599786040) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85771571798154) (lf 3408241) (lf 85771571798154) (lf 85771571798154)) (node (lf 61026049810471) (lf 102265050841116) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798001593970114710) (lf 12617244732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 66528306077753)) (node (node (lf 10268876947) (lf 13087506460) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 102266795671606) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 141302345441441) (lf 945830694713180168) (lf 141302345441441) (lf 141302345441441)) (lf 1153060609606910140)) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 123159932829786) (lf 16980091037) (lf 16980091037)) (node (lf 13282196222757368004680) (lf 108862657576996) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3490065))) (node (node (node (lf 1122313) (lf 3440975) (lf 1122313) (lf 1122313)) (node (lf 1351813) (lf 1116971880478769168) (lf 1351813) (lf 1351813)) (node (lf 16174932113) (lf 1080987063388209224) (lf 16174932113) (lf 16174932113)) (node (lf 7852679251) (lf 1062968271932588092) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3539321) (lf 11745222791) (lf 11745222791)) (node (lf 16107552912) (lf 819740899189112860) (lf 16107552912) (lf 16107552912)) (node (lf 120410684874907) (lf 15838576735) (lf 120410684874907) (lf 120410684874907)) (lf 136905641238713)) (node (node (lf 12282159251) (lf 12214362166) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058262908952) (lf 117660227125306) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1892547) (lf 6936804511016068513804) (lf 1892547) (lf 1892547)) (lf 2056439)) (node (node (lf 103914386186381) (lf 13086851144) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705568800) (lf 1008901980485648430) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 97867675353126) (lf 16846266603) (lf 16846266603)) (lf 3359007)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 1035945575865442498) (lf 1116992771199762486) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135039063399416036) (lf 129753781469226) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 3473755) (lf 2885787659) (lf 2885787659)) (node (lf 12416508041) (lf 117657945423896) (lf 12416508041) (lf 12416508041)) (node (lf 1089988771729391762) (lf 8265105228598277226574) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 15571026024) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 878297594512916496) (lf 1204243) (lf 1204243)) (node (lf 16443220147) (lf 85767544733724) (lf 16443220147) (lf 16443220147)) (node (lf 53332555767837) (lf 91268592222216) (lf 53332555767837) (lf 53332555767837)) (lf 16980599003)) (node (node (lf 88520954912905) (lf 14631329882) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124557991190806554) (lf 15033172040) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1099008067021611172) (lf 97866467393556) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 17249050865))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 6509830173) (lf 83572547584016) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 117653516156992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 8707709980683172020280) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143965709) (lf 3195235) (lf 42333143965709) (lf 42333143965709)) (node (lf 10994736874783047434250) (lf 1116976278525181976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804250415315) (lf 11006631972) (lf 135804250415315) (lf 135804250415315)) (lf 16712130775)) (node (node (lf 14161240211) (lf 13087473688) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520901268) (lf 100067235512366) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1843423) (lf 108860778528776) (lf 1843423) (lf 1843423)) (lf 114852675792889672658288700)) (node (node (lf 3959644179) (lf 963877534318641198) (lf 3959644179) (lf 3959644179)) (node (lf 1548349) (lf 136353267253326) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 972868789983297572) (lf 16577781927) (lf 16577781927)) (lf 3211529))) (node (node (node (lf 2617434119) (lf 3342663) (lf 2617434119) (lf 2617434119)) (node (lf 352291) (lf 117657408552976) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 5637767240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 108864268189756) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973579) (lf 3506545) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594819598) (lf 113260167282716) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136904298930329) (lf 13556768842) (lf 136904298930329) (lf 136904298930329)) (lf 13872496543863466164280)) (node (node (lf 10268876933) (lf 107212853313564) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 113261912113206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 1062924286098636808) (lf 942181) (lf 942181)) (lf 1056879)) (node (node (lf 51129237069837) (lf 1135014320695902262) (lf 51129237069837) (lf 51129237069837)) (node (lf 516155) (lf 131956428636256) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 11006607396) (lf 16712016103) (lf 16712016103)) (lf 3293461))) (node (node (node (lf 40133315338245) (lf 3162451) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724199943) (lf 85772107743256) (lf 30239724199943) (lf 30239724199943)) (node (lf 16107815056) (lf 117653516222540) (lf 16107815056) (lf 16107815056)) (node (lf 7718199347) (lf 115462009143366) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 11289668611578869858322) (lf 837755298235498524) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 999919527894007962) (lf 1099008064269221996) (lf 999919527894007962) (lf 999919527894007962)) (lf 136904835801273)) (node (node (lf 14429905047) (lf 13087752250) (lf 14429905047) (lf 14429905047)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 972880883000770572) (lf 1925283) (lf 1925283)) (lf 2023615)) (node (node (lf 103914386137229) (lf 123158389325896) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 1116988373153185838) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 108862791794726) (lf 16040943787) (lf 16040943787)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 1269911) (lf 131954482479188) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 1135009369000935482) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554573168868) (lf 101167015591986) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033517067) (lf 3277149) (lf 5033517067) (lf 5033517067)) (node (lf 1351817) (lf 136349643374616) (lf 1351817) (lf 1351817)) (node (lf 51132995624981) (lf 8855446081551400173658) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549875) (lf 15838576732) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570207763) (lf 107212047974416) (lf 5570207763) (lf 5570207763)) (node (lf 12685090981) (lf 1080949679992700956) (lf 12685090981) (lf 12685090981)) (node (lf 68725718556749) (lf 97865662087176) (lf 68725718556749) (lf 68725718556749)) (lf 16846250203)) (node (node (lf 119309428007061) (lf 16107724912) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399583387) (lf 13825065036) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 103364025614356) (lf 7047274567) (lf 7047274567)) (lf 17248952545))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 4362346513) (lf 9297843639466133225488) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 138546787221568) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 115461069619256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797112474236461066) (lf 3211625) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 129204361715851) (lf 1116976278525247512) (lf 129204361715851) (lf 129204361715851)) (node (lf 135804250415255) (lf 12819185706) (lf 135804250415255) (lf 135804250415255)) (lf 16577781975)) (node (node (lf 46730922074131) (lf 927848735823216664) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 11677564974) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 9127559176) (lf 1843297) (lf 1843297)) (lf 139105067180221)) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 15033172052) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642343) (lf 7305739405685070168100) (lf 66528037642343) (lf 66528037642343)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (node (lf 1400995) (lf 138548129792016) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 131948912148552) (lf 13893197967) (lf 13893197967)) (node (lf 16175177961) (lf 12617220156) (lf 16175177961) (lf 16175177961))) (node (node (lf 3154239499) (lf 3309941) (lf 3154239499) (lf 3154239499)) (node (lf 11745419407) (lf 123155772080156) (lf 11745419407) (lf 11745419407)) (node (lf 136354006220952) (lf 1769567) (lf 136354006220952) (lf 136354006220952)) (lf 136905775554777)) (node (node (lf 3691192343) (lf 981891931620196380) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 81373255860236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 974959)) (node (node (lf 51129237020685) (lf 102265520816186) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 138554572243056) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 972886382169604132) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490073))) (node (node (node (lf 9740205138888510980100) (lf 3342675) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 702645110390882328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 136347495596108) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 129755660517446) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784716) (lf 3383707) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12550856883) (lf 927827290380304412) (lf 12550856883) (lf 12550856883)) (node (lf 53332555817045) (lf 76974940848136) (lf 53332555817045) (lf 53332555817045)) (lf 9187586568371679461560)) (node (node (lf 31337759301641) (lf 1335368) (lf 31337759301641) (lf 31337759301641)) (node (lf 1515673) (lf 688192) (lf 1515673) (lf 1515673)) (node (lf 1876069) (lf 14496661516) (lf 1876069) (lf 1876069)) (lf 2105473)) (node (node (lf 846764701413228684) (lf 113262784528460) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 100061195796534) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 11140825126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 1335431) (lf 1335431)) (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 5637734464) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 14496972850) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 1515657) (lf 819738699897421848) (lf 1515657) (lf 1515657)) (node (lf 1531274456545771540) (lf 9127583752) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16980549861) (lf 134156257230956) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 963877532305375248) (lf 5570453523) (lf 5570453523)) (node (lf 16443187365) (lf 1080949679992766492) (lf 16443187365) (lf 16443187365)) (node (lf 105181121531399715726983244) (lf 101164197019656) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 16912769148) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260109995) (lf 15033172044) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 115458653700116) (lf 6912794663) (lf 6912794663)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 10805813393) (lf 95667175669776) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 138546787287104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 129754720993336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720901) (lf 3260781) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944578863022218) (lf 1116976278525345816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 9076798002144061571270) (lf 12348547128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929)) (node (node (lf 10182981044251920580612) (lf 1080971123154092056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 65424633258023) (lf 123156980039726) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 7453376393276635529224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139104664527037)) (node (node (lf 14698111123) (lf 107214598144054) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465884) (lf 123159664394326) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 66527500738633) (lf 9002839860469435924516) (lf 66527500738633) (lf 66527500738633)) (lf 3375377))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 160535408844834) (lf 1008885487811166224) (lf 160535408844834) (lf 160535408844834)) (node (lf 131405532717255) (lf 119852807913544) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 891816086486958140) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956871) (lf 3424633) (lf 9731956871) (lf 9731956871)) (node (lf 1433745) (lf 783712101364776988) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 15570821224) (lf 51133398278219) (lf 51133398278219)) (lf 141303956283625)) (node (node (lf 10268893331) (lf 11678277678) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 12482838586) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 8560027917512914272268) (lf 1876163) (lf 1876163)) (lf 2105591)) (node (node (lf 85837127663781805736280084) (lf 1116994973108994106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 95662612414510) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 1044925280483508260) (lf 7315742795) (lf 7315742795)) (lf 3375389))) (node (node (node (lf 84122371432583) (lf 3359063) (lf 84122371432583) (lf 84122371432583)) (node (lf 12282290311) (lf 95667712540696) (lf 12282290311) (lf 12282290311)) (node (lf 63228026183699) (lf 1008926169741606988) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 127556905664586) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187983) (lf 3506559) (lf 1187983) (lf 1187983)) (node (lf 16308986035) (lf 1008892084880932892) (lf 16308986035) (lf 16308986035)) (node (lf 51133398294605) (lf 6051198663690790535176) (lf 51133398294605) (lf 51133398294605)) (lf 8389615731)) (node (node (lf 84626873552489231146975240) (lf 1597516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 16107044928) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117)) (lf 8658067521)) (node (node (lf 270359) (lf 123156241842252) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 963870381587365942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 6936804527508742930474) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162407))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 90119) (lf 90119)) (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 1135007169977614390) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 14496907306) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 1515687) (lf 10201169944) (lf 1515687) (lf 1515687)) (node (lf 102158438020456222074355730) (lf 981897974504915022) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681444) (lf 129756465823826) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187981) (lf 878287698908119056) (lf 1187981) (lf 1187981)) (node (lf 16443187379) (lf 981870486714122268) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605853) (lf 90169080578056) (lf 68725718605853) (lf 68725718605853)) (lf 8255135803)) (node (node (lf 119307280507029) (lf 14362632278) (lf 119307280507029) (lf 119307280507029)) (node (lf 67623924949035) (lf 688200) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 90169885884436) (lf 16443613413) (lf 16443613413)) (lf 8657969217))) (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 138546787188800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 103366441533496) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 32438747488267) (lf 83567716073496) (lf 32438747488267) (lf 32438747488267)) (node (lf 12618104422856248672278) (lf 9932890132) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 1062964968028864594) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 878287699444989976) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 9150593952646429409308) (lf 16443023509) (lf 16443023509)) (node (lf 778331) (lf 7748479262460251439112) (lf 778331) (lf 778331)) (lf 68727329366077)) (node (node (lf 1269787) (lf 107214061273134) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 117661569302606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3211591) (lf 1105927) (lf 1105927)) (node (lf 1008894837687255184) (lf 9664299024) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1495245658989871116) (lf 1117024657037197376) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 1657395039200706664) (lf 1062950674377703480) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 85771370446980) (lf 3441009) (lf 85771370446980) (lf 85771370446980)) (node (lf 11142112669538808283150) (lf 10469507100) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136904298930391) (lf 13289119814) (lf 136904298930391) (lf 136904298930391)) (lf 70926621024313)) (node (node (lf 10537312403) (lf 878297595318222876) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 12214337590) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564909216) (lf 9002956938666584981512) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1139548161054703804)) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 131956025983066) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044872) (lf 111061680865316) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3522833))) (node (node (node (lf 13745036271623) (lf 3457359) (lf 13745036271623) (lf 13745036271623)) (node (lf 1876133) (lf 1134986279256686608) (lf 1876133) (lf 1876133)) (node (lf 16175079569) (lf 1135030259721961544) (lf 16175079569) (lf 16175079569)) (node (lf 7852679219) (lf 1098997068951617596) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 3187075) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 819740899725983772) (lf 1466419) (lf 1466419)) (node (lf 138003407855771) (lf 16376127604) (lf 138003407855771) (lf 138003407855771)) (lf 136905641107641)) (node (node (lf 14429642899) (lf 13087719478) (lf 14429642899) (lf 14429642899)) (node (lf 1405189058732695576) (lf 123157785346106) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1892515) (lf 101164465455116) (lf 1892515) (lf 1892515)) (lf 2056431)) (node (node (lf 88521223348365) (lf 113262784528456) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 1080959575597318190) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 6936804525309719674918) (lf 15906726091) (lf 15906726091)) (lf 3408159)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 1319063) (lf 1135020368882270286) (lf 1319063) (lf 1319063)) (node (lf 963883583311200390) (lf 927843783054721082) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957302051044) (lf 8707773023381373927466) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 15637880999) (lf 119856968712216) (lf 15637880999) (lf 15637880999)) (node (lf 1089990970752647314) (lf 1008926169741606996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250566740) (lf 15839461484) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1543675923) (lf 878301992559493136) (lf 1543675923) (lf 1543675923)) (node (lf 12013838485) (lf 963856087936237596) (lf 12013838485) (lf 12013838485)) (node (lf 68725987057741) (lf 93467615510536) (lf 68725987057741) (lf 68725987057741)) (lf 16980598971)) (node (node (lf 119307817394325) (lf 15033720928) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916399648939) (lf 16107044936) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 6936804515414115024916) (lf 1892455) (lf 1892455)) (lf 17249050849))) (node (node (node (lf 872488965) (lf 3506491) (lf 872488965) (lf 872488965)) (node (lf 2214797329) (lf 684626312492679184) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 123151745384512) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9002857885863061717048) (lf 16040911055) (lf 16040911055))) (node (node (lf 42333143932933) (lf 3309923) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994736881380117200906) (lf 83567984574488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311441748119) (lf 11140587558) (lf 119311441748119) (lf 119311441748119)) (lf 16712130743)) (node (node (lf 14161436819) (lf 837759151089598488) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476094877844) (lf 102266258800686) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1827035) (lf 111059801817096) (lf 1827035) (lf 1827035)) (lf 114852675792889672121417788)) (node (node (lf 6107389979) (lf 981891932828155950) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 138552290541646) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 97867541135396) (lf 15503777959) (lf 15503777959)) (lf 3293449))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 123154966773776) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 117653516157000) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 111063291478076) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 3539313) (lf 1140973575) (lf 1140973575)) (node (lf 11745452199) (lf 10469670940) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007638) (lf 14094426194) (lf 136354476007638) (lf 136354476007638)) (lf 13872528070710259417144)) (node (node (lf 10537312389) (lf 927848736091652124) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 8707908112678497615880) (lf 876647) (lf 876647)) (lf 1056863)) (node (node (lf 18143888187405) (lf 102265520652346) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 136354475212896) (lf 516151) (lf 516151)) (node (lf 16175145189) (lf 127554355527716) (lf 16175145189) (lf 16175145189)) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3195219) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 6715317487938654404632) (lf 56628540203047) (lf 56628540203047)) (node (lf 131956429406352) (lf 119852807913548) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577896691) (lf 14497136710) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289920815357227327522) (lf 8855274910680699322396) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1126021967331868826) (lf 5460866824533992112136) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 9445854497302812360920)) (node (node (lf 7896026202252887867526) (lf 1335360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 589888) (lf 12416639129) (lf 12416639129)) (node (lf 1990851) (lf 846753701934104588) (lf 1990851) (lf 1990851)) (lf 1958111)) (node (node (lf 6936696433977169445004) (lf 131952334995528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 9150593962542034059310) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 111061815083046) (lf 16846250187) (lf 16846250187)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3506479) (lf 1597573) (lf 1597573)) (node (lf 1269903) (lf 138551552344148) (lf 1269903) (lf 1269903)) (node (lf 180326886875206) (lf 9298239979323086733370) (lf 180326886875206) (lf 180326886875206)) (node (lf 1957999) (lf 103366038880306) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 3293533) (lf 9597722763) (lf 9597722763)) (node (lf 1908901) (lf 138548666662936) (lf 1908901) (lf 1908901)) (node (lf 64327135158293) (lf 9150666047623862812768) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 16375513180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422740499) (lf 107212048007184) (lf 3422740499) (lf 3422740499)) (node (lf 12685090965) (lf 1134992876326453276) (lf 12685090965) (lf 12685090965)) (node (lf 51132995575837) (lf 7748434226463977652232) (lf 51132995575837) (lf 51132995575837)) (lf 16846250171)) (node (node (lf 119307817394313) (lf 16644333688) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001394393259) (lf 688204) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 972880883537641492) (lf 7047274535) (lf 7047274535)) (lf 1157563659344281824))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 6509830161) (lf 85771570872336) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 1135020364117164096) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 14497022008) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474035109892) (lf 3309929) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 837765199679471754) (lf 1008889885857775640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116164807) (lf 11409285162) (lf 135804116164807) (lf 135804116164807)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 107212584943640) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 113261375242286) (lf 31339772796967) (lf 31339772796967)) (node (lf 1585337444088922204) (lf 127552476479496) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304224719085)) (node (node (lf 12550643867) (lf 837769597188259894) (lf 12550643867) (lf 12550643867)) (node (lf 1423172670715281436) (lf 16107044948) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 62129454243913) (lf 828752497564123172) (lf 62129454243913) (lf 62129454243913)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 819734302119346192) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 136347495530568) (lf 16040714439) (lf 16040714439)) (node (lf 17248952557) (lf 127555966140476) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239495) (lf 3342709) (lf 3154239495) (lf 3154239495)) (node (lf 16040452263) (lf 131951865233436) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454570648) (lf 1564764) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905775554745)) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 136351656640566) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 972858892767887372) (lf 1892581) (lf 1892581)) (lf 909407)) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 138555109113976) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 118758262407204) (lf 1925227) (lf 1925227)) (lf 3522841))) (node (node (node (lf 9740205143286557491204) (lf 3375445) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 8264843990133075312664) (lf 12282355879) (lf 12282355879)) (node (lf 50033618231379) (lf 138546787287116) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 134153707094086) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 3408255) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12282388627) (lf 85767544635420) (lf 12282388627) (lf 12282388627)) (node (lf 53332555817037) (lf 972854494452875272) (lf 53332555817037) (lf 53332555817037)) (lf 9445854497302006923448)) (node (node (lf 31338296188949) (lf 589891) (lf 31338296188949) (lf 31338296188949)) (node (lf 2039993) (lf 14362001472) (lf 2039993) (lf 2039993)) (node (lf 7315726437) (lf 9395994636) (lf 7315726437) (lf 7315726437)) (lf 8658067577)) (node (node (lf 846763051944411276) (lf 13086916684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834058006599) (lf 1135007169977516086) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613)) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 1564823) (lf 1008926176385433690) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 119852807815232) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 11946131506) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 1908921) (lf 819738700165857304) (lf 1908921) (lf 1908921)) (node (lf 1531287651155091476) (lf 12818939916) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1135043461982863588) (lf 945864779573641286) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 981891930814890000) (lf 10134659219) (lf 10134659219)) (node (lf 16443187349) (lf 1134992876326518812) (lf 16443187349) (lf 16443187349)) (node (lf 105180088500219139439820828) (lf 7305739390291907379208) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 68727732019261)) (node (node (lf 7969822190145161576596) (lf 16913031292) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001260109979) (lf 16107044940) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 14496727060) (lf 16040927463) (lf 16040927463)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 100065222246416) (lf 15100813469) (lf 15100813469)) (node (lf 59929625469003) (lf 1135024762163740736) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 134152767569976) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 3342701) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633913991695749628042) (lf 9150593950447406153752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191327264458147414166) (lf 12819300408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528440393785)) (node (node (lf 10182981046450943836164) (lf 10469269532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93694038668630720082395158) (lf 131953073193006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585337444088922144) (lf 7748524298456525225992) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1153060609606975724)) (node (node (lf 12550627467) (lf 927848737836482614) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 131955757547606) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642313) (lf 103365099356196) (lf 66528037642313) (lf 66528037642313)) (lf 3408145))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 1315106069256880132) (lf 79169938063376) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 123151745450056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974505) (lf 8707755018878469062716) (lf 1974505) (lf 1974505))) (node (node (lf 13892722831) (lf 3449251) (lf 13892722831) (lf 13892722831)) (node (lf 1974447) (lf 783712102706954268) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961242) (lf 15570108511) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956283609)) (node (node (lf 10268893319) (lf 11677491246) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 12482871354) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 91268860657676) (lf 1876131) (lf 1876131)) (lf 2105583)) (node (node (lf 85837127663781805736280076) (lf 10939367488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 1135002771931004974) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 1098968476817260580) (lf 7315742763) (lf 7315742763)) (lf 3391773))) (node (node (node (lf 10268778631) (lf 3408215) (lf 10268778631) (lf 10268778631)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020456222141603906) (lf 1135026961187029068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 129755928952906) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 1116978477548437532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 6936642379230459625480) (lf 68725718605909) (lf 68725718605909)) (lf 8389615723)) (node (node (lf 10330320810210796666888) (lf 13825761358) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 16643981376) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 891789698207891468) (lf 7315693605) (lf 7315693605)) (lf 8658034801)) (node (node (lf 270351) (lf 123158389325900) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 1116992771199664182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144652) (lf 101166478721066) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p34715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c16d445f8a66117a15bc255056d0aee12a82ba8573095415c44eb8a5e13aa21ec3f1087910de1f88436886b0fc421a434f87aa0d3a1a9c3d506a50d561ea835489130fcc24443ab87a60eaa1d2c3d307490e8e1e983a28503094c14042bd84aa0af2248c3f30921122e1f9848a88270fbc20944c58a621312261c5310985130629884c0869b0f541a6435187aa0d4217fc25705fd0afe12a82be88230fbc208440d87de1032207c3ef081d10e61f8843888770fc421d448f87e6123a25ec531097912fe29884be8a8f14b42a344f38a5e13ca277c52f09dd13b629784ec89e314bc2784eb387e23aca7dcc3731f713dfe1f98f7e9ed709547b54ef187aa3bc27e5c1811f9322843e8c8df0fa11f9e3f3820a9f8f142c7ce4885914e2212412c8df104937c66f88dfa9f8b0b4404f82ba9f87197446a4fc18b5a16943784fbf8c0e18242b94fbd83823b627ddc2570e1e1c2417f40e581ca03840154fb987aa1abc0b083509f6f14943c4853a9f5b1e24286813719e63cdc7d64fb5875e3eba7d9ce81092e367a7d8c70d0e8512361f9848c9be337c424b8d889f5f14347ce4fad84560ebc7d5c1a903b93ea624b8e829f4f125c7424fa58382036c1124fa38f0214a47cd84771112222c47a88ed113a21fc29d81fd094d3e863c0850d19e63e7e11688a903ba1f8e42187e29f3b08e47c74f9b835e1c1c23b84de9f3309040cd4f978e1e0e927cacdc91b0e12546e6453f8a4a14fa7c9c6250c4615ca681c3d502c20d3267fc8a111bb237c46e4cf38a4a08b4286853a99df33cc67f81d703b233ba67fcd0303a633e2679ccff19e607546944f918eba1d9439f448d8cfe12327c5cf8b15b11236097848c9f1f14943c4853b1e3a0f8a7c6c3f10be615ca7c5cb7f075e2daa7c4c03f1dad0e9e1e983a69f0f083410a819a9f0b3dec11d821503e53e0e092848e9f030bfc01582b1037e0ea27bfc52f0a6212227bec5ad0b521dca178c24f05e13dee11d819a9ef30fcc092848c9eef1c3c1d341f98f1a07e27bac3f3091922de2ca804b0b8a01dc45b87af91361eba7b9c24103453b261f785a30821203e764880e9ee30344166459b8b3619a419e855504ea1ea445843a987a60ea27b7c3d30e1e0ea27b6c1b703e93dae2f980a705793da6318862d0ae53d9e126808d055d3d9674684151cdd3d8e6bb8d7b087e35ca7b0c7650eb61bda7afc4411d293d761268095055d3d6e106821503451f3608a8039092e3b9c3e5813c8cbb226c3e6464f8cba193c3b94f598ac2158c38d4f578ab2156c38d4f558a52218443388f511961ef444180f503fa12a27a9c61f07a2034416548c58ef21c042fd85030e5e190c47588ed11893d463be83e08a7b14943c2853c9e9f15f47a6c03304bd3d2e2bf85df049a023477e82ad100e1fc27a4cf2f0f161dca7a3c0950559206e473881a9e8b2e742fd8bd09e873d0c2c0857f1d393d0e6e8857d1ba506962b986910c1506860d0820f03493d06097849086830f3c1a04f1b87963c6a79fc09d086d3cf60dc81b5086d3cee2988615005606cc1124f3991ea203a79bc89f0fbf23b43ef4f3582c6068a799c7850a4a187422786451e633b244304f2f8e161c242b940c98bd618d2062c0c500220322796c09d08713cae2f78439086a008c38885729e53081407a4f2783561382792c61f0c893c8e04e843a9e43160c78fc5e70c1d3c7641f88a5914e229278dc23907c93c6601f8ecd00553c5e38381af07113c561e9871703f3188c3b941f783ee08340fc42618af60982789c59d009e1002788c25f11d301d43d6c7f311d21eb2787c03b02020302786c10701853c2e32d846c8df31c3c3b946f58df21d7437a4f098f1a1cfa783c54b1e0b22ec3fa4f038e4a11143014f018aba155c2084eff8e4a1264346425d8492097277ec249006e098a77dc5dd0bfd3bde01d8ef69df3177c2ff48bb91b222ea77bc0ff01853bd6393868c9de71fe412f47a58f4a234c3464ef18d7205b41a84eef8fe2097a776c1d5016d215642a88e70fe13bae0c6818504493ba624b8115027d3b9e2c082629dcb08b4105853b0fca23d444e47cb8fee23043e547b390aa239c3d94ee38da61b743b94ee182ae1a8c0c18edf8d9e3b763ea88a711c53b6e1e781550d4a0d0c367882311ea236a76cc70d09dd3b5e04d80be9da71754302c6d90dd21dca300c3f11da5152e302854b0c013b562ee843f0c053b4e2f980a708713b4638b83a49d9f153c2e14ecd8242047c11247498a6618cc22f47478e8e1d6c3a4480582c20dac0cd47a98f522012425c89b10953b2e3ac864511e63b2647a88c28fff1ffc4748856908b239c42a479b8f362112403c8e7100d3b1e0b1822490e71e9443948b58b2a0ffa3cfc79f1169207e3d2881e908f1e7c4234ec591d21ffa404c7ff11d22022761c77f0d951ff647387fc903b2074405c8d910153b0645187c391961f0a30ac16702d600aa308c6150ab2184275fc16902ca00aa75ec15f02ba00aa75dc70d037213ba75cc0d101ed0f8e1e583e29d6f083c10a81f49d6b38e42208e329d6706d40dc843a8ec31d843af83ef07e2117a758ce33088638f2757c211042e07d212fc24904bd35463b1875b036e0e9a67ec05900ba0892678ccf119fa00bc0198d5099fb33c467e803719dd33c60188035007233c2756c23907c1) (ReplayFast.packedGroup 6 0x8d47a987871e723c4641b83e49e07146c2fd8779045a3c447818f809e5308a43e287e11e5142b683780f4a15708dc81b80f6a15300ec05f50a7809209d2852c0710305428e2f882bca117422c0ee50a1807a021284fc16506991136226909d90ce228a84dc007016d42660b684c2a12f058c2614f818ef63e0284ac3f307e213b2849c1b703e542463538340a0934124432508f837a0892846cfd501ed422e3f0882ea11309ac4754f0391461d4c781480d801a203282dc3d320b5421e01e8f5f005542163e8883b07c9420e2d58412a10305840cf507f85c6184283ec881114141ee1f181df20f31f8441f507781a603d279dc0bd1e7541d60d981b5005541ce0aa8182a0e306e40fa506f8f861fa2798cf310899218e4458862a0db40f407b506b836e3dba834c2370a7d419e3ae87650e89419630187bb117d418e3c7870f0e8941863588772a0bf107c82ec6210899416e38983a70cf319e43b942cb8c420b2a82cc5c520af1e7c3f950558e2e0ea2829c70d0e893bbe3cc8eeea0130ed4804505181a203d27c7c3b51f1d413e2f482b89d8f14c4763472f8efa0f8c397904d918220e2825c149028600aa824c8810951411e2648f34a08b01c407b47b58f3e1ed27eecfdd0c85410e11b8071208314fc7e48182a07f187c809c787202540f63e887c0a077081480a503980e203e481bcec10a7d40d67a990339e721ef2818c21d033540be383841f09c140b61218546a0570f843ea8182a0533afc1a9502781b2113a7c7c22b0a263e3a812c71909e5408e09b8180a0430fdc80fc6a702b612a280ec16106a1406e069844f082a191280cc0d12029405e01f80c0a02b0f8c7fa80f4a0273fe4478cfdf0c8523be2fd87790a3606ac380841f0e5e23bc27047e38fc623c2808c1af0e0e0e2a807c16106a5403615d83aa9e533ca40ef500b82ae060a804c77d07c5401e0dc84f0a00b16bc20948ef906a23ba801c57f20033f347ffcf050c053ff679c82ca9ff7070c38c84f08c8f04dc0ee46418c8e1d343204ff984563fde3c383e29feb1f1441f4ff384721e247f8c3e31fdf20fc7f6c8a50a7d3fae3c483e29fd3006415e4fe78f8603da7f2c8c90c893cde0ef8f370a753f8e38684f09fc318741fb844e9fbf21044674fdd9fb214fa3eac7d5107d3f6e29d8fd9914a23327ebcf2b01ed3f5643087bc9fa718841664fa581ee3cac3224fa38e02137a7cdc21d03453e0629d872f1182227a7b8cec101ed3d7e028805304491fae00687ea9ea3082c4574f4781ea190c795c7c7119d236638088d89e4f034c07b4f118ef6144c29d4f039192190a77fc72d0afa1cba773c2571f0106962c381a49dcb14947724edb8d463e8a2cdc24b0b3522de20a88b69d5b00cc78848ff86ba3b6a47ec57d1dfd23ee2c08ef491f315f478148f78a5e3e9247ac5271f3523b62218f5e83f31c2c0fc48eb87a23dc2473c3cb1ea11f3612487cc91bf17847a348d98a4e3c9a45ac3e91169232e01c8ee6914f160412f42618492098244dc3f11e550bb612782ec84b7092412d43e587960f92165c3d105950aae12682aa855f093415742ad849a0ab2216c3eb0859223e11a8eb887f70fa41fd440187d210021a1c3cf068509d6125827484e7092c1394271849609c2166c3d105990b1e1e882c688530fac2144345879e0d1219fc3cf067d0b261e882c885e7093c17942ef849e0bba421c3cb1d590f861e583e087bf0f2c1ef43dd87960f72241c3ed09050ff61f483fc87ff0fa41ff440387d2100a23fc3ed08fd121e1f6848689030fb424044e18a4e1382226c52b08991f9642187e49083210c42048279086209a40cc84310311f5e42187d68f8f210c3e3420b914e082a3f0c8a70fc121a64538868906b229c44747c5914e1f123eac8a70fa91fee41a87fa8f7720d43dd47b1906a1ec2410c8351041003644d800c912f226c44b47b991361ee2464c8cb1191219e4658866902b232c40a487b91be21ea440c8df1101214646f8850918323b4475488b91da222a43cc8ed10f1217e476885e905b23b441648ab91ea22aa3ecc8f50fb1222647a888890fb23d443e486191ea2182415c8f51055208e47a88228f4f23043d348d39182234a44ac8c1112920ce46088329053230441441b191b206c242cc8d910b11ede46c87b68fdf239c3f7479991ce1e62436c8e710d91d6647d875891e723fc3ac48b191ee1d62457c8fd0eb122b647c8758915723cc3ac4555915a15523f7c8ab0aa91fb645885548fd722bc2aa420b8fda082a3f4c7eb04151f963f7820a8fb71fa410547d98fca082a0d8c7d903611e9e3ed81b0801b1e9c00647a38f4600323d0c7a100191e763ce800c8f331e640064fd188a210f2131c2490afa098a1c6c3cd07190e261e6838887170f341c544df8a4e137a251c5290945129e29484a6894b14a425244a98a5212a2225c52b0895113e295844e884f0fac213442b87d610aa212c3eb084912161f684848a77149429d45378a4a14da29cc5250a713f1612a8fc49f7b14bc7de4fcf84723eda7cbc3d31f2d3b662978ed89f1b09547c64f7787a63dda7c1c3f31f0514f611b853c9e371e2478d4f5d8bc23d7279ec3f11e793cfe1f88f3e9e8319fc7a04f2387e23c8a7e6c57f1df93c0602b8f009e2f0f3478b4f2d87e23cb2789c3e91e253b461e98ed085b7)) (q (ReplayFast.packedGroup 6 0x4746146824b07a60f545a38b5b239f09bc15487eea39b0a341eb827106b22cc28e5c7270bbe17f28cbc55b232d461e1e983d7230d472632f85d4a38f1b1434551c584d6019415151c18026006c88951638026008408380c099db458c67648fb84ba327c1eb87f90fee1fcc32e88d30f3e470464d916311f618dc8e248fb99c64534667828d0b2e0f4c1ea85c111f6339c1898675194a0bfc01c80210036045401d80ff010a05c409c81c72151471607f82e4a383327c8e0916319c5470e1e983d70bd2461a8e0c28d0b2e01943f9879f0fee234c64f91c10b8218dc0839118a38316cc12c828d04d623ec6738307054523ee8a68ccf0d8a199465f8301060a330c652849711f546fe2ef88f8a37b3c142ff51618bfe22fe8b088bea377023c21451b98afe3d3289fc37f227d46de64d802f193d46d62ca85c280ab01548ce51b38ce63dd276ac72b1da946c61ac8a3e99630d64596428d99620a2c1464c2597e20d7461251af8ad20afa8d6c6e30ba933ae08a83d307aa453417f867519d54646046808f196a45fc66551898ca61752146ccb105060a328c0c35d06be2d1a8b7c5610c2545ae1e983d507ae0ae48b582b6851b0a3445accdd0af632aa146ccdd196232ac45a916f0ec60f543b683d7051a1af41bb86f10b0e1a6466391ad230210542b08c9b00aa0a028c1c5610c150a366588cab116a4624658828d2306097a146ccb122de331c2ca87f30f3e46442e085c30d8a105465f828d193546463f9879f196245bc663859507aa0f5c31b91910b8a105464d8055234a0a028d5c33323460caa8c8d191196146068b78cc70b2a460430587f30c6e1e7c2e05189996245bc8c491aaa35b32c48b78cc70b2a46043f9879f0b8618dc308518187aa0f5c12f80331936184c02a9180a35732ac8d5915d117146ae658916f198e16542e18cb1195622d467385870c6e469c34a860f22de331c1f482490ed20f4c10c83d507ae15842f385e90502332c2788cb5008e006c02a8095091e0bfc64d825d199e32e401987f1235304743cc51a78b0e1a7c2b4860aa30700cc8c151a58aae158430751a387a60f548d0c12305fd467e080919d807a064c04250d982ae43648cdcedd030146662f38f2ca32f15a43095195809601da8c9c03902f243f245ac8b522de331c66e8cab0b2a0a2464d84150066097c3f9879f0b8a46463628287197d462e82b85c0916b0f4c1ea88b519ba462c65c919100360bfc33a8ce6a32332e48b783d307aa0f5c140856305fe048c6738cc719563294183825d007232fc3fc87af0512326c8c7c04b02f201da8c6c30d1985462e8b79189998e10548c148b5916a33728c3c09b057d461604680b2916b22d48c1c289193522d68b78cc7116a32aa8c0c561050122d62ca841500960fa41278769079208640198c9919c6098445a87f1196a1e6c8bf8401199612842ee87ef0cc619b466784f1091145fe1e983d722fb17cc05382bea2f71fec13048b58b2a012c12785df04be1fc43fc87f30f361fbc3d7879f116a1004336866b0cd201dc2e185c50c3a439c3bf8885115d45e60198260a223444447e51778bc210a255ccab922e745cc60251758ac210e2788c8231e2145ce1ac835d186541662bd905904c145c600687f8a2df0f541eb916d8b5e01841405121807205e4890516b8ac2006414051698bce3c8a76ac57f04be3c1476a5167810a459600c80c0a2c70f5c32d810705c945863fd825ea2bf17fc45f915d8ff609728add07903b9456604787f90f7202da8abc59507f5455602b8412982b0ebc1da8c14a2a719543085147838e451a552c375154945461d98b5aa29f1fdc4698686a29b0f4c1ea914b825e19fc17f51498bce182a8a3c71d078d451645d85fca287096c8a0d125016544fe0018005055e2074179513d87ae44ee32f82e4a273230c3225137903223ca89ac179152944ce1e983d7224544c65bf835916ad44be1e983d7209d44b609e8fc30d1544ae04680b6a2530dfc893c5df1ecd44963db87f4a247026c15b5121827a1f2c130511f882a16540258400a23b00e409e911b8f96097a88cc3d705c9445e2558f78a22b168c209511382120212888c8d30fed443e333868aa21b19cc7c1510b9d8241a2884c61f0c85441e4118836a02b1e1c11a9014a20b210447946798cfa19e2881c03904b5440635186c88f931e643e4813ca0bb036482e419d82c60672226c23701a6113429f50ff81a6220c43e8867113a113c3a69068a1fb01dc3d6c7ad04bd43ee0e1871909dd43e63c986f2a1ef036c06e802aa1eb1e4c87750f39fea0f92878c1a90e060e22877c23f0a8d43b63c49068a1d708dc83b50e98d4e056c1a150e782ae1a8c25350e585ce1a0c19850e39d7e00ac17b83509e33026c12a8f18a1c33d145e650df86ba055435283429aaf075c0ec8d56a1bb13e42898ad2a1b705b426250d98d461b2a86bc15502ae2d4286acf6311da39ea869c12d02520892868c5fb17ad433e54b85fb1525433622f8468a19707d47b681b50579432628785110a122c7a600c15502ae3002863c781208308cc82050c5836e0efc0f750c387a606dc11250c1836e0ea285fc07120e542f613b82daa123056c84850bb8baa0a8a85cc1e91d9942de4168838a16b026c2f482baa0d70f0c8354feb84723faa859c1b71eed42c611f8f6ca15f) (q (ReplayFast.packedGroup 6 0x15ca92ec5a70821496e02d8224a4b309f41a947ad847a037411243b782260eda039c7ad00e5495e1188180a4ab094c1f785af1e5d28ae1158235046228aa929ce55087e393a80dc61d01a620fc41e87c510d2232480d80f6a4a318ac2b9524f81a61874227524d81360af2925c75f0ece1cfa377c78b0ddd423e297908e957f0d6c1ac8abea493199c1785247875a07ba1dbc039076d491642587f8a31f00c48c751218af644840049192a4871cf430652418072097a09ec039027948fe04d82ba8f631ec442642e185c2030a91ec2dd1dad48ee32d8610904304743368820a4730124756523785ca0a1c16d52358bd20af2919c2390f120f9478e8fcea0df41bc07b447d8f3211f43f747a381a642aa19dc3eb067604743d152318bd21832917c7851fb948b67ec8642a4570b3c14052298af63bf219dc4dd0675489e46e88ac8f4721cc3d1522588d60b8c2344cff99fe1b3a8b7c55722dd12462b48490a447029c2f9843ca4431fec7e64fc39f861a3290fc35106a60be490ec27f0ae5486e06c82caa43308b490bd2130a7514ce90b82e30a6614b423552178a5a14cc23452159fca0f9229ec7850a7a484e7ec8644a4231e1c1ef4fe59fca20f2826d04d0e59483e3d6807a9eff19cc7bf520d824a122a7a0c3f31e81482e2f38434a413015c207507b8f1e43ba81dc51b015a08a43bc83b5207641ea903c6a302ae1e0c1af83e510761f4444088dd030612a420a86cea40b1c640e183a8a00b0184802520387823dda900c7910ded1be63c686f8a3ff0dbc1a951fda1a63dd28fdc04f04e53bce3dc8ef2a3f30e3c7b551f78e1a13aa8fac5e90c1d47ce32d860ea3e3179c21c51ef8be610ea8f6d05704bd47ae1bb84d8a3d3200440f82f2a3cf023c22180b282370fb408d808b0f31479626c91e30f221dca0ccc199031608928f1c4d90d5a13428f0c37d05fd477e2cb804904e510a604785dd085145ee8bd887487ff165420a804b07fd1fb62cb90a68f531ea43f651dd8b2a10542e251db88c610428a3d14704bd1e76762879c8853110c21451d98d3a1d0286dc6b921b5475e2ac855708a210448eac019087142c61e190b0a38700dc0198cf4890b0474179848504bd461e12f8275228f3b143f943b98f060f848e886ca823332ac04881191972327c65280390226334c1dc914719ce461c3f8825f0afe22d467186e30e7a19548d35187851a1ff440d82f10aa2198c3368275199e01240278c9b198e00ec07f84ab230e3dd28a3c5810cce097c178848590361fc21dcccab0772024465c828d066e32fc18c8ce70932335a1dcc0911972044c14683b9066e32fc2428667228d121624291478632339a242c0390b02121412f511ba0121f6441b4aa59ffe097a406c22b20f519ae08380c4890b0f4c3fc87f70cba234c09f91470d190ee61ea8b4e876f446c09f433b823a19b424241199986046464f426f851a092c1e983d704de09b43f687990bae021c15f41199956024408c41d1866e0d9208ccca5007232e464c8329066219ac1db8ce30afe097c3f887f90fee1fd4403881b0cba22ec1dc883306ae044c14683c906fe177c0e882f305da0aac15787230e3e19a419d82c50586024c4578aa50416089c08c43b7822600e4146824b07a60f541eb91c3196a0dfc1db896b168a2cbc665826d012a20347ae466b994a0f4c10982190e3a19ac67191c3196a335c0f9837f03ae2b12335c039193215fc12f87f10fee1fd4403881b106622ec0e883b9a26632d20e8c113051a0f241bf85df05560abc17983b907760bb42fe82c50586024c334866b0f0e074419d8f508f4f002c17943b78b0e179c309411986fe20cc1db82310efa0f9441f8837041622ac08c80930e021e9a552c3d302720ed455251d38ed21d8c3a251d190822392410c2f310421fb28e6c783229b1b2c472884107c93bd63c183e499db0ed45b64ca38ab215a434f4c118aa20bc25fac01300423c32181c3b31821024604883031955234638e919689071954307430389060c24181830f17ea4534146824b193e333c6528cc322660fb43328ef5196a23442ef87ef0b2e0a5c66e430386220c0c6768ca2a3131ff413951358d8a3e2a181c683043e1d8c109876d061e0c0c6528cbf052e0a5466e86f11936066c362913497eb0244241857919ba0a5c6554483812232ac1888ce68123453412c80910a9a22d42c08ccf19ce0c4c652803917ea440c3f887f910da1974241849519ad120e241813d094205c466986e309a9461e01080c2a2cf0064061513d838e0312774c03b22cd3b860098021018133ae010801301852fd60868cea91f70d741af8bf491c7160c8c44091a30e23ec8a68cdd1932327c6678ca5007244f48e891cd04be199424b811507da0a3412583c90fe21fe43fb886d0cba234c24184851dd204f4345868d0d46055c38085070356089c3bb86cf1dc2238c024883504161e6404884e0a39b03b401c8c9f239a0a328e8c0ed00720a346738307197e473612f87f90f5e472c07f8c9aa39701240bc80729deb125c3328ef4a30f23ec8a683132346198c2b483050616337464f8ccf19ce32fc661918707da32d412e87f10ff21fdc3fa87af11a622ec1508c9b006647346618ce707ae0b9431b86552396338a8e6c28d00921ff41e983d501da01cc8e691d106b20d7c5a283b10d0d) (ReplayFast.packedGroup 6 0x4e4e11c822d046629c2871d1ff21c54e4627d850d18b94cd62c29334a71f169c206538d848a151a9c2c55727094e2e00e8019001e09f475f8062a713018492e4c41960213ec6204dd59baa342420a8dd897fb055c0aa8bfc95fb2aac1138afc98d31e0c3c38c68a70f1dc43b3876f0ebe49ac99a93858ab218d299ec56526794de63b887670ede1d7c9bc53838132025c112538180b61042966c6a307ee4b34254537f8bda0aea9bec0a304494dee7ec92d0a6f33df4140534d9d7a4d34015537786120eaa9bac6250c4e1dac1ba9324a6e708ec0a583751f0a07cc040807f036606d4015825104ae0ca2063c1e1018d4dc617a920326df08541a8536d801e0064063536b807e4da60639367804205429b2c35f268d4d8e00c8410a6c313ec0d58ee4a6bf4a0c366535d8bda0ae2811c22720454d6e0208ed6a50b0efc17e9284a6b301c49aa505fa0be4d5e434883ea6ab0fdc813886510a210629a9c3f70a7e42748135351803a10429a7c37503414d360a2819a8fc70dac3f148e784560ed447391d126594d2e0688b36a6930f143a248b18ac615a431a43e18a5640bc38388b08407089c10183e0a5f72dcc5b8841f16f1466e11887830ece1d7c0aa919b24ae1a0c97d5347826e08c41da851911ce080e41d883f0fa21f84101519b82aa1a948cd534587e60fbc86d8988a3fb0e948fe83a6a68706fc15d41dd8a3207729a0c5fb1d1d4cfe2639098a67b15ac31a4821849e208299dc5e30c194ce60db83bf05ea0e9a99bc25304ae0d3a101c203030122c644588b0a11741c41d981a921154cd62cf85d4a667178c30748e9806623a48bc52518c5e4942998c2fd074d4cbe56b83b517a94cb63bb86850d953f267e4817ea657005c01280c6a6530d645ac532786ee1a4c87c4edd9dba495a97dd2fb0e814c9684b92731d754c6e1b4827726354c8e2df9286a6430fcc1f7898921b6259a98fc27706e24aca98ec03f02a14c6e17c834ea6331d7c3b583770d261bc298bcb6f06b22d2225ec3f307de12f2898d18122614c56494892d0ae5266e4cb899b0ae526464c789910ae54c4e17c8350a50f0d6c94347e385f24072368c0d30fc51b36368874b0d994c46266837b24014c1e3bd9306a61f058c26584c2a61b06e40f8530b8d0a1cb2984c0eb04494c1e2878536a60b14242858ba2a60711146ba52e589864b9425e53019eea13ca97fd02f10c7218c82f4fcb846605547e5504981b21f8e0ad904883bb1cb43f181dca51b0d7c946504987ee1a9c82452fd876a2b5297dc7d1075a20ec1f0482386ee208a97cc36925dd466e8cd86caa5ef1e0429f52f5815a2b22979c021003603aa978d05f17153f2e7e58538a5df0bd477852ed82da0d52975c15b094d3e7e7cf853a8f63012c88f87b100e918f62df863ca5d31dec285853aa093412422752e789fa107c73d48438a260ed442152e582ce123a971c15507ee1a9c2548883110e219c3eb8fe103fe060a970c5171aed4b5e0ab92d6a5bf0bd490152dd85ea480c10a8354868305541a052db89e213ac0de8f74a5b3144464152d787ee1a8c25452d58f0a14fa969c15503014b463c28536a50316fc94052cf95860ed45ac52cd840e113a7b2cf651a6523fe2df88fe9b8b10546e252cb8b2a4162964cecd02dd4b1e352835d0d9d4a063c292810a7d4b165dd850f172d483e019920ea0831e2482052c382560892960ceb11acd4afe5d192bd8e561c9c72452bb9abe47ec6b852b996620d7c53e52b78b3a100a95ac03322f2105402588e8a56705b41a952b1898e1bda47fc77f11fd46268c487f0a55f006c0425145a28a1fd28fdc59d23f54ab601b8ef3230902d601b8ef30169215642a842aa5570e3c19751d98ece1d7c8ec420384060772954c38f078d40ae118902aa53f026494f4cff8f0233fa94cc1c3075502e605c8dd09dbf1a9476f90be8f431e0c1189298836306c43d052a780be12cc20952a58d4a05547a852a38f024a86119853ea2cb003c8b2529f83ca02fa425c80310963c4a94ec4c9081949de0089276a12f132484b529b97220d7c5b75299a1be441c1f0529797720d7c5ba48db86b629fa411c75f0ed61a6c2e886f088031e6c200463d8efe18f21a1c0311a0d07f646d88e5104621041a181fd07c14a561ca82bca51b08c4946529396e217ec5c0529187ee12a2947c4151ce9210e7e78f1d10854a363c48fef108533fe67f853ea51709dc1a9528984ee43c2943c6a50d9d02e66e6843f1b8d02d605c800301694a160db83a68c7b1a9431e86cf250723744635281914649fe464863ca4fb371c2218d58a4f7026c061527997462d7c1d88b70a4ef0064042527588a63cb2939c057082149c6333811305e5497e0899248a3fb028c15d4073806601ca410c3ed10410cee127833aa2bf15fc8af44858cda12127bfcf7f23f940e61179038a38f15e48e350bf845e42fa80cc235203149662cf925ea487161c92146f987a61be282fc0d920bd40be0d7902ea0a308d482851ff82d24962878c16123fd41c61d990f0a01308ac8045047847e41c275dc243208d237e12688de9197092446548438f12210a297c52f1d7549be046926d8bbe0ab284cc6b9213149ae2cf85a10ee50d063528340a4d314ec84e844ea4cf06e427752658aca15742ea526380be103a930c215041e07c292fc5e30b06)))) (q (q (ReplayFast.packedGroup 6 0x3b6e27a8eda988b1c3c6224a3b845e28ea621c77f18854c6e359931aa63f1abc98f434186ba0d02813c621204d1f8e35987e2a50b1c4c94253d98e1a401a959c6b9256549d62f59274a1670f0c859447d87da11f28a6d14d25a9497622b925ca7af169c2b94fc984663f228a1c03722854f5650d8a2108ee28529e9cb71164e2b2a9e8c0a3073604ac0e253cf83061f541ee4c8f8a0a144464753cd814a13940e252d184564f0a916c785245a4b427edc7851fb6190a9e1d3c315454f2e17a8f96a7932dbc9198b8c840704dc1014d119e9634425f7cbef16f54f1e9e18ff6a70b4e1499953c58d321362903c231240d4f0e7ef9322a2ef02548bb53c194ee2df29dfcb75159e0ebc5b153bd9f7a47c29ddc04f0fd53e6675e8f9894f30ccc53c832a868f0ccc1a38330a77315ec2bf8e98a76f38fc24b8e349a2f19943338d16a763340469d84971a611a36333868ca74719943465393809201ca9c8c4d9099e058c26253898d3a4e228ecc7670ebe1d048ec93898d2a3e4a9a4c57f0aee376216cc2d926fd117622e80c8a67b367c995c1791c6d4a6e75e81a28cff19fc9d15143811a450a940c0391a01485e2bf825ea0cb177c0469065016547461ad9232a337099c7f7c69d0b190f861e683e095fb3fbc5b74aeb95d62bf2539d131150516a63af8a730ece4d2453987670ebe16a434c873ea29b1e149094ff18f0a485a7f2c7871fca3fe253dc4fb18dd16a616e82e314f64cf42d483750106090453987670ebe4e1c3a2873f06460c94151939503353fbe56483af16b929ee53987670ebe118c53d824101060dd43a2873f064a324a7f6c4cf1eb53f6612882650055324e0cd81a102c6133a53dc46305c629cc3b385a907e60fc41f7802500524cac0849265192623b42758b71038a29ea649c7670ebe0f043a248dba262236c54a4c4587820ea253dc76709b23d945c68c4509e223b49c88b028b5304242d44a6f94de29ea623c23106be2a8a57ed39315f92c9e1d78b5e964b1e0c8e883e48edf1dc43b78ab3a1a6122a53bd14d15ad29be1af8a6e8b53041c2d482e314e61d9c3af876b164e2dbc5598745075a0f145928a771719311655987891f9e22a44208ae907c92ca67ce8b8c964f041c2d482e314e61d9c3af87450e7e1a7434a933506320c8c26c82a31eca094c9289388955f4b542df921291ff16fc32246cd84ce16322d4ca73155e0b74171924b08c64e1c3b3875f0d9a4e343a284d506320c341918ef1054609ac2d480c911da30646198bf3155223fc6184aaf8ece1d7c9a446cd94e60b74171924b0d06118c9c387670ebe4e343a284d5075a0c6418683231de20a8c2d480c911da2e8454f86cd189a2fe45818aaf026e466a366c783153e0f7c41d88dd0d9a1b2c2df86a518052ace11c823115652c9657592810f060f8a574d29b15092ab6133860e95471e1c1f24a9f86b60d7c54f4aa1a5a23f643204a7982460542539c10914e60b8c16e85e30bee185c3078267270a208c2c1846315420dd453c82a304d62dec5518c4715fe1e141168fdc95472df43c08fdd0c8607fc11688c315ba3ce41664aa185ba0b8c2f1860f270a118c4118a730bee29e430b8aa116f64e4c3c08fdd16f92a865568c47188a08cc9174a7394e60b8c2f1860f14f30f143b3875f0d3a1d0a53bc83f0f123fb2539d3b70212042c9d882e305ba178c2fb87710ece1d7c30b876b0c1e156c2ae855f04ce4e14411869d0b060a8c22b8a73272a066c0d1814d099e13147c188f70e86438c1d68a771fe62c9a53bc78314ee08e47f84a778f062ba4115901319262a8c1f14a738bee185c3b58aeb164a1e0c550937114ee3fbc3c183e507c60d7c53c8a7294ef1e0c5e68643119e21041f283e306be29e453b4aa18bee2c94575861715422ca29dbd3b105c60d5c1bb837516514ed63c4927f9fde3c6a594caeb0bee185c592878307ca20fc41e88a51192190c29f8bcc964b2bac30b876b16524a02574c78315d22c2459288e10b7e49fa5f7cbef15a94ece3af876b26871a6437853138d321bca31fc7870c7e4b667ef8ff6a29b0ebc5b44bef875e2d9a593cbef192e40fc5934abf8f061af43528abf2299487e1b49337243d48761b4933702da4acc989921c95430d7c1ad8aa09f6f3e5c9a18f76965320f44648fb727661e2432192d916514a06575928106ae4ed49b88f8b1fd63fdc64b53b5a2622a527dbc83f107a22944648fb72767325c991c7870c854a061f2878717a529e61d78a8094e729cc53c8a76954720fc452883b11ba1e0c29d93b294f34a0453c4aa1953a2a849408aa29927324c28b8c8095d31e0c5748b0926462c929d9c78316a62e349918bcca7630b8c16e85e30c1e118c9c24aeba72608c41158a7694f72bac1ac8a7aa75f06f427853998ed64e627b1c215043a02a475e4f37846e3cda476cf6321aa23b42228e7e9e6f02b42888f36a3a3474436653ad809e09d2323c5190c8d4eae10785469923146c2828517192128e61d883b514714ea6264819e947708c41138a3aa74f13e457d53a5847214fa9d1c12f091d4e869c084c4a72b05849ca539f82963dea9b7c2f526de0e9a95bc04f256d4e7601d8084a737101c031539988ae425a537ca7106b629ba9cbc12502a10cfe0aa833e9f0317ec7c04c438f021e0c62140dd81ba018a9cac05d26f1) (ReplayFast.packedGroup 6 0x32ac1468091006e464408a91711936092c1eb825b0fe21fe43cc865d04da2cc4150829d116a32fc1ac835b027a4fc453e8b4119a6074c7d784cd16790bb60068cab051a092c1e983d507ae0bb41778ca5023200e48c88b2f12d609b412d87f10f32044c08a8cb92296333a177c00d19560bbc01b9191051a0bb41eb83d3165e09b45ad896b04961d8c1ea876d04b61fc43cc87c906ae0cdc1ac835b19722a045b5914b06261bcc6678b63099611ec5b247c985da0a341eb83d3165e09b4177919104960034655803712d6096c3f8879902b22d6c0998cbf06ea0ddc5408b6b04621e0ca1742ef87a60bb414687690ec6024465c8337197e0c5c661831f19ce335c3a1872916d90bb61e983d51689003614687c919720a5c14a829319ba326c65f859700920cdc13a8801103e003417682ef0226199c652832719cd00360069133196a0a3414b8cdd0b2e1f2465c8293197e0cdc14a8c9b009209d4400881f296a0dfc66183232492339a006c28d052e33742cb87c919720a4c65f8337052a326c02482751006092c1ea8c9f236e4644a5a8965001952d6146829719ba1f2465c8293197e0cdc3b183d50eda044c652832719ce1bc43628b568f931f241498cbe8f930a341e983d522960244188830f199e46446738ca507da045424b80350f920a5464d47c9849601240bc87c8a37b15fc8de8fcca9670f4c7b591331996110c64f54b186b22a4aa57cb4b16e20d6c5d04a33846208d451950498c424122a44c699291152b62ef8602a9572c3463b851318e152a604e8ef6a94f09340468798a777092c9dd54a581363bda241c5830bd2120aa51c09b03da041c80b54a18b0619543064d6f8e7a35baa4fc57b22f2415c8ee5189a312097a78ec1b11e3a2a8aa4ec1b9047e07caa4dc4ff11e9222e06890ac90ff222c43f54998b4610320dec1c10379519601d9464a92f16142ea54958b0e182aa49d4810ae610bc27848e786b6239aa48c1c30e320e9aa47c55f0ae21a7aa46c5850d3d51e61f8858728f106f60de802aa9170de40d054898f160de43794edf86ba3b7aa0bd4170ae5521e10b84f2a90b1c3427954838b461312812c1c32049520638887150ae551fe00a802702a14d9e00893668d6316843588572a8fb0b8c062547b8bca179c27554798bce15caa3bc64d0ee510b62958527012a17842165475851232caa39c2951959518621294610a3951c600d8150a8df0a5464e4fff8bbe3ffaa36c09d007e030aa35c09d0185109e2958527084d147629385250a3911fe29385290cca11faa34c4030b3a519e1458cb2a8cb0274015546380363dd228ec7250a39109629585270bba10928abc52b0a52455a213c08f084d147e0ea851e8903149c2948115090151864228892a8bf0494015545d8f36447aa2dc04b07f951664038093055e06b43cc4f738cda0bc203ec07d1ee510ae2ee842a80eb00bc03a54578ff645e2a2ac4cb00f141f696a907d09514fee06c93faa8a71a4434b9250a8a30f543578772a89f08ac30f878701a23c944668fe50f8a082c0e59050a3df029c8f7544580c25112a26c3c50e8d512e35686f0a893005401180c299fb33f414054479c06382c20a8d0e9b8b341c6e28dcea88b16bc20850a3872e428aa21c67b0cee1dca6e4c4931b915106338866f0ee550fe0a3814f01c93f4e06c8fd287171e241c5543d84861e3c2648546a8771d5436754398b061752a1bc787071550d635586a90ae53cae3c3888f1e563c92a19c3e5040e20ec3e890a4a86308d41ac9085217d50be8428180a85b1e2c34c8fb09f7f1e447df86a90d221bc2879c23521e550ae0b082430d5e3ee41b9819f062643e27d2c23501a61e1c30e8fa4a8531a8c367542786e6403a3d9d1e70f6610a2879d0f301ed50963579288a1cf055c351878307ca20ec3e8888111ba495c87384970d95429611790a4a8471f5455141b18f0a41a2045c08b0361508615086f4a83f1e2c39f541d8efe41a445088a311ba2324364941b8eaa191278dc35f1e35506611e81f0a82f008c21d541583e202ac08c407b8972017c20940798d5a130a000c07b000201e2860c3bf2181504e206938f282316ac3b9540fa4d61752a06c793099a151aa05c25305b550267b582daa80f0f140fb482d850e20b29afc5bf26be23faa02c05b081d500e11a83e2a80341341f1527f8b7e187c93f9100a7ff08d43c3901b07c5203e30f82cd101e23fa9fec61f0c86203c16648ff8efe23fa9fdc62120ba172c16651378a560f44310913705994fae30e877f0b7e191446388cd11024faa9fcc8dd0f814fde87980f4a7eb06dc1df81f2a7e705840cd53f18072097c3e58138a7df0a8414f819aa7db3a4c24a8e84a177094c2b3855f04a242ea9f5c86925994fa62b185d4a7cf16fc36753518ace4d429f2c61d278d4f8e30e813aa02b034c80a497592ea25e401553e18cea0bfa8c1c557230549fe9418644a30f0d648c34aaf8bde10d2478c77f155d20b6144819a90230dbc80e438b847249fa0fdc8111e7220b441b838b03f63fda2e7d21b20ba172e43488168283172c2e78f2e82771e1c47883de800b0504002813aa2e30924024917104b548663c29218a7bf04540898e1aa7bb167c8d653d787de4f5a607caf5181e0ecc61b4b2b87622caa9edc7850ef6312257dc50d09ea2bea8e5c0312395)) (q (ReplayFast.packedGroup 6 0xbfc1ba832ca1ab196c86a54b986ee1bc286ac94d1d161d1c83383ef07e61a649c8494da96a253450f84fd13fd2536a5a850909ea27ea493d4b323220fc41f98957124e142c27a895b23ee2552493d4b32322249c012801707e22534060865b21a9249e493895707de0fc41f98465129e52e44a68e8b1ce239ec1fb841f12a6255426584eb0eca4e42493c957124e52e6284894c924f0fbc014801702a2249c232894f07e20fcc7458e7b23c61344262894d042a107c84a8954924f249c00f8017120e021403894b91a6a125468054b987e634c2a59c467004a005c06194b2a96f0fcca5b94b92976282450384fd08ee3a0aa5dc3f107ee4b9c50c54b987de0fcc7388e6d092a3662a5bc3ef07e627ec4fa89f908ee0fdc73654b583724252a59c3f128bf25f4a17c65b11d950a628a84fd1445509e7498d3528371054738540b8ece117a8c8d3e72816196c8c8540b87e223b44fb51918aba15ac1f8919113ed4f9e0838025002e030a97bc3ef07e2034406992f6a6fb480c38783130e854cc627b89f68e9303a43a4530d8476052c0f9530985ea073a97bca050e9226aa97ac2df05754bb60d9814703e519ee33d8488a59317ec7ed52aba5560cca961c23b218549f693e8dd0a54b08ec986524986da4bba909c5870c1d473e3b984e3199d46de34d86f4a34711448f851918c1e23b28c6c22d09f63e7a58cc4f70a22142458c517f8f16134437b512d8b561ab48aa51298bc617943b95125a7064c2260bc75b0d012cae34d858c95df2cac57783b5182d2cae1d78b2aa13b1dac3af86f6a11b4ee46e885771b9d1a5e34886970ae5059e0b384c0a10b0c9c37a50738d5a1302830c08f0165036e06f80db087107260e48111027d1e9e1bf87a7055d40060b186ad099613027fec0d31fc242740d84faf846e4bda7b9c6b925d93b762d782871de20a02724d2f51489339e228926299c70064008911299bb1144a224cd7888a387a669c0a70be60aea667d443091d332e2ac91c8998f158c2ad85d4998716148e447eb811a1faa65fc6af284d32e62869232996b1a8c9f34cab875e3fe2652c3592785077e0d483b303bd327e1ac9072993702747864c9985260cb25b6c33715852d9602691288a6314c48304b638cf20bfa5a8c665022a44b21c8c39105fd07fe01e945e81e703cc0ff80f8968b1dfc41d883d11ba2324a0d86ce913f08541d348798a76127c43c889e94e708d44f0c0d3211a493a4efc713266125c60ff8ffd118525ae0dc93d903e651b40fa4965856e027c9be495f8d321bd2499c6af0ded24c630f8785242606c2495d3b71b21236e33f90da916b27844ef802a915b24cc498802a90070a2495947dd846242123e4c6f109a91e7608e8f728e0b15ec12e45ff8bce10ea2cdc5cd0ba215ca1edd2c904490f262b3855f0ba90e1e3428e48870b2e8c1d88b5e85ef19fc886832a85e3236c53942ef8af638ea176c03704be449405842eba1a22f4a162c56d0abe182a154c3ad118909be5b88ba106be2a1a136c5610ab217520fdc2552815076e2e9879106e21bda0e8c3d502ca4b0c0e7c6af06a106b617b834c82331e0c0ab8edd2851045e83a81ee81af1e7413940918efa1ddc1b1404d900e1fc47e6400d85da00346558c99051a0f241ea83d7012232e41368b2d168e013464f8119226604cc65a837f070a0b0c661832503da339c56185810cce08ac12e81db0fe21f7440d87d9022e0bc2026c00d195600dc12d919107aa09b45a383d7165a024465c82ed001a32ac1e987f10fea1ff442288bb009a00240d681170226047465280d7196a3dac89782b91996338c2eb94b30afe10a4800842b0bfe486c1d8870103f5035e66783d504da2d1c4b283d7165a024465c82ed001a32ac64c828d07920dfc1c382c505860aa46618317064a32fc673858104ea166c2ce8cc719a612ac5a884a7110e22043f283db115901363f8881b001a32ac01b919107aa09b45a3896507ae2cb40488cb905da0a341258c9907920bc48b88799249215342a887050cd2326c02780d7009a339c663829d054232fc66e81d1196a0dfc0e78cc3064a32920e8c7f1108a0f4c1eb8f6b225e0ae46658ce30ac210a42249272839f1fcc3cf87f710520e1416281cf03a217040bb87871ea1073e3c1918111e64fc40e787e484db024465c82ed001a32ac64c828d07920f5c1748337197e09bc66183170632329408c8ce70072464446587f104da0bac1f5895f199645fc65a837506ee0e141c382c5058624ac4cc82310f064a92175c00d19560a348b8829d193509b6146824b07ae25c4598826d0f3109be17682eb05d2003465583d307ae0dfc65a8f6b225e44cc15c8ccb19c6327c2eb83eb296615fc7e6803720021fc43fd83b104de2cc2048c2ed001a32ac146824b07a60f541eb914b0122333c01b83ed05de3294182830b23460c4c65f8cc30cc615a467382b90b02096c65a87f10fee234c3e48803239e2cc2401c3b106b61a1a3e4c3d5168e0ebc1d88ac30d0e052c8c08a7e85df0f541e9914b199e0fb40068cab012200dc8c8828d022a45c464d82a1053a22d465f82ef22624fc43e681d3231a339a177c3d507a6452c66783ed001a32ac1468091006e464408a917119360bbc14e82a1168e0bb43b1876d0de20c3434c8cc307622d62177c3d507a6452c66783ed001a) (q (ReplayFast.packedGroup 6 0xfc448689071f3a03641d6891928164dba4fdcfdd040a0fcc1f8902506ae27ec4d789ad09f23f3c44e88891f4611dc4d549fb81b2187c1e686af07e60fc481289fb25923e744fa83ad29ee1d9c9b74fdd9342034406c890f137e1194a7b84631396185c2d489bd29e227247ee85fb13994b36357835292fb435423843cd879a25f2859c70f0f1e0f0c859823f036e1d0c18981f293f30fc41f994da93ef0efc4d3c2bb0745155637f86fd0aa90f364c29505134e0f341f88e7a934f27dca5f89a6879b27e41e683f307e25322963c35b21e527e69a989f908ca4b1c2ae80250ad6005c1f88613018623b2963d353297a085c86a80250ad64b1c1e6896ca58f0aec62249f99302107c4c649a7934e14544fc895a93b30fbc1f989d921b626e2929c7650e8527de28484fd143d108e7498d79088239f21e6c98512fa27dc28a84230d0a15bc2ae83cd0d3e3a5a23ec47d29ca26a2913d50110fe526a4fcd4b5285127de1e6899e934f269c28d8517142d269e501851913ed22be9298e58879b52fc1e684232642263429387072a0e269c9988029003e009400b83ef07e6119c50089e50efe537c45785bf110a21a496689f921b652e44de88ad0d4a489c9635331934e112499893209dbf1dfc2df8edea66352cc23649a7aa0e2634383852726420f3421183ef07e627d486a8461134e28044f2861f0efe16fc9988ecaaa0f4c84a82d4b326a71574012856b002e0fc43079352aa0708c455142038f060d7c10154c5896a1aea457c77f07de0fcca6f88af26631a8c35294c513f14c864c694e912e64cc44c284231db648cc1ad9320a66313d4998550188ee4baa4cdc61d0c3e246486a890c88fb187431089b2884715bc2ae856b0aca266a210c23909ea2a8c99190eb01a6493c226853d01ee165421084230aee00bc20a804b0b8a22dc459817908fa1272a7fc0ad25c14b9e1f892e6a9fb20fc3e2888ea9f726ec038890ea9f31574012856b07e2183c77b9264a9ef0fbc1f880de93470f341e889a2928f034c068894f21aa251a9a9cf0d11d949fe3bf927e9a8318849a94a198a52149c50c4a07926a055c50344dd87de0fcc6a084dd1a7d26c606980d113613eae1d98faaa9eb0fbc1f989bf21b6281aa61c3ef07e6530a4d6c3ef07e6268486d89ac93f713e428789faa9e71e4c2a354f18f121df4513481d8cda207206fc0df08bd53be3be90f2a5ef032c97b54ed87ee409aa75c7870c8926c650590d5136153a62b7855d0ad615944c8518d83564632a73d15b2805539630f8a0c91b3107c46c54db93b2409450c54d98e021df439650b7a16e41c210dc21b0ee5513e357834e90030ce414a8800903b04741bf82f3103a3d728aec1b707453bbe08a93f0942727e41fb89f4890f14a4293848691af0f3c1e5836090db092401b808f1ddd207e8ae88d6900353841f883f31d16513c73c8e811b96137450983f31d020fbc7378017003e0ce40428493092a3a446cf81911c6e0c4c70e886d0af63a341488df329b20cdc400881f0f3921b61f98e81003e005c19c808509263a4424a8d9f0626387408e81911c6e0fcc74083f11cf213741f78e6f003e1594336825d0fe21ff440d886d29b21e742438df3066a0fdc14090d513015366027859d04ea0cdc1898e1ca89f3a2c1f883f3289e39e474084dd29b2284e1f883f3142252fc84a94b509d6285c106875b0a8e284aa6cc3f31d020fc473c84dd0052005c24a8d9f02a252d44c6544f81060ce2932ce8f1cf2110c6ba51cb9d1639e42208d74a2c31dec9b044bd80660d9e2bf916086730fbc73783ef29c23d9419c94d91d1d0ce6a6d83cf066a0fbca708f650cbe0a5c6e5824905160a7c93286bd0b6615bc01483e707e20fcc2bf8d330066335473c8e811c6e37cc2ee83370b3a0ce470e82ff204a485c3f887f90fee1ff43f7865d0f5e20a48fd86651d221b4c18984bd1b3e4f540bc91cb022a0d9ca278138a9b3157432f94d8a9b70fbca708f650cbe5394a6d8e8ea9cb53941f794e11eca0a5c6e5828b1a6600cc6f993ad0ffa1fc490b54e587de39ba44fc2f5069e0d343b2889ea9c7196c55654e1804a00a400f801712e9076e35781daa9bf187c30e89a721aa27d2a6ec7650eb61bca989c78b26254eb62ce93aca9b71574a6cc56b0c1d3ece7d98e90a9af0c8c19381f6a9ab3c9c50749078a2613e448354d3930203644b054d189ee4bfaa42c3f107e65212a67c23701e9532e2e986f0a973058ca6544fba97213ec4ad54cd8bf625f2a65c3ef07e6132425f54c9a04a25b2a63c3f107e6274481289eaa98b436c4de54c3921e436c48e54c19236143427a8907920e52d448f44fb944e13ec51154bf87e20fcc8fb54bb8c3a48baa5cd4b90a0e144c50f54b992ae13e44aa4a13a97214642898a12a9732544285895683bf02b40ef54b785ea0caaa06c24328194bd611b80f70f86228c0d851918d5a131c25e50d58c66435287fc3f721fe408286ac3ef07e203a422f494d842a083c0f94927a9664644493894d21aa4bd4a5a814b261a085ca5e94b6a5eb134474550d5a1aa0fbc1f994bb0f221ab42628215041e087c0f994b9062652d4299856f004a15ac32887730e364bd41d154bd87de0fc4313845ea9731e442e994b8a9772534a5d84d91d1552ee2b7855d0d3e0fbc1f990db005208ec0a581f3036e) (ReplayFast.packedGroup 6 0x1f0c3e8883d02fe04cc1c487d9035e19941f18ff70e964a445064665876219945078fe114511996a42898c87130f341f980d3141a3fdc97b83b127621a6450740f988ca20ac4b9823121aa03dc07c80d3015628341c4817f0fa220ec6558ff7128e0eb40fa43898156034c1028973046243540998389128e04dc502438983de0eb41e283890e065352232c973046243543e787bd106e05fc07b80f90266034c0558a0d19563fdc9238946844325cc11883cb21aa0fbc1f989d1137624544f390db0a56034c4f488090441073e15483ef07e6268c23290db0fd2073c4e88915134a27a4404822f01a214a4110c15720dd073e3f483ef07e6119419a8025055215ac15f801f002e05c40428339079a0f9c1f881cf0dc60a2c14b8d0d1a6234b46978d0f1a0e34ec125804f0b3a09d433285e10b021ea20e7c3ef003e005c0b880850fd20f3423286af07e6436c01283570442073c38d8313061a0b9449380c319dd1c6e00f8017010a0ce41e686f10f261342110c3cd08ca1abc1ab821d04421bc43c887608443088410a801f002e05c404289610fd20f3423286af055215ac19c83570ade1b7c34c90950e36514430b865112061f6ca27490384d625cc4488923124a247c48b88c50762244a448c88f206623aa3b0c3cd0f261d8423848138ece1d0a404c1af035227aca5a894a8fd3009400f80170052242c03889748fb70a8c18886f109f71e44172438387063fda232c9730552268c1ac8231137253ec48789a11fba223c210c231079a1ef43e188a321da27248c889c30a52055c3ec81af03522714a5a894885530fc41f9902512e60d6427d89c50552243c21089a108ca27243c494fb20d213de760888e88cb25cc1ac84fb079a46444e182a929f60fcc1f89025138a007c0b88017010a270423b8d30884343544df842105be272a210c90f12060f3435e87870c3a11944e490691142227445188a910f621843e188c9108210844e04465921e0f348c889c329f629cc1fb89ba855325cc1ac84fb07e60fc481289c506fa0aa416e89a108ca0b8c4e5446588ca26fc11883cd09ee27248c889c31376055c1fb8fe110ca22044d684a489ef4b5444e8f3910c23f4c90d902720ba4eb44048f5c88cb1194a7b84631396185c2d489bd1392273427b85fb245913ee3f483cd0d5e0aa44b983cb07e60fc4812835707de4c2417a937102a6085410e944f04ee13ec3ed94f11122117c483881291230f34984821505ea00942b58890902728245059361129d1f6e1e6835705ea513c13b87db079a0bd4a27826b261208743579371124a243448c877d297a248ca6693fc8fb70f341ab86af05ea513c13b826b26e2118c50789a90efa118c2338a0d13ea17ec9fe44fb879a0d5c17a944f12e60aa413b9309042a1abc9b883ef07e6436c1f890250fb613ec483895489f70bd41ab83cd0d5e4dc4984821512e60aa4a27827707de0fcc86d87db102613ec27e84ff140513ee17a8357079a1abc9b89309042a25cc154944f04ee13ec1f783f321b61f6c012856b05760e8c1d583bf0df6256c3be83cd0d5e1e4c17a944f04ee4c2410a8231004a15ac14582bb0de20e8c34183ad2801204e012856b13ee25423edc15307e60fc48128a1904620f2c40981ab0fb622044a98a1d142e27cc23b83f70949254e11881531369204e0148171002e071c0a883f307e240941be83ef144627e450894c70a3204dc1fb8da889f70f3417a944f04ee4c2410a86af26e20fcc1f890251026288c50f890709f625541da8f9c90270f34357937105ea513c13b9309042a054c1f983f1204a0fbc86d8a190462204c5138907136a255a483c0250ad627da409c3cd0d5e4dc4a7893a5079a0bd4a278277261208544548841004a15ac15d83a3075a3faa3f4c3cd06ae241c4fd83f307e240941f790db14320f3435782a912e608c41be835726124dc40a987e913f228744da8953077e266a3f4c0ed07e60fc48128171003e005c1f787e9135e26ac23b8085134a01c41fb8d3e8fd30f3435782f5289e09ac984821502a64dc41f983f1204a00942b58fd310263ce444088370fd2500c1d689a68fd31d2c3be84a7144611dc50b42cd834e08543f492cd102a09ac16649fb86ae0f3401283ef07e24c2417a8215043a513c4c08fcf08bd26d61e581ab2235266e1e682f526120854012856b134d0aa64b9823106b20d5c1e682a921aa266c0698907137d266e4b9835904620aa44cd82dd121d26b623b89c0933725cc1ac823105520d5c1e6890785ea09dca2742a986ae0f347ee86af120e4dc4154490781960f34012856b07de0fc406880d313524c2417a89ac85533f740658357136a0aa4a5e82e3111b243406c891885533f740658357079a00942b583ef07e2241c154890d1246266c98482f5111a26b610a845f11231d9c80642a99fba0fcc1f8902507de0aa423e888d135226bc4d689a513560fdc27f84771d3d22363be83cd040a0fcc1f8902501b22824a7a930905ea0854a278a0504d613fc23b8fa3111a224440a884105920f8c15283ad07450aa61e686af07e60fc481294f708c6185c3b389ff143e2894154936e936b0f3401289b5124a036498482f5141e0854990944e920f3f741ab83cd004a241c4fd89b326120bd406c8215289e2834990d4f71f9f1d9c16c83aa920f0f3435780cb07de))))) (q (q (q (ReplayFast.packedGroup 6 0x22344b7877d04a20a9c1ab83df10760da41ba837712c624a44cb82310ac90a9e4898969133a22344b7877d120207ec12b825104a60954194832b0266052c494948f0462513c1f1896310760d640aa87d11c2636c46f38dfd02fa0ba4153803322e1244e12b825522b922364b7825704aa22341da83a3036e2502487c25704a60dc4a27488d911a25ba486c43f1a69242e41f886920b9241e336913f090924167b989c69207058ca2a48f5875a4c32456c0d321e522361d8896890ff25041d7896890fb034c2b74809846a2a8a0fdc95d12f60b7c0fd48018c3a4b423f4c23527c907ee16e81fb0ada157c3079449004610e447647db8762500a0fdc0e90c6607ea3e7c87f11e91ea635392268ec3141ca6c474b8a223e7238dc4b108251b2e0a58375065102560e180948ccb095c12a83c11f2d178631682da8adf1e0c879456b87ee218443e844f0eaa4a4227bc4f721d9159635281550fa2209446e818106821b2c09990e48abb12ac8024479874e0e8c1f7c5f1247d0f9e36a86df0ee50f3635585b085531df482683de8307345c68d866d1a8d03e6116822b0452297204ac25704aa1c641d540298f0e4852012c5830c15007e69284151cad005e014801f004a005c4ba8095079a060c8c882a90c6e0f9c07c9353142503e607c83ef1c61060e0c194e885530aa40c1856f0aba15ac2b2846313210aa604a89730f0e060c07c856f0aba15ac2b28991055225e4485807108f243cc86a80d112c111e640083cd099a464404a89730f0e03e411a8aa31076406c3e88a07214a24d21f9c07121e50fc6118942324ad0f9e1bb83cc871341b485242c38f0e50c215fc4151c61060e1c48972812b025416f8994812b00942b582bb079a0ddc07c801f07de38c415f8e3b1002005c04a94e1082a34740c99112812b53841e6837701f237fc04a8183003e159414082bf079a0ddc07c83ef1c6237a402780f91b220fcc71a8e3b07de38c420a8d1d022a0fc471983e7052a196c9f38db3211a21b46b3409581f20f341bb83f11c66178404a8183003e15941408de907de38c415f8e3b0b2a0fcc71a880107ce005c4f884151a3a042414a9113233a36cc8008d9105de00e450d8a15022a11e49dd42bf879a174c50a83cd06ee03e41f98e3507de38c440086e31c7e33040c185d313960f3c4f8801f004a15ac2b283f112564edc2498665200213340a58a1b27aa28944ac815b07ee40941168a0d13b614e486a81a9113a26cc14082bf0fb237a41618dfe8ccb0f340148017127a05443328a25232252d49ea46658306272c07c8fca871303e41c542cd8a1248ca0c1c3cd06e225cc332818305c61c6c1e683cb120a08c416f83ef07e6436c48e81570a521d2c4908461111a243448c8621059a246c1c48477212a247a3a5c0f9298248ca38dc0f9046a1c6c9da83cd0d5e174c1f783f321b603e4014801f004a005c1f783f10e961184061865b258222b44f28a1300e2347a3a5c0f9079a24ec4d889ed22fe01c4a7890f28e37007c00b8084830725cc33283ef07e6436c00f8017127a1c6c0c180848e3725cc332893d046203e438d93b514491c6e38d892307de0fcc86d8a1b01f2118c4f88a0d07ee38c20c1ca1b02ae08c407c83ef07e20fcc032818313e21f3c43e8761144a118c50683f7252239043a593d520564094a5a94bf15dd1d8607c90408e37199449e80f913e201c468e4665879a25cc33281db079a0dcc35784dd099a3ee465f828905c60c4c9f98211297a11aa332c3cd06e60fbc1f990db0cca03e41f993d51c6919961e683f107e640944ed847d144a3fcc1d683b1285a28a223ec4cd28550e2607c83f31c690ce6353950085530f342b7855d0ad615944009315099a264207cc389055225cc07c856f0aba15ac2b29315130a26444cf850b1f3a0eb41d883b512da25140db930c85530aa44ca833905c6242a232c65b08e50ce600b80ed004a030c19c83f128be11ca19cc2a901f20f34014801f004a005ca5f8801099a24f449c893708c224d497388ac85530aa419c838981f20f3440084cd12590e0e22f8470867303b431b897d05c90aa631b82a912e61e1c4bc80f9079a15bc2ae856b0aca0fcc48593151322400416e8239131225846a089810b5253da154c0f9079a0aa448284cd067253e448b42a9a97e03e4014801f004a005c23182a9127224d445692e7126d0aa61e68083099a0ce207cc0f907120d5c4b9835905520e0c23389ca87070f344b982310796118c8c882dd05c6286c506847d136614a40ab80d9059a118c5068a15140242549738a20855300a400f8025002e25d407c82dd01f20e24231898101f20e2423182a9079a25cc8c8852b04620f2c4b6896129a626240ab8fe110d6206442087e50706486a1c4c38908ca0ce40b883ef07e6436c26844dd8f22532a232c10901f11086a2584d10de90e264b9835912cd0886188944e839f1e2c9a140f985520d5c0e7897306b21fa44b98231079643541f783f301f2530c11089d929ea436c1c44221a68a270a07cc22112e6435407c891313a60b7c1fb8a7313b503e6110897304620f2c86a80f9137e243c1c4c0d3084203da07cd0d5003e005c0b88085079a09dc16f92cd289e085410782e701f20fbc1f8891907ee34f484a84dd123d03e60ab852912e608c41e590d508ca218443e80f90f82) (ReplayFast.packedGroup 6 0x67a4f2c78d0ba61a640e787650d56260c3a049dd93021bca4edc533137610424ecd2030d3d275e7e68037228116762ce87ee93ab1fcc3cf91b493a719b417949d1806641624e7c9df0ae5273601082bc93970cdc9d649c9866e1e72483c37f120d1246248843c8d1b160434644f9977613e45d944f58a1613d45e549c7938e143453d49c7962213d4586499d8ad2156c3074991878a07ca4c7c00f22cd25ee24786730e121d0a296c3d30a5a1e3c387899692d31a9c8488659095219b48f491fa9213143c91942cb81a60b2a45ac76b0ebe18bc31582a70de519963bd90428cb31a9c97542e98cb251da153c69b0d2615ca013c17916a1007617f8301240900564848095002a0f144a0801512de19944b481a903f60a9c16082e5012a0eb42b8855f0ada159c23089910f123cdc4bd4015933a0a9c04a83ad004e0074011801505d211844c788b51fe627f24c7c96f012a0eb44c7850f1f39271635686f29387335c7ff8fcc938316fca0e49bf8f0a19124c9c5fb27850fce06883f283bf08a428d81de854f07ec4c98637054d23661d68ff290c7218c46c49938ada008c21c9449132650bc4bd49bd8432084ca0a49bb80be496a4dcc0ad1e5126de0e1871921f612341d349b3930a07c20d7d33905ea24b40d749b1a2d210ec2f78744935f08ec7c381ee935b13f497f49ab81ce00aa4d4c36b2101269e1e281b926190b8604d90b505c247d240fc581103e471a4d2c5670b4a168c031802a93472b745718af520922be20fec783059a0d6c35281fc818f026406349a18ed61d7c378499f8a1e4b224cdc22f00e2212e7eb88fe8b93212c9d645c78b9215242e349978b4e50423e7c28b05b51a5e3e78338802f005c34b41ff802e07fa2cdc0170b35265600b9464931b005ca0b498b802e524a4c4c01729011ac600b86b0837b005c0de4117802e045a4c3c0171e75261600b90748283005c0a04983802e3efa4c0c017286925fe00b943e92fb005c8144979802e514a4bac017253525ce00b8f9892db005c9c44967802e47624b0c0171ec5257600b921e92b7005c90e4959802e3f624abc0172715255600b90e292a7005c9a64951802e4dca4a7c01724a1252e00b92589293005c87b4947802e412a4a2c0171e3124f600b8f689277005c8434939802e3e4a49bc0171dcd24d600b8f48834b005c0d2492f802e3cba496c0171d7d24ae00b8ebc8c2b005c30a402b802e00aa2b9c0170ae5249e2df9100924b095c129836b1a05248e11893ce844b14cc112421b8432086a490c23507c91f6e3be87da91b3140c46c491f8c3e53aa48ec0611db9246e3bf8cb4923308e478e49178b0a4f72489c36d261124463c493a4872304ac1c848a7806e229a482c57b248101f60af807c835b08e4519416582ca06b2480c78927b523d61e093ca90ff026c85140e5802e0b040fd80e4906b18849aa482f845a3e7a323c2270c8d1ec620a87b0901b19cc7bf47b38a2e323a3d0c35d217d14be354932688cf174c988435586b21e82166c783250d06be3b28354812b1ecc0d7809508c202be4c7897b12de20347ce4095812a02bc2b6802308724f643d9852f03f625ec4bf898b29a2263c11f84670cb65124166480d8a12260a3d9c2e9015e08f42af856d0c1e25ec08382cc8a5f095c12a80951f2e25a20d7c1af020e25ec2b6855f0a5e18dc30780af035e08f416646cb9c46335c6b1452f93260b8c0d744bf85c6264a166c1f51d6623b20eec55f0ada47ca0d7c1dd121225bc1668527035e08d40fd80d107a2095c12984bf0d9624a44cb878306be0f9441f820b02aa055c4b18f73130d0b364b78909046a0254174878d015e15c412b8027004615b4129898b1f624f6429781b90d0610e447a897b12521b2c4cb89831eea0d7c1668461157e24123b0c2350f7a1f0c79c883d11d61d341f241dd84ae095404a8f9703ba1b2c4ee41dd84ae095404a8f9703ba12fc49741dd84ae095404a8f9703ba1e0c4e741dd8f66095c12a80951f2e24440ee8761136d1ece12b8255012a3e5c1af89ce8ec3095c12a80951f2e094c7b989d7045e273c87389d483bb095c12a80951f2e2444117825106ba273c0ee83e48e0f0d7c1c546cb812a095c128869909c30ddc19544dba5460d742b288a0897f02bc12b82510d9502be4a084bf121212fc3b0825704aa02547cb896f10fe08ac12b8255012a3e5c4b481a912f607ec2af856d05c6183c4c989150f0e3fdc4c5883f0e0e141441a84e1101a40bc05787b3207d12fe12b8255012a3e5c4b48913123225bc48087610356149c0fd822901a20f4425f87d90416245c41b8817105e258ca0183dd1e2e1d3419b88ea897f136c12b825302a612fc4b18f73069a261c0ab836b125112fe0a98571004e05540ad8929130e1324247846126a212fa48cc9130ec202544c5865b1229245e0fd80d107a2095c12987d9106e500c1ee878306ae513c4cb49158f1e414a489c1fb01da0a9a480c901075e25ba480c25704aa02547cb887f139d223630f93c68ec3263c12b8255012a3e5c4b7894110fe1d2c4bd42e983f60a9e16082e483bb159441d409584ae09444b7899d0efa223415389410456402441c88c105d20ca419581330d061d844c5809512d21c0c0d481dd13050ba6804883b04561df41ab825106d20dd41bb8963125215944cb42a7933a)) (q (ReplayFast.packedGroup 6 0x3ece2468fb2a6870e7c09582fea6031c649805331837a33f289bc02123e130fe06c9136986f144c5824bf7984e30dc5fb8c3f20922f7a8c5d18b04c1248e0aa89229e8327d47a04c7d98563fcc6384b1985ea2042589c9c718fa31c42808b12938f2c644e3532794161a7a990c6b50b614c560548985037e0f1a09cd3df02714c4668b83c6a4d7155c2b1869e806349ac4ba40278062009a985c3c7060245fa984d2b309a94bfe495802b13d2067a97bc5f10ee54b9e9738d6a9e3b14cc78e8224a5d73d24a258a08a5cf110c7274bff98a63164581851318a63e7460c4397872e2ffc1e9899717fe0e544ed52d18b421aea5ffc2b9056e15849b14ab58f1a1d0254ecbff156a2a741ad8aa6a2e7282c33c8330984b19f41954c058d5a05ba5ffcc2506b20d7c5ff4ab984a20dd41328952953f2ae46028a9f155130166029172a5930dd419752c3a6ee0f1a94ac0a325294aa624c8d34a53717d42b952998426087c0cd51e9a3d20f1a948c0a305794a3e2c191c6a50f160c307526b807e0682367c77f0d9d1c4e2c2873314210eae1d5871320e9496e04e845ea4b305344a940c7807e031a928c2f5078d491e3569312a4631dac3af86f2a45b1ae44aa50c38e261c5c2cd49ed87a61dcc4f690c2a44f1c4c1d5521f813a48761a791918eca4642817d02f12c948562f38960a4072fa493b51e986020eaa8f2c5e70151476628993a6a39f44a439f51c7943a18327e0cfc10de21abc14049878176261a1cbc5f1072d46462fa86b2a2ff1c6494c504d83d641320ddc309075606fc0dd8958a2e306ec11281270755287e0f28a0f143e003c0614397872e0ae28b3ca0d1ee945061e280c4a27f14cc209513981f6283c0e251298e1a2abc47651258cde23b2473c6a511cd446e1b682a70de1444e2d483c6a203158c7ba50f789421ec2872c6af06da073a871c78b140935c66b88d79082a33d286ac3751ff5434e2f290c38e2615ca298c5310d6a15ca85cc4d92896134284ac4151cda39dc2498e70a10f010493d5083846628ba840c4d50a8612d411250758e2e15ca837c5610dc130e65068c0b93f23dd2602cc0506ba2fca55dcc3915760d64605506d9b2238e424c8e3ea0c3265c20846b79b46340420a8d988d671adc3598572a0b70b040fd83d705620e544958224a0a70af42b482fea09b33ac061816f141d412e2f787729f933f2495046e18ad21aea36bc6d70dc21dca821c4991d2941062f48572a06712d43b95031872a028c91a502f872a0892815c4b502dd40a639a873b0ee51bae36d86eb0ee5406e2588772a01b50e44f585e51ee53ffe0a087449ff7084410e8cab03353da604a892f1ed13fae316893d250a0af27f0c5a9267512ee02f84ba9ccf287430685a91ee5398e7148e630d8a399a7eec6c51cb53f0e2288f3c827f3f0c09f4fd9836e11e27ebce991f9f4a3c69c46138c261c242b94fcb93021bc27dfc187031e089200fc01f1c993e8e2d8892e9f3f362c0bc8dfe9f333da43b281ce88f3026c23c82b69f2702948f84f7f8d5e1bc27bec58924613dce79b860c9ed31a647b1c78b0e81273e04a8267139d3d7e10b821103e53d263b2875b0de1299e5328a610d0a299a7a0c16f04493cee80284ab1ca13cde4c089349e5f1cdc5054f1d8966103a4a5c8b112952fa60c4819704492a665ed8a9906be2fa278cca0f01853c5e2e987911ec2076c78ac9f305013bce90086f50b0e2602775c98504493b9e091802a81f7040c07d82249dc7085c10e81309dbb1e2c769c92f0e7d29fe53f8a7d150a2a248248a8c9d9b290c51f835b14a53afe954832e9d7b06f42774e9f8b5224d2720c0a90055384e4c484ea9a3f347c8a544f18ed213c26fec0371de600dc8304de78bba46f242ac5dd10a936c605280a1140536a61d88ac4887b13a42f7843c89cf139c10d4d9d8e56152a6a3c3a1057934fe5e18b93175e2d0c8248b589a7b023c4eb4d1f9ff63d0268dc1bf0055345e0df81bb005512ee25d9082961b00fc0c2818d141e2c3406081e113e933f6052843a980b0d641af8c048f5b1eb49b64cef842240c2667c3d502c2089265ad2050cfd32ae0a2814d01c9323e2b5913896c710bc38a948708bd2c3600a8a0f007e251c0604af98f1e151a57ac24302c64ea2577c93d15bb039416d4abf859e334a559c05d00b2089203bc04b082a05e4018807694f74acc2464a7383c20892519c6ad09961bca514cda11b3a124c6d34a2781460892512cb8f1706288e2fd8b9292ab0da44aa466f887210dc2f784ee8c9f1a7c510866f0ce2193a510d3e90d3d26ee2bf825c8a6714cc4dd49978a66265a174c53305d10f9e29983e6943f14cc8924a1d8a6644a250dc533239d28662998cce942f14cc96143db8a660f6a302c5330c090666299819892cb14cc4b24a158a662d8a0e8c53303a1284e2998ab2942314cca074a0f8a664e0a506c5332885282e2999440941314cca094a078a6633f2502c53328a1280e2998eea8f5b14cc3d64a018a6649aa327c5330c9d1be629986f893ff14cc8f246798a6619e24fec533217127ee29990c2928b14cc4a249f98a66434a49dc533127527de299905a93eb14cc7af41f98a6607e24f9c5331ef924d6299893493e314cc77149ed8a663c524f5c5331da527a62998ecc8ee714cc3b947778eee4c2a4f3c23b24c2) (q (ReplayFast.packedGroup 6 0x448e355929a9fb3448c7ec935aa43f309457182e3002a260c151826501864d4404e88aea43b210c0fb82e3287e44ce061809d2a11210ea3e950510853ece2f58f2282d71344073c16b01cd30962e98ae2982b30948d043678bbe0d9a5d8c09724b506be00a81af243d039e073939a95ff44cc97b924c95c7196c26c8bb094df29bc5718a7106ba2bfa5d8d519052e548c5d8951b1eca0bc4a6d845118292ec6a8d951905c6005414b952305be0bc495981af04ce135c7b294db0ca2114490e9521061e3ecc5458bb11772481c5ba552395d2546aa90c58b062248720d7c041002a026c9ad81af2245547e521838b149d547671d82bf1a39546e26c8e36aa33197c1514ff592423fd4828492d869e0d34359821d0bce24b2a8bc21d125954565218a5306be28b2a89c0a1044954467f9950caa1f0eb49bb41bb83760f1aa86cac7015a290aa85cd6b1cb2111472a529f80824a7c9ad92c2a52f4a5c5455509aa1238f2a07d40f0665059e17f914b02cd542671c843f1c65541e50780c0aa0b38f471c84451acd54065068488a3430cac8d08332a9f701c427b54f981d627a2a7bc01b299553d63938bbaa9e35114a6d531d84aa4c7294dc7650d524a6aa75c5df23793e6e1088f9aa9d31e2c8c154e78b4644fa15ac2b505b553963b98a010c695026319874901d25022a70c0d11ee1139e2738224a9bf28042b954dba566103493185ab06a553668fa933305b5534e31994d2a9ab0d3c25d834ca9a703a416d54d1a0aa15caa66c773132e1aeaa65c019038a2acaa38c00f28e15326359834ea63b0a9c53dc5ed0be227c208fca7b229503ee98e93670242047c07d9016a98f085c16d54c3824e0bfa347d36705791a26083927a8a9b1a3c2a68688a98349543b954bf85a64dfaa5ec61f24313ae63e18eb8a97324bc3b954b58d5a480264bc61f245d30f655183e51886325a60ad26524452bb662c8c19076a2c0a181cc1515da0c0c61e5485a90a104aa59c4951ca1305660a8aeca95724f416d4b1ba4963e8a3d9c7b31635526e0de940aa9272f449da8b7aa91f049c49b548b97762dd41da8acea90f521c6bb81d71aa9521e0ec81d31b4152167ac8996a90307ac0f28224a8ef430417f519187aa049c84f4bd98ed64642093c12717b13ea6a2886109bbf1cac6ef4e898eda1d8c37b4a299f5228a424c8e8892671e4c49954658eda1d8c378545f8b0e2874398860c943317ac21a44e789ce2862a29c5eb0875426e3c586f0a097514c6d14eb59162282a2f5c5eb209539060ea909a9bdf24d481480949b573ad46b34b1d9bde37d42208d5e8e5f1d4c3974af7a7162dba573c78b0e852b7e4c28e4094eb2b9c57b8a75163a329456f4d839b06074c6d551af873646bc17f5459854e48c2928c33324a20cba585c50d0a162c2a9e5c037007235528bed3cb15052c7e58f917ca8ab11a422f91ef292245f2911cba1150e2dc43838b9c9e0f1c9c7834b1fa922488a19dc08d06752bb65768b1f07622bdaa29ce9b09323a4aa28c5870e6e28743074b15962a32141da8c30a89316a48144dc79b8e37342208d5893cb0ddc4f24027892e009a9acc62126b126d611589b4994b08c46524117812a045a873c23121cd3f861718fe0929719244a553438afe52b23e7c6330f9d249e3bf892682330d7c08c495b8d72256a5b1c62b16c533ce3c08cf28cfb19f49a154438c12181c17180150ae527ce13589f2a88308a4a7340d78496035a436c3eb10d926d629389b496a3125c5a84ca58c3e3292126c24d28b14df61e0937ca433144490c4967812a259aa1fcb9d07162dc2a1ad3db16fd50be5e18b76a8573a2c74884991b3d4a6e171801525350e46197839106652bce61a851315e53a2624a8e8898270d341a982570d6525f699b897c981f4cc41124bd9825608924d1c7910de108b66078bf713460ecc3bd822d17b235046094ea9828a067a750ca0d1c2535267548dd71d424ad46a4529b92724a6a69ec4431a7943261198aa89f533a5c7d48a28a09314d4864942a962f142458b4bf397e62f746168c19209230a2a16c6150956018a50cc9f9143150aea558b178a16143458b4b018a1e1444580542997222dbc1ad8b48843f087c262541d95222f3c1af8b7aa82f500475b45318a621dca540ca81150550563c68744a8274bf45bd5411971a0e2c5b7540f865e0f0417f540b814a10daa00c0bb017a00aa9fed2c517694fa647693e795962dc41da8ba2a7cb4e945414843973a2dc45d188431595261e0b58986a7bb0bd47db53db95b20ed45eb4ced875e33b29eac14b29154f3e1c58bcea7970e2c54853bb8ece1d129dbc50f150d260e4c18f9895032a5c1d88a80a5fb4bf45e853b587622d9a5e1cad1076a2f0a9d6c147029e00aa9d4c7830efa2f5a9d3c3b116b94e9654b83b514d94e2e5c983b515914e260a6814500554e0e04689d6a2c303648b05377973a3fcc5b85311930a4c428a2d14504bd4dce5b793639fe62e324c1c9830d56073a9b0c6230c4a0a9c4d05355a1f612348bf49f3851a27ca5decb3d16a62ef48248ba8a60b2ddc9828b46a6a7265c89f47a997262d745c58b4917121ea45c3535197462dc45ce8fc7172d4c16598904916e54b1698292c4978b13fc5e2534d9a4a389c0bc8d94a68b06f427644f1843213c2496c215015224b21edc98507b5) (ReplayFast.packedGroup 6 0x7c25e1c2e3035e210c51c9519146613340e583ad156a359c9a89376946742140d041cb956a28e471381af1086546416f8791197e0b8c5e1832714662b8c0a581ca978728e455a8e27035e210c16f8cbf05c606844d784cb1f32072ea098e3d1ace0e2c5bb8b31158e2d1c5218b8107a2034428981cb02b61c8c7724ab5956a28e4a8c8843035e0b8c19394650dea063c0c3939f1fe92ad651c95190082210c3c881af05c600547c3947d04763dec495927b013a2f0a51cc5d31087196c42181af029628e40d788431ef608ec7c38f8502ba4a646778ec727e6197c15183230cc219448b38a29226528e60d782e3002a210c7bd823b1f0e07c47c2951900820c8c836892b013a54245cb48438cb6210c32f81af1e12090c55a8a3927e52ad678484610cbe210c6588ab50f1a51f4a5793e5239d3c2632f88431f46133c171846b0c4e197c4218fa3196200543c681af1e124c84151919b0646546a784c4b1080a0a8c8cd8f0929713e8e0d781a1147328e41514cb190861e3432f81af05c60054151865120ce1d1c3a28a390b161da40d08f8719de24bc2d88cb10486118478e4cb188d610142674ab58cbe210c55a947d035e547465882a3147254aca874f0986424a62658c8430ca251f4a8290671c4e1be49e94ab58cb6197c15181af1962340c1848ab49963197c171801510862ad495f878d28fa535c151919b064623b48e78f9124963c242288fa2956b196c32f8843035e5444681900f0eca32c455a5511a8524afa9a8d5112a6d4afea3e82e31c92359a51cc3272a51210e32d947d0cbe06bc421952f14723aec12184612a5a4afc9a888ecaa5b2e8c56594af16e20ed468193f329e20c2c00f5351a3aa4d447eb52bf9ae247544764a39aa5e210ca3e865f035e0b8ca9695352a6e54347f9891114724afc45480ad1a06210456d87db05ea2b12a9bca4f015a2b52a9acd7108d654ce22888ecaa63334c476552f85c60b7c7248af7166629145b793a9203154b65d18acb173a4f6e7c78b70a59f085410b8f8702420294031804300554afe9ed835b259d28e61d68ecd1486295444f8a38908751f432f81af05c60a8ca828d6710863aec1218e4908c2547471e840d24c649ac0cd8321257e389a95ece3d257a14e2a95cebb04861184931819aaa530c843a34ec19d823ebaa93c45913b554965bd8bcf06b62d4aa91c24327e554864978740aa3724bc78454db8a6608944ed80e30055535e5fc8c1906b6315aa68c2cd15854e963c68ffea73724ac03152b1878e0c2c8bf5133969e2ee41ad8b74a247052c4d7409f813e289a812cffb05b527de4fb94d0a02f061c7faca0f202d3a268bf8cd3204906be32d81ae9c9339245c14e478d5a4ac253fd35b158d009e3628579004d10865b88a8715962e8c5cb936517410afe25894cc835f06bc15f865f08421e54171912322660a8c16f8e89098e118498b8e4711da47547eb8d71236229fc2228ff4a62f513c35783110de1391e210865f2266448c15f8e89098e118416f8bf31c8e2a1a744ce8908c24e6a899d123035e0afc32f84210f2a0a8c23086512266131c5c188ed23aa0f3497b86af140a1bc42c5889aa2670afc89181db25ed448e0d782bf0cbe1084891846122664c5c17894f126b33f5c6b89351888a509a8eac40d081e15848ea5317a6122a7a899c2f129e23d92891cae9057d06be32f84210f2a0b8c1518041210e0314061823f013202745e184210cbe0b8c15180410186031411f82bf05be194417883d5141e099c0d78309061e25327fac0711a692f0e13391230de20c9c19181f2953b13549598a9c857f196c15f43f396de2d741d88b92857f0afc32f84210f2a0b8c00a83f32a3a38dc23094db098e103c206800f0032155c2b080c31f96541415182df06462fcc7cc94d71c4e4e9459a8b9517864d6452343f39706541432f82e30546010489942bf8cbe108417182a305be3fd471b84610a860afca828ba116e22a1c59a8a470f060fca15fc2e30082030c04c80971c6e003471d8d1d1e3a0afa7facff52a0a2e0a7fac65f05be0a8c17180ab0082030c04e950905c630645f08a5f18ae1e0c7fa4fff85c600547ff530796e230ee1af8ba0981b30341ac8c3a943712b450d4c258e660f9a571cf49156910866128ae30f221084a2786af209b32c43784421801a196c210951b15c630947a4941f0842413416f82e3075a46c49a8931726ee3fcc5c0930716dd413632d8c2515c61e44210951b28960b8c1518265209a543ea82950ea09b031406180192099546e61293e586460a8a983ca8316622dec7b8c22f00e203447b89306a6532e049948a96a6b729b41ac8ac2a36346c451652fd950e392e5b88e4786b22d2a29ccb8107162f42210cc2515c61e4429c84208e534af472587291c8d487698b8a908a73196c29c4fd98a162dec1d892fd22ba2d9a658c311054514e66128ae305c600544c182df05460994193921d1fb24d6c9f291b1262e08bc962853911461f0c97b807101ee03446588b30a7cb07dc9f2534b9e4e4d2c07b539b8f2248047b08f650d5a28229add34d26a32a4490fcff315053f666128ae305c600544c182df054609941888327243a02ac90f8fd9018a457454091b1045e4c5c962853911461f0c07a80f301a201c4599531796f60d645a951b1a362290a97bd3171509)))) (q (q (ReplayFast.packedGroup 6 0x1dec29f4c41a3b23102445c22f1115243669c890d1a5d546e69c8d2f088633d2a8cd1a50d765142a89c5651075420e11b9082aa234b1428a8bd08cdf19bc276550f81a2036452454f9812e03aa15fc5e5057e2872a6bca0d299929c69e99376945728ac53854c7892a38d2646c5250a5214ac64654bb93e60a02a5cc155068950b63b09050a7bb1dcc2d88988934726044d14e779cee3a4a655c211043a32ac0cf4ee385b63b8c56e4ef38caa3bca757d36729f2054256fc1f71d5e051c56f537fa34e525436f86d5143946be6948d311d26527c738511b921e446a7f5c2551fd51eb63d6898ea21f028c8d74f4d8b023d324f2c09513c9439e1af90e69c8f18bc88742b58f26391a070c0e105691f3e07487ce887b029421e4ee784ae3b9a820c255208127be00a82e313dd12fe25f801492d3056c4b4531580324c52733c2e31ccd420684091e2991f1874647456586ba159289cc00f285904160829138938715fc4e152eba8ca4baa389c7390e2544a639a9128a2371abc88d4feb9fd64dfa327c5850c9d26c604e89b0a6030f049ee514183864c02491c3591245260e04a89828c370b8c8a046198c32186c3f7547d8a262ed29f2cc9729762cda9e6c2f70989354e6b281d903ae354a17dc2fd05f54ef6598838b16794ebe4c281f4a7470b949cdc27b05b54d86945821d21794d4613b8adca6430a1c967d4d305c9363ea5f87729acb363c71581d51ac924665638ad515ae246451b4fdd9fba395a961c0ad14954afe3a482e4a55f0bc471b4fb78bd23edc827529f968e0e2c5a947e98fd2292a94ec9cd0ee51fa65d28b75176e4efc3f4529b85ca0a1c577528384ee0b927d8c78f1f61303e60795130bfd47ae13b92b2996b1d7465a4c45988a0bfa698cd311a6936160b08d7f8d6625726adc34f069a1d749d54cf99afe36146ad949f19f1453e14592b29d43531c82a44f18ac613c47504e6f8486049a63fc50118fd386e0f481e313e91e5e2a087969b9f12646ca4d4580264aba2bccd451ba615e46e744e7895e12b42734de39c0647ec6f14c5d9cde47ec6f94b2180ae4972583c23f03dd2c1633387aba29e0972346c58104ba1fdc46993a30d1a386a200c463253901d60258ead00ea152420087aa84271e3c57c870d04262802508c7310e6e2842581d39b0055136e11984da87b7053c1ed4b018efe190a282c505160631342808c508a0b2c0462e850516092c0627e8517160d271e1ba91ea8f67271c59087b295e72c04579525b9ce24ad469a51f189561232727c0a123e1385e2df86410d9f4a0c3674deb81a201c4a77433b805e37ac7008e171c9e3944024833a9fbf3f7c3b949ab81c626aa409c75f1025494e0938a14a4171d74929519b8d4a47328a5c46d271a11a289bd3bd2415443e2029320a10b12247ba913725b53f7e4f986349fa3482c8f8904726cd3e9e2c0914f04bd0aa61d882a89f47038c0544f8d925e1d0a33dc70d0cf53c26a438e549b932d14a814d458b0215ec74d4d438efa50c2694cdc91b9934666e391c304be15ec21142ed9ae237146589447011a16041764d13941a3de240ecd451a3234a4689881d1a85382670f8e091d06207473d4bff97fe3a2a6e4cdc91ba539de74284931d352c8e28a851709fa2c8a698cd31092634ea5ffcbff1d212c4e73b8aa28f67271c3d98b129dcb3ec44bd4b21962613f428b8b2095df534c23742fb85f62bba763c12d2799222e1e8888a9d0302b40794e779fbe190267ec8b122e532d63b2876b0eda14c2607c5e719f92ffe2498e8096a332d48a54b198bce11546074aed95da2ffa571c2f516321d941d24a39975e2dcc1d88b60946717bc7964843818a053c0f38f188f5334e42228cf484d33a6c7d38da2835f196c0d741cb864e0a8a0d7c1af108628e451984cd09960b8c00a8791197e54640e594650de21aac1348321031e061c0a58ff515c61ea416f826712ca4a6c45b8b511cda4b3c7eb8cb11f7e1c9c22a8d3e9cdb519422892ea96a3210c0d78a39146613345e148b795ee4dca3d4c8431472072ca8c826906422b8c17181af1466063c0c3814b28ca3fd41878f49099a0e9416f953127ce2f0a134ca3910861e440e586f104d21ea445b8f91078d22dea8c87a906120eb40d78cef1f0e210c51c879103961bc43548f4928ca0b8c00a93611466133426586bd02e2071c11d8c0b26a639dc9b98d711fae1adc65880350afa2d4445b80050cba23548878e1a916f4ec47d388b71cd939de02080c324b611aa3d4c269035e3e1c4218a390f22072c37886ab1e925194171801526c228cc2658cbf15c60cb42468a15003605742098f7b09de28a43d48303003d09a616f9519035e3e1c4218a3903963d2413483c1077e4b0c171929f0f22519400a93611466132c6698b6d22ce4ebca804cb19a7639dc20a8e9a84d306bc6778f87108628e43c881cb0de21aac3548f492a320b8c00a8a3309960cb41d4848d05f6421c5b685f31f1a029c4db8269125600ac7e8806296db28a44768b968397546451c8843035e28cc26681cb197e1a64193832306222544a3e8bc328264124a438df516da387a5e1d50b26ed08b611683b1076a2b1255ac0a31a8d27362f8839d139a2852519ca330545072e32d81ca89e7262427941cb908606bc51c9519146613340e58321035e2ad47c38bc30476) (ReplayFast.packedGroup 6 0xc4c0c38145029a0c9c7788c4108d20f6413685d50d62168c4d2939108be10c488643d9854645b400f8fd71b8a511c6b88b6513850bde6e291c31c8506ee12080ed075a06ec1e3832506460c341e9819b1f0e324c8bf81631c221af437187b326ee22dc67c8dc524b639120ddc3250d32324a0c1c70d25b502be1ad8b7281530dd417181bb015202bc0c182970516160c2e686d90dd232fc0a282f7012a0cac733821918890bde2c182e305ee0f1c1e991c685ef0034a244183815e02a40dd837503060c847a482f687532ed47f98b7487272ef458441838376061c07e824106ea02bca3282251e92132c054818305ef2b9c83f4183829a15e415190050d7a0b740b882e301da0eb418582f7008e4dcc6e28cb1238601cc4ce86111ef21c740c18fa685ef094c7e0878b262102be05482e3015e08168d29438815f090405484cf05c60dd485d85f70376061c16e80fd015e162414183211fc24acc620820501ba007ca8e8cb1157244cca92800d05c6089447b81bf014a3e2c9e0845f0d8a4f9455083d915f508160a28321061e133c0c3800d096212ac2c4822505ee16247cb8205157202941168f8b277e4f0419dc5bf1ced0bde3cb91c6845b39546b58d251ca2396c249833a840b006420591a3038a24bc27540af848202a426782e306ea42ec0dd818705ba03f4151826b051a08940d3814d040a0cac11680af05c62d445fb84c4845b0a8c12084cf05c642ec0b8916d0aba3374030833505ea48b46eb8a710f663a4c6d58d190fee20a450b8364840b04cc1d6830b1de224741d4951d188102be13e90db037a0bda054c1bb030e03f41ba82410152132c102828b0ba2173405780951ed208b41c980dd24b200342bac241044a06fc05283a591da4f4a1c9d49908a24fa2116c09504820e4c06e9259001a090411280a504590e4ea4c8451045b3aac9bb40af829a1ba436c84cb030e09041d6822d01ba02bc2ba82251d3e4c42116c3ad293211444769376840b02a426581bb030e0b7407e837504823d24a328225040a0a0c1878321197e0e947cc88b71786504c9df822d14e22c5c4768d351d2611447639094845b504c1168d3e840b132c35e80ed054640141028f99065622dc24682ed1ae232c47eb801f03b21c9c8d78bba840b03b435e813305c60eb41859373211a0bb46e28d7119623f5c8328cd7160a1c742fd8721256243848c68bc6815306ec0c380fd06ea090417190bb099e0e4c14b828b198e4acc0a680a92356468411281bf12a620bc06e40a9899e4acc0c38133048203b41d680a901ba49641028fbf0ec615d61e987690e7e0f1a102c087034e02941d48d671c7a36cc96089d681530eb40a682e3198e09b42d984cf026609040b880ed07ea168c2b98575136a3efc8eb80a912a6101c654952507523fcc1028b7d1e662dca654c28d19524e4c68e49b5875a04cc0d383a92a0a4dda417c40708d10e4e26783750376061c16e80fd136a0e4c141882e988350a4a084bbd9fe62bc2417c4cf2566061c1c9830f02662ef441781a7183700347df4bbd8e8e50d4a0992bd22662d4c7ec850d15b52d4e7498a178d8a3a5a417ce27075344cca928ff307522dfa1c9c14d028a0b8c85d824106560a8c135828d044a0e4c17a922d014a23b45384393834e09ac146813305c603b48b68b510cfa13143ae876b0e822854902839315ee504c50b91331a6242545f8439387263fcc4808c41105e2b1a4dac13301fa090417183ad06420c2c1518ef104d60a3411281a707263fcc5bf8b7507533e84563439396a62dec5e781fd171a0cb65e685bf179d06ee16e80fd06ea090417193f303363e1c94c8c9302be06ec60d832d052e160c36c86e9238e5124199432d9342458415183cd04a2162455c91e51ee506ee1ba824119263e1c9f981bb065a0ccc5a882971e923e641d48a2906062f0a0ddc3750482324c0cd816302a64a649f982dd075a06ec14b85d10b9a1b649648257091a3a7c1e382fd0726181487d894f136906ee120819b02be324c7a48bbd283e06ea5dec24119260eb40cd816302be0b8c15192c91f8212343c5937714522edc5678bbb1e062ed24dac9b51a7e2ef486e8f9d260945867e094e9140d414e05181270736414a34bcb5d170e2d245c486971715415665a84c48acf057c67384130ace25827bbcafd1eee2bda631ca070545316e10a9054983f160c90a4c1b85c646949534bf7a41618425f8cd711c8a41925f2d2c1287d2f6e1c58ac6936b26d47f98bf117ee306c5ed8c1f15e20f3c8b049b59842316c5f28b0918c626d463352e7a54e117a832cdc5288e35c49c18fd69d7b401416d94d3271d3aae9738e589d4b35e4722ce99088a3a4a721cfd71ae24194a234e258e4e3f5a031c0632621124609684908eb71d943ad945e8923029427284909c23539c691d0050545285ea968a16936b03644da4a179c8a348c20a8e428367285c18081f303660dac17f4dd791ee1da475e49079c2239847128eab1bae3a942ef89068e2b43ec7b582bd0e2a13aa5a2c5bf168954be30891a51f1954b61c58c40a42b183c8fa9214988b18444ce91f5188954ae5bf8ad917421d2c5e7508397322e845c18b9f27d62e52734c225024e443a555c61121c2504c73441ad835a420a52ec1ad155608bc52e5529836a3acc8379452955706b48418aaaa3b3)) (q (ReplayFast.packedGroup 6 0xdd4000824105ba068c0b08f5b00fa0ae41518a070b5a0e8c3c986f687473d94a148e36857306847ad830f06420c9c7b286f51eee398c5c8407d86ea0ae400081a1029a0904151825312ea01f416e81a302c24de47cd82e301da11a422f84310f66352215cc3750002090416e81a1029a068c79a8f5b1f3601f417182511572099c1878321064e11a490a83a30ad2277c15c896108621ecc509882e874711a4605894f28aa117c1d184310f6620be5ff874706063982410cd33272637ca400d51127f91e5e5648b8f16de20045c247638f1e4e3234fc9970825175e04a858d2a4116ee93e92392a3513a6229821b814a13a410d40dd81ba3f5a215c08f0855162e246832e8003020c000457591b63bc2058cb170161000608380008a6f34ac73592b51cbd10d6398873729990e8610d83a115fd100669880731a510e965c38b4916de2e4456488e71725060e151825300c200aa058cbd10a322b52054d3191046253a000c37504820b8c07e80010152060c75d8463099a1504300826d198e0e9416e928727e63e1c94c88ed05724b4460580b11452161499a929d13b1060e054800101fa09041718183074a132c16e8cd308021dc41e982b7003244548664401830e3efc4b280a3074252fc30243a585c609b416e82b905760f4c0518fbe830702a4000825501fa0dd412082e303363e1c94c8c9302c6539c371829708d201144b980a70e92117c955935c8153000407e837504820b8c0548ebb08c6150430083a5225e0bb48fa8611133a161c0c1840113d23efc0519031038a0e843a14401a7e6066c0ae940e874b000405484630c0213341ba8ebb11da0b8c84140b1989a31ac6398c6d27d631d2054c00101fa0dd412082e305ba334c054828305da02c42658cbf08d20e941938f872532203427683230f663e644768aab172e240429b8f0911422b945878b1111020ce21d2c4cb19a651944d08f4908be0e940c38fbf12ca40bc73481c306fa3d8c8fe8a130f66175c4768bc315da2e5c58a8e770b6e16ec70f88211d050e962658cd303364a9c2b18c0b16d90d865148b9685db16248fa40b181520a0c00082dd01fa0dd412082e319a611a464984cf0086039c05883d306420e945e142c598463fcc632415398ce3fcc61340b1830e09544f48fbf1a362592054c00105ba334c07e837504820b8c151916b0152132c802846908be4e5451394be81530dd407e800105ba0a8c171824122d6324c26781871f7e2594817839b037e2474a5f9454800303f41ba82e301523aec23184cd0a8200041368cc7052e4a1c058948d210623b421a8439004246cc7de40b1899a118c75d824105c61e5c84188ed086a10e49aa81c1078e333c8d04001815200042a084cd08c60dd475d80fd048205c417180ed05ba42ec17685f70b0e469c4ce91a5058a054c30783131ef21004a3c8327028a175ca3d8ed1054609ac14695191f7e0cd40e280872106371c6d58d1923861fc43fc87f7100e1ee4414836101622e3c5648b8515fa1d8a058cd71288e007c05883af055d0bb617184cd2176118c75d824105da0c9c2c5819b1f0e4a6475a880d0d3e3b64132832312c2419c50c42ed85c613342318ebb04820a8c135828d1d6a0bb4935869f0ab20d2c7df908311da0f660528438869709ac14693f31f0e281a176cebb04d64014266846305c603b438e82ed21060bde5c28b3311da10749fd42ed9fae35c46e282f701bb0f6472240018152150426683751d76090417182dd2176037430891a50802054c000858906423e32000c2e30c22118c4ce8ebb04820b740a98f79226e1c748d2817101da0a8c2bc826b051a420c6e38dab2386097c3fc87af000232c41768a1d0aea3f7c00f870f1f164efc3628e7685db1aec1a5833505d900065c380011a610bb66e391c30af2097c3fb88291b5632c4176868d06ca145c5a9457584d60a3450e857482a746944ce93f31f0e4a6435d8a07143a2ab415140dd85c602a4266837521760b742a084631d7603f41208153030e20bc1418043116e037484188ed2936306a45bc4cd08c63aec17191d511da420a417c2e301da0a8c802879709d62e3c5648b6f16662bdc512903e8f2f0b8c39f87472252420a0a9cebb27e6066c94c815d24c6054c5148b87226654723b1c61d20250bde84682f689d313a421d472196e62b341d78b608aeb1cec39a902905ae3f7a275d0651fae35c46e28bf107b3111492d43aba56632fc2674153981622c48b340a981520b7407e837504820b8c0a98587058a0eac1938fe1028a0c4c83f80950d321a5439b87311f2e133c77883d9040a0a8a1ecc26b13e60a34a3c828109ce13aca6543ab85c6161c120929919261b7c36a8699238d0b162c3873d064a0f1c8c182c51f0e06ee18683aa82a702a416e80fd06ea0b8c0dd809507b2054c0c38327062611a439084cb0dbe1b5434986e30d36253c1518bc304d64014146845f1f7e15d41f384e928a51c86267926b1de2525c62082a3178645b47eb951d1ae2511c6e294af16ca335a0a9c375015206ec1ec809504820b8c9f9819b1926054c0af81630daa1a4c371869b08d2253c5e194132092240429b8f0911422094390828304ca2ae42b38961086210cc2d8898c8e430ca4151942f15860b9c13586a706890f6604a82dd01fa0904171871d0d3216a434e8c93099e) (q (ReplayFast.packedGroup 6 0x18448d2945126661c6c22f4657818a1a3432b90ee8a63192c30385308987130c18a85870cb647d494d44c3862a161c18f831d060e130c373854106ea1a3c34a873109aa005432d828705ca011449e87730a6212b42f48ee28d1f196c8d344c3862a161c32d82e5050e130c3c7854704225362261c65b06ee469a210c40509850c5618a84210d1e1b3e062865b0c2211cc3c783c50a86204c90593f503e62bfc10b92368d1f0c5432d868d818a172e308907b08e50c5632d8315138e0b942e5863308d9172e18a837706d2172c23682e50a864c840748611133a46948189029298a08922e5c293062a10842a0837706d245cc198846d264246942a085430bd23f14829929d139a089441786ba862b196c18a45bb80e245f218ac4730b76108418a8cf105ca0a1c16085ca8b7718447d8907b0f1e11b41bb85bb26411086210803f062e210ca35865b043a031423684730c22469483d881325cd108632d84730cb6169c1bb83170842196c308907b1f621e3c2ddd1ef0b75172e2bc8dcb04be1fc43fe8df31d1a477c69945bb8e861c3c1208afd1c9235aa120c2411ca510864e384210cb6169e990846c8acb3b7c5ac44218a82150c0ca83170bd2432c91d87430e1e1a3a208d4710821100669890951ced0f8625984d68677409c2e5921a84e70ddc00e422d8eba305a00ec29f0039037630f935e803b007408380dd08420b8c308871d062e02540a7828705ba0c147db899d038e17dc18d800101da0f842318fd1208e3e0c56f80470676108c6e3822d170e23a4698422d9a321fdc41987f10ffa108c2bc82e301da08b41de843d0802382458e859704e609d427e8ca5178d10f65db85bf17710cee5c18b9717420cec5cf442181ba007418d8305062e041c1ab83e105c64694308800128e217dc2318fd123b60b747db8f970f2e007c120d3d327823e2c2df842281bb007406e810b062e041c18d835707c21d1c23181f51eda3cf447692790879037616e801d062e041c18d800126ce51c43a3857900020f84210846301ba23b48ba91da81bb03b406e82408a6f14dc6ab8d828a6f365c6b681d51cc1007614f801c887b10f45d045038eaa33fa26dc43f1cf1117635084a8872f1ddc3a8932c8277169c22e407d80be05ba00ec29300fa007426d407d86d20b7400e835706ee04ea00ec2e3003a118c149807d05ba4e143088fb10f1e09142fb835706d20ddc19880fd024e3eec3b9867f0d4228a41718b87176e385c5dc407d85ba007417186110e764e3438e91a5133a0eb42fb829306d20ddc1809449078a01f435d84b1095a37146588a290d19007600e83970526136e1bb83e186ae0da426d401d86ee0e5c3a38293050e03f416e8107021615941cb801d06ae07dc23183e12856522a1f0c2e30a0635b47328e61088a10f200ec46305c63c7410a8541012a0da41988cfd024e39a433e82ff003a418450481bf281644e45b6439995aa3fcc5634397872e0b741bb83ad06ae0da429b43978aca042c08382dd01fa118c1d6835705c60da41bb8301072e0e6486283c507c2140e5bf8ba117a62eb417593e287c310f423182e3271a50643ba8fc303720f842dd88da87c32cfc5aa8bab16d22f545e386a50c42140c1f045bb968a16fc90892fb1d4510f600082e316e22e0c21e8a8687331d8c1d683f505c625841e3839922fe3a2481784b924c50e6617188ef07322dc45c1843d973e08c45a283dc873322dc11883dd107e21a43a08399168a17ec03e4399967e409c5d5439788c6150478e83970b763f0c21e873f073116ee2dd88f68733150498583c728160e6450485bb89562db22b2c3770b760a4c16e835706d21b3c26dc00105c64a7c31e8c4322fa136c2b2823116f5159631e8c4309b615945bd883b18791b3e083846301da07dc3a382410af203722ddc3690526041c16e83770b760d5c09d45bb88c615e41d6835700020b8c07686cf1eca2e0c5c28355171e2ccc5b785bb2422107448546cf88c615e41d682e301da150406e8b83170a2e3c5b793e3239e289206ecd711fae371406e85cfa55a34f45ca85cf166914de9de929f0a6e310430f863d0b7e23fc35286ce8c7b4f3c5bf413b875a000491193bd253e14dc620861f027617ec29c83c515d654ac2df88f100522dea09dc63d02762dfa4b0cb4116fe2e845e98ad905d640fa477c00105c62a1c5368a8f152e2a4c4778a8892a72b2c5cb8501173524065918c91159d23de00084d491cf2dcc9f58b7691b72e1451293e316dd22de5c08b7d16e62b1c4778b78905f1504819435597222d245b78355150920869978b7c8f6712bc6054741975e409c5a14677a2a22e022d6c08f011a383a2b3c73f1f222c6a06dc5eb01b512de25b85ab0cee1aea29bc00105c62a4c5e68bd3251a2df2234c3751ef5020e4a3819e8003020c0838001029611a21a5c34b054511a600083751f0e5062218c75f0ece1d021d1cb9916be2e845cd8b9d1db62e5a15cc15d1d51090617180ed144a2bdc29b8dc2800300340848107000101f65648b8f166640fc5b7400180020dd40d0814d04820b8c0d1807d0746000414b828b1b963a3c2bf82b88747077460f42b9800205c4076882080fb041c00083750342053412081a302c23cd47ad8f9b05c601f4708913f24c6339c2b383270ac6118c17686f518162ffc8998be480fb) (ReplayFast.packedGroup 6 0x2b441718ad70f0e14f4560823107ca20fc43494ed05850e2603c8ad107122b6456790e7158d0e261c48a3715920b8c56b879300f22b4400b837708ba18947a48a051586190c97182c28c8705c453f462588ba0ddc0b882a10c4a1abc36c8a7f1a4118961c48a3708ba1e4c03c82a105c62b5c5688171158e08c4312935b2a061f548054625958e17342e88acf15a2005c4a083d5140a24d4861898915b62b141e38ad32a020ec423b8d2688bb0ddc1c48a3705c62b5c3c9853d158205c400b8941158e08c422e935b07aa1abc50286f10b6617442e6893515b6430c56283b111ed11761c48a3715922b1c11883770a7a2b041718ad70c3e1e4c03c8ad102ae540c41d8881005216cc20a845d0de10e261bb853d15820344117807915a2055c5648071071214f45608ac900e20344117879302e2005c07b87c110a2106c2d98f49140a29fa29ec2dd158e0f5c0b88017128214f41ab835f26b62b6413b86af0f264c6ca27877326c20bd42f882bd0b3649dc826453d80f22b4456482dd146e2b1c0ab90a50fa220ec40483d185be2b5a03ccac9049a2b64263853d146e2b2c03c8ad708c62b341228171158e08c41e8835726b653c499f43d187a22be456d453d80e201e456b8171158e1e1c29e8ac10c3e034444890f304d60d5c959935a8a7b093456c8ac7263e01e456b878728622b0a03cc24d15b2131c3c982e3146e08bc564807108c22b342a3820f00f20fd479387bd10c214f2126c24d159114f681382df15810f4630e8992849b0f441268a3687a30b8c56b85bf158e0d7c6e4424d958e01ae11780710f060d7ca1990f2802f185c564801715b201ac56b82e30c4e18a451b8acd1582034c1268a6d00e208bc79387c10f7a1f444408f390f424b5c4758ac315a209ac95983570ade2b1a126c06b15ae18a45608627159a0b8c51b8ac90c2e1dac1e88ad50a7a2b44a7686d110d62b0c40c824c8a7b01ac9ba8ad687a301ac56b86291582189c56682e3146e005c56c8ac90c2e1dac3c090690f46228444e88dd1e722184475902704d6105456390f129a101ae00b8ad91592185c3b588ff119a2294434806b146e14f453683d127d6493c56883f5212e06c456a453d80d628dc00b8ad90c2e2b2447f88cd0f8a01c4117899b1e4e03444ec406b802e2b6456485bf0c2e00045368ac704620d7c0144017802e2b54a06801715aa14f403582c388c62b32035ca6d002e2b5416184c715a2055c03585b30ca22b5c5648617128217445638787046200a49ad8c8f01b22b0498d893c8a7b29b400b8ad50586131c5688157159228dc038822f0a7a2b34311c0d31e4e15ac3de453d94da28dc1178ac900e201ac2d986331582034407b87c110a2106a161c06b0ca20b0c236862b018a114c565928724c90b0e0358651002e2b543b887670ebe1dac4a084631596041c16e894b131a4992035ca6d00d618b4560862b159a03643288ad7002e2b545648617058501ae536865115ae005c56a8ac90c2e01ac318862f15822b3406c82c386ee0ad49d98ad115b6055c2b5877911861e64321406b92820a9c3b5875f0de229b43288ad715921dc41b8829d04e62b0c56382c3146d005e4a085350a7a01ac56b87e50c4a188c3b887670ed6005c174941e80d714d40358a6d000228dc11b8ac90ebe185c3b58941123622cc8a685b30dee1bc4265897915a23ff4566491b8a6a01ac1bd8a6c916714d429e87e581622b3a29ec53500d629b40008a3715921d7c30b876b12821f9456b853d0b660dec84e86f109962b447fe8acd0c5e18ac15347e58fca1e2456347e58a6a01ac5368001146e189c56680d30c522b0411b8ac90c2e1dac6a0926915a20fd498747b592062b423ccc5fb1595113682f892082b30564884406b95aa11340358ad8889b270c56a43d1959a18cc56080d114da11341e88ad48b8b3b04a67444d8c662b043138ad70c2e1dac9cc8ac915a223fc2df880f118e09ac46e891b06ae403c56182cd158d0f46566862715ae185c11b88f11591093684490f080d725040358ad70c46189415389cc80d71af40358a3705c62b5c11981710f0a14d43b386170ed64b5491788a30bee232432285b313862b64563839907160eb41ab935b1f324dbc6d48ada80d708cc3c28617128624fc0d8922f113a228c4548f3910c21f0c46486450aee05645608633159a1e8c226924f21d601ac221808f23ba1ed405b41598aee08cc29283d101a223ac7a994cf01ee01242cb85df005e023403885c511661ff43cc824d214e05643f249d9958218cc56649cd8ed613741ab8bda93871c1c56349b58bce484a44dc89b11d9269630f8f2501b23cc24c6c5eb29c925ce8518d8e92c3177c157491f8bce490a485d0b7201123de96c891e91df23bc6178231156d23be11c90c891d31ac45be47ab8b021eaa358c00105c652c45aa43c9879209b42c194390d62520a46dc35f17011dde3bb8e8a916f1614510482f8ebe4eea3cbd1151a451dde9818e8e8e83160c79b94388e7700cc87e471b850606ba347c10708e5195e371864e80fb12cc03e431589860c52298c5bf1f15130e32d9118862b0a7c18a4465965a2d1c27b8a3e862b0a7418a40eb80a203aa18ac4650986031418a8587063e0c6400a823f293a45a432b86e70a820dd40f9868f042e1cc4346853109a91a364c7858708da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42f435d428d9f3e343a120c10b24762be491d85890b06042425182a304d60a3416e810b020e161c37a83990cb61564162853723ae45b480293010d72512412042c58b12160c151826b051a0b742c380010ab6155c1628419050251c41c842c58b0e160c37a80010ab217dc9808afd15d638dc1628393153240fc64b8c208a6f160c7b244fd9eea2ffa254c1d9002d128e084858704e7003413943998cb60e64308447b83e20c5c0fa43d5821209ca1ccc3d5280e0e642c485870b06157c2ad847b043206d40db810903c6482c377801d029e25548d0447b87aa0e6411e8467878a07d220cc2dd18c50f56083839887a3053c02243998cb6172a1c6d40905c90ce6141810705ca33ac56e42cd83ee14dc00b42cb8f1a161439886070c923cbca6f424d854609cc172414180021334239408b8ca64a1a03cca05180901b62a3879508d9005e0368ac9002e093420c4017802e2b5c0458ad500f229b40a08ad908c22b3456483f507ee1ed20a0c07914da000451b8141159a034c0458ad5159201b4165824d08320fdc56884c921322b1c5618783258d093642987c700f229b40008a3702822b34069806d04990b2e03c8a6d1592000451b8141159a034c03683f50832214c3e3824d958e08d407b4141802e093456b401780f229b40458ad5048601b40008a37002e2b1c0a08ad9159216fc161841b1f4a3cac1ab835b109e21445668ac1158620ac46380e9199e09dc85e88ff034e340c152875305ce0bd41c68ac48283022c56a8079281a29b2036c06500f229b40008a3701162b540368ad702822b241658ad9059a2b4475d835705862b1a166c06d15ae2b3c0a08ac905962b642df8adb0d0a249c47088c9159617ec32042cb81162b5403c8a6d099a2b6c56b8acb0c224d020a0c08b15aa1e3c0368ad700f229b41218065000228dc00b814107aa11f4402836f15b22b24a1e8ad11a260b2c5698ed923ee43ec10b8f6b217a2b04068927f101e1a0c1358fb10616340a165c065159e01b456b814107aa005c0458ad50f1e01e45368243100a50f46898ad108ee2b3c56584fd1d050b0e5a288088283022c56a807914da05045618ac700f229b40008a3706b620245a28ac880db01e4536808b15aa01b40a0d40d15b101b60328339059a2b0c0328acf01162b543ca807914da000451b8ac900d201b41658adb0672005c1ea824307324fcc689816112820b0c1e8814106260c94833901c82831e5439f81411ced0f461ea807914da0584121800100ca4fcc7fa8ac90b6610542308acb29e23f3c6b884451ce10b3656886a300f229b40008a3715922b1c3c1823506b6056c1f2883b11022374254841505990e6603c837514d90ce603c8a6d01160ce456a42cb80f229b40458ad505960ce61ba8eba8597022c56a807914da2b2412182cb15b2133423084670ba60dec0068f5b0d56276c7b242cb959e01e45368ac915a214a4563877d000228dc1e58943127e1a14351824d159a034c1fb82df1582409c310886510d6219c7aa888111ba20643ac84a30d920b2c37f86fd08f616e42de87ea849b022c2308ad4811701e45368001146e08dc2928943127e093456b860915b61dec8ec88a1113a228c45488810f8621041cc8ac307a22b040688ac7111e248482887db06ae0d6c56c87910ba62b3c0458ad10d5a132c37b408b805e0f3c0ad8659203e0ce43ec847b0096022a1e8c24d07a10e66563807914da000451b82370c122b6c8ec88a91082227479c824d15ae14d41b7839905be2b0406887db158a2b8c44f82a504d60b1a1ccc3ad073118261268ad70a6a0e641d6860913ca2b62304c07914da093456b8ac7071614d41cc83ad12820d6c56181610586182434e87468c131e344a0807914da05841618d7f0e161d12161c6070c1235fa126c07914da000431b81598a6a11ca03cc07915aa08cc1618adb0ef6190c56b8799146e093456c87a106e24b540ac88a904ee210456394030fb60eb433247a180f22b541618171158e4d6c3f2923282b301e456a82330c862b5c3cc8a3725aa228c46487c3113a3ce4454824d05862b6c3bd8943127e2b0430f815912611e663218ad705862b6c03c8ad504662b2c4cf861f05ba2b023c0d0c32235199644f8ac48a7b1dec29e86648c8701e456a8bdb00f22b541618adb0ef608cc29f88a910820d5c1268ad90f220b8c51b82c315b601e456a823302e22b1c321935a8c4b228c1038fe6827f199c089813e858701e456a8171002e25041618ac7122222a4420862515ae2464623935b15b20e261c490e28c4b0b0c03c8ad5158e244445488410f1228dc1268ad90ba624841cc8357075a260a29ec20721550b0e03c8ad505c62b5c3c292a1115221040b8801712822b1c1618ad90f1650dc9ad8a0507131c24385859b21c90b0e56380791e362b5203cc3890d0614f4560807915a2055c563845d15b20b0c51b8625159201c485287d30f86223a368c1572149189603c8ad107121a0c22e8ad9058628dc3c982310a7a2b040b8835726b61a645648adb0c4a190e3be8017140a25041f187db075a2b1444f90c30e2e09fc88d462580e253f222ec2310d460d7c8e642c387120b8c56b807915a22b2434c8adb159e1a0c29e8ac10586118c56681570f0e036430f8231106a15ac0bc883710ee230c1f1849f0e564c8a161cac900f2) (ReplayFast.packedGroup 6 0x110c0478fcd10aa177422185b90a0e400a303c4150c0d1cee171898e8c0f012c019873b04be3ab4a4f87d5045e1fc43bf90d928b90ce601d946a85c301042c482e10526181c9998338927f02740208f0c8d8f1b1c7a349318c4e27fa493ce211d3649c46d1491d94ca28c452d920714c51ece0568ecc8e3707dc00b446f8ce61eca1edd00529a6501475e424f849e46a218dc0c506361c6c16f828307b6079c48e875f0c66151c237491d802a25fc84382da92372a0452a8071172524660b4834c87b70c6c1ed871b852a1c6c17248e98f223f021edc03f07b6030a471ce3f1c72124c71a43db802a25fc04d83db0ece238a1edc09b002a25fc1ed88e385060b6a1edc09b0032079c00681e1002a25fc112814b061e0c6c193876b05ae18a41a783db04ce12bc34084c291c30dfc15548c78f2a43ba394c6e3116d1b963948e2f1c561c9471644f589ea2f145e8446b85c623a2165c5870596284214dc5832306231c2ea41438dca11ac0a58143077e4f541bc829b06651b96235814b02861b94253c2a1034111ae11d814b02860dec0d08f612182431400084a682871334000801511c2050c0db83d31f7e05244d5846a91c308ec9fa48c9859e0a8a463c6e90db24a3a461cfdd1c4d0e8609394c307420d2450748b385e236aa445c1bd091d221601b9184879f0f3c1e58b4690cf345c7b748658ae624f407046db8db61352429c78707960d6c35291051011213e13592b2905f1a641bb909a9027166c7a440fb841603ea309c58707ce17962f2861280cf002403393f08563008400882b115b9202ea8b8bd906a51fae2c291ac8fcb074c00b47db83ae00123ecc5a3024a445c255848b0ab61c44a4c845713d51e8601e8193272d129e01d927a8417063c3d0411b910a082c08d84a68fab15ec8bc841513a91f2e2bd841500961cea3dbc41523691ed6357909a8f4707b433547a18002405a3ccc5af00c2247420947718526181a3b6c65b05d91da63e580048dfb04248ce43b3811a202c3db88bb224e02dc1d994ac8d9f029490145cb83d6549ca4045c3812a1e2c2e685d12a41101e07a94cf14b90e86015827d05fd086630f914c803b086434c801c84330864a26401d84325134203801d07421bf48598461078a52745d08bb9175a2f245b589ad1681101e20383c512a1101e1d0907b0a86007417186ff0d061bf4859801508c218dc10c878f0e3a071c26a87690156263c2e5939d078a1a744b6949d129a07cc3a289b11ffe25ec5078f19034e085c385892f12b200b44ad84070b1e423492981af06ae1b3c37780b9115e097c3fc87f70fe61974419879f02720ef41188b25239a170c352806b147d1da600e94068eb315fc8a246ff802a004c00d8ceb13651bf616f83a1803a0e84a0346659d7a1d222e5c2190b96474a1d0c219078a20bc332801d293a1e3c4d8907b0a8607cc10b845f0e8a419c1d086fd0dfe534c34e92548dff199423182e48dfb199423182190f1e41ec3a3924b1f221cfc1e185cb15fe1c347d992bf08b252049d192a68ddf36946d0843f1b351b3e5238b9516962a1c59a852b0d9d1996332846c8d9f0554445468d84f20b92332c01d078a041c0fb464985ca0b5415146098a8600ec08089f5273a062478c40c78e7e031c10f45cb843200743c78769137a0c8c39f4219878a0862261c25105ca0a0ca5542198cb600740fb810708da01e600e907b0a860f140f98219042e07dc4a6846308c201e43468f1900821b3c19944678e92534c319901b200901e600e907b0a86179c7598990803b007423385e71d6641ec2a1878f0cb6172ca3690b103ea1cd47b584c305ca2674304845508a6534c7df89fd044a1dcc55980792101182672791370ba71ecc11245cb803a119c0008463020e0f147e84467a0f600742a185cb08c63cf408384668b9700741e2907b0a861e3c4b591d30e8a419c7d9870b1d6607d2205d10d1f061c2439f440789aa32d4262925d29810f2614383cc840b194c102421f9e921cfa063c70b0e12166a00ed07b02960f1400e80c70b7a1d1a063c14b003a0f1483d80c709aa1a645738f490e16022a063d07b02960ddc26a401da7b20f1483d854325da172c04a814f0f1e131c32480c7063e1824a268743241654bc23189490ed2102c2628f010039031e324907b098e4f641e2854325da172c04a814f0296174c2038463129219941e486ef234a238c063876d043d031e2058225018e0424178951d1b562e0a205c09508151bbe04a907b0a86419c8e984c50817261c75b43c9878a41ec2a192ed012a252423184c70f1e12cc1e487470e8a474c34e8225125e102c4c243c9a88a0f248d292730545101e1e286490d9241ec04a814f0a864bb423689ab08be12cc20393af2232210a364c76b0ee2204ca28882e8c9341ec9ec83c50a864bb42e582e308c218243248665a9e2436a324c2e30c1241ec263814b0cb60bc4171950917422a1c5238b830c8701ac5b84609863e0c54a2645d3878a174a303c2950e35174e193878f0e8e1d0c38594e28b971e3c8868ee48b7b1a6426a45b9806e456477e4419a5862e5a120c241062a196c308865b0482106417285890b0e1e3c2368547041a090c2dc828924ee534c91a937d255516e62c385830b120a8c13b85378dea4aba20cc65b048211ca1ccd1551a450e4e01e819e858b)) (q (ReplayFast.packedGroup 6 0x172a367c00d0d9d027e006809e943f003450f4613801a184a304c00d0c11119e006846692e700344b94741801a1d0232bc00d0cad1a7e006869e97b700348294435801a10d215fc00d057d2f16006952897870034a6b4bbd801a4dfa5b6c00d1d5d2dae00693dc96cf00346074b61801a4a72273c00d09cd2d7e006950696b300346894b19801a2c625a9c00d24a526f600689bc964b00346124b23801a540258ec00d1f652c6e00694da962f0034a424b15801a5332588c00d22cd2c3e00694f6961b003498e4a7b801a29ea582c00d28a5049e006812695ff00348e3475b801a1d6a57dc00d290117ae00685ea95f300346f74a19801a2862572c00d1f512b7e006902895b700349934ad9801a3d0256bc00d22e52b56006935295a7003478e4ad1801a4bfa389c00d0e252b3e006913e820b00340824acd801a2fa236bc00d0dad1bae00686ea959700347974ac7801a3cda50ec00d1e2d1eb600687ac8c9f00343274533801a14ca4cbc00d132d0ba600682e887cf00341f34a15801a2872302c00d0c090666006819892cb00344b24a13801a2852507c00d1425282e0068a0e941300345054a07801a2822501c00d140d2806006908e93f3003450149f5801a2802406c00d101919e6006867893e300344fc493b801a24ea4f5c00d13e907e600681f8926b003449a49e9801a27c23b9c00d13d1174e0068772844b0034112434b801a30e215dc00d0ba504ae09589170d6904ae00685410e1a1ad4500858513d5040e00681e1275a079c2994031801a0d2c018809b0576273c46482a3247e0adc2b08ac714e60a0402e8103036e1eb2081d23f0ac24dac081812b06512b260078688958f48fc2b0809b056e0fbca5f8395077e040c502810709f5040e0068281140e040c8b249cf820e421a15dc34b013649ac651924d057623241328323139e06dc91e434b801a09541a58a7b0dba166c50582d3247d0d2ea468ca30136493415d928505ba0312018c09b0002031411d8255018600ec018834b02861b7c36a869b1fd62bfa1a5c0010136030c01d898f04aa03144a3823b24d600c4563908706952b1e371948d0ad24a14926434b91920d2a562cda51ba23bbc7434ac385ce1a0c099833095832e149fd8b32941b3dd400688b1141924e654a85bf152510f621e8b868fc708749d0447d845e41121b9c69906f6426a1a3c6af1f720dcc5618347062213721a3cac303b632fc13f800d1582132c3578ac3197e2b141a386e30f22000400a87e30d3624e423e8161223617ac5648ac6905b08ec4164ac7a00a2b1a564c21110592b1e22f9224958b1abc1b98ac31f720c4c26e4ac3997e00049414ac19f720c343578cbf06e6000426e9282957b08c464f4ab7a40a24548238677802e33b433b4aa99962389400f48f1844e4b4a281c8f10b7e140a52dc22904562aa40008a5a95671a5434e8572955b003404f92fe9063003411d8eea8817090c40243bb8e7e1c3420542af88a24752001c37f0afe1cac2ef83bb106220cc40387f7055e000c12f41bb83760f1a198cc9906612aae1718b9e95430034329900c953309044ff40ff81fe196c4a04a7f8cb6041c4a04a73812a1abc44f94b726de09fc34d869320e929c67248a6d80022a12531c07f0335297611794232149106620c8016946f00347378d44945701fc0408d1691f728ac47d8a8a9457303455e48b98b8e22e43fd91791219153648287f711a61b1424c87250a991f763ee925687870f0c51d8a2a946301fc040802a82a335140a84a2f8ce6445a513c4ab2931288625591b2943711146be4a1788a23cb2508c22b1de927fe2f391f293fb47bca488f6a8f4f201c40d86670f4d16761f4859c93ef0ddc37a49e58ae624bc50e874491fb100c2a888fc80e739f421f8e9280134474004807293bf041c18d49db852a06824aac65108e5249600082e3219d219e487895490cb025443343ed80462192127c3ed049d1f562bf87d4841700341054665924a36121e9c0e90cc9088e1e9917081b7088c06d4843801a210a4ecc655274926460068b0c928b00344a246b58f1e2642210c6b5084106b652e8535035904ae095910e93ab17a47e240e18c5a0382051c2e3014502fe01f80bf139b079c0068a7292d325a487443d787ae523a4e1c01126290bee12b82fa937b286c8b349b1812a27da4d6c095275d267e2c08b0493370254a90460d85c6028c7688f970c19264ea78909893231c3439f49558d5e25524c6c625218d261e7eb86b7288e371477c8f0524810f5601f81ed2a0d0f0e1138229045628ba051c0a3049b09048fa40a385ba028c897898707a9028e2f482bb0146413c7be83c3130e00049b392aa81470424051904f130e1c3c1e08ae683bb354c6b28d6903a6364a051c00109b2028c4c3904f0e1e17a415d8019225e1e3c78a81dd05da0932051d04f0bd20aec05192de878708f430882dd216a413c1e18f6c930f161c8fa49858bc618d2058c017016251f45dd4983875a07dca4545bb8b76547a4bfc237206e101a485cb7b17a2242c5b3497b92f61e1c3be8c8492f730c43bc8c3492f3442ca67496d96e22cd427b8b9c92d730c4641835b180525469c490a092973d8484e85f4929324bc4f5494388a249ca0eec58303ba4694999900c80f31844236847300f239224a0c66b0c22215600e84728fab) (q (ReplayFast.packedGroup 6 0x33a46508ce519b2327428f8571067233322b8c43f28c1147e64e8cd90402328423f8ce90932124c66a8ca719a246743d0851d80a601444e6447f840211fa248cf4f195911fe0838ca084a3027404d825084031244666820108fe01046748cd90e4a111428e8895117a46fc65b851f23de1ad463b451f8a4a31c2278cfcd195912461008ce908fe110c295842910b6225428e8cd887f714ac29492b68403080466c42098cbe1f62100cce90926126466a8cd108fe111467487250402010429485251992329c255920d18f21ad463d4201888a1c942938525194e080465683fb0a46224c3cd820928dd0fee0ec832119890826025852b0a520ffc2b84201888a1c9401b87570a56080410485291f9a400c3f887f50a9e154c3cd88bb1f4e0fec201854b000e012c42589d688ff0104672442d895611442078c8d0922150c29943fd8cb60932128ccb7085a3332020ccd519d217fc3b780411942147c6538cd90882109c42e885b10ae1eec3fd8873112a211c12883fd19a2124c23f43fd8b0613c4664852b0a52178c8ab83fd1e26337c0258cb305223272128c25504a2005465b8cad01da22122f1c4f11992336437086fd0bc5160e2c1858919be48a465645e3824a123c2788cc90ae626242f1900715421e84402ccdf082a327237ec52b0a52163c201804700961bf464e46e18a4e14943708c9d0f42071c46885228dc314ac2948415009615c6a348cde89e3049488b84ab0dc2158c2b4855b0ae21034245845709e22b1c2a084ce8c97192c99947b180ae1bf23b7c5ff19991d3e2c1865322a6469499989488dc3465c88b451f8bfe333467480410dc2328428f87f710b610b43a78cb68a3f328444a851f19b11d3e453876d19591bfe32d91f48a3f149c29284410a3d1b8624c8cd88bff179c0458cdf19d2010454c89ff0b12475c32d855b0a5232846568cc90dc2334437f8c9d0212136c239846d0bfe150c22a84e505751bfe01b84150f6203b403c46e1806e1b848bd847e8dc3124c66c46cf89560aba337c4c70f262712020c1070cb60104305c0ab0bee19ac30887570a4e0804104874f0a4a00749ec8c951e8e29a2020c65b0c164664a36946b00260104308899d05ca534c13b8287281d182e85a82df0c1518a600e86108c17028c4a046098b1227fa26fc06d0189136e05086ce88d316542958529009e097c922840288b714ac214922110b9113e26d8e8e87272184444844f0ea6137a1b7c07108fa40f40bf42c38be218120fec611133a1a641e291a083673d7c530418b9e4615841b7406d83fa1184000823b00da13242a0818b0366052c26682c303e20e4c5e292be8727052c161823b03e2085c9308a6108150b0e11d814b058605845058ef710090b0e0fe8461000201b426684c9036615040c582c305c90dbe79186e116390b0e074874923de3c8c58e86310dc107f6000846d05be0dd40a582c324c208ec0f881fd14c23e1a161c2c303ca06d40a58ef706ea3e12161c1fd00da062c0a5823b000211b42a0801d159a06646678225035e057c9fa839283fb052c036823b042e07c410e860908d107ce5078b2308b611b431481f2831701b42a0814b099208ec00081b9254a0b0c0fe818b0332282c1b786ff16210dbe27684550cdd07f60a5806d254a0b0ca4e83ad047606e42a081b30992133400e81c7000205c43048ceb27e62c4427784ed21f628cca358a1308c200b4020832f116e0a8c13581fd0c2242347ca825f0ff219741b781390d6d0dbe3088a2515890b0e3b39275200d07ce3b792f3091506de61c840d140e06dc7ac41b380da132411d81b3042e116461c41b380da13241578541029608ec00081b303e22b4c0f98ad508c221fc1e982e4836701b42a084c9003a06dc0dc81b3081a3d6450341b38296085411d806d0a82132400e81b703722c5c02b819b06ae283c15784cd08c20dbc2b48ca314520b0c00e86110476052c47681b310610dbe0368541099200740db81b9162e102422b84610296085411d805703360d5c50782af099a000400a836f0ae6182c56d8679145220c447682c29063052c57d833086df115c0a58215047601b42a084c9003a06dc0dc8b1700ae066c266855b1eae0dbc58a42c3899a0004161439394063d64a5d419f90124d5c927415d846a4fda0a4cb9717662eec4628bb68107252c153406d987a01fc61e823b000201b461580830a8e1d7c4638015072605240cf89e702ba00ec4ca802b08be026c6064149800200540a481851061020e11d8001002a087402880e3010530ae14e8c3c94c3000400a808100fe20c2161cc4d185631d463982c314c13106000801508b2015c4184c3d82964d3a61cc533081d0e4e0b1823b10620e4c79a4c3585ba2ce2613c5f107cd2d3e5a7835915152fee1ac8bfa984b174c3868a1891f70d5c8f588fa85971cf404a82ca9847150c5694aa58afe2a9260fc2d705c9305e1908317054520be7c8882e981f18c41724c0d87b60b92318c6312735302e172836926c130165bf8a8316fa3b7c5a34c03802e08ac1148a4283fb2d3c21e8bb903fa2dd24f2c6bb0ba5003600689e487ab00341ea4bf7801a530a237c00d08dd24c6006893097e3003490143a1801a0e8214dc00d053525260068948859700341654be9801a36c23ecc00d0fb12f960068e1a81f7003407d45cb801a) (ReplayFast.packedGroup 6 0x215453f873d047a07dc7b680010a42196c34c801d136a0e8c35c831f116610fa1d1c9b509a6472c1d145218cb6161c78f93d88a3b0b040fd893c89e30b4c9ae41b39f0a25340d940418082214a08dc0410235138e0208f50891f01047654487808242b2240c0410fcd11fe02088f288d30104455445b8e721ccc2e9444f80d62dea130c69504c110fe34c9222818f1e2c063405380a64282216c3771f31109622c82248807007426c43fb9b9e396a1eac2df11d10c6e0008a9085c30b846338b090a32317a170cb0b186e3182148c44f1d150a3e171809b131e3bdc91581ae84a32bec1e341a58de23d243579476830716145048572825707942e54101972629540388a968083010408085850256168c66a86e3239104ae0958cc8820304ac0808cc8825b33741514101825a0a3c032810119aa33640c18cd10aba0a8a0c1ccdf051e0404656857b025a33041708ca70306048c65d8291090d060e65381a5007e337c1478101195a04b403291790fe22114128818285c305e408a8495223904b61478101008233543738cdf195a0c7c66c8ca7025a334437e8291a8ae21d2096c0410ce612ac510842d0912006c0968fe324d6104a147c1010256069466a8c9d199232b402b831b233e217465387fb120a337a080c29319be51bc660804119b20694141893f05c20c446598ccd19ca32ec19b843f084a1ffc3f64097812e040400a828f00760a4218dc1a502020054147803b04a20a4649590a900da3104912428f80ae4e72136c51d2141094e32a82018b0a192c8d2875b13d250e2095ccd502563334100845b19ca336421f842510ae211c1fd9466840306941008a7f19c908060958ccd07aa212442c831b084904ae100812b04a60a3c2fb8805034a0104371865705220b8c000871304da4f1448a8f228523010432b86730dc6069467580c5091e00744d384d8851f04ac6728c9d08b6105466f4253a9520692100c25319a104ae0d2828f193a080442687fb02560a44672831b199a24fc8dc8cac863710fc66c4291834a0104083829082570694020810702560a462c3865b13fe182a095c28f193a08044248859109a1fec0d28ce5084a333449f8cad025645e466f412b8082149c29286570cbe31440958c52851f0694142c10101333bdc04bc09701322fc2129c28504a6329a142c31b19aa0454240886f108e0fec65983d50522116c1478c9d19ca33041428179195a15fc88e43d587f632cc2958cdf07fe0a2464e431b84a6329c24a8cd884a733540d2847f090e21d443788710ff6211c42c83fb04a232cc18d825308d23272129c3fb1966094c0d2803f008214ac294804b223e100c66f858f0b0a1b8c32b85d509b213544ec82e30a8618541ea431b834a14ac294800103260c6c64e8cad009600cc201854904bd11fe0208313197511a6080805488b70104371865305961ca2213d53717390a6633085d284c31a744a741cb86b21f720d2cca1008233640e58cdf0b0a197c1458cb3034a3334220858310b6215c44a884707f633242d182970baa32b436e86d30bc633942918a152941069632f8cd900820694130891f19c9098614c828b1966168c66483fb04c2213214cc65f008216142ea86e319a9069632f8041012a33140d28ce5088a148444c82618ff613c20d2c5850bce11fc8a486dd034a1cc44fa41cb99b23284020842719ca11140e58cc503b2148444c87fb1f9a32b4193871a8397109c6728ca103961fdc130866d193909863fb804122f20c8c65641cb912a21cc22d8ccd084e339466a8cd90ae232840e58c9d02120a646648295195a16542bb84450a5614a401b826108d21fc43fc8cb30f361ee402a84031c82329a14cc42719ca16cc66c8ca1053217fa0e5c5b30082019420a8cc919ba10b466886fd194e0c7c0e5445b994233642138ce5088a0104295842908b6216c65688950a42138a213ccd519b215c465080410b0e1d5c64e841519921d8c6668441084e216c32d88950a461d6c99d83e7234d148e02085270a4a1c7439e852303b233123b1c4511c9e3e4c61192248eaf328466a875719920a5465680370af611a4a3a47578082015c590851f0e6e1cc434f84b10ba51bf624a84808dc30b8c3b186108533010414c8cad088a3f343fc88970a420c64662466d9f9a51ca2ffccd91942010467284450a4233142ff89430cda1ccc39c89968bff32842ff8ce48cdb3304020852b0a4a114466e8943241253c4659926b056a30241868337197517fea3985e388b63332271c323198907c60dc823f03e110864c5894f0ac2108422f905509b2138c1f345838882109a2b8cca119b215c46728445170515c62958525171a2e14231846100f11486293852503b21cac29144f1852e13c2243c66d023a121a28fc65b177912462c389fe88ff179c16594a0840314ac294945a808308040208ce908fe147c2488ca119ca336424c8ca7063632b429087f11e991486422946d199a10fc212449188fe08040208ce90a4e14946508ce519b21c9424888930a4112461008ca119d201046728cd90e4a11fc29385250922148689e8520892333a40208ce50402328428f847f1132225c3fd88d50ae20c6c248457199d21e6c0208ce519b215c466687250a3e14ac2938525194e160c66484511912321c35a8c8a8b0714ac294804b11f9147e23f82010082)))) (q (q (ReplayFast.packedGroup 6 0xe820a9c09502d2505a0a4c29d04e5050e0ab822f00e2188a085c2a5058d03561ab838a81934f4c7f94097812e028c32d82e4812f196c04b824c81731e3c81640978906232416989d5014617a432d86ff0aae11cc2a08543012e455495384b1013e08946a385d2812f0b3c32d80a30dfe11cc2a1846d0ab627543a4838d23de43ec0e182ba81270b0c2cd4083a6f626fa014c08308c600a2041c0290106041c17186170b6618ac229928724ca000417188ef173a45345cf4083810600a2048cbcd1fe62df2041c633020e118c229862b05c6245c3b386170b6600049438093012a10c4048808324f247f491182fd0b35024e1d68617249623b40414091a44a114c3158107011623b2041c00105c623bc0418c2f21c218fc6404083a29a3fcc618402985ba041c171859f270e03244c287670ebe16cc00092250052007480388ed12f6452c2638083150e2e545cf8b35173203640ab8c8e810731646288a25189a13fc74a4029820e00a42cf82e3130a0324476402985c6167c31a85ed0c2e16cc0008083150e005c5cf8b71046200a47f28b2706b23b4417a8b4a8107489408582e3270e53cc2cf82e30c6a17b43b3810b01fa4e1c8898223075a4894145829f019222c44c2861700021b8c2639141283e122c4bd808302660c2ca278bf3150e2d2c60081ca81070b8c514814880b349d4305400b85c602ac3c8865b012e197c16f8083018a33ac04c81c7001605c42668903068e0dec0a18955035e0f545888a130ee2016434c908d06520eb40a98dc50d6e4f7c9f8400b80162e0c171809701061dc40488093026619443c880c50cbe196c16f873b01320a3c3b28ad706ee0ccc59580151ebe253405c9225084a13440dc84208173002c04b82e3018a020c32887910cbe196c16f873b01321dc4147876501220f241bb809302661af431b84610a8628cc9fa866c8127002c04b82e3018a020c32887910cbe196c16f873b01321dc4147876501220f2405580931b2a0ce401f946b115d024e16f865f05c60ddc151826b17260ddc5228b3316de41441d8876116ba29cc97b400b812e0b8c06280830ca21e4432f865b05be1cec04c8771051e1d9404883c907de1bec84686bd002a18dc00f8dc51fae511c2ef800b0d6e00fc9d6946b06ee021c5d8825d22be137415187f10fea1fcc039831304d6201c45d879f0b82457415685fd0b2628e43918c3e80170b8c04b80830132197c32d8fd705be1e4439d86510ee20a3c1f794470bbe3714048801f211a03140e38637015604cc920803906ce1fc43ac88070e561c9c65886e72a3a002c230949d146639ec97d83b11eb9002e39181ad00162a0c5bd90391485002e39592410fe2201c2ef83cb07620aac4b08f5d0016035404993f102e6120442f844681230b8c04b80830132031432f81ed0172024435b40b985c600543c8865b012e197c04186510ee205bc05582df075a02e40a9c15306922dba0b7cb25043e16341438566817302ac32d80970cbe0b7c04182e3018a1e4404c87710e76194414783ef075a07b42eb81eb19d61af431b8461098e28cc50f816f066a0dc405c4091875a196c16f87910cbe020c39d82e30132194404b8771051e0fbc31b80ab1b8a3f5ca2380390bbe1d64048834916622dec2628a4286933fcc3be8b3d2032293a048c65b05c6025c041865f0ee2423404c8dc505be1e4439d8651051e0fbc92087f30f3e1fdc41487f90cba18dc01c8fd7288e177c3ac80ab018a0eb40f685d703d61bec0e38ceb0d7a11842638a33143e2c44039816f0b820cd41b885930b220a8ca8e834902720d8c048817707960f8c420847e8baf42341718637130e0ce660c8a5f17c23fcc80c8c530efa007462c40b9a11a1bbc05c950924821fdc3f988290f3e0d942e3833887931dc432f865b0f221a6426e83c90bad19b645786ef0172542454088b9067305e40398d4e851f281437594bb0545020e16f82e306ee263c50e81af05c6196c32f837703b64804355828f0dea005419c80828ccb372c01c8d9e87ab0b8c4c786f507aa02640d744c58ef6134a1bcc379010510964a683290cfe131426883470cfa4c320aec78302b9073e2ef88e0817f39e446f8e06812f0b8c04b826d0cda02fc0f381e1039e06bc8029445096610920e7c2e3032a33ac421836d00f902fe04b80fb0cd9025e32f82e30cda025c3c8873b0cca19cc92e865b002a0ddc0d781cf0de240142d7855d0d360ad426584b313da02fc12887292a1222bc3778a81100205e469a4729a4f231f437ecd9529663952336c65f0f221cec33646738bd6285a336c66506ee4802332c7650d5a1a7a32ad4430e7d194e028845e8c97004400c8be90109182e2e98989160909b64c8826d1dd117fe3fb85530f49178e01992808bab08ec64945cb865e0efc50940bf898a11643f14059830e063c5058015041602fc02c89468b0f090c6674583a9c23eba2b8c95b0cca13522a4c7cf1ed61d22295cda11b4a11146aa452988ae4e3a233c46708d9149e2a182468a4b1dac3288c1f201d148634e85208a4719442e945218a4614821d5c3ab1351148e42a94150a4633ac7dd452390aa0c4c4a6906703f22572290c31303ed134e068897e85d30ba439887370746161c7f085d285d31cc41d182e905ca1cc439b83a30ba6161c34a851c887f000417243a38cb6) (ReplayFast.packedGroup 6 0x80e00b820317aa2df416c8b5506b24d1c5db42d985b22f4c1018bd5002e2df48048839118220dc415883f0fc22edc92486fe85b3080c5ea801716fa4d945db4203802e080c5be82d9179a2edc65c8fad06ae0d645b48353a5de2d5216cc69909e5080e5db8bd3002e04dc1018b5506ba1c6c3e8883b14222df2101c729179a1e3c5e98715002e0b645be82030a020d4c5e3420394ee080a16cc70f25be4b7447a85d3037e0b621a9c16d17a6005c3948bcd0f1e1c5438685d30c2e16a4528836923d60d4c59f826b11d63ce441b8b7d06be2842394cbd3002e2edc67988a910823c6c5be471b86ba23c238ac0170d721ab45aa8bd302aa0d745be8a1110761f448118bb68dff005c5ea851916fa1df4410822b16d20f1c3818fab20e22b0c39646fb85ce0bd48388b688ddf11d423b8e89178d1bae8488659023a25a233ec265119119ce1af835917a6244c5aa461589ba2e7a2c3c58915fd0bae1758ba08a67245418c86b487073d6c7cd85868137026c4b940c380da2dea05dc7a91a690086143803f020e02ec0f383830a8e231c3af82e50042030a1c1c377020e052c055835707060b7c203c1ad2a3e18f49de80d1080e1f0c451883d1f5e3bd45bd4383820e07b40f081e705ca2bbc01f946b013611e416894bf0a660e0a05dc3770176052c26a44af88b211b205dc9c7060a0c7c00e81ed03ce052c30a80bb24ee027404d8a0b22ba12cc2578315053e19cc5c38b831a6222bc48d93a716dd19ce7eb801f19621004a7a461583da02540f0803f0c2a1eb49d6466d8cea2fda329cb2f16860ec459845b9812e042432d92cf1e15167605585b88587110c161415f82be298a10dc24b0b3904a62f5821a80f704a403d4021802200820a9c2e302a5089e1138a5a8c9b085c32644e9a8e22db2011c023138510d65658434857f15a415f421f8f16087a273c5eb09d111be273834a843b0874237464d841a2f6a323c39d182a181231fc2f5069918be5f2947089734fb46d1407b8972440403d462ba2aa40140d7460b89ba294a2f9c5fb0a2a159639793c68a1f143c7c0450780e253bc1038a5c834b005c0d28c7f18ed13ee80483b520f2191a279c3770cdd10be39583e2879b25b42e143a1a6622b321bcc1f124a10ade95582b686a315842f584f285932e845cc8b9716e2439c54340218042026c56e422d8c3e0b22109c5411ca5069628c850718dd06367b284d109aa05463c98f7e81c71d9418583508153295454b8b9317aa15945eb40858f2617444f489dc805f114c305402da386341c0178d58804b042400a829d0c7e00b40428193233a351415080a90a4200942b485ef0be60f9c071893108e5038e8ce81930f2605445f281a509c1009601282a10c7e0214084919d002a02a4595805700aa0f3414e8193005a0a9c4d185731f960e3494282fd272e08b2042c29d28420a841448085053a3d8431f83130d361a4c1928109002a22d401283cd0ae6063410b80e308aa03a41d382b70be9063634d8109002a1a4c042829d116a0f342b98025211a18fc016845f086617cc217910d06261a64192801512a201fc0a890f50742241a042c63f053a042400a88b5004a00b402b845108b244b404286f7031a06145568379273613ea012c109002a0a7431f802d0c5e021493b805700a20094109862b08bd084e04285e70cb611cc2a181511d6627aa012c015116a14842f3843b1de611cc012895f04261d02317c63f005a00540a289ab053a064c45a8185031a01fc32d8b1908be44b415086f70f2611ca029c18500a518ae1bb875f0c5618bc41182a705423f2a31fd3cb1ab200d46c34635937a499a311c5d31ec22c3437945fd8d5e25f22f6c2dd1661175e5be82e31485170e5cf82e3148d0aee2f882ba885b1a642e1842c8b831e0c3bf8b7c8b7304cc0ea871a8b232f0454a8a531722050c5d64479812a3e2404d81e103ce3b9c015847905a21dca25bc76b096e117a2afc07f15a1148602b865289ff00044c844f98b464a9a27ac56d0abe183a126c731049913760568016898b187c59844838c221abc57287b48903531c71c41e383c607a411241ef9e7a08fca4e8f3f03dd0d0e01c834288ff541479f9508888f15846654431a4c23dea212c9f52391108695c8b4087df444446543d580723b521e5c0a70e2a47ba1e4c517167100962f39149004a46da1d1c2e5051617821d0c4f509f22ed21ced0c30c090d267708ed715b90ce63fe881b1822429a176c0d101ee3f5482e42c38afe16e215dc39d05790aae2d18222849b1cdc2e942238cbe1faa0fec137002d07ae36985eb030507760ee801683972eb4544835f16e504ae11a822f150502f6953812a801b054c32f8357001a1a6405e416f8b120bb42614153878a003434c835702a602f605e86f482a7003434c878b06ae054c2e685d1052e170c379899d20821abc83581fc82a71a643c580bd0ba21b642e18a150c1d02f634c878b003a42e2006c3c506ae0bc40b480bd02a60b943c6816f0ba61c2432d8169002a5134290869d069e09fc006416f8c9a259a0a9c16923fe0b7c364815282d3419c1d1920a82a74a2c9b0820f043a3adc4a2894c817b0bc41ab80bd05d20f1404a823d25da482c8ff940103ee053c4d640bd85e20d5c1e28095047a4bb4a2690670d2a4dc40a9835306a20c4c0fb8f5f017a)) (q (ReplayFast.packedGroup 6 0xefca0442198e26193a031c215042e018a0f5c7850c3e19144b8914c8377108430f941d24324c1c27d41598cbe01bc0ac83a702b2005453d829f0402173436e86d328b2188a0acc159040217340dd825303d6438474741eb8dba08049c6415982b208cc2e681bb05ba16cc10c809503d6453430b861f13d2430c329421982b208cc16e85b3075a07ae8a68ff3098906ee36985850052116c04a893482b3060c0dd81590b660b740488a830d3208e40f58219153507ae11c93b71fe2187c53e415982b206ee0c183a31522173415086d3053e08042c2842503d6041c00a82e529e60d0c01881ba83d707ac24041bb841a06ea240c6dd0402452a0f5c5cd04a61b740c18463002a2a1c476845303d5109610090f4874702542e682530da61b740c18201054e29ec2f583a3074f0b943e7846c8747041c9328a8686e734246a58d1119ed060e14f8201094e060c32f8201000202e423941838542080414f8f9b1eb6000432f828b116e060c3b385cd0626005419283a7227613c42f082a68307080414f82a10cbe22dc2e68f9b000200540c18b0d0745069648081a486871a4428e893485971e5481642ab89023642111c3431b0d071660d81450389080614f86e305560b8c11182010b0a000422381070cae4f143c7857108c6007448a8425155e23b454f89531c71088e371822285571b8c15582238446167c2d0845b24d50aae11186e324d60aac32f846c85570a7c11186e3059616941558373094611ca1b9c2230b4a0dca251d063281244ea0fcd06703f1049627e8bff024a50aa1b9c2a1035d0c5634c870f07821d0a174c237254218947e442bf89621b6a0a4c8230a39047e08f8a2880eb196c18a82e90cd6052418c800100ea0afc30842e9a0fe0ba40a442bfa78a0dca082d04b19621adc24c941b19624aa435b4075862a128c14983150be218442d383070c1a4ccc2b6860f012a46942f291f50f1e4e3418f830704a6000407685d30bce00741b485bd057e128425a84ad28f6041414e86150a0a2bf46b78dc1103a01d472e46158d6e35c43f2801e8be3052418a45a7863205248fa85a68b27015c34f456d8eb61b5a29fc2e30c51146e045856d0e9d145e1bb8699002a14341e28ae68a1b1c2c3848812822f052c11d815f135e020408b419d848613240ce418383061b746614509a2aa3d6c567429988e6255414c44fb950e2a44a5e8a7c89e71b042c99058897f03144c7806d273912963548680893b2d3c5ba40af969a02bc5d6449b8e0a440c6d1446b9d7e0cca21fc96f12c60d64494441b90062a7a20bc5f115690fe68d9858a872f08944f8888a86e70c7c1664105a2c6041216cc0951f19080e206840f0ac6518a0d9c35f190506a65f58a8717ba481c5f64163878a51fa037cb9f00de071c5db809114a20314a7f4091973e2edc0d9806f0a2e0ddc048846b1c7102460d984bf05ba02445ea85a9071102465be8b9f00de2edc28b8091152604dc0b18bbf201213ec41d8837035221ec4158b69093a1bec37741b3976e02445498163177e2f4c8738b7c80df2df400b8b9f01220b640068bd50406024400b82d9001a2f5425f81b317a60d5c549835916aa0d4c5b483b10e061df411883e31072230439686831dfe20ec42886af02c62efc7ce8bcd0f262e3c37885b3082e106c14b828b07f2012c0378dcd230e37d21a9c3bf113e0bd499c827f1aa21c5c3c042d981222a4c1188017173e058c5df815705b22f543be837306a60f945e6883b10f62edc28a87dd02660aa45b483bf293a2f1c23b849a85531c0c15442d9802e2e7c00e8bcd05b248ca1a9c77d06e60d4c5e6437392122e7a1a9c091152608c41f2883b11021f440b18bbf02ae2edc3ee8b8f092e1b442528a5107ee118c5d541b382c62efc04881b31525080e28a8bb683672df48738bb68123080c00b806d02962f345be809107160eb41ab81b28407071c00080c514a218545cf92e1176d05a628d89b882c72edc0b18bcd04062a4c0b4940d17a505a65be816904062a4c036801717aa402441f87e1106e20ac41c88c10dfe0dcc1ab835b06a50dce1018a9316fa17040b4806d002e2f5480488391182000452882290a322084342872d0ea247320b4c203287a2a4a0b1c397176e058c00b850d02d22df4919835706e62f4c8e88fb516aa4dc45b4437384062a4c265948882d3143435c86ad16aa2f4c8e88b7c82c705a41018a93072e10fc11d814b02c62df49f7928906e62d545e9835b071505a629a839702d20eb4048439797aa0e5c2858bb6872f2f541cb80170ef6080c549800114a208dc29f88a9108240245be4397872e0d5c9198b7c872f080c549814b0002294411b81631ef62edc03292e90197228c3e180f70196298216cc509176d080e0b8820305b22f341cb8b7d09e600343588bd502da19cc5b483b11f8e2eda279c38b17990e5e16c8bcd072e0e2c5be439785b229445e68b8f0466080c0b88357001a2f543bd91d911461f0c23e8b7d01a250c45aa91eb167d0d7614f914e85b32df41188203003a2f545db82d907622da41ae8bd306be1a148e686a525f22d521aec203098e43d216cc203003a2f543be823107c620ec41c88dd11820b641cb835d21ea2f4a1cbc2d9040600745ea877d04620f8c41c88c1107623742638bd306bb0d7c1cb42d9840600745ea8515173d) (q (ReplayFast.packedGroup 6 0x2f42021c23d020e08e410f812905c608cc16e8245075a02540fa81f7036a4eb402181630121010e11e8107075a07d40da81b903ee03f4000815302120e144768777086e3f0c4ab8042848b3fcc000812902a6087c11982dd05c609145ef8c971891091610f82dd05c601bc119922f0ea6187c2878bdc843f041c000812902a6087a11cc3bf1ed9087e11e802900020b8c0488a8315220b7411c8a7d111a0eb47b68a8084070b8c048800102a600a41d3820310ce488c86885fb11b5080e99485fb1c95036e01480da82530b7471b802905c60244000917d277a50440948233192e120407685390bf650fa094c2e30122187c000802922fa2dec1188425278603b487040d980520b8c06c40ed825203b20e8c10700520004171809126ee36ac90e8ff302c7325c598413b85c60242094c6990f161bb42d486050db2000414b85cd0ba2143457c899b04ae058c19740ed8f161a640148109000209cc85c40df8d460ee206ec699043d036e000921f0635036604884a326ed00a606e802901be0ad406c81d105ba041c231810900020b8c06d8611270a00743c783a3025203b435c82f081db03b4308412985c6184400e86e1234a0004a7884b1095610448998ae51451036e06f80d90052074416e8107048a042417182030a824d6447684b3096204ec06d81290449080e06c81070eed037e06c802903a2041c08480df03674d640c6c2af11d9037e00086e101be1352076cae5184a174c56f8cb108461c3c89a801e81bf04240e8802908c60b8c8d2840d01ba184400e86e105ba4e144ce84f50bee037c00084830c26426c7a4920b210a0eb42008abb186a29d481f8b7481bf036406e810708c60b8c06f82af081a469496040df83a2042406e80292a39036601481d101ba118c08480df0f260ad45cb8b7101b25474a2292eb04060a8c19382aa81b300045438e4b00022a1c118846305ba074401480df01ba0ad40848aab0f0e2e5c17194f1090606347eb8683166a2e545cc80d902ae20d4872856b02f22e8c41b8877085e127a06fc001150e0b8c07680df036630c206fc00101da2a7c54381d101ba0b7423182e318762f746148c3301b2037c427880e81db07440008a8705c62e840488b7101172d14a81402985c600a4223808b0b66037416e810708c60004076812d11da1074048842103962694166c7870b822dfa076c029088e022c14b844b01ba0b74083846301da0b346d98d670b9e38f2166c2e30052118c0008a9f06ba420a014c0dd00020b34543802906be0c767258e3680530b345cb80290db2080428d8001150e17342e887930b66037416e824502120b8c07e846f11c634c40bd831d073a02445b88b3511ee3b7493c431da66e10fa166c5cd0ba200a40838463059a146c44d8604859b0914a7942bf9eca3d8450341d197060b7406e84630212000417181d1057e1b842a080fd09ea1d3c574853f05c64e148d28611133a13d41228001098e120c309834b0de23d2489b831524164b6c166832114522ac45fd8c1c859b0a8c587828e857f0374083812c83a3041c0e880dd00022ba41d141d1820e042405d831d07ca0b342318107057e49f407e879301ba0b7412282e329e21abc0e8933f143217ac1ec8a0d1db237441718a2488973d0c0ac908c87cb0afc16e810708c623b420e83e51e8605649dc43e581da48e4560435f92661abc0ac90f8863b03740839504857f041c06e82bf0f260e8c1418297262e0b3600092f6857f0a0c3bb8001153a0e8a06ec29300ea0b3416e80dd020e042413984630d061b9c15f88ed083a02ec14f8ea506ae00b4536800105c603b426a90f716de08c46348b8507ca20fc434844b20ba18745f342bf86ae00041718a8717c2312c60c8c5506be315c11895030942473441f88370d4a21a479c90270b923f4a06ec107021209cc1668075057e23b416e86e70d060d5c17180911742037459a42bf859a150423182dd05c60424139831d0dce0a7c03a8107000203b430084eb057e475c09d8c2515b50d7e0008a87189e306422e837718ad0b360848273020e0c7c18c82cc82d701cc74c40df86be30c461693eb1851010e0218463020e08f40a5835709a2478c06f81f51d6e06e49e640df81be118c083810902d5037e01480df0a06118c11e8107029613648f186e909ce07d41d6937705c61844048880109463a520b5c2e30a0618441d6814b26ee4d6497b40438642010c0838463021208f40a589ad050605aa174c07105d1140e0a5800c89fb15dc7678758823b04744e944fb83da03ea278c259054513162ef87a6896b1afc36186c5091d129e8ae801689473d142fd8ff31701120631e94110a062dec212caa3168a18f21d3c001124a2a1a175ca250b7e0baa126c24d292904b66d595050cb604b21d1d5051b560b8c096c2531e4204b2129cdab2a0a094c32d950484a7179c3078589051216e2096cdab2a0a359c096865b04a504b668e95051b5638ec07686091b664ad40968e3084a711b4228951d00f1046e08d88cc843315ec4e885510d15060e1698b6082b305642c282190c9e080414f8e37030600341d182532392163c14b82a105160e9c19a86651b963a3c90b87f10ffa34cc8538df2874f29bc6cf8e5303ae3a2a1d1c201053e38dc0ac8585088e086404a818305160c4ca6482f08433056432f82188687) (ReplayFast.packedGroup 6 0xec328805508de076a02ac2e30f2a197c0d484610142351493b80550076030414a82df04aa0a2454385430c6e00f4029831309d20d3400e823283b70aac5cb40c185c612fa01dc65b05c604b4a84847f0076030493a8a330c6906a602a82e324ee02846a284610f2a196c3288289097e06a44768601087210dc4de85eb0bde13bc36a821505e20d341868313156e39546ca859d1ad506a605084610c6e2a1c0d484c717062e542e18143173106a620d84d480ab0a54230823900aa1e5417182df0cbe49dc03284bf04aa094c0ed8a870ca20a2450292b303522474068822f08fa1f043e8900b173108e602a846105c6196c3ca82df24ee197c31b8065097e09541298a8703b61cfc119cb4b16e22e8c6a185c283b73d2411e85ef0871015632f805503b63d2417841db85c61e5402a865103b6118416f927701d602846a285430ba60bc435486ad07222b620edc2e3014219448ce826d007a01546a285430f2a076c178862f09c1076e33c830b05fe08e453c405585c6197c32d858d05be49dc0508d450a86118400a81db007a4674029826d00aa24ec2fe891904ae202c20e8f3d0842072ca8a83c30465095e1cd896483b70b8c16f9277056e0b8c0ed939d24ee0284144846129e2197c32d858d0f2a0b8c00a856704ae0de421b4257a566196c3ca82e3002a16345ec87c883b70b8c93b80a1001e09f42fe93088143197c16f8289014201942308e3705c612fc32d863724ca2e0c5ca8b710b862cd444787bd10c253b45cc94b5256652ba050c2e305be02840ed82cb24ed076e0ed82e30f2a118425f8e37002a03ac05290ef236235d426e92fc81430b8c3ca8461083a12fc16f82950cbe38dc00a8d75014203ac8778c03014a10840e582332a29029604082430abd028605080a524ee090c0368ccf002e1ecca5742558cb609549608b8284ab0b8c20e8b6f148a2e145998235046509163c1856f115a03445f1423d8cb618dc9608b9516e2170c43e8ba084670bb48e293fa843f2dfc5298bcf09ee2d020fdc0290022038c17240118582087c0fd942906ae2ba413b816502c24a24121876b0466004404f935084674a243b5827702c218fc68181651462102c812830f057a111c151422d966614d410fc0e305ba11ca071c23316de08b410f942915d2038c1ab9373047a019444787c3114624445c6423d82c24e7c7f68af725be2bf210fc22d043e08ce16f8b32845b0b8c522421f8cb6118457482e316de2e145c8878316de01b40fa8b831c9241dc80c87bd075a2bdc430891525e1038e574942906ae4acc13f86b9043e038c5b7421f88c24c92071c21f06ae50a4116823304061ae433086510ba6038ca78823c81c7194435c86610ba6080c071823d8aea1c340b6caf726c5038e0b88a7102da1ae47788451095611640718f8709da14146bb40e382e229c42e98c1b01c60e7c57e8d6a84670d5ca1482e304061ae4959865f0cb642644c984510ee20a644768aed1fde4952116c35728520b8c10180c4843f0d5c401942884074acc0b6814b1059000600084de83fb052c21841f5845208d457841eb8b2a165c6f641d181020e820ddc92d0bd253220dad41b1d25058e0bc81d509321da4465415380da052c2ea414f81a2034c5f1412984b61c1401b8d788213174c2588592820f39dc69491ed0b8d03f616f92f281db0b7c8b640db8af6462a06cc35921d1028e03a82a2812b01d404b40798052196c03c40918eba12b4588404383fa2a1a014c0d902520a94021800100522bac1718091014602545bf8b6f0b7e0b740f58b3081470b8c048802900025074240409585c6024406c8129054a025401481090002244444e8f3901464f1426b827301b60bc416e92b3084209ac11640db8052000406c82e30122010c57584808147036409480a30052000416e8cd3020e488a06cc12901460a9412a8043000200a457580950b520b8c07680fd06ee036498985d1248e053c21686a113020eb40a98091243a4bdc06d90d71fe64b5444e882b114222045ad8b4716ee404483e90210cb22de41fa8b7308ea2d8a083c10724c9054e1bb809501da38da0a7c78b062904a6021800100522bac17182dd025217dc048814f0902507464b8420829f0004014809500ea17dc16e804315d616a407680fd0d324c4c120920b13fe0eb40e8413ba5b21902094c095025203b434c83771f224c4a094c129008600040148aeb05c602441788480825302542d480fd11ea0b74021800100522bac1718091002e1204574941d037616fc7c58ff316fd03f6487838881b30254076895e812b00a402180d9282602540008aeb16f60b7407e40d98086025409d80d9000200a45758129029e2e8c2888fdb0c3e0b745a1414f808600040148aeb012a04ec06c812920923f6c30f82dd15c104a600b8513076a159206cc00100522bac5798fdb0c3e17b204ac2e30122010c00b809501b217ec9ed40d9874e010c00b809500022e045d187070a2243443a5923306ee0eb433b932914e60a0c44f409580520b8c87040438086042404a80430212041c139831f03ed025618c827280870004171812902a618440948043047a041c04a81f7029e080c00c89ac812b010c1d680010252054c06c40438252087c0008153047a041c11c804305ba00a45bd8095046203f601482e30122223459e4095a76a))))) (q (q (q (ReplayFast.packedGroup 6 0x1749128f6508a206e618c942b05222e5a083c45102d900a601481b881fb00a40834015802a03f2065c02901950266014809883a300540e844d98052303a02ac02900a9029600a80a480c7005403144d3802a28c225fc029097d134600a850c898700a428b4353802a0d4a1cbc015072d12be01484ae895b005455944a3802a191a250c0151605101e014840686a300541a8449f80521642241c0290c15021600a8084815300a4054439d802a0e721a4c029069111fe014913a80b3005402c447b8052192a23cc02929f1119e014846688eb00a42934093802a024a080c029020111ce014852488e300a4269416f805205ba029c02900a511b60148c0288cb00a460f41f3805207ca231c0150acd109e014842688bb00a46054261802a0982063c015018d10660148418889f00a451b43c380520f0a081c0150205113600a8a2a889700a494141bb802a06ea21fc029214110e601485ba886f00a426d443380521922218c015271110be014868c871b00a41c6442d8052130a212c0292641108e00a8ed2835b00a40d6441b8052543a208c0151afd103e00a9344881700545b543f780521fa21f2c01513550f66014950c87a300a4a8a43cd8052299a1d5c01516350e9e014898e874700a476643a1805246c21cfc0292a3d0e6e00a9310872700548694391802a26ca1c4c0150d650de600a8e12854f0054153434d802a22d207cc02901f107fe00a81fe869700542cd41bd802a06f218dc01528f10c5600a8980861f00549eb42ff802a25d217bc02914750b9600a892e85c700a417242478052091a015c01500550b860148a4a85bb00a452a42bd8052293a15bc02914590a660148a42851f00a4529427f805228fa13ec029148109ce00a857284db00a451e42578052292212ac0291469094e0148a44848b00a452b423d8052299211dc029149908e60148a58846f00a4535420d8052291a00ac029002907e645f93428087010c5cb41f5847219ba06dc02900ca3b3406d95248373103c57a847082db00a4236416980ba01ba062c2e305be002c062801d02d20b8c055835706ea101a0b4c2e30cb6186c32f80c50ee207e4a0a82df0e1a3c8c055803b054608cc1359509148e2cd4a168b70829f388470c84151a29041e0d6863d2a3e45f42dd844f131a4a8a071c16100764e7a06fc68501bd0176083871d00ba2dbc07182e3148a2e4411a8ef5107e053c0b6938b002e05a45c1416d80da50420a7c05d17222dbc07182e3148a08d477a88371e7220fc452877d150a4a8c5c6846105be2e145c18b33029e09142268fd3015613740328b8b04d608fc0dc847b035d041e02e8b6f01c60b8c083846105be05b4724814f948a2e440a7815c82db00745c94107971a2dbc02e80e30715037611b822f03ea30840368aa680bb2dbc1bb863713de037432f805d02da002c3b89225004a0a8c10683ad22460f44083823b25ee4f2211dc00b0cbe1e4432d835304fe219c1c2911b086623b2083d2c5020d083606e805d16523fcc083cc5f18a61454633405d8d320ddc02e40dd8f22197c1bb805d01ba1bdc373800b002606bc135865b08c20b7c17b8b8281bb004c0d7805d0cbe0ad423082df0f221d943b586af0daa002ca5d801900362c4432d94f3041a44945c1405d8c6e196c16f87910d7a197ca2586f51e9226843b8800b00ba004c147801b170e2c447a1802d020d017632f86f50f2242e4005877113423d24a2582df0d7a0b8c01281af051e401402e939f01ba392467c40dd8cbe196c06e82e08473056415a423386ae00342818f84843f00a4239421582b20a8a0f5c3b5175d06ae0aa87dc83530a0c0b2895882d700cc82c85511f4d03f69d6936a81d71c2c38b83c6819700847c440c1853a00ea04cc03f08f100ee01d828900260304050814b047602641d595248133004c06082e31c6e02640968b9c81830284171803b018218dc2eb82890026052c11d838b07563b32060c03b0182032c00982e300ca0b7c06dc237043e11947d7835b11463ae459840cb8076004c050823b02960a2495984cf13510306009803b014238dc0c4823700ca18f40658fae814300ec17182df0026019405080551c6d028601d801309b101560d6941d084254542c1821e8077197c012c025005f004c31b806505be0f32012c02f00261e4400582e312aa489401d81930996065c0128455159a11bc27387650daa1aac3548a290caa260c1d4402580161af432d863702d60a54012927d01b6163c315828903d500ee005803a805f004c005863700ca0b7c01783cd0077196c3bb402f80260b7c31b8065079a004c1718295051249dc3c8800b05c6005432d8b2b2172489436a84d11c8e00bc476401380760204050803b08c20154009818900da150c17180150cb62d7c47684db1461004e03682e3002a196c009801b1dc20b7c47692f329362b3202ac0a1007613240c987950a8611841718b9700aa28a43288b1101fa0d2a02ac4610142150c01d819309922e5c02a940d00da030416f91b301c6005c1138b97002e0b8c00a863700ca020403f8a3109b64d145ca85c317324d2c5cd895301a60fdc3de847703560e4a060c4610142150c01d819309922e5c02a940d05c60b7c9798a370512427ca57405585c641b415591b301fa203201dc0a10a8611843ca82e31a8a49dc16f80eb0352) (ReplayFast.packedGroup 6 0x3fe6d98e3b01fe02546ff8d670376196c03792290ff21ee491d812d00f222142df81cd82120f820ddc50d2475004e009922483470a5468e418d8e4a06320c3c445030d0646221842a831b12641fd418783aa00d4895418583ee1f92092c161033604861ba809081472c14837843a81230494048851b024a024410084cd088e061c0a2814d0242090c051828b0cbe18fc807816d0ed60f94112847f252242f2051c4471d76090c32f8cc705160a5c23f90d5044a028c19591a10c9a06fc1ed84a081474a541ed90252496018a048c125099a06140fd8091024a082c0908ebb0146063419083250a2606cc5cb8d230801063605185610aae0244092820b030e05340908ebb00da068c8028c13038a40140d781910e8e0634157816d0812103a0c8c5ab0aae158c2b0830f22de093429694e32341028e092820b024201b40dd81a30322048475d900501461b340e2c3270429028e2c480a283770244092820b02423aec0368321064a348c0e2419181220494105812100da06441908325037607166b88401083106ee75d8d2283230244092820b030e13340a2814d02423aec121806d03220714802840d24761e3c16c831304c206ec21a41c58cb6007ca13854102da0f940e281cd0a3e100418141cd85b21a54130831b08bd071687d8393034a2d9c3a1826108bd0646092820b024201b40c881a3803e35c4254942683230244092820b030e05140a681211d76090c03683ab0826085c00c8191038a418c0c6c1a51caa06349f34191855e0de2048c185024a082c0c384cd028a05340908ebb048601b4245809123663de424688110ac6156c8e4819103463ec4a489197039a0eac31584e511da25ac9e98e5705d639620e6c01f26b24f4a0d1cf790ac6156c8e485690cc646cc245832123e61ad40d18d2319623f5c6b894271b8a4d6435f86c30d8a1c941e69003002e31ec603822919b634dc2ec85db039a056c07784e28347348c0168cb11fae509c6e287251f4d064609281211d761334246814501222044a148185824a082c266814502423aec036812d002e2e5c0c2848b012246cc7bc848d1022158c2b4855b0e2247248f986b50322316462b8519070d0646a8e85410a522f0a0c2c125041604b45cb806d002e238c1928e271c7207646b3412582423aec12181a31eb60e0ca0682cb017238dc8999429024a3d94567807b24d62ffa092ccc70c9e0492090c2430326064401e8013024227e415c83e502d904860c9902d0242085c0c8875f069a061422f847b09a5061601e8057037a090c0c28191069a1134228878f0eba1dd410b81a709fe04cc03681a506da23b400b8b7127a6089c8ad83e286db45bc8cb8509072e13021a6c01302d90c76264902c85ef16fc3bf82f7119e2394a1d88fe85ef1f1c3eb847d040e42920edc6b71ae2005c0ea942682af04b40ed41098d320bdc4fb8525099a131c17b90e509a20f040ab84c30d321e2c54384dd08ea149c03a865b0e6a139c4d0816d063a0b8c074874902de042218ec65b02da01d44d0866b1cda11542f38d7116a6538c26f832e85ef1a6417b86ed0a36031a17bc3770cbe0a8426884c305ee0f0434c878b29ba1bcc4e29231140a1aa41a6816d052e197ca07801b06390d361508321069a0c740b6434d801e0064a38824305fd0c763cb854905c50bde32f821e82ff1a64063415786ee14cc0b684c30cd605fc0ab86990f16537437a834d140a0a84038831d015a33da0abc4c302ae005a0bfc4c3002d055e29984c305ee13441d6815702fe1f0c41e8ff700dd05fe299816d09a20eb40ab807112463a044478b4b166a1abc1b6863309dd03ce0378ff9107e1f1420c80f282af055c103807109860bdc29e817f0fa61f0c7408b7082af149426381570a7b04dc5ba415786de055c5bb45338cbe196c293c699105d149625d869906ee031a084c1091a4513461bb86990f1613443a144d988661362277c45b09dd0dc614a8ab8810b0564042424d8cb60932166c63705990d4e1b883528a47196c2c3429b8cb60a6a06ec23501b9145e03a853281231dac048421d8cb65052105c14b0415083e107821c8a27196c8d2450f8cb63df2083c65b020d143600e84ba8a0b172c19944718a6a11c227ecc0505310dbe117836e89eb0eb455b4059813a0162277cadf018d13ae0bc911c837701d40dd44e980e214f21a8c55906a10fee2bf8fcd0bfe400a1fbc6610a45091e61382a681430a7405041e98cb617dca1583f6812f196c03a8f7d012d063e0c781e9048d08161fd8e54810b196c14582e3040a01d4a6e9231010a17a42f0821129e5139e32d899c89c31f3c23f44dfa8e210fa26dc65b01d20b8a25dc65b043d120e09688e3172d11e64d7800c87c3120c5d0436b86d6038a1dbc6710e2e09ca1a1c65b0c6e38f46ff8db329d6359a148d17920ae13f2111c66b11d9079633580c5003a087a0dcc5e3044506660cc82e30cd6008403a821f02da18cc21280e910fe2bec0f284510976174c2a081b883cb19ac0cc82e302da0a1c1a14199853e0e9c14e82930cd60794010807505be4234148819908c211e402e8c231b8a0c6435b81c7020a0edc180814e83330a4400580c5053e0a74335831900ba48940cc84db284d06660f2845915f606641f044db80ea0d5c7eb8cb10e4a14e2148c29f053a19ac0108075118e)) (q (ReplayFast.packedGroup 6 0xb7c598800d16e6196c9128535004a0f64061812b150601c4176844308823532012c00d244a14d414c82df16622dcc32d8025018604ac541807105da10744864025804a2e04006922505320b7c5988b730076196c335846d002e41dc43187bd0f7e2de479c88610fbe3f4c90d902703be09ac152841516b606bc27a8d250e32070c8f44025801a489414c82df16622dcc00e846d09ba41dc3de8f3910c23f4c82e826b25f6145c0d7400d85be118402e8025005e013c5c08b3105322dec08480d116fe171400683d8809f0094230805517a2013c00b808d00ba0424230800d8182022400680fc811b015423082bc811303141ba81fc80ab0224027802507163fcc48888a910820154062800b0cd608dc78d835b04aa0dac11c4055875a009400b82dd01820152044c8d9009e005c0608789004a017423082df01122d0c068838b06ae13dc08089790156448a044c0c50986015407e8375224501561ab850308f1013e017802508c20b7c07c804f0f1214443a5853b075a0ebc45187c3011202b48288b4300aa2cba044c2dd00aa09f2027c461057a00942308bd108c20174084804f0f062f3a027c461038e013c1d68bef00ab1c3c10e404f88c2071c21380f9005e0b7c1f19019107e0f24794402f88c22e745b880251746035402a82df08c20174027802f16e21dc432881af011a401407686b90df2032202ac2df08c20174027802f16e21dc41ba80e3035e45b4046404f814e2dc2012c05d08c20b7c0128b71014e0dd4012802f16e2017423082df0ee206bc04680ed01c6005c7c78b9c805f0a7401740258cbe118416f865b00aa013c14e80c10512009433580891aea359c0cb80db11da115421b919109a5013e02a865f0cb618dc050808f009e0684228814b0cd64992047c05d0cbe118432d808f0cd602c2047c055011e02840a940b1811254cc6b840a186ea0152047c05d0cbe196c00584cb0365015602e865f0cb6028404780551fae1caca134055811e0b7c38e805d08c2196c22880b100aa002c476405581fa135c02a83d105e201c497c8a8081630b7c050808f00ba118432d92651a6602ac00584391d1e10841e8941d0e4611c2047c05d08c20b7c0d6808f16620a645bd8f711505023e3be8ff307c60af459e8a91107e03443e2847c8113005c2138f8f07b101ce33583a703322bec25987968077197c039866b016200ea026c35706ea0ddc07e403b807601340448b7105be18dc04781688113197c2308073002e2dc4115866b05be00ec14980f7016e18dc0b4820d166a2e540448d0b05da379c67d407385be00ec31b816906ae0dd40398b71150e02d400e820d174637ac59a40b586ea029a039c03b06ea0b7c05b83570cbe01cc05a80ab0332008407f800b080d03fe23081ee81ef0a7401d40b78cbe196c74c408980e201361ba8a868077197c32d8e99016e18dc0b4803b035e022432f807319ba01346b840b78cbe196c7228088807700ec3358089016b197c058c65b1d49022601781af00ba1dc416f8b71166a0224106826b0cbe196c31b9445172a3f5c6e293fb0c42177425e8890811311845b882df00ba0224053ca87011f2cd45ce94fb041902265b882df0ee20174044808d8c4e197c230865b0c6e3f5c6e2808d029606e4677845f06ce334ca23408d802e19ac6b88fcd0fea2e7445d8f8f0a95022632f8771035e03b403085af0826080c35c83f70cb602247f782e4811311840588e92809f3d940b4404d8cd600ec32f863702d23d9431b81690ee219ac01d81c717ea197c32d908d1b8a3f5ca8e80730cc2194464d803f0d6e34dc0bc8eef137a3a12023d44527020b6a01ec65b097617a41718085059e538c15140378eda0252014c02905423472014cd1d0052359c1428e36805300f468e81a301fe3ac471e8e330bba00a46d982ef1c760a2477e82c3237a37f46f487f10452165c3fe8845085227847938037206a47ea01ecd1d034652a401e8dff008e01341a182e2809b52a4096403787d200dc1448efd1bd21fc4027821b100e1ff4a5382750cc63d9c086833523c1011e07f8e3d0bbe52a46b3808d1b660b0402682ac807b3474a548d67005247e47138e39025a076404440299a3a068c07f8e3d1b660bbc71d808f2952359c01b8029007a36447e687f90f72011c6ff8abf19a637a416085972312001c71c812d1dd9011e6d994a91ace03fc71e8029007a36447e687f90f72011a014d4a91ace385407f8e3d1b660bbc71d80b70fe21fe43fa88bb016a1ee43fe94a91ace03dc6c880291bfe011e0c38e38805352a46b38037157e334c0538de9058246248fd80471c6200ac22891c105be00a207bc81b2952359c07b82c119a637fc2ef8b651c4e0c9471f88f91c7103de01b8f4b1bfe2afc7b580a71bd20df48c4811d008e07fc71a40b781fe06ec71e408f9a3a068c6d982ef1c66023c6b394a51bfe09746b387f10cd6347401d880711be0b04171408f9a3a068c07f8e3d1c6617741f58e151b660bbc71d8249197a00dc758808f03761fc43fc87f5108a1ee445d8429032202dc8f38efb0c06034c380822901ee18ec31c89e10f7a11a42ca86690fdd06ee7e68db2816b165c0dd40899a3a068c07f8e3d0e5636cc01b82ef1c763bf405a87f90fee1fd43dc8833117602dc6ce80890c7643cc1de4013802605b20ddc2891bd1) (q (ReplayFast.packedGroup 6 0x135403f81d0803b010c01b87470d3a1e3c3a2870b009e418c48a84d1003a19ac0428243063a40b41ba812103e608040ee81fb226612e403c86fc810b00743358043006e134404284d50eee0b22042c0a1008600dc3a3869d0f1e1d14172869520ce245420292e50402068c72340798a620302027c04309a21e3c2088571275500de0278037003a19aca438016809f010c00e866b09a20484027826f002e4a5ca7f83d0809f0f0c03a812d032d00de02180f700ea013c09080a11c4e1344058803709b642f4178404f808600743c780750cd6077407b80a1009e08143988491016200dc09f8e52809f134489980fd016200dc26d82da8087010c3c780b1009e503418e80a109ce144c31980e9006e0b1456f404f808602c400e866b009e150c39a873d00ea0eb43c7871d0142139c28d863301d200dc237812505b642f409f84830512041c05186bd010a00b42008d311cee34a403c92cb02d63602051d133080250a2042c01d002e2dd45458b8705c201c4079404f808602e41e083fd003a1cf404280b1009e534c0f484df182d013e0218075010a257c12089ff0f1e151c10880b907fa02c400e866b0e7a03f40868adf01420f4c25b8bff11f6120a021c043050e010c1ba829f06ee0c6418b829306ae013ca15878f09aa163451484ab08c5013e0378a8b170e2ee417b82e0808702dc021804f1a06403c1868f90809f0074027804304861e3c8168189030e0284090831d281a031c0bf8455086e028c50084d282ff14844768b9703221ccc34f87490161031e05082612495013e02180a1018e09840908f870f1e090c18e8cef101a3b643998ad5009e0284a068a0908b6117c35d91ef0c6202c2063c04302421e3c18e801d0e7e1ad40c8867b172e088c090804f0f1e0c74a06818b2266055a021c0c7008602dc3c7801d078219ac0bf82f1256606cc18684d51ab506ce7c8924b03222e5c4768f6b0215031e02180b7064a0c2c7c8834f018e0bc2021c78f003a010c335812c80872e5c0218d91064a0eec47140b7816e0a2c0d181b2816f038c07e8699016e06ec3c7873313e609ac1d68281038612b41aa862d05120b3ca8e8cdd0be9073626a8e3683871e3c07e873313e6070c14041bb8f1e1ccc4f980fd01c606ec14041c3863a1a6425686950c5a27920ddc6990e661e3c05086331412174c35d831d05e106ce3c78423050616320d7ca87041a2e0c3218ba0834709ec058419796e202bc0378b83168a2e820c8c73f0cf628a2057cef5154602ba0c3ca0b1e1d05be47693d31ca505b6783826281eb465495a822f25960ffc88f91b501a61a8c76193f901e900e6392803907de154c55240258afa009205cc0b909750576007801900fe0bfa0adc2c10161054e6e88e23090a3a1a005c00b09b103ce00580f28287002c1754141801612ba037c00b00dd02a600580a8827f002c2334125801605ba08ec00b09f9043600584648217002c22e4109801624e207fc00b087903f6005844a81f3002c0a040f780161b22076c00b0865038e005842e81b7002c1c640d5801610b2068c00b0d1d03260058424818b002c19640c38016331a060c00b278102de0058712816b002c51240b180160b8a057c00b1905029e005821e8143002c0b6408f8e4a23e42a987aa811b002c949806e811303c4845406b847e424a02ec0d1019a49b202ad05b078d01366df8dd30e4e3742023c01b162100ee2d18046805f0b7413e83b1053100960ea8725027d00361ca8224801718dc0b4800d00160a74009400b801a0b7c01d865f004a002c1368257005e06bc1358fd3102e2294434902729da105411d8d1d12220af475d82b507a100be1ba8357001a002c12b82df04da009401d82b704620ddc1478ef5107620fc3e88869204e105455e836904fd002e012800d05be00bc59b80d300160d5c1ba8a7d00d601c45a094ef02122d0a005c00d0cbe06bca22951d001a0b7c0178b3701a6009432f804d001629f40a1847d16761f0c15a88a312222cf2005c04d001600340d7944505be00bc59b865f068e240c5968b3b21fe2cf4048806d03b5013600682df005e2cdc0698025046a00ec5a084210f061b141ad8b2d01c6013c00b8b3d1fe617140ec81d310f22ce2017c025046a003416f841b005e01349a587c10f7a1f0c4128f39107a01541ab81af04d62244163874d0eaa0a941f1805d015e072c02784f7175101761d6800d0212002c5d78a392012005c08b915d06a62a2417394b916990156a77856f175e04245d6404d805e00340388a8906ea0034017804d175e01c4544803b082a009411a81af04d6511402a8b4d00ba2e9c75d8903175202bc1c5405d975e1df420d901f0d4e056c4418887102a209c42082c7068a0f8c80482a505ce0eb42538a3880ab038c02780171f1e2ea2026c02f001a01c4544841b004a04240448bad009a0d5c05781af04d6013c5d490ed1fe622741d687211e72042c571404f84860492026c00d02ba13745ca402f804a08d401d802f082a01c4813886b103221043e38fd320a209ac0d7835712423bd4026804f003a0732027c77d27520dec54b402f8c42003420d8025046a0b7c32d934b05da22443de87c304d63ce441e81af24360d5c15294ef124215bc1ee83ad009a00bc5d193a9083e002c27a8bca805f042448a8ba1083e2f22012cb710532) (ReplayFast.packedGroup 6 0xdc24e8a8b1a3a01c41704027816200145c38259006e0a8c24d87f90cba09dc13c88c90582009c0b8809b006e068412c855d0f2e40040c64027804e02d205bc3b5015102d624e8e36804f02d412c80370546126c3fc865d0fe2201c1998a8b004e03cc25d4027806e0a3446f80270d6e33746cd4027806e0a3446f82590372072401381792a3a017666e8e32804f0f3c68e80271a720e840b981770156017205ac259006e0a8c24d87f90cba34946ca8e571ca64d3409e87cb022a3cec726409b803e1adc3ed9426800b0c2c186800480133d9466e8fa3288900161808005006e0022002c3010009017602e8486800b001405a828b000a02d404d811f077e19aa04dc0b10136111c33580a1077e49343e740b584b202d408680fd0cd6029c5fa85410a09026e058806f01560eb437486d90136534c5d28b75202a0b8205ac03709e102268f8826880af47c49d8400586020012013ccf51a7249bc6874005806e0014004c1a100124cf40424009806e34ca002c0270a360b9c04480051aaa36946d0852b00ae1f548fc8d9a800b022405a8259006e06e47a1825f0fee20a43fc865d0fe2211440380a7014215042a180db025a23b40bc91f908aa114c46b8127016e13ac00480050222043c11480ad090e01746b040db8892150401c842906c204bc33f81f1002e075473d8453137900e601c8d7c816b3a7471e8d7b02c63a5201cc0391aed022601b8cf51a72340469d816b1a69015e12c80370372369c6aa80891b15009e0518027006e096409487f90f5e15e402b8e9b1a6e38ec6d1919302f2463c02487cd1ce637dc2ae8e8480af009c0538057003a02d202bc0371d3a38f46d28d3920864482029c0371d3a38f46bd8d391cfe1b144e8854f2375009e0138e9b1d3235e46d1816b1d25009e01b81290fee20a401380a7014215042a180530282114422b88ed03222e5a013cfcf1d3a38f46d28d390d8a009c0bc83650d9e12ac19a8d1e80a700dca8e803719621adc2a6942680a306b40744037806e040c0538289053a00dc009c43f00ae014402984df047e27ec06d8012806f0a7401b40e9890201ba04fc1fb039601bc1e8849f0c3a034c095884a806f029c01b824300da007412c80b101020a2405080e929a611ac02a83290cea113c04f403784b20a84053810b00ca00dc1788028806f02c408581af051212fc00e923b0142534c01b81f123de23b201bc0a129a648ec01b889f0cee3dac7554037802e028407494d3256602141e3838f056653543a48037039a367c09b92968217338c8e082b501620fe40c980ff01620a2404284bf003a48ec05094d3079606f40ab40ff8f261abc07f89730215027e194828900fe020405884d3013e06cc49b87670561027e058816108e6027c56e413b85663a8207fc35f0d5e04ec085408380de03fc0418bb4836f01bc1d195251fe627045bf41a39d32068c6bc419f9ad63d2c700419585c22dd40cf8ba481b30d6406c91071011039e2188195244a0a2c073415f89a60a8c0af822c834b01bc54181a5056d02262c0825f0fea22ec3fc87b90fe2201c0fc9143224e44ac8df8088834b4ffc544405f852e0a2c150835d259a017c3cb419b80de2dbc97b83f11509048622c93808207048405340f780de0e7c8be94110a72141c2748b7a80b72dbc5428bfd0fb9006e9ac801999ba23b2007c4cd098e1ec4802879306ee003c0e2819a801f1e4c1bb81a50f62401400e800f0032006ca38805f00b617f411f8103208e27ec90681b70a52114450981c5065602c404280f7090606f64768e4a834b0c940cd947100be016c0f1419ba22a3d2434f41959b9606546e282a3033640120c6c18d014d066e75d80a682bf0a5c0ce80a680f704841498ebb052e06f4121806d003a3e1c0cd815f003e01ec67384ed034a39520afc29302be0a0c33b80b10c660ac41b841bd8486067414b82930386276c6778f8715a606f400f41c3833a0a4c75d8297003a06f400f82130a5210345ac926b1ca2396c4618e5509262ee20dec06d003a01bc00b943506ea3aeca1788e727d607aa0cec121031b06f40ce818d003a49ac0e183750732007a0e1c19d00da0074935837507321adca1381d7002d063614f8297031906f61ba8332836706cc19941bb81fa0bc20d9d3e10651068e7a58e0a832f02c4160914723bd064e98c8148832311bc514418d82b20cca0c5c3890b61061e1ba808482ff00741ba806d048619f402a416b888a063209fc525073a0f1a006c00d078d04ee194833305760f9a092c541014d041e14a807f01022b340c981bd27a20ca207bc4bb003a143c29184b107b503ce00e851e818f00749e240c18bea163413940279d0e34e474c8da5004e3a7205cc23f072102de4de8a28814712ec00e923a810b2a1c0378a83010a0adc051801d016d028e0518a90816f005c81d8a96810b028c15b8a91003a48ec54b85fb010a2a543c980b1150604ac54585150be60eb45408377250a07d40a48a8d136e2c8c54784771d4d021605c86bd01462a4400e8a970bf60adc541812b01822a0404280b7162502161ab808505e1030615b812b150602dc09d40b981462a4400e8a97056e0eb4541812b0be62a2a05bc1091509028e29a80a6810b03f444f40218042277c0f6832a80f33d840ac94dc809f0a2426b829d2565010e2c58a28806f)))) (q (q (ReplayFast.packedGroup 6 0x2e82049c00304b200dc002832f0402085435b8cdd0f32366c16088c911be362a01cc3ad003a03f40db400380ea00dc0018d390066096414f8287211a3a640cb8df88007000c18b8037007234944dd87f1063e001468a8d3b098a343c0658037007201d405d80370072000c18b8d2513760c7c69d857f0fee234c39380051a2a199c34391c302da1dfc099836906ea0ddc1ab809280730a7c01c405f814e0074080403980060c7c1ba8005013600dc03a8039007a00143658003062e00cc90b87f511761fc43fe831f0afe0d5c12482871d4a542c3a380dd098a1c9c3338291133e17e42da80e90fde477c91c90af13c500f6050953326b100e6001835706d204cc1ba8a8716e20ddc11880af10761f4401c8231030205545fc403980e2170c5a2823c800700dc01e8d35006e00e401e805f1a020c6469280051a2a0f540eb8d2f000627f4687405f800a0664198403d853e017c002803d04b200dc0dc92170fe2206c2bf8377050e02d472b8cdb1c4237dc089804906720cf4058806f05820b348c485510b320bcc1c0848e816b00e41bb81e5028601ba02fc199007100f612c829f1b4600dc0dc92170fe21ff4143803d1b1100e601c803719ea03246804039816a0d5c12c80370372485c3f887fd108a00e400283310d060a7c143805f019300e406481851ca9032601c859c816b096401b81b9242e1fc43fe829f050e35e401e8d5e80bf15fc0028d951b1a35546d18b65016a181c6c582c1067636642148d9b08a22c7a01cc037053e00e469b8319053e368c1438259006e06e490b87f1103615fc03a80051af237dc4938e2100920df4089886d1cfa02c47b582c1034500e601c803700ea02ec01c80c90632096401b81b9242e1fc440d8375075a00dc0028d1500be34ea01cc0c9050e0c6412c80370372485c3fa88bb0fe21ff4058806f0582477c01c85f901d303746fa88f91abd00e601c8df502d637ea06eca1b1d2d03261438259006e06e490b87f10ffa02c41608d01016b477c6c4409b80424daa049cb71150e08c4057883b0fa205f4103815521e6091202fd25f16e2248c543403d82b6477a004cdff24de38f2002c009053e0014004815904b20ccc058803700be024c0a6814b013600f406e80b100120a2c09181590582001401b8259033a030c91291a11c6e18cca9282b102bd00f614581592462409405a83491ed600f204dc0b1000a00240ac82590666024c0a5846d002e053401b8ffb00be0a2c60d864d09c2409430b809b0192052c91280d1803a0e92064c03704b20674912409b80de16cc17384d10ba2133417d914d1215024e02f8093255e024c02f8009051602c40ac800509a248c405a809b25ee0fcc71440b585fa04ec1a5409b8012024c0ac9231000a134402f82590666048c09991a1142614bc3ba8e53150200bc17494928127017c04982f1000a00240ac8051003a0a6c37280a88127017c058806f000a00240ac8259066604cc2d980370d7a1344251829b01b605243198f4305fa09743fb882901262a040178a3900e2034c68e8fa506de05541b1409381b601bc69281a5020201c43bc829904fe0e840d5405f80120a2c058800502b209641998123006e0bd402f8ffb251250940a6814b0ed60d249a88f6b012600f601e816e8127306c223929080bf00241ae82f505f202c4002815904b20ccc09985b30126017c04d8b9116de2a1408c8b888137111c71b83d101361524729809f244a01c400e8a80813700dc12c87971fd20f6a02fc2f500be0d7c2a4922481270d7426a808982921abc0499360804f01bc166825316922dbc5c88a8502563c441a04009806e00140588009050e0c1c182837506d20ddc12c8075211a06e412f87f10ffa009c1ab805780de0b341298b4916de2e44542812b2a262022013c07506ae0b04028801d01522aa404d80270112015c26a91df095637c204dce531d221c9c747402786ae014401382d10c9a135425984b1044a15140c1402787ea01bc1ab80c9032900260588259006e0a8c16b827905ce009c04d8313001202d421880d113ee03760088e3681a3096401b82a30296048c09980b104ee03b460d81a7038206fc5098775002e094c5b78afd17161404a20400981360c4c12c80370162232400282a304ee009c5a8827901da037421880e913ee3d6c004819d01a103a609180b105ae306c0df81251425037629b88e305e2029c00784008137096401b80b1119200141518277004e2d4416b827b05ce0ccc04d80b503423e1c341825316922dbc06e80e90022466c5c840e989a21b7c34d82a70daa132c2668b9313620d445c6850b0d2d02d612c8037054609dc135806f04a62d245b78a8525ee2024883833e8137001412c803701620a8c01382d70136068407c818c8137001412c83330cea00dc05888c9054609dc5a8827904f603b404d8f651c6e1e5c17886ad20e6059c62d82a68137001412c833316a20aac178869b07ce0edc3368543014d009e0588259006e0a8c13c88c9000a009c09983130af209743fb88d3013602d4074814d02964efc432948a81d3096401b82a304ee036e5a4819b02aa2a1205ac0371a4a395c72d88c30431026e01383130162096401b82a300de09dc16b827901da001404d8431029611b405a89f7033a44cc24040b58296048c60d81bf14264efc2a083a88137) (ReplayFast.packedGroup 6 0x3405d8b82801b076c05380e30171002634c81fb0d061a6401c4007814600247478021000e000c0028259001a00640ac832b09f6004200cc033001a001c0048019064a28bc12c908d04be1fc440d8003006e0a8c0028e231cb2054c743837f0f3a383419a88c922d900660108009000a000c71e8e231d323a7433386c5103e1eac28a8e94801b00240198003000a0964006828b02b2007a006c019000e04cc001803704b20a8c006820b01fa036a00cc00700420024001800504b2006c0ac832b09f600440198259000e0024010801b02b23d0c12f87f10ffa000c002828b0031006e0018005006e09641518fd70096006a010c009000e00cc001800504b200ac01d828b02b20cac7a180212946097c9b687f109c21ff47648048807700ac004800700763a3c12c8003006e0a8c002804b8b5e1e6495382d5139a03ea01dc03300560964846825f0fe61e7c3fc87af0fe21e6c0558009000600dc7eb8e3d1d3239d495a87b7232a0ffc965817b0c3a034c363402b805600ea024c003000a006201dc0091d1d00ae015803b051600cc12c82011e86097c3f8881b0012001c00282090092388c6fc89c91d0d01260018e3c807700ac00480070066000c002803704b20a8c84680610b5e097c3f8881b00920c945178e59007638f47118e8702a61e741bf925d066a38341239428807700240198259211a097c3fc8d7b0f721fc400180370546001401d8798809300240198259211a097c6bd87f1108a000c01b82a30056012474c944519ba11240294049800a000c12c8033211a097c3fc87b90fe200dc15180090f32157401dc2cf19ba16b405980691c46093c743402b801200cc001800504b20034100828b003f3d0c12f87f10ffa006671e8e231cea272c6fc400d801200cc001803704b209248468fd704be1fc43fc87f31c7a33846bd8e751d321e6c3d7879f00964ad43db919507fe4b2c88f80f101de13cc0ba861d02362c02004c009000e01bc2fd810300bd00265c18009001a0a2c05882c10066485c3f887fd0006001471b8df300323872006c00d001200cc90b87f1100e000c01b82590546021466e82cf058202fa006c0090066485c3f887fd006e3d9405882c105163172004c00d000e001400182590012080419584fb00560046a9980a0801b001c002800304b20024100832b075a0a2c099800d0162007c2d184f916de53547f9812101b62e340f184cd01a10036002800304b20024100832b000e02c400882d105a600ac27c81e3007600742a1800c8077078c0c7813f044a111c94a402b8162002410080070516007e03782c1000a000c12c832b09f600cc90b87f511761fc43fe857f04924aec00f83e923f637a46fd8de5195e199c30c8df511f2023c2ed84b4803f37b471880191c310046058806f000e001400182590012080419583ad051616cca69801129aa168c27c803b07b6289c9c081e30ed6185c3b3846d002e3f94340914d02922dec264811c80230b0401980108033012419b8270802300140018259065613ec90b87f10ffa201c033926f1bc500260038033242e1fc44038133000600dc12c82a30116002401f80fb041607840a381e701fa038c05880ed0056089404c82c1010e01f4936944701b500260018259006e0a8c0088ea50032096400180370546022c002832b0022542c01992170ff21ebc00d80b1119209dc16087f1100e15fc365807700122d9404d8e0280230014001825901160cac01b82a300de001c019857f0266007c05882c104ee23241e781a3033e18e431d8093001213cc234889d0021026e019919523024b2a03bcd63039e3582008c06f04a6036c00881b1022e13342689412803f022c12c8003006e0a8c01992170fe221143fa80b10582232400f9445089215fc019819f19ba01dc1d984291c09007e0028037003e053c6b88b65288d022e12c8003006e0a8c00383ad09f6026c00d808b003a4dca04dcb83000e02c412c803700062324151827b05ae0b0427d83250066485c3fa88bb015a096400180370546157400281a3013633747a484a5018102b66588d71288e46fc0da40938bb61c7c552408b944605a2042c003000a00dc12c82a30f323d9203bcd6122ee35ca033c57f1afa35846bb872503f10176037817100e244c408e808b051d00f646480b0800f000c01b8007034200f49958084807b001c6cf402381fa392a003c0070006096401b8005065e0804019821504b61fe43d787f1100e369474c8e3d00ee39d466e87991cfe0b0446488df1c19001e058803700060964002832f0402008c01e805d0afe00cc12d87f1100e0b04464800902f2464c907800700ce49b40e380ad0cd6358202ec02304b2000c01b8005065e085403785fb007a364407e81fb0d3203e4994403d804609640018005065e080401b806f0bf6029c01e801d00020402011c0231705002612c80370402000c46482c10066085412d87f30f3e1fe43d787f10f36201c3418e3b001237fc07a88df00ba38c2011c0af04b2000c002832f04022cac34c8033006e085412d87f1100e024c3fc865d065202c408680e301da232413d83e7054e0edc2f780eb038e008c12880bd041e54740bc81388047001401b8259008a0284011839b08be00ac2ae92a7026102be12c8003006e001419782150402000c07e809b295e38ea04dc06f0b7e)) (q (ReplayFast.packedGroup 6 0x402a806700c5003614b8201008644cc0204007aa46340c185819c800b000c1ba8005000e0a54133803f014e0074264806d001201ec03e830906420f1c06a8f87244d001e002800306ea029c00e8003099201b400480250512001c005c04d0141002623681fb16de2e445c98b8717122bdc06f40078006062403f808100462b34530839b020d001607c80038006001400380a7003a002414b800d05e202a40058b4917221a940378b6f04a6202441d88dd265a2e1a005c2f11a3a002c71d400d801209941338283014e00740038005006e0594039804b0a1e0034a6a82f51ed606bc4e788ec801b099414181650076099c01b8073052e255c0d48049031601a2004c0a7003a001c0028009003e04040068159088e528400a400d803e01bc151802704d603f40058b6f150a2d245c882311546441c86f400b80ba0422004c00705e2017c26a8032800f002c71b806f000a002c68e8007001a0074080877903ea00ac0ad800916de2a145a48b8900b62e1c1188aa31076220441286590dd6125424b82a88013347400e810100120b840388a8a801b149407b400b800e099c14b8005014e0074015879303ea4bdc994849d001201e44fb8f650dee0afc191869f00ce025c22883151ca62b240168e8f011a49941c24009852e07d43c9808504ca099c1418009064e1a4c1f386d506460c44005806700ae102c244400b803a00c420b8b07002e1464784400983ea1e4c7a48009001e2d642004009820a28a4023869e800f0014053801d03ea001c00f8101001238dc0ac801d05360052004c06f007a021407682a300ce014c135801916de094c5428b4901b22e22003c0a700120564019801d0536002c994806b000e1c94008400b806e021a004c0a703ea001401e808501da014c033803925ed0016144806500de00145b78253150a08c401481fb101220ec3e8900b17124acc55e8b48800b0a84144829500ca0024013800b05e2017c04f804d000a0254010800d050a09bc222801a80170a2400982a1010a0a54004802719c6470405381f501fe0fe4017400980de0a242df8029051e04245bf8009003a2f5c28382f1051200a4004801d00de16fc14a805f093e013426a80950286002a004c06f0b7e0a3c5bf8109059a26642db829500ca056c25d8051018a0bc497a82e920723fcc02780cd019e00d41d6800b0012035c2ce8639026a020a014c2890052004e00980a680530a840428ce323820a5403280a701fe07d41fc8029005f0a54017849c80570a5c141822102a100961519005007100060a6814502b20a840ce922507ca030c8d08033099e306c0df80008033009c68e84150055005600c80150e4a0092001c075053e000a043c089016102160c980b080fb05fc05840018002039a03bc0011ba9015602a80b080e71474058406b8002374a034c3ed0161019e1ed80b080c30ac4058405fa3d602c202cccab0161015e77180b080a742f4058404da9a602c2025cadd0161012607080b0808b0f5c0584041800236ca01fd0d5016100ee07280b0807300046e24037a63602c2019c0011b9500be0008f94805b0acc058402b800236d2013c0011b7100960008db680470b4405840218002378200fc0011a09006e0008d5c803300046dd4015800236f2008c0011b9900360008ddc801700046ed4009800236b2002c0011bb1000e14e800100060ddc0028009063e002c1b4837505260d5c6df89c700ae0074035800d00dd0026000800306ee0014005837508060da41498dbf00123742006c0a9005e2a04283811c80170ddc0028357075a0f141ba8369015201bc166800b023a0f7c41d8b450fa22a545ab90bf051d002e542802716922e441aa8b6f04620cf41dc8685170d001600080050526000c1ba836906ae003402b8dbf018e002a006c00106ea001414983690e8e00340058dbe801b00043a3804d172500160cc837506d20a4c1ab80050632000402b8dbf014e0074005c11d016e005a002c0050526001a002c00105260dd41b480050e8e00246df400585260c0418b802d0009002605480010e4e377a003c0011ba100160008d871b5e35646e98dcd09320092001c29d06ea0ddc1ab80510002061c05882c106d20dd41bb828705260074054806f1b5a37646ed8d092692092c2cb91df0c7201747628b6f12ee2d245c882530aaa0102000c0a3003609640018037003e0854006800500021e6402582d500e60ca2000c259000600dc00f8159211a09743f88807001a001c68e800500020ca4692803f04161a249b4823322ba0e9c00a80b107e6027416080188003007c0ac8259000600dc10a800d000e3474335800917ea0e9c00883bf01da03f400580b104a2029c050854100021d240dd902b1656016200fc00d0006001412c832b0f460cba00dc037000e34ca006c0a304b2000c002800d02b20cbc1458037000e347400d94d5014e028404884512a364bf200dc259001a0564145803723863d0c12f87f10ffa000c01b80071a3a00146868d15139634b2006c0a300190066a2388df1a5d00360068259000600dc15180050f3209dc1678019000600dc0038d1d017652bc72580f9150d00660068259000600dc1518007000a1e6416083728023000c12c8037007900360068259000600dc15180071a3a02ec053809100462a1a006c259000600dc1518007008a) (q (ReplayFast.packedGroup 2 0x1e5c03b8008800f000c1ba8001014e090c0ae806d003a01641448081014a001c4fc839b089a19dc729400784860ae402c89a9000e0ccc19481b30cea01143b38060800f01b4121801d00aa002a002c003281a029a000c00500060dd414b82a1051600fc053801d099a1324121806d0012001c006814d1836) (ReplayFast.packedGroup 1 0xc00082970065000e000800306ea029c00e806d000a001c14a828303423aec60b807b0011001e002800100060dd4053824302ba01b400e80071d76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34715 : (runProg 6 (evenMask 217) (s34715,get4 s34715 0) p34715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h96 h98 h100 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z730 15),(R Z4612 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,(R Z5619 u102 102),Z1789,Z1789⟩,⟨(R Z2777 u22 22),(R (R Z7434 u34 34) u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3719,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z969,(R (R Z4940 u22 22) u86 86),Z969,Z969⟩,⟨Z2105,(R Z5811 u102 102),Z2105,Z2105⟩,⟨Z2961,(R (R (R Z7754 u34 34) u44 44) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z3911 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1315 90),(R Z5147 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2355,(R (R Z6738 u34 34) u98 98),Z2355,Z2355⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z588 u44 44),(R (R Z4284 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1454,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1454,Z1454⟩,⟨(R u49 Z2550 49),Z7008,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4700,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R (R Z5713 u96 96) u100 100),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R (R Z7594 u34 34) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4987,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2189,(R (R Z6063 u34 34) u98 98),Z2189,Z2189⟩,⟨Z3018,(R (R Z7787 u44 44) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1331 90),Z5183,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2371,(R Z6824 u44 44),Z2371,Z2371⟩,Z3188⟩,⟨⟨Z615,Z4320,Z615,Z615⟩,⟨Z1493,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2622 113),(R (R (R Z7133 u34 34) u98 98) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z789 79),(R (R Z4787 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1933,(R Z5746 u96 96),Z1933,Z1933⟩,⟨(R (R Z2882 u24 24) u40 40),Z7654,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R (R Z5073 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2238,(R (R Z6455 u34 34) u98 98),Z2238,Z2238⟩,Z3080⟩,⟨⟨(R Z485 u26 26),(R (R Z4126 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1364,(R (R Z5325 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u104 Z2497 104),(R Z6852 u110 110),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3225⟩,⟨⟨(R u79 Z659 79),(R Z4444 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1533 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2669 u20 20),(R Z7244 u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4869 u102 102) u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2064 104),(R (R Z5773 u100 100) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7723 u44 44) u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3862,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),Z5101,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2319,(R (R Z6561 u34 34) u98 98),Z2319,Z2319⟩,Z3110⟩,⟨⟨(R u79 Z544 79),(R (R Z4256 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5355 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3251 127)⟩,⟨⟨Z702,(R (R Z4520 u96 96) u102 102),Z702,Z702⟩,⟨Z1629,(R (R Z5464 u100 100) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z7290,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z4632,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1810,Z5628,Z1810,Z1810⟩,⟨Z2790,(R (R (R Z7449 u34 34) u98 98) u110 110),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4944 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2130 u106 106),(R Z5819 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2988 u26 26),(R (R Z7758 u34 34) u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z3986 u22 22) u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1319 90),(R Z5153 u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2359,(R Z6759 u44 44),Z2359,Z2359⟩,(R u127 Z3151 127)⟩,⟨⟨Z600,(R (R Z4292 u22 22) u86 86),Z600,Z600⟩,⟨Z1470,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2574 113),(R (R Z7058 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4728,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R (R Z5717 u96 96) u102 102),Z1894,Z1894⟩,⟨(R u127 Z2841 127),(R Z7638 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨Z1038,(R (R Z5003 u96 96) u102 102),Z1038,Z1038⟩,⟨(R Z2214 u44 44),Z6186,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7843 u44 44) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4058 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1335 90),Z5190,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6835 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3196⟩,⟨⟨(R u15 Z621 15),Z4340,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R (R Z5393 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2633 113),(R Z7141 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4791 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5751 u96 96),Z1977,Z1977⟩,⟨Z2886,(R Z7684 u110 110),Z2886,Z2886⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3829,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),(R (R (R Z5078 u22 22) u86 86) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2275,(R (R Z6535 u34 34) u98 98),Z2275,Z2275⟩,(R Z3092 u44 44)⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,⟨Z1381,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1381,Z1381⟩,⟨(R u49 Z2509 49),(R (R Z6874 u44 44) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R Z3229 u110 110)⟩,⟨⟨Z677,Z4456,Z677,Z677⟩,⟨Z1553,(R (R Z5410 u22 22) u86 86),Z1553,Z1553⟩,⟨(R Z2673 u20 20),(R (R Z7251 u34 34) u98 98),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3412⟩⟩,⟨⟨⟨Z148,Z3686,Z148,Z148⟩,⟨(R u90 Z910 90),Z4894,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5786 u100 100),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u49 Z2927 49),(R Z7728 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1247,Z5123,Z1247,Z1247⟩,⟨Z2341,(R (R Z6567 u34 34) u98 98),Z2341,Z2341⟩,Z3114⟩,⟨⟨(R u79 Z555 79),(R (R Z4266 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5360 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2534 113),(R Z6978 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3256 127)⟩,⟨⟨Z709,(R Z4568 u100 100),Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5471 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7333 u34 34) u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4656 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R (R Z5656 u96 96) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7479 u44 44) u110 110),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1006 84),(R (R Z4948 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2135,(R Z5846 u106 106),Z2135,Z2135⟩,⟨Z2992,(R (R (R Z7762 u34 34) u44 44) u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z411 1),Z4002,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1323 90),(R Z5160 u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2363,(R Z6788 u44 44),Z2363,Z2363⟩,(R u127 Z3162 127)⟩,⟨⟨Z605,(R (R Z4300 u22 22) u86 86),Z605,Z605⟩,⟨Z1479,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1479,Z1479⟩,⟨(R u49 Z2595 49),(R (R Z7108 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3598,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R Z4742 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R (R Z5722 u96 96) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R (R Z7643 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3774,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1063,(R (R Z5014 u100 100) u106 106),Z1063,Z1063⟩,⟨Z2223,(R (R Z6254 u34 34) u98 98),Z2223,Z2223⟩,(R u127 Z3056 127)⟩,⟨⟨Z455,(R Z4086 u102 102),Z455,Z455⟩,⟨(R u90 Z1339 90),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6842 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3208⟩,⟨⟨Z643,Z4356,Z643,Z643⟩,⟨Z1504,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1504,Z1504⟩,⟨Z2645,Z7227,Z2645,Z2645⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4796 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5756 u100 100) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7691 u34 34) u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1158 88),(R (R Z5082 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2290 u100 100) u106 106),(R (R Z6547 u34 34) u98 98),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R Z3097 u44 44)⟩,⟨⟨(R Z507 u106 106),(R Z4164 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1390,(R (R Z5346 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6884,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3237 63)⟩,⟨⟨Z683,(R Z4476 u100 100),Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5414 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2688 84),(R (R Z7255 u34 34) u98 98),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3434⟩⟩,⟨⟨⟨Z159,Z3701,Z159,Z159⟩,⟨(R Z938 u20 20),(R Z4910 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5798 u102 102) u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2943 113),(R (R (R Z7737 u34 34) u98 98) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z364,Z3879,Z364,Z364⟩,⟨(R Z1259 u26 26),(R (R Z5138 u96 96) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2345 u110 110),Z6714,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3119⟩,⟨⟨Z565,(R (R (R Z4271 u22 22) u86 86) u96 96),Z565,Z565⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2538 113),(R (R Z6992 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z719 u110 110),(R Z4580 u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5598 u96 96) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7356 u34 34) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4676,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z5708 u96 96) u100 100) u102 102),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨(R u63 Z2808 63),(R (R Z7588 u34 34) u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3749,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1010 84),(R Z4956 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2155,(R (R Z5915 u34 34) u98 98),Z2155,Z2155⟩,⟨(R u90 Z3004 90),(R (R Z7766 u34 34) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),Z4020,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1327 90),(R Z5173 u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2367,(R Z6814 u110 110),Z2367,Z2367⟩,(R u127 Z3166 127)⟩,⟨⟨Z610,(R (R Z4307 u22 22) u86 86),Z610,Z610⟩,⟨Z1483,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1483,Z1483⟩,⟨(R u49 Z2607 49),(R (R Z7128 u34 34) u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R (R Z5735 u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,(R (R (R Z7648 u34 34) u98 98) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R Z273 u22 22),Z3800,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1071 u86 86),(R Z5027 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2230,(R (R Z6410 u34 34) u98 98),Z2230,Z2230⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z480 u26 26),Z4104,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1349,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1349,Z1349⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6846 u34 34) u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3216⟩,⟨⟨(R u79 Z648 79),Z4424,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2655,Z7235,Z2655,Z2655⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z864,Z4837,Z864,Z864⟩,⟨(R u104 Z2010 104),(R (R Z5760 u100 100) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2900 88),(R (R Z7695 u34 34) u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z5086 u22 22) u86 86),Z1168,Z1168⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R (R Z6555 u34 34) u98 98) u110 110),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3105⟩,⟨⟨(R u15 Z524 15),Z4180,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1400,(R (R Z5351 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u113 Z2526 113),(R (R Z6907 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3247 63)⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨Z1618,(R Z5443 u96 96),Z1618,Z1618⟩,⟨(R u49 Z2701 49),(R Z7284 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3445⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3708,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z949 84),Z4918,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2086,(R Z5803 u102 102),Z2086,Z2086⟩,⟨(R u113 Z2953 113),(R (R (R Z7743 u34 34) u44 44) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3883,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),(R Z5142 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2351,(R Z6727 u110 110),Z2351,Z2351⟩,Z3123⟩,⟨⟨Z579,(R (R (R Z4276 u22 22) u86 86) u100 100),Z579,Z579⟩,⟨(R u90 Z1436 90),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2543 49),(R (R Z6998 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z723 u110 110),(R Z4600 u102 102),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1773,(R (R Z5608 u100 100) u102 102),Z1773,Z1773⟩,⟨Z2756,(R (R Z7360 u34 34) u98 98),Z2756,Z2756⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R Z4620 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R Z5622 u102 102),Z1791,Z1791⟩,⟨(R Z2778 u22 22),(R (R Z7444 u34 34) u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u84 Z184 84),Z3721,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2107,(R Z5814 u102 102),Z2107,Z2107⟩,⟨Z2965,(R (R (R Z7755 u34 34) u98 98) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z393 88),Z3922,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1316 90),(R (R Z5148 u100 100) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2356,(R Z6744 u110 110),Z2356,Z2356⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1455,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1455,Z1455⟩,⟨(R u113 Z2568 113),(R (R Z7027 u44 44) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R (R Z5714 u96 96) u100 100),Z1886,Z1886⟩,⟨(R u127 Z2834 127),(R (R Z7595 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1020 84),Z4988,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2210 u44 44),Z6098,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3024 63),(R Z7809 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1332 90),Z5186,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2372,(R Z6825 u110 110),Z2372,Z2372⟩,Z3192⟩,⟨⟨Z616,Z4324,Z616,Z616⟩,⟨Z1494,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2623 113),(R (R Z7134 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1934,(R Z5747 u96 96),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7656 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3826,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1141,(R (R Z5075 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2240,(R (R Z6494 u34 34) u98 98),Z2240,Z2240⟩,Z3084⟩,⟨⟨Z486,(R (R Z4127 u22 22) u86 86),Z486,Z486⟩,⟨Z1366,(R (R Z5326 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u104 Z2498 104),(R Z6859 u110 110),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z3226 u110 110)⟩,⟨⟨(R u79 Z660 79),Z4448,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R (R Z5407 u22 22) u86 86),Z1536,Z1536⟩,⟨(R Z2670 u20 20),Z7246,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3395⟩⟩,⟨⟨⟨Z139,Z3682,Z139,Z139⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4870 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2065 104),(R Z5779 u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2912,(R Z7724 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5116 u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2338,(R (R Z6562 u34 34) u98 98),Z2338,Z2338⟩,Z3111⟩,⟨⟨(R u79 Z545 79),(R (R Z4262 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5356 u22 22) u86 86) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z6961 u34 34) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z703,(R Z4551 u96 96),Z703,Z703⟩,⟨(R Z1630 u24 24),(R Z5465 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),(R (R Z7297 u34 34) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4636,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1811,(R Z5635 u106 106),Z1811,Z1811⟩,⟨(R Z2800 u102 102),(R (R Z7450 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3735,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5822 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2989 u26 26),(R (R (R (R Z7759 u34 34) u44 44) u98 98) u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z3988 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1320 90),(R Z5156 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2360,Z6761,Z2360,Z2360⟩,(R u127 Z3152 127)⟩,⟨⟨Z601,(R (R Z4294 u22 22) u86 86),Z601,Z601⟩,⟨Z1471,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2576 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4733,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z7639 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R Z1045 u22 22),(R Z5008 u96 96),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2217,(R (R Z6194 u34 34) u98 98),Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R (R Z7844 u44 44) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4059 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1336 90),Z5191,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6837,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3197⟩,⟨⟨(R u15 Z622 15),(R Z4344 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R (R Z5394 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2634 113),(R (R Z7163 u44 44) u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1998 u40 40),(R (R Z5753 u100 100) u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2888 104),Z7687,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨(R Z1153 u24 24),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2278,(R (R Z6538 u34 34) u98 98),Z2278,Z2278⟩,(R Z3094 u44 44)⟩,⟨⟨(R u90 Z497 90),(R Z4152 u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1382,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1382,Z1382⟩,⟨(R u49 Z2510 49),(R Z6876 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3233 63)⟩,⟨⟨Z679,Z4460,Z679,Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5411 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2680 84),(R (R (R Z7252 u34 34) u44 44) u98 98),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3417⟩⟩,⟨⟨⟨Z152,Z3688,Z152,Z152⟩,⟨Z917,Z4903,Z917,Z917⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R Z5789 u102 102) u106 106),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2930 49),Z7730,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z3874,Z349,Z349⟩,⟨Z1248,Z5125,Z1248,Z1248⟩,⟨(R Z2342 u110 110),Z6670,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3116⟩,⟨⟨(R u79 Z556 79),(R (R Z4267 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1423 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2535 113),(R (R Z6982 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z711,(R Z4572 u100 100),Z711,Z711⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5475 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7343 u34 34) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4660 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R Z5657 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7567,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3742,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4949 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2142,(R Z5847 u106 106),Z2142,Z2142⟩,⟨(R u90 Z2995 90),(R (R (R Z7763 u34 34) u98 98) u110 110),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),(R Z5161 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2364,(R Z6789 u110 110),Z2364,Z2364⟩,(R u127 Z3163 127)⟩,⟨⟨Z606,(R (R Z4302 u22 22) u86 86),Z606,Z606⟩,⟨Z1480,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1480,Z1480⟩,⟨(R u49 Z2596 49),(R Z7114 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4747,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,(R (R Z5723 u96 96) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R (R Z7644 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3793,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1064,(R Z5017 u100 100),Z1064,Z1064⟩,⟨Z2224,(R (R Z6255 u34 34) u98 98),Z2224,Z2224⟩,(R u127 Z3057 127)⟩,⟨⟨Z459,(R Z4088 u102 102),Z459,Z459⟩,⟨(R u90 Z1340 90),(R (R (R Z5317 u22 22) u86 86) u100 100),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6843 u34 34) u44 44) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3210⟩,⟨⟨(R u79 Z645 79),Z4360,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1510,Z1510⟩,⟨Z2647,(R (R Z7228 u34 34) u98 98),Z2647,Z2647⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3660,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4797 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R (R Z5757 u100 100) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2897 104),(R (R (R Z7692 u34 34) u44 44) u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1159 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2291 u106 106),(R (R (R Z6550 u34 34) u44 44) u98 98),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3099⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨Z1392,(R (R Z5348 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6889,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3238 63)⟩,⟨⟨Z688,Z4484,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5415 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2691 84),(R (R Z7256 u34 34) u98 98),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3436⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3703,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z4911 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R Z5799 u102 102) u106 106),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z7738 u34 34) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3880,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),(R (R Z5139 u96 96) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2347,Z6720,Z2347,Z2347⟩,Z3120⟩,⟨⟨Z568,(R (R (R Z4272 u22 22) u86 86) u96 96),Z568,Z568⟩,⟨Z1430,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1430,Z1430⟩,⟨(R u113 Z2540 113),(R (R Z6993 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z720 u110 110),(R Z4588 u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5599 u96 96) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),(R (R (R Z7357 u34 34) u44 44) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4684,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R Z5709 u96 96) u100 100),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R (R Z7591 u34 34) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1012 84),Z4965,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z5990 u34 34) u98 98),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u90 Z3006 90),(R (R Z7767 u34 34) u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4024 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1328 90),(R Z5174 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2368,Z6817,Z2368,Z2368⟩,Z3175⟩,⟨⟨Z612,(R (R Z4308 u22 22) u86 86),Z612,Z612⟩,⟨Z1490,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2609 49),(R (R Z7129 u34 34) u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R Z4757 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1922 u102 102),(R (R Z5736 u96 96) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2870,(R (R Z7649 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z275,Z3813,Z275,Z275⟩,⟨(R Z1072 u86 86),(R Z5039 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2235,(R (R Z6411 u34 34) u98 98),Z2235,Z2235⟩,Z3068⟩,⟨⟨(R Z482 u26 26),Z4108,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1355,(R (R Z5321 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2477 u44 44),(R (R Z6847 u34 34) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3218⟩,⟨⟨(R u79 Z656 79),(R Z4432 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5402 u22 22) u86 86) u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2659,Z7236,Z2659,Z2659⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4850 u96 96) u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2013 104),(R Z5764 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z7696 u34 34) u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,(R (R Z5087 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2295,(R (R Z6557 u34 34) u98 98),Z2295,Z2295⟩,Z3107⟩,⟨⟨(R u15 Z531 15),Z4188,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1401,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1401,Z1401⟩,⟨(R u113 Z2527 113),(R Z6913 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z692,Z4504,Z692,Z692⟩,⟨Z1625,(R (R Z5454 u96 96) u100 100),Z1625,Z1625⟩,⟨(R u49 Z2705 49),(R Z7285 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3446⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3710,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z950 84),Z4919,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2087,(R Z5806 u102 102),Z2087,Z2087⟩,⟨(R u113 Z2955 113),(R (R (R Z7744 u34 34) u98 98) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1267 90),(R Z5143 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2352,Z6728,Z2352,Z2352⟩,Z3124⟩,⟨⟨Z582,(R (R (R Z4278 u22 22) u86 86) u102 102),Z582,Z582⟩,⟨(R u84 Z1440 84),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2545 49),(R (R Z6999 u34 34) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z726 15),(R Z4604 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,(R (R Z5610 u100 100) u106 106),Z1786,Z1786⟩,⟨Z2767,(R (R Z7361 u34 34) u98 98),Z2767,Z2767⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R Z4624 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,(R Z5623 u102 102),Z1808,Z1808⟩,⟨(R Z2779 u22 22),(R (R Z7445 u34 34) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z189 u100 100),Z3722,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1000 84),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2108,(R Z5815 u102 102),Z2108,Z2108⟩,⟨Z2977,(R (R Z7756 u34 34) u98 98),Z2977,Z2977⟩⟩,⟨⟨(R u104 Z394 104),Z3976,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1317 90),(R (R Z5150 u100 100) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2357,Z6752,Z2357,Z2357⟩,(R u63 Z3137 63)⟩,⟨⟨Z593,(R (R (R Z4288 u22 22) u86 86) u106 106),Z593,Z593⟩,⟨Z1464,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1464,Z1464⟩,⟨(R u113 Z2569 113),(R Z7031 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z757 79),Z4712,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1892,(R (R Z5715 u96 96) u100 100),Z1892,Z1892⟩,⟨(R u127 Z2837 127),(R (R Z7623 u44 44) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1023,(R Z4991 u96 96),Z1023,Z1023⟩,⟨(R Z2211 u44 44),(R (R Z6130 u34 34) u98 98),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7833 u44 44) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),Z5187,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6829 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3194⟩,⟨⟨Z617,(R Z4332 u100 100),Z617,Z617⟩,⟨Z1495,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1495,Z1495⟩,⟨(R u113 Z2624 113),(R (R Z7135 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3324⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3642,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z793 79),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1944,(R Z5748 u96 96),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7682 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3827,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1142,(R (R Z5076 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2241,(R (R Z6495 u34 34) u98 98),Z2241,Z2241⟩,Z3086⟩,⟨⟨(R u90 Z488 90),(R (R Z4128 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1367,(R (R Z5340 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2499,(R Z6870 u110 110),Z2499,Z2499⟩,(R Z3227 u110 110)⟩,⟨⟨Z669,Z4452,Z669,Z669⟩,⟨(R u90 Z1545 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2671 u20 20),(R (R Z7248 u34 34) u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3397⟩⟩,⟨⟨⟨Z141,Z3683,Z141,Z141⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4874 u102 102),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u104 Z2066 104),(R Z5783 u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2920 49),(R Z7725 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5118 u102 102),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2339,(R (R Z6563 u34 34) u98 98),Z2339,Z2339⟩,Z3112⟩,⟨⟨(R u79 Z550 79),(R (R Z4263 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5357 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2532 113),Z6971,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z705,(R (R Z4556 u100 100) u102 102),Z705,Z705⟩,⟨(R Z1631 u24 24),(R Z5469 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R (R Z7322 u34 34) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R Z5636 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2801 u86 86),(R (R Z7451 u34 34) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3738,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1004 84),(R (R Z4946 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2133 u106 106),Z5824,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u26 26),(R (R (R Z7760 u34 34) u44 44) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,⟨(R u90 Z1321 90),(R (R Z5158 u102 102) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2361,(R (R Z6769 u34 34) u98 98),Z2361,Z2361⟩,(R u127 Z3153 127)⟩,⟨⟨Z602,(R (R Z4296 u22 22) u86 86),Z602,Z602⟩,⟨Z1473,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1473,Z1473⟩,⟨(R Z2593 u98 98),(R (R Z7097 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨(R u15 Z762 15),(R (R Z4735 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R (R Z5719 u96 96) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z7641,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z262,Z3767,Z262,Z262⟩,⟨(R Z1046 u22 22),(R Z5010 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2218,(R (R Z6195 u34 34) u98 98),Z2218,Z2218⟩,(R u127 Z3050 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4060 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1337 90),(R (R Z5314 u22 22) u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6839 u34 34) u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3200⟩,⟨⟨(R u15 Z630 15),Z4348,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1500,(R (R Z5395 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2635 113),(R Z7183 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4793 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R (R (R Z5754 u100 100) u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),(R (R Z7688 u34 34) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1154 u24 24),(R (R Z5080 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2287,(R (R Z6539 u34 34) u98 98),Z2287,Z2287⟩,(R Z3095 u44 44)⟩,⟨⟨(R u90 Z499 90),(R Z4156 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1388,(R (R Z5344 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R Z6879 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3234 63)⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5412 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2682 84),(R (R (R Z7253 u34 34) u98 98) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3418⟩⟩,⟨⟨⟨Z154,Z3697,Z154,Z154⟩,⟨Z934,(R (R Z4905 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5796 u102 102) u106 106),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z7735 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨(R Z1256 u26 26),(R Z5131 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2343 u110 110),Z6710,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3117⟩,⟨⟨(R u79 Z557 79),(R (R Z4268 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1424 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2536 113),(R Z6987 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z714,(R Z4576 u100 100),Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5479 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7353 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4664 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,(R Z5692 u106 106),Z1828,Z1828⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7568 u34 34) u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4950 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2143,Z5863,Z2143,Z2143⟩,⟨(R u90 Z2998 90),(R (R (R Z7764 u34 34) u98 98) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4012 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1325 90),(R Z5162 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2365,(R (R Z6808 u34 34) u98 98),Z2365,Z2365⟩,(R u127 Z3164 127)⟩,⟨⟨Z607,(R (R Z4304 u22 22) u86 86),Z607,Z607⟩,⟨Z1481,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R (R Z7118 u34 34) u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),Z4750,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R (R Z5724 u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,(R (R Z7646 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R Z271 u22 22),Z3794,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1065,(R Z5019 u100 100),Z1065,Z1065⟩,⟨Z2225,(R (R Z6310 u34 34) u98 98),Z2225,Z2225⟩,(R u127 Z3061 127)⟩,⟨⟨Z463,Z4092,Z463,Z463⟩,⟨Z1341,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1341,Z1341⟩,⟨Z2454,(R (R (R Z6844 u34 34) u98 98) u110 110),Z2454,Z2454⟩,Z3212⟩,⟨⟨(R u79 Z646 79),Z4368,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨Z2652,Z7229,Z2652,Z2652⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4798 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5758 u100 100) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2898 88),(R (R (R Z7693 u34 34) u98 98) u110 110),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 Z1161 88),(R (R Z5084 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R (R Z6551 u34 34) u44 44) u98 98),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3100⟩,⟨⟨(R u15 Z518 15),Z4172,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5349 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R (R Z6891 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3241 63)⟩,⟨⟨Z689,(R Z4486 u106 106),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5416 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),(R Z7260 u44 44),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3706,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R Z4914 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R (R Z5800 u102 102) u106 106),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z7739 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3881,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R Z5140 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2349,(R (R Z6721 u34 34) u98 98),Z2349,Z2349⟩,Z3121⟩,⟨⟨Z573,(R (R (R Z4274 u22 22) u86 86) u100 100),Z573,Z573⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2541,(R (R (R Z6996 u34 34) u44 44) u98 98),Z2541,Z2541⟩,Z3264⟩,⟨⟨(R Z721 u110 110),(R Z4592 u102 102),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1765,(R (R Z5601 u96 96) u106 106),Z1765,Z1765⟩,⟨Z2750,(R (R (R Z7358 u34 34) u98 98) u110 110),Z2750,Z2750⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R (R (R Z5710 u96 96) u100 100) u106 106),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R (R Z7592 u34 34) u44 44) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4981 u100 100),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R Z2158 u34 34) u44 44),(R (R Z5991 u34 34) u98 98),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u90 Z3009 90),(R (R Z7768 u34 34) u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4028,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1329 90),(R Z5175 u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2369,(R (R Z6819 u34 34) u98 98),Z2369,Z2369⟩,Z3177⟩,⟨⟨Z613,(R (R Z4310 u22 22) u86 86),Z613,Z613⟩,⟨Z1491,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2610 49),(R (R Z7131 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R (R Z4784 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R (R Z5737 u96 96) u106 106),Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R (R Z7650 u34 34) u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z284,Z3814,Z284,Z284⟩,⟨(R Z1074 u86 86),(R Z5040 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2236,(R (R Z6453 u34 34) u98 98),Z2236,Z2236⟩,Z3071⟩,⟨⟨(R Z483 u26 26),Z4112,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1356,(R (R Z5323 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2478 u40 40),Z6848,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3221⟩,⟨⟨(R u79 Z657 79),(R Z4436 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5404 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2661,Z7237,Z2661,Z2661⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4855 u96 96),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2015,(R (R Z5769 u100 100) u106 106),Z2015,Z2015⟩,⟨(R u88 Z2903 88),(R Z7701 u110 110),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5091 u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2300,(R (R Z6558 u34 34) u98 98),Z2300,Z2300⟩,Z3108⟩,⟨⟨(R u79 Z539 79),(R (R Z4254 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1404,Z1404⟩,⟨(R u113 Z2528 113),Z6914,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z694,Z4506,Z694,Z694⟩,⟨(R Z1627 u24 24),(R (R Z5455 u96 96) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z7287 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3451⟩⟩,⟨⟨⟨Z172,Z3716,Z172,Z172⟩,⟨(R u84 Z951 84),(R (R Z4937 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2102,(R Z5807 u102 102),Z2102,Z2102⟩,⟨(R u113 Z2956 113),(R (R Z7745 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3885,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1268 90),(R Z5144 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2353,Z6731,Z2353,Z2353⟩,(R u63 Z3125 63)⟩,⟨⟨Z586,(R (R (R Z4280 u22 22) u86 86) u102 102),Z586,Z586⟩,⟨Z1447,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R Z7000 u34 34) u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z727 15),(R Z4606 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,(R Z5611 u100 100),Z1787,Z1787⟩,⟨(R Z2775 u22 22),Z7423,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,(R Z5624 u102 102),Z1809,Z1809⟩,⟨Z2781,(R (R (R Z7448 u34 34) u44 44) u98 98),Z2781,Z2781⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2109,(R Z5818 u106 106),Z2109,Z2109⟩,⟨(R Z2987 u26 26),(R (R Z7757 u34 34) u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3980,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1318 90),(R Z5152 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2358,(R (R Z6754 u34 34) u98 98),Z2358,Z2358⟩,(R u63 Z3140 63)⟩,⟨⟨Z595,(R (R Z4290 u22 22) u86 86),Z595,Z595⟩,⟨Z1465,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2572 113),(R (R Z7043 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4720,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,(R (R Z5716 u96 96) u100 100),Z1893,Z1893⟩,⟨(R u127 Z2840 127),(R (R Z7633 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1037,(R (R Z5002 u96 96) u100 100),Z1037,Z1037⟩,⟨(R Z2212 u44 44),(R (R Z6131 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7838 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),Z5188,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6833,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3195⟩,⟨⟨Z618,(R Z4336 u102 102),Z618,Z618⟩,⟨Z1496,(R (R Z5391 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2632 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3644,Z88,Z88⟩,⟨(R Z810 u96 96),(R (R (R Z4790 u22 22) u86 86) u102 102),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5750 u96 96),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7683 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3828,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2274,(R (R Z6534 u34 34) u98 98),Z2274,Z2274⟩,Z3089⟩,⟨⟨(R u90 Z491 90),Z4132,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1369,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1369,Z1369⟩,⟨(R Z2503 u110 110),Z6873,(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R Z3228 u110 110)⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5409 u22 22) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2672 u20 20),(R (R Z7249 u34 34) u98 98),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3399⟩⟩,⟨⟨⟨Z146,Z3684,Z146,Z146⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4875 u102 102),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u104 Z2076 104),(R Z5785 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2921 49),(R Z7726 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R Z5120 u106 106),Z1235,Z1235⟩,⟨Z2340,(R (R Z6566 u34 34) u98 98),Z2340,Z2340⟩,Z3113⟩,⟨⟨(R u79 Z551 79),(R (R Z4264 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5359 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2533 113),(R (R Z6972 u34 34) u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z708,(R Z4560 u100 100),Z708,Z708⟩,⟨Z1659,(R Z5470 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2732 113),Z7332,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4648,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R Z5655 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7466,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3739,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1005 84),(R (R Z4947 u22 22) u86 86),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2134 u106 106),(R Z5843 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2991 u26 26),(R (R (R Z7761 u34 34) u44 44) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z408 1),Z4000,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1322 90),(R Z5159 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2362,(R (R Z6783 u34 34) u98 98),Z2362,Z2362⟩,(R u127 Z3154 127)⟩,⟨⟨Z604,(R (R Z4298 u22 22) u86 86),Z604,Z604⟩,⟨Z1478,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1478,Z1478⟩,⟨Z2594,Z7107,Z2594,Z2594⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4740 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R (R Z5721 u96 96) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z7642,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z265,Z3773,Z265,Z265⟩,⟨(R Z1048 u22 22),(R (R Z5012 u100 100) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2219,(R (R Z6253 u34 34) u98 98),Z2219,Z2219⟩,(R u127 Z3051 127)⟩,⟨⟨(R u65 Z452 65),Z4074,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1338 90),(R (R Z5315 u22 22) u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6840 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3201⟩,⟨⟨(R u15 Z634 15),Z4352,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5396 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2636 113),(R (R Z7217 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4795 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5755 u100 100) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),(R (R Z7689 u34 34) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1156 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z6546 u34 34) u98 98),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u90 Z502 90),Z4160,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1389,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6881,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3235 63)⟩,⟨⟨Z682,(R Z4470 u96 96),Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5413 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2686 84),(R (R Z7254 u34 34) u98 98),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3432⟩⟩,⟨⟨⟨Z156,Z3699,Z156,Z156⟩,⟨Z935,Z4908,Z935,Z935⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5797 u102 102) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z7736 u34 34) u44 44) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨(R Z1257 u26 26),Z5135,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2344 u110 110),Z6713,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3118⟩,⟨⟨Z562,(R (R (R Z4270 u22 22) u86 86) u96 96),Z562,Z562⟩,⟨(R u84 Z1428 84),(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2537 113),(R Z6988 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z718,(R Z4578 u100 100),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5504,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7354 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3542,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4672 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),Z5706,(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,⟨Z2806,(R (R Z7578 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z3747,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R Z4951 u22 22) u86 86),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2146,Z5869,Z2146,Z2146⟩,⟨Z3002,(R (R (R Z7765 u34 34) u98 98) u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z420 1),(R Z4016 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1326 90),(R Z5164 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2366,Z6812,Z2366,Z2366⟩,(R u127 Z3165 127)⟩,⟨⟨Z609,(R (R Z4306 u22 22) u86 86),Z609,Z609⟩,⟨Z1482,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R Z7123 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R (R Z4752 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R Z5731 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R (R (R Z7647 u34 34) u44 44) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R Z272 u22 22),Z3799,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1070 u86 86),(R Z5025 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2229,(R (R Z6311 u34 34) u98 98),Z2229,Z2229⟩,(R u127 Z3062 127)⟩,⟨⟨Z472,(R Z4096 u106 106),Z472,Z472⟩,⟨Z1343,(R (R Z5319 u22 22) u86 86),Z1343,Z1343⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6845 u34 34) u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3214⟩,⟨⟨(R u79 Z647 79),Z4422,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2653,(R Z7234 u110 110),Z2653,Z2653⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4829 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5759 u100 100) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2899 104),(R (R Z7694 u34 34) u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3849,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1162 88),(R (R Z5085 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2293 u100 100),(R (R (R Z6554 u34 34) u98 98) u110 110),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3101⟩,⟨⟨(R u15 Z519 15),Z4176,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5350 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6896 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3244 63)⟩,⟨⟨Z690,Z4490,Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5417 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R Z7283 u44 44) u110 110),Z2700,Z2700⟩,Z3439⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3707,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z948 84),Z4917,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2084,(R (R Z5801 u102 102) u106 106),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R Z7740 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3882,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),(R (R Z5141 u96 96) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2350,(R Z6726 u44 44),Z2350,Z2350⟩,Z3122⟩,⟨⟨Z577,(R (R (R Z4275 u22 22) u86 86) u100 100),Z577,Z577⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2542 49),(R (R (R Z6997 u34 34) u98 98) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z722 u110 110),(R (R Z4596 u102 102) u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1770,(R Z5607 u96 96),Z1770,Z1770⟩,⟨Z2753,(R (R Z7359 u34 34) u98 98),Z2753,Z2753⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z752 79),Z4696,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,(R (R Z5712 u96 96) u100 100),Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R (R (R Z7593 u34 34) u98 98) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4982 u102 102),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z6062 u34 34) u98 98),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R Z3012 u106 106),(R Z7783 u110 110),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1330 90),(R Z5177 u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2370,Z6820,Z2370,Z2370⟩,Z3186⟩,⟨⟨Z614,(R (R Z4312 u22 22) u86 86),Z614,Z614⟩,⟨Z1492,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2621 113),(R (R (R Z7132 u34 34) u44 44) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R (R Z4786 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1932,(R Z5742 u96 96),Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R (R Z7651 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z294 u86 86),Z3817,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1075,Z5052,Z1075,Z1075⟩,⟨Z2237,(R (R Z6454 u34 34) u98 98),Z2237,Z2237⟩,Z3075⟩,⟨⟨(R Z484 u26 26),(R (R Z4125 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1362,(R (R Z5324 u22 22) u86 86),Z1362,Z1362⟩,⟨(R (R Z2479 u40 40) u44 44),Z6850,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R Z3224 u110 110)⟩,⟨⟨(R u79 Z658 79),Z4440,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1532 90),(R (R Z5405 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2664,(R (R Z7238 u34 34) u98 98),Z2664,Z2664⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4859 u100 100) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2029,(R (R Z5770 u100 100) u106 106),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7703,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3861,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5095 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2318,(R (R Z6559 u34 34) u98 98),Z2318,Z2318⟩,Z3109⟩,⟨⟨(R u79 Z543 79),(R (R Z4255 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2529 113),(R (R Z6922 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z695,(R (R Z4518 u96 96) u102 102),Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z5463 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z7289 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3718,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z952 84),(R (R Z4939 u22 22) u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2104,(R Z5810 u102 102),Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R (R Z7746 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3886,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1287,(R Z5146 u96 96),Z1287,Z1287⟩,⟨Z2354,Z6737,Z2354,Z2354⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z587 u44 44),(R (R Z4282 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1452,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z7005 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z728 15),(R Z4608 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R Z5615 u100 100),Z1788,Z1788⟩,⟨(R Z2776 u22 22),(R (R Z7424 u34 34) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34715 ok34715)
