import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s25622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 1098993765584617532) (lf 57349)) (node (lf 16107700398) (lf 109957605818392) (lf 16107700398) (lf 16107700398)) (node (lf 7583899665) (lf 1044909887320743944) (lf 7583899665) (lf 7583899665)) (node (lf 68727597867061) (lf 1044916484390027284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9814001136677396004875) (lf 927848737836482614) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 118760074313770) (lf 66526963769429) (lf 66526963769429)) (node (lf 139105000128732) (lf 1044916484659019796) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 31337759285257) (lf 1135039058432458864) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 864790092555223092) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 972892974609006674) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 127550597431332) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 109959216431120) (lf 4362346525) (lf 4362346525)) (node (lf 7047028745) (lf 109959216529480) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 8560036922513145774088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162451) (lf 1044932977064640562) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335435) (lf 119859854393360) (lf 7969939303522319876164) (lf 1335435)) (node (lf 8929043885775664726162) (lf 131948912312344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 990896931314827284) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 8560090972305744085012) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 1135009369000796218) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 105559559241768) (lf 66524279136297) (lf 66524279136297)) (node (lf 1794139) (lf 990896933730746424) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 107756703268900) (lf 2056415) (lf 2056415))) (node (node (lf 10537361555) (lf 85768349646864) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1135006070466150452) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1098997064119607384) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 8560090982201348735014) (lf 3375401) (lf 3375401))) (node (node (lf 1466531) (lf 8053850128) (lf 1466531) (lf 1466531)) (node (lf 1044953874296258696) (lf 113257751511118) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 137454927306954) (lf 7453313342881852227592) (lf 137454927306954) (lf 137454927306954)) (node (lf 3318163) (lf 990893079265771576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1613957) (lf 10939727896) (lf 990900776921169990) (lf 1613957)) (node (lf 64325524332597) (lf 810733700471226396) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 111063492804644) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 972858889278554132) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161240211) (lf 1080977171206242382) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 138546787287080) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 909834883244310596) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 101162317971492) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361557) (lf 95663149137936) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768226848834) (lf 864793388674187322) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605)) (node (lf 3408183) (lf 91266713354278) (lf 3408183) (lf 3408183))) (node (node (lf 1035923583015338118) (lf 113254932480024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315480645) (lf 1080983764853325914) (lf 7315480645) (lf 7315480645)) (node (lf 8855513644349823500462) (lf 7305793433487435923464) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178861) (lf 8560199078488010473528) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7305658333200028598407) (lf 102265520603176) (lf 9003002015344788996178) (lf 7305658333200028598407)) (node (lf 1098979476296319124) (lf 927827291588378652) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571270) (lf 105014501015590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 8117477200926966628372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 1080981571400237142) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 95663954755630) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 1044943972181205062) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 1098986069003108388) (lf 3293449) (lf 3293449))) (node (node (lf 778255) (lf 102260219002896) (lf 778255) (lf 778255)) (node (lf 4899528773) (lf 9298059838636526469184) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 891787497707962376) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 8560280133385698639910) (lf 3506497) (lf 3506497))) (node (node (lf 58827831894059) (lf 1080963973643681816) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 74773166325768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 972852293551194120) (lf 8255332403) (lf 8255332403)) (node (lf 3424633) (lf 891820483057057852) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 95668450738192) (lf 1044956066809086012) (lf 155659)) (node (lf 92484965266054652776169490) (lf 1080977167783411736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 50033618231379) (lf 81370236092436) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389300) (lf 7748380189865518874644) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624270987) (lf 1080963977066709046) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 864791188308672552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 860288695843356722) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056863) (lf 801731996492808228) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 2684551184) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 8855337974269622157364) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 115461539594322) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 828753594659717158) (lf 3473695) (lf 3473695))) (node (node (lf 6509830169) (lf 113257751363600) (lf 6509830169) (lf 6509830169)) (node (lf 110514274869385) (lf 8855419050058031251528) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 74770817564680) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359063) (lf 9002902918560800620594) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 10939727888) (lf 8117540277710028996676) (lf 7158066364012550996100)) (node (lf 33538930286643) (lf 1135039055815114776) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 81371108990996) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 7305739396888977145876) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 105564055797824) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 109956800512040) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 107764957872188) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 882803388063301668) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 98959536488464) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 864791192066850870) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 122610311331932) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7231952430489609371686) (lf 3162411) (lf 3162411))) (node (node (lf 88255274414891845003001860) (lf 85764591550488) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181262859) (lf 117654187327572) (lf 7181262859) (lf 7181262859)) (node (lf 1957999) (lf 8560117987306438590472) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 7305793459875714990136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 810737553593761820) (lf 9002956974950468698186) (lf 4764803079)) (node (lf 33538661720085) (lf 837755298235498524) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 118760074313764) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1098959680723976212) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 117658683621460) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487963) (lf 119853210615848) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555816989) (lf 972885278027612228) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304157569216) (lf 118753161871396) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 121506840682645) (lf 864790088797028368) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 9298023806540972556346) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 7748299118475156291592) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 8117450189224807006246) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 95663149137944) (lf 22542605918217) (lf 22542605918217)) (node (lf 893021) (lf 1135039055815114848) (lf 893021) (lf 893021)) (node (lf 7584194665) (lf 8117450172732132589576) (lf 7584194665) (lf 7584194665)) (node (lf 3285391) (lf 8117513249515194957880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 10939531304) (lf 990910672525819992) (lf 40134926016521)) (node (lf 31339772796967) (lf 85769960718364) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 945860936248999974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 7969939277134040809492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966516703364) (lf 1080983768276009050) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723839311925) (lf 1080959575597514798) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369885) (lf 945866978798223434) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 1098989367538040868) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 900825483422728208) (lf 1319055) (lf 1319055)) (node (lf 7047028807) (lf 105561170018368) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 990866690986508296) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 1098969576329019430) (lf 3195205) (lf 3195205))) (node (node (lf 10994736881380117200906) (lf 102260219002904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 647185) (lf 74773166522376) (lf 647185) (lf 647185)) (node (lf 16846332147) (lf 1044909887589253128) (lf 16846332147) (lf 16846332147)) (node (lf 3539321) (lf 990899676335603772) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 105564055535632) (lf 1099005860212703292) (lf 1204357)) (node (lf 102816619602099) (lf 6443139096) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020455122562727954) (lf 882810540257738772) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434676557187076642734132) (lf 747678909252026388) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10470113412) (lf 1135014320695902262) (lf 10470113412) (lf 10470113412)) (node (lf 35737953558581) (lf 864793387331960872) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426767385) (lf 972875382422962226) (lf 66526426767385) (lf 66526426767385)) (node (lf 115457138689183988937637950) (lf 909818389160312868) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 117653515730960) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 981883680853753908) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942183) (lf 990910678095855704) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 990883183660974118) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 138546787287056) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 109959216627784) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582792) (lf 801715504489578504) (lf 131957033582792) (lf 131957033582792)) (node (lf 3178841) (lf 9003001997752602951730) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 98966985670680) (lf 8560280149878373056580) (lf 4630585349)) (node (lf 33538661834789) (lf 864776894657396764) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 105014500835364) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 8117396136133673811988) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570453523) (lf 1135012670153392192) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 1135017065582231592) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 118760074313788) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067577) (lf 101159096746020) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698373275) (lf 113254932480016) (lf 14698373275) (lf 14698373275)) (node (lf 6778691653) (lf 900819989085880374) (lf 6778691653) (lf 6778691653)) (node (lf 8929278100447367282850) (lf 127550597431391) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8560118003799113007142) (lf 3359023) (lf 3359023))) (node (node (lf 30239724199943) (lf 981870486713761816) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 131948912312404) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 891787497708158984) (lf 16175194343) (lf 16175194343)) (node (lf 3260771) (lf 8117450199120411656248) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10134560903) (lf 981874339434151964) (lf 990902975944425546) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 9297996768450533867548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 127556167467044) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 8117450179329202356244) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980732527781374738436) (lf 131954482479188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109979) (lf 138546787385384) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369947) (lf 1044942878508122180) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 134148203708452) (lf 3252619) (lf 3252619))) (node (node (lf 270363) (lf 98962489376784) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 1135009369000935482) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 666607518889443336) (lf 1892455) (lf 1892455)) (node (lf 3244349) (lf 7969885243834116915238) (lf 3244349) (lf 3244349))) (node (node (lf 57727112241161) (lf 819754091852234776) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 105015306608690) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 7969885227341442498568) (lf 17248952553) (lf 17248952553)) (node (lf 3178869) (lf 972878681830260792) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9195012228) (lf 878300895061114926) (lf 1098997064119713880) (lf 9195012228)) (node (lf 93696104730989123407855654) (lf 9298140883638609985564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 105014501408806) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419772) (lf 9002956945263654748180) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 131952334995552) (lf 5838921751) (lf 5838921751)) (node (lf 11658900736126696767540) (lf 7084369478396991160372) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 138553297944732) (lf 1004423676739420234) (lf 138553297944732) (lf 138553297944732)) (node (lf 3277077) (lf 1098993765584617508) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 1080969471201902608) (lf 1826971) (lf 1826971)) (node (lf 5973286981) (lf 1080969471202164800) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 747672307753074696) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 972885277557686314) (lf 3342661) (lf 3342661))) (node (node (lf 11142328850567594819598) (lf 927847081589604376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794697) (lf 891787499385962504) (lf 794697) (lf 794697)) (node (lf 16577880243) (lf 801722100888141844) (lf 16577880243) (lf 16577880243)) (node (lf 3391869) (lf 972886377069330492) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 10939432976) (lf 9002902928456405270596) (lf 1204359)) (node (lf 133603213615283) (lf 117654187327512) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605092909203) (lf 945860935041040404) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754100) (lf 6789203541226405904404) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5301985295) (lf 102265520914490) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558569) (lf 1135009369000722472) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777878) (lf 105015708975160) (lf 1777878) (lf 1777878)) (node (lf 2105567) (lf 1044926379994693668) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 837755296490422288) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231119008) (lf 963869282746941492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 118760074477656) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 6789203551122010554406) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 119853210615824) (lf 319523) (lf 319523)) (node (lf 1044953874296258756) (lf 1080977167783460942) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742763) (lf 801715507710803976) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 891813885987225656) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122437) (lf 13086916632) (lf 1098986069003436100) (lf 1122437)) (node (lf 64324987412517) (lf 85769960357916) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076821) (lf 6375833636) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528305946681) (lf 882786895388966932) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 963883583041880142) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 1080977167783411752) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191345281055680184474) (lf 12818677820) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 945857082320945188) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477269) (lf 131948911853584) (lf 33537319477269) (lf 33537319477269)) (node (lf 109964384813188) (lf 1080963973644025910) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047258181) (lf 134148204101727) (lf 7047258181) (lf 7047258181)) (node (lf 3309875) (lf 909818389160493094) (lf 3309875) (lf 3309875))) (node (node (lf 100617059360903) (lf 98959536488472) (lf 100617059360903) (lf 100617059360903)) (node (lf 614469) (lf 981902372954128470) (lf 614469) (lf 614469)) (node (lf 16040943791) (lf 990866690986704904) (lf 16040943791) (lf 16040943791)) (node (lf 3211625) (lf 7969885253729721565240) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 8560262143176444936274) (lf 13355835527)) (node (lf 134702322573461) (lf 8855301932278463594524) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 134148203995172) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 7453376399873705295892) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371656237060) (lf 981902377450422358) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 137451705688218) (lf 837765193840148526) (lf 137451705688218) (lf 137451705688218)) (node (lf 68725987057749) (lf 1098986074036666436) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326211) (lf 972885277557686308) (lf 3326211) (lf 3326211))) (node (node (lf 221199) (lf 100062001020944) (lf 221199) (lf 221199)) (node (lf 8486430125394151096454) (lf 9298239979323086733370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 801715503818375176) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 8117540261217354580006) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999369) (lf 98964099989528) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 120959097626716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255348851) (lf 7969939270536971042824) (lf 8255348851) (lf 8255348851)) (node (lf 3342709) (lf 9003002001051137835064) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13422895238) (lf 1080962877555081268) (lf 1099005860212736104) (lf 13422895238)) (node (lf 101717107957911) (lf 95663149137960) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 107758515421226) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304224719069) (lf 9002983966861419020308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 138549404860512) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 837768493180338228) (lf 532543) (lf 532543)) (node (lf 794719) (lf 111057922941002) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 1098997064119549988) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 109956800512016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166948361) (lf 1135012667536113728) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 7231871349203642138632) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260743) (lf 7969822200036403380274) (lf 3260743) (lf 3260743))) (node (node (lf 1071961176664227982) (lf 1135012667535654936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794641) (lf 945830694914506760) (lf 794641) (lf 794641)) (node (lf 9224480056519836713138) (lf 909808493555646484) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359103) (lf 972892974139195452) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 10939531331) (lf 1044953867785797692) (lf 90117)) (node (lf 1466419) (lf 1080973869248479256) (lf 1466419) (lf 1466419)) (node (lf 7584096273) (lf 105012488142856) (lf 7584096273) (lf 7584096273)) (node (lf 66528306045013) (lf 81371108507668) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1171595) (lf 981884785264377910) (lf 1171595) (lf 1171595)) (node (lf 135801968418983) (lf 98961684070440) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 120959097602090) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754468896988) (lf 9003056024455457079316) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 48929945329673) (lf 1135039060579942512) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564859) (lf 9298023803242437673012) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 990907379560972370) (lf 1827031) (lf 1827031)) (node (lf 3522845) (lf 1099005860212703268) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 113255335444496) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745161) (lf 963880277863219272) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 747672312182259720) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277139) (lf 1098976173398392882) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597579) (lf 10939531280) (lf 8560235113882099269700) (lf 1597579)) (node (lf 8929061900174174208146) (lf 8053850136) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48933972369477) (lf 990873288258060308) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147447) (lf 9002812830075578630164) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 927848738507571264) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 1080969471201902632) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 105015709368376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 127550328487972) (lf 2056383) (lf 2056383))) (node (node (lf 10537361547) (lf 85769960259600) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 7084387493895012302902) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1044956066809110620) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 801732000385220646) (lf 3424553) (lf 3424553))) (node (node (lf 10773132748219717271556) (lf 138546787385360) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044953874296242312) (lf 1135020364117311566) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584194667) (lf 7748461248061741924360) (lf 7584194667) (lf 7584194667)) (node (lf 3375457) (lf 1044936275599523896) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 13087211544) (lf 9003002008747719229510) (lf 13221666949)) (node (lf 31339638464533) (lf 9297969746852769595420) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 111057050353700) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 990873288056471572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 1080977173353726030) (lf 14161436819) (lf 14161436819)) (node (lf 12886417588) (lf 117654187327528) (lf 12886417588) (lf 12886417588)) (node (lf 53332555817045) (lf 945863686705791044) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050865) (lf 1098979471933243428) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230805) (lf 95663954444304) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 864793389479493690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 666607515668217864) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1098969576328626214) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981061849222) (lf 5637472280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315628107) (lf 119854821277786) (lf 7315628107) (lf 7315628107)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 909828287046959160) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1122313) (lf 105564055535656) (lf 9003056058540317540434) (lf 1122313)) (node (lf 134152566751380) (lf 963856087936303132) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191327264458147414166) (lf 882810541465698342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 8560199058696801173524) (lf 2072701) (lf 2072701))) (node (node (lf 98966516703378) (lf 1135024766928781398) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860085) (lf 1080959575597416494) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369941) (lf 108864469827654) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 990902974870536228) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 981886979388424208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 927847082797678656) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 909801896485879816) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 9003001991155533185062) (lf 3522881) (lf 3522881))) (node (node (lf 10994520702000933650442) (lf 100063611633688) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 647241) (lf 860278797419986952) (lf 647241) (lf 647241)) (node (lf 7718199347) (lf 9002983960264349253640) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 909834881834975292) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966985670672) (lf 120953527566396) (lf 77978150488493595035746308)) (node (lf 92487031319406406334308386) (lf 113257751363608) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222141603906) (lf 860278798225293332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582258228) (lf 7969741118750436147220) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13624369291) (lf 1080971125167358006) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 900819985864507432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 882810542271004722) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007711) (lf 828753594659684388) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252196339615170568) (lf 100059182202896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806208975238779568160) (lf 927840484922605620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 115455969452114) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 882796790993469478) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 1135020364117164048) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906183) (lf 981894677983346760) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 882780298319052808) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408215) (lf 9002920932959310135346) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1089541) (lf 13087211536) (lf 8560262135479863541828) (lf 1089541)) (node (lf 31339638579237) (lf 138546787581976) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045651) (lf 1098959680724000788) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 7453313349478921994260) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 105559559266368) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 109957605818408) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139091) (lf 107758515421244) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 972875381952888868) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 100059182333968) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 9298023804341949300790) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1098999268176199772) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 7453313359374526644262) (lf 3244331) (lf 3244331))) (node (node (lf 10773348927598900822020) (lf 837755296490422296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 117655797940308) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 828737105475076104) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 7453367412465659838520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 819744752848519196) (lf 8117540281008563880010) (lf 4765048839)) (node (lf 64325524299813) (lf 837755299040804892) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 118753631862820) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 7453367392674450538516) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801155093) (lf 119857706909780) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 119854821228584) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 1004421477313478724) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 120952453562404) (lf 3162371) (lf 3162371))) (node (node (lf 14832378013) (lf 900818886352863248) (lf 14832378013) (lf 14832378013)) (node (lf 127007486189767) (lf 9298059835337991585850) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 7969660047360073564168) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 8560172046994641551398) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 95663954444312) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628101) (lf 1135039055815180400) (lf 7315628101) (lf 7315628101)) (node (lf 8657969261) (lf 8560172030501967134728) (lf 8657969261) (lf 8657969261)) (node (lf 3457393) (lf 9002956965054864048184) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40134926082057) (lf 131952334995496) (lf 9003002018643323879512) (lf 40134926082057)) (node (lf 30239992635415) (lf 1134992876326518812) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 972882534013272102) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 8117513229723985657876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 1080983770423492698) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 1080959576134516782) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 972888583004946506) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 972892974139195428) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 927847081589604368) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 1135012667535818816) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 1044909887320260616) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 1098976173398310954) (lf 3227973) (lf 3227973))) (node (node (lf 1433647) (lf 102262634922008) (lf 1433647) (lf 1433647)) (node (lf 7584096335) (lf 882810539452432392) (lf 7584096335) (lf 7584096335)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547)) (node (lf 3187075) (lf 1044942872669356092) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 107215269134352) (lf 134148204101692) (lf 1335429)) (node (lf 100617462112403) (lf 131948912214040) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222074355730) (lf 882786897200971796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576181) (lf 9002758786880050085908) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171471) (lf 864793393975787578) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 102260219002920) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048137830297584173128) (lf 105015306715186) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2105595) (lf 945847186716147748) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 6442647568) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 98962489638964) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 990910671653404760) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 1044926379994726438) (lf 3227941) (lf 3227941))) (node (node (lf 12886220956) (lf 117654187327504) (lf 12886220956) (lf 12886220956)) (node (lf 119310502109321) (lf 1135017065582428232) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033566408) (lf 7231925392399170682888) (lf 131957033566408) (lf 131957033566408)) (node (lf 3211609) (lf 9003056040948131495986) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 100066497314840) (lf 9003002007648207601732) (lf 2483200005)) (node (lf 33538661834773) (lf 900805692213231644) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 12818137124) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393817) (lf 8560117993903508357140) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10134659219) (lf 981894680869027912) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 113255335444520) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 118753631862844) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 882806686598234148) (lf 8658067569) (lf 8658067569))) (node (node (lf 8043618171440365453450) (lf 5637472272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5704818693) (lf 927841585239539766) (lf 5704818693) (lf 5704818693)) (node (lf 1876069) (lf 1099005865245966440) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 828753598149492774) (lf 3162419) (lf 3162419))) (node (node (lf 56628540203047) (lf 85768349646872) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 8053850196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 909801896486076424) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 8560172056890246201400) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 85768349966364) (lf 9003002010946742485066) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 7379562406379015110684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415315) (lf 127550328922148) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 8560172037099036901396) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371656237074) (lf 10939727956) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 104466155454618) (lf 138546787581992) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241869853) (lf 1044942872669577284) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 891820483057057828) (lf 3285391) (lf 3285391))) (node (node (lf 270359) (lf 1080962874132037648) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 963872581281824826) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 9002677715489687502856) (lf 7449944167) (lf 7449944167)) (node (lf 3277117) (lf 7748542329347709157414) (lf 3277117) (lf 3277117))) (node (node (lf 31338833158153) (lf 864790088797028376) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 12818571324) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 8560181037701221892104) (lf 140753663541480) (lf 140753663541480)) (node (lf 3195253) (lf 9002983986652628320312) (lf 3195253) (lf 3195253)))) (node (node (node (lf 109960357789828) (lf 95668451147822) (lf 1044956067077619804) (lf 109960357789828)) (node (lf 93696104730989123407855638) (lf 1134992876326617116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 91266713640998) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 8117540251321749930004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 131954482479200) (lf 12282159251) (lf 12282159251)) (node (lf 11658900734477227950108) (lf 819754096281436212) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 138553297944732) (lf 1044946177043005514) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293461) (lf 990910671452045348) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 105561169854480) (lf 1237135) (lf 1237135)) (node (lf 7047028805) (lf 105561170116672) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 6567788562548890320904) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 1044946171204288554) (lf 3162439) (lf 3162439))) (node (node (lf 11745419407) (lf 105558753935384) (lf 11745419407) (lf 11745419407)) (node (lf 925769) (lf 909832137216704520) (lf 925769) (lf 925769)) (node (lf 16846315731) (lf 828743699055018004) (lf 16846315731) (lf 16846315731)) (node (lf 3416479) (lf 1044946171204288572) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 13086916624) (lf 7748542345840383574084) (lf 1335431)) (node (lf 133603213631667) (lf 117655797940248) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 945837291984273428) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 134706416615604) (lf 801722101559345172) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222795) (lf 1080966176089964602) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 900825483422728232) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564376776) (lf 882810542673657912) (lf 14564376776) (lf 14564376776)) (node (lf 2105535) (lf 91266713174052) (lf 2105535) (lf 2105535))) (node (node (lf 3959644171) (lf 864776894657298448) (lf 3959644171) (lf 3959644171)) (node (lf 1597507) (lf 981883681256456244) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 118754504335448) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 7231925408891845099558) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 1080983764853276688) (lf 352291) (lf 352291)) (node (lf 972888033719779464) (lf 963883576398102606) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7181262891) (lf 9002812823478508863496) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 909828284765143096) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 10939531288) (lf 8117477228414757322822) (lf 10000343173)) (node (lf 64324987412501) (lf 1134992876326158364) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 107764957872164) (lf 64327403610181) (lf 64327403610181)) (node (lf 66527500640313) (lf 891794094777925652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 981897981551394894) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 113257751363624) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 7248535612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 972878680487821348) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164982626875818004) (lf 8053391376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026930679425286276) (lf 100063611977782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3326259) (lf 972868784883204134) (lf 3326259) (lf 3326259))) (node (node (lf 127005875364007) (lf 100059182333976) (lf 127005875364007) (lf 127005875364007)) (node (lf 761931) (lf 1080981565830070358) (lf 761931) (lf 761931)) (node (lf 16040911055) (lf 1044909887320457224) (lf 16040911055) (lf 16040911055)) (node (lf 3260777) (lf 891813888537444408) (lf 3260777) (lf 3260777)))) (node (node (node (lf 11208417415) (lf 98966985670696) (lf 972892975481421906) (lf 11208417415)) (node (lf 134702591025301) (lf 864776898415689756) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 105014500868134) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 891794097328144404) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626131) (lf 117658683703382) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026805) (lf 864786791604420654) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 1098986069003329604) (lf 53332555767837) (lf 53332555767837)) (node (lf 3350935) (lf 990899676335603748) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 1080963973643681808) (lf 778267) (lf 778267)) (node (lf 8486466154191170060422) (lf 1135009369001230394) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 828737101985251336) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 8560262118987189125158) (lf 3408193) (lf 3408193))) (node (node (lf 10920724715757726105608) (lf 864791188308672536) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 999912930287337614) (lf 12818677855) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 8117513223126915891208) (lf 7852679251) (lf 7852679251)) (node (lf 3252619) (lf 1044936275868319800) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13422895236) (lf 1080971125033140276) (lf 13422895236) (lf 13422895236)) (node (lf 135802102669491) (lf 95663954444328) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106505241) (lf 111063492804650) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754468946164) (lf 8560280123490093989908) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429905047) (lf 138551552344160) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 9297996781644673400884) (lf 516155) (lf 516155)) (node (lf 778331) (lf 122609103372362) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 1044956066809085988) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 981894675969933328) (lf 1318945) (lf 1318945)) (node (lf 57729259970569) (lf 927851480844189768) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 7453232278088559411208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293511) (lf 8560118010396182773810) (lf 3293511) (lf 3293511))) (node (node (lf 1581231) (lf 109956800512024) (lf 1581231) (lf 1581231)) (node (lf 925713) (lf 972852292678778888) (lf 925713) (lf 925713)) (node (lf 2007157) (lf 945837291111481364) (lf 2007157) (lf 2007157)) (node (lf 3383707) (lf 990907372917112892) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 10938941456) (lf 118754504278076) (lf 155653)) (node (lf 32439284441139) (lf 109959216431128) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716473472877395984) (lf 74774039224328) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 66528305913909) (lf 1098959680723779604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269899) (lf 100066497658934) (lf 1269899) (lf 1269899)) (node (lf 7010591510958326464662) (lf 98962489376808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 12818677802) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056887) (lf 1098959680724369428) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846101) (lf 138549404860536) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564855) (lf 8043681235024925491252) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 990907373118521426) (lf 1827023) (lf 1827023)) (node (lf 3359007) (lf 134148204101668) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 113256140750864) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125765) (lf 963880279473832008) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205353373736) (lf 9002758780282980319240) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293523) (lf 7969876243231931924530) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1335443) (lf 13087014928) (lf 945863681135755332) (lf 1335443)) (node (lf 8929061901273685835922) (lf 138546787385368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 1044916484390510612) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 828743699323617300) (lf 7986667575) (lf 7986667575))) (node (node (lf 927837190347636870) (lf 963875884313002048) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737953542185) (lf 105561169854504) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 101162318291000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 828760191729549348) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 1134992876326060048) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 837769591886659638) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 120959097733212) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 9002812839971183280166) (lf 3457321) (lf 3457321))) (node (node (lf 10773348927599102173218) (lf 131949449314320) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1663051) (lf 1080977168320561230) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 7969822176946659196936) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 101162318004280) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 138551552344088) (lf 9003056051943247773766) (lf 1105927)) (node (lf 64325255864357) (lf 7084387479601361141788) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045589) (lf 115461539381284) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 1044916484390223892) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7748434236364146507923) (lf 113262784872526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1080981565829988392) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 945863680263340100) (lf 6510321755) (lf 6510321755)) (node (lf 17249050817) (lf 107756703416356) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832345243) (lf 1080959575597105168) (lf 14832345243) (lf 14832345243)) (node (lf 98531217785703672605851654) (lf 8855301948771138011194) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 7231790284410349322248) (lf 7852564517) (lf 7852564517)) (node (lf 3473719) (lf 7748515307749944885286) (lf 3473719) (lf 3473719))) (node (node (lf 8486322024707295297670) (lf 6442778648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 761925) (lf 1135026961187078234) (lf 761925) (lf 761925)) (node (lf 62129856946281) (lf 7748515291257270468616) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244397) (lf 9002920936257845018680) (lf 3244397) (lf 3244397)))) (node (node (node (lf 22541666230281) (lf 117658683621416) (lf 1098993765584830546) (lf 22541666230281)) (node (lf 134152768102548) (lf 981870486714220572) (lf 134152768102548) (lf 134152768102548)) (node (lf 9076798002144061571222) (lf 882796792805621798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019261) (lf 909808495837659156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 98966046916740) (lf 119857706958938) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860061) (lf 95665565368366) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820701) (lf 108858899685446) (lf 6241820701) (lf 6241820701)) (node (lf 3457291) (lf 1044946171204288548) (lf 3457291) (lf 3457291))) (node (node (lf 1319067) (lf 102261024309264) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 927847084408291392) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 945830694041714696) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 1044926380263669798) (lf 3547567) (lf 3547567))) (node (node (lf 10994736881380318601250) (lf 1135007169977434136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 794703) (lf 105012487602184) (lf 794703) (lf 794703)) (node (lf 111830139851395719213236274) (lf 8560280116893024223240) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3473785) (lf 945863679390810172) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 100066497314832) (lf 1098999263142838332) (lf 1106053)) (node (lf 92487031301390908245950482) (lf 1135020364117164056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 105013292908564) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434528969722038816768052) (lf 8117315071340380995604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286283) (lf 100066497855542) (lf 1286283) (lf 1286283)) (node (lf 9076653868811560468630) (lf 100062001020968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 882803389875388466) (lf 53332287234073) (lf 53332287234073)) (node (lf 974943) (lf 91263491948580) (lf 974943) (lf 974943))) (node (node (lf 84628054252200188107210760) (lf 105557411430416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601592) (lf 8855364995867386429492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 1098993770618060882) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 909818389160345638) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 6443139088) (lf 6509830161) (lf 6509830161)) (node (lf 119310502125705) (lf 9298140907827865796680) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 990866690986557448) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424599) (lf 9002956961756329164850) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 138549404860432) (lf 972885278900027460) (lf 1409359877)) (node (lf 31339638579221) (lf 810733698323644444) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 1098983322371915796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 7748461254658811691028) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 1080971125838446656) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 1080973869248479272) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139083) (lf 111057050353724) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445859000902036996286) (lf 1044932977064558628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 105557411561488) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 8043681236124437119030) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1098999263142862940) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 7969822193439333613606) (lf 3260715) (lf 3260715))) (node (node (lf 1368103) (lf 864776894657298456) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 119853210615892) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 9002839845076273135624) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 7748515317645549535288) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79187223900077411688054791) (lf 864780749122306076) (lf 8560262138778398425162) (lf 79187223900077411688054791)) (node (lf 64325524299797) (lf 8855274910680699322396) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 120959097602084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255135803) (lf 7748515297854340235284) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 10939531348) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 131948912312360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 990899682979577924) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 127550328635428) (lf 3187075) (lf 3187075))) (node (node (lf 14832345237) (lf 927840484519739408) (lf 14832345237) (lf 14832345237)) (node (lf 113812943986823) (lf 927843784262795322) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 8117233999950018412552) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 882796793678037030) (lf 3440955) (lf 3440955))) (node (node (lf 31338833174537) (lf 1080959575597105176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 105013293342740) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 882780301003620360) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3482023) (lf 8117540271112959230008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605864921497911300) (lf 10939727912) (lf 1044953868054364248) (lf 79791760605864921497911300)) (node (lf 65424633258023) (lf 963856088607408156) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 990896932522786854) (lf 53332287348821) (lf 53332287348821)) (node (lf 68726792364093) (lf 8560235087493820203028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 1135026963804553306) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 9298239972726016966702) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913244378) (lf 972888576562495562) (lf 16913244378) (lf 16913244378)) (node (lf 3178773) (lf 990907372917112868) (lf 3178773) (lf 3178773))) (node (node (lf 1269903) (lf 105558753935376) (lf 1269903) (lf 1269903)) (node (lf 57730333745223) (lf 963875879816708160) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 74774038741000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 972878680487821354) (lf 3260741) (lf 3260741))) (node (node (lf 25841409253391) (lf 1135009369000722456) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510206993) (lf 882780300131205128) (lf 6510206993) (lf 6510206993)) (node (lf 16443662515) (lf 1098953083654602760) (lf 16443662515) (lf 16443662515)) (node (lf 3219847) (lf 107759387836476) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 113260637044752) (lf 7969885260326791331908) (lf 1597573)) (node (lf 133602945179827) (lf 8053751832) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361377491) (lf 909832138022010900) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 81367887331348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 102265520816186) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813337) (lf 102261024309288) (lf 31339772813337) (lf 31339772813337)) (node (lf 103971162662587912732344344) (lf 97863783407666) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2105591) (lf 972868784883023908) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 131948911722512) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 1080962874132299828) (lf 12953526433) (lf 12953526433)) (node (lf 106994141370981130044981282) (lf 1044953873624399960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 91266713206822) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 1080981565829988368) (lf 1335331) (lf 1335331)) (node (lf 128106595131529) (lf 1080973869785677896) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 8117369107938839773192) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 1098976173398786098) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 102265520603160) (lf 1044942872938086468) (lf 4630683653)) (node (lf 64325524299827) (lf 85767544438812) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 105015306240036) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077785) (lf 828743702544842772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 109962102308936) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 963883575726948392) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855771) (lf 120952655151164) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067553) (lf 891813885987192868) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 117653515862032) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 100062001266742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1099005860212703327) (lf 7315726437) (lf 7315726437)) (node (lf 3227955) (lf 9002839861568947552294) (lf 3227955) (lf 3227955))) (node (node (lf 88859811084653856798556166) (lf 85769960259608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 138546787385428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 945830694041911304) (lf 16175194287) (lf 16175194287)) (node (lf 3342691) (lf 882806689282687032) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 1080953531236483100) (lf 9003056054142271029322) (lf 13355786375)) (node (lf 101716973740181) (lf 864776895999770652) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 12818677796) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 882786898073387028) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840614172431630340) (lf 13087211604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 137451705688242) (lf 6862999539014284247086) (lf 137451705688242) (lf 137451705688242)) (node (lf 68725718605853) (lf 107764958199876) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 909834881834975268) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 98964099989520) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 981886979791339578) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 747672307484622856) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 909818391442309158) (lf 3326269) (lf 3326269))) (node (node (lf 57728185999397) (lf 98961684070424) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717199) (lf 107764958093380) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 8117477194329896861704) (lf 1990771) (lf 1990771)) (node (lf 3277173) (lf 8560280143281303289912) (lf 3277173) (lf 3277173)))) (node (node (node (lf 109960357789828) (lf 878301994975412276) (lf 9003056064037875679324) (lf 109960357789828)) (node (lf 93696104730989123407757334) (lf 9298239962830412316700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 1098983323579875366) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672121417788) (lf 8560262109091584475156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 10939727968) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696718364) (lf 7084387492795500675124) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16913244316) (lf 1044946171204460618) (lf 16913244316) (lf 16913244316)) (node (lf 3326229) (lf 1044953867785797668) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 1135012667535654928) (lf 1564823) (lf 1564823)) (node (lf 4899512329) (lf 1135012667535917120) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642281) (lf 6789149491433807593480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 1098999263142838314) (lf 3211591) (lf 3211591))) (node (node (lf 16040452263) (lf 105559559241752) (lf 16040452263) (lf 16040452263)) (node (lf 598033) (lf 909801897895477256) (lf 598033) (lf 598033)) (node (lf 16846315699) (lf 81367887282196) (lf 16846315699) (lf 16846315699)) (node (lf 3441021) (lf 111057922768956) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 117658683621392) (lf 8560199085085080240196) (lf 1597575)) (node (lf 6863008549520194945170) (lf 119853210615832) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 972882532805312532) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908639412) (lf 7231925398996240449556) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892706443) (lf 1080971125435793466) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 927847081589604392) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564376776) (lf 882806688410271800) (lf 14564376776) (lf 14564376776)) (node (lf 2056439) (lf 1098969576328445988) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 85767544340496) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1080962874132398132) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 122610042896472) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 7453286337776762372134) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 1135026961187029008) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 981897974907617358) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 828737102253850632) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 945857082320977976) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 13087014936) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 33538930286629) (lf 6862999529118679597084) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 107758515421220) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943288) (lf 909808493555843092) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161207443) (lf 113260637192270) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 6443139112) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029609626) (lf 891820491177246788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 990893079265738788) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 819750793317302288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 1080963974181027894) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 6124985639985762959368) (lf 7852630117) (lf 7852630117)) (node (lf 3375413) (lf 990883183661121574) (lf 3375413) (lf 3375413))) (node (node (lf 819750800901554310) (lf 105557411561496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 893003) (lf 117655798022230) (lf 893003) (lf 893003)) (node (lf 16040911023) (lf 74774038937608) (lf 16040911023) (lf 16040911023)) (node (lf 3309929) (lf 9002902921859335503928) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355901063) (lf 107214463729704) (lf 9002984000946279481426) (lf 13355901063)) (node (lf 101167217918100) (lf 9298023790048298139676) (lf 101167217918100) (lf 101167217918100)) (node (lf 118211661586583) (lf 860285396503117862) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 117660831187030) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 900815589428756526) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389402717) (lf 909835982755938374) (lf 8389402717) (lf 8389402717)) (node (lf 3457287) (lf 1044942872669356068) (lf 3457287) (lf 3457287))) (node (node (lf 188431) (lf 100063611633680) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 900825485033406528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 74770817515528) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 972868786225610790) (lf 3440961) (lf 3440961))) (node (node (lf 10920940896786378440740) (lf 900819985864507416) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998050958) (lf 666607518017028104) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 9002956938666584981512) (lf 7852679219) (lf 7852679219)) (node (lf 3375481) (lf 9003056044246666379320) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2885902347) (lf 837769597188259894) (lf 2885902347) (lf 2885902347)) (node (lf 101717107859607) (lf 819754091852234792) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 111057050353706) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975708) (lf 990873289130475540) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 963870385950048390) (lf 131952335061104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 864790090139303988) (lf 516151) (lf 516151)) (node (lf 778327) (lf 1098989367538212938) (lf 778327) (lf 778327)) (node (lf 3277083) (lf 120953527566372) (lf 3277083) (lf 3277083))) (node (node (lf 2214830105) (lf 109957605818384) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 109957605916744) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487820840) (lf 7969741112153366380552) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342663) (lf 9002839868166017318962) (lf 3342663) (lf 3342663))) (node (node (lf 1974447) (lf 963880277192015896) (lf 1974447) (lf 1974447)) (node (lf 7584096329) (lf 990896930509520904) (lf 7584096329) (lf 7584096329)) (node (lf 66528306159701) (lf 972858889278357524) (lf 66528306159701) (lf 66528306159701)) (node (lf 3441023) (lf 1044950569250865212) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 10939072528) (lf 1098997064119550012) (lf 286725)) (node (lf 63225878470707) (lf 113256140750872) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728595) (lf 1098953083654496264) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7231871355800711905300) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1663115) (lf 107214598307894) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 1135006070465789992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 134153237332010) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056879) (lf 91262283989028) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846089) (lf 85763786211344) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564847) (lf 900818887963639860) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095537184) (lf 1044950569250971730) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440927) (lf 801731996492840998) (lf 3440927) (lf 3440927))) (node (node (lf 4362346521) (lf 1080977167783411728) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147973) (lf 981894676372734024) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 801715503818424328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342675) (lf 9002893911361545863218) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597587) (lf 131952334995472) (lf 9002956971651933814852) (lf 1597587)) (node (lf 1482805) (lf 131949449314328) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 105013293449236) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 7231952420594004721684) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224996691971784712) (lf 981890282822516800) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953542169) (lf 1135012667535654952) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825607806998102042) (lf 1098983324787834936) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023615) (lf 97860561813540) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 95660598951952) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 864791189650931766) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 120953527591004) (lf 1892515) (lf 1892515)) (node (lf 3522857) (lf 828753594928267302) (lf 3522857) (lf 3522857))) (node (node (lf 10773348921001831055364) (lf 1135039055815114768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 9298239990318203011150) (lf 6107553867) (lf 6107553867)) (node (lf 13429788193594314408036) (lf 8117396129536604045320) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440993) (lf 1098979471933276216) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617319431) (lf 89620666974236) (lf 1098987168515063878) (lf 2617319431)) (node (lf 64325255864341) (lf 7379535384781250838556) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 115455096930340) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 81371108704276) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 1135020368882270286) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 117655797940264) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 972885284470063172) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248952513) (lf 115454224334884) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813397) (lf 95665565057040) (lf 10805813397) (lf 10805813397)) (node (lf 98531217821732469624815622) (lf 864793391090106426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 7453151213295266594824) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 7969876236634862157862) (lf 3522871) (lf 3522871))) (node (node (lf 31338833174565) (lf 8053391384) (lf 31338833174565) (lf 31338833174565)) (node (lf 892997) (lf 131949449314400) (lf 892997) (lf 892997)) (node (lf 70926084186217) (lf 7969876220142187741192) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260781) (lf 7969939296925250109496) (lf 3260781) (lf 3260781)))) (node (node (node (lf 40133852274697) (lf 119857706909736) (lf 8560280160873489334360) (lf 40133852274697)) (node (lf 1499191) (lf 85768350105628) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 909832139229970470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889492541) (lf 9002920916466635718676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 810733704834072708) (lf 119859854442586) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 981880382721572910) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 1098987168514957382) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375377) (lf 111057922768932) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 1135009369000722448) (lf 1319063) (lf 1319063)) (node (lf 5973286983) (lf 105559559405632) (lf 5973286983) (lf 5973286983)) (node (lf 16577781959) (lf 972852292208590856) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 9003056034351061729318) (lf 3178821) (lf 3178821))) (node (node (lf 10994736874783047434250) (lf 864793387331960856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 925775) (lf 860288693024784392) (lf 925775) (lf 925775)) (node (lf 16577896691) (lf 9003001974662858768392) (lf 16577896691) (lf 16577896691)) (node (lf 3506553) (lf 972885277557686332) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 102265520603152) (lf 127550597431356) (lf 1138821)) (node (lf 92487031319405306755432466) (lf 117653516222488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 860285395295158292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 8560036929110215540756) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286277) (lf 1135007172595253302) (lf 1286277) (lf 1286277)) (node (lf 1515577) (lf 100063611633704) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 972882534818578482) (lf 66526963769369) (lf 66526963769369)) (node (lf 909407) (lf 882796790993436708) (lf 909407) (lf 909407))) (node (node (lf 84628054252200188107194376) (lf 5637341200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788228421268288241696) (lf 963869282075836468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 1098993765584724050) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 945847186716180518) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 131948912214032) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 1080973869248675912) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 1044909887320309768) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539287) (lf 9002983983354093436978) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483101701) (lf 10939072536) (lf 9002983993249698086980) (lf 2483101701)) (node (lf 64325255864371) (lf 837755296490520604) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1098959680724262932) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 7969822183543728963604) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 105564055994432) (lf 3422773267) (lf 3422773267)) (node (lf 66524279119897) (lf 109959216431144) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733373595) (lf 115455096930364) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 1098976173398310948) (lf 2105473) (lf 2105473))) (node (node (lf 14698111115) (lf 109955994943504) (lf 14698111115) (lf 14698111115)) (node (lf 5704851525) (lf 900819987475267638) (lf 5704851525) (lf 5704851525)) (node (lf 1990819) (lf 127556167499880) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 8117396146029278461990) (lf 3326251) (lf 3326251))) (node (node (lf 30239724216359) (lf 85767544340504) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768011) (lf 1135026961187029076) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194347) (lf 882780298319200264) (lf 16175194347) (lf 16175194347)) (node (lf 3195235) (lf 7969876246530466807864) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597689991) (lf 89620667334684) (lf 8560280153176907939914) (lf 9597689991)) (node (lf 64324987297813) (lf 837755300651417628) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 120952655151140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599027) (lf 7969876226739257507860) (lf 16980599027) (lf 16980599027))) (node (node (lf 83417800140907063963435012) (lf 13087014996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 8053850152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 990899676537126980) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 7248248868) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 98961684070416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023060679) (lf 102261024522298) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155989721284) (lf 8559955857719852957704) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522875) (lf 9002893904764476096550) (lf 3522875) (lf 3522875))) (node (node (lf 57728185999399) (lf 95665565057048) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302214727) (lf 12818571306) (lf 5302214727) (lf 5302214727)) (node (lf 16175194345) (lf 9002893888271801679880) (lf 16175194345) (lf 16175194345)) (node (lf 3539315) (lf 8560262128882793775160) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605869319544422404) (lf 138549404860456) (lf 9003056061838852423768) (lf 79791760605869319544422404)) (node (lf 93694038668630720082395158) (lf 981870487116922908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 1044940128051331110) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419804) (lf 945837292856688660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 1135026965952036954) (lf 3691175955) (lf 3691175955)) (node (lf 11658630518499585720348) (lf 6863008549512073887796) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 14832844956) (lf 990902975072010314) (lf 14832844956) (lf 14832844956)) (node (lf 3195157) (lf 1044950569250865188) (lf 3195157) (lf 3195157))) (node (node (lf 1564827) (lf 105559559241744) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 981890278326222912) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1098953083654012936) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 120952453562410) (lf 3293509) (lf 3293509))) (node (node (lf 61026049810471) (lf 900825483422728216) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948817) (lf 891817738707189768) (lf 7583948817) (lf 7583948817)) (node (lf 16577880275) (lf 747678904554389524) (lf 16577880275) (lf 16577880275)) (node (lf 3375485) (lf 1098986069003108412) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 113262784528400) (lf 891820485607211076) (lf 1138823)) (node (lf 102816485367955) (lf 138546787287064) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 909808494965243924) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754148) (lf 1098959680723828756) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3154239499) (lf 963872585778118714) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136309) (lf 102262634922024) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564376776) (lf 1098983324385181746) (lf 14564376776) (lf 14564376776)) (node (lf 2105583) (lf 990883183660941348) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 8053260304) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 1135006070466052148) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 1044953867785855064) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1098969576328478758) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 117655797940240) (lf 303139) (lf 303139)) (node (lf 128107668906121) (lf 113256140800078) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742795) (lf 8560090965708674318344) (lf 7315742795) (lf 7315742795)) (node (lf 3342681) (lf 882806686598266936) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630814725) (lf 105564055535640) (lf 9003056050843736145988) (lf 4630814725)) (node (lf 29140480991253) (lf 85768349745180) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672078421) (lf 105015708942372) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306077753) (lf 9002839851673342902292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 113262784577614) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 113256140750888) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 127550328922172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 909828284765110308) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537051025429) (lf 6442778640) (lf 33537051025429) (lf 33537051025429)) (node (lf 125357748953282) (lf 981884780768084022) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852597349) (lf 134153237332076) (lf 7852597349) (lf 7852597349)) (node (lf 3277107) (lf 882796790993616934) (lf 3277107) (lf 3277107))) (node (node (lf 88859811120682653817520134) (lf 1134992876326060056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 131949449314388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 972852292208787464) (lf 16040943823) (lf 16040943823)) (node (lf 3178857) (lf 9002893914660080746552) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 1134996726765027356) (lf 8117540285406610391122) (lf 11208351879)) (node (lf 134702591025331) (lf 864776896805077020) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415303) (lf 7248535588) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 9002893894868871446548) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 138551552344148) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078618) (lf 819750796135940142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 107759388057668) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 945863679390810148) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 900819985864507408) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 1135009369001033786) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 74769609555976) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 98962489376792) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532684431) (lf 118760074371160) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986913395) (lf 909801898767892488) (lf 7986913395) (lf 7986913395)) (node (lf 3309941) (lf 990893080339775544) (lf 3309941) (lf 3309941)))) (node (node (node (lf 109960357789828) (lf 837768497676632116) (lf 1098999263142969436) (lf 109960357789828)) (node (lf 101717107957927) (lf 1134992876326813724) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 107764957872170) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245789) (lf 972858890620960788) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 13087211616) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 837768492375031860) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 111063493083210) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 118754504278052) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 927851479636181008) (lf 1564815) (lf 1564815)) (node (lf 57730333745221) (lf 9298239982621621616704) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 747672308961034248) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227975) (lf 828760191998033970) (lf 3227975) (lf 3227975))) (node (node (lf 16040452239) (lf 105561169854488) (lf 16040452239) (lf 16040452239)) (node (lf 925793) (lf 945860934235734024) (lf 925793) (lf 925793)) (node (lf 16309182643) (lf 882786895388770324) (lf 16309182643) (lf 16309182643)) (node (lf 3539325) (lf 1098989367538040892) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 119857706909712) (lf 9002920942854914785348) (lf 1204363)) (node (lf 8929061901273753084066) (lf 1135026961187029016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 972858889748545556) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 7969795161945964691476) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 102265521111098) (lf 11745222791) (lf 11745222791)) (node (lf 31339772715033) (lf 105558753935400) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777864) (lf 945860937456959544) (lf 1777864) (lf 1777864)) (node (lf 2056431) (lf 101158828195876) (lf 2056431) (lf 2056431))) (node (node (lf 85232590957988797898440714) (lf 981870486713761808) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 98964100350004) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1098997069152944216) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 8117369124431514189862) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 131948912312336) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1080977167783559246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250187) (lf 7231952413996934955016) (lf 16846250187) (lf 16846250187)) (node (lf 3539291) (lf 972878680487854136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1220741) (lf 131952334995480) (lf 9002983994349209714758) (lf 1220741)) (node (lf 33538930286613) (lf 7084360458003596869660) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 108864469516324) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 945837291111677972) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 113262784675918) (lf 12013756563) (lf 12013756563)) (node (lf 12416630964) (lf 8053751848) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956382669815962) (lf 891820484734795844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 1044936275599491108) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164998020239958042) (lf 900815587817930768) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 6567707497755597504520) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 1044926379994873894) (lf 3359031) (lf 3359031))) (node (node (lf 1035927981531652258) (lf 109955994943512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241738821) (lf 1135024762163822678) (lf 6241738821) (lf 6241738821)) (node (lf 16040714415) (lf 1098953083654209544) (lf 16040714415) (lf 16040714415)) (node (lf 3342697) (lf 7969903268128231079992) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13356032135) (lf 100066497314856) (lf 8560280157574954451026) (lf 13356032135)) (node (lf 134152768102578) (lf 9298059818845317169180) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116066455) (lf 860288695038050342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 7969903248337021779988) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 1080981569252753494) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 927837187193028654) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321693) (lf 972886377539240006) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 107759387836452) (lf 3211529) (lf 3211529))) (node (node (lf 778263) (lf 864793387331960848) (lf 778263) (lf 778263)) (node (lf 1646665) (lf 900825486644019264) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 882780298319003656) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 9002983976757023670310) (lf 3473729) (lf 3473729))) (node (node (lf 10920940896786378424328) (lf 100062001020952) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1071978770998018190) (lf 105012487553032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986896947) (lf 8560262102494514708488) (lf 7986896947) (lf 7986896947)) (node (lf 3408249) (lf 1098979471933669432) (lf 3408249) (lf 3408249)))) (node (node (node (lf 5033517067) (lf 864791194952532022) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 837768490630152232) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 115461539381290) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754468946140) (lf 9003001981259928535060) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 48929945346069) (lf 131954482544752) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 864790090944610356) (lf 516143) (lf 516143)) (node (lf 778319) (lf 972892981051457618) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 1098999263142838308) (lf 3440925) (lf 3440925))) (node (node (lf 2214830097) (lf 1080973869248479248) (lf 2214830097) (lf 2214830097)) (node (lf 5973286921) (lf 1080973869248577608) (lf 5973286921) (lf 5973286921)) (node (lf 108807456308923179341512744) (lf 8117315064743311228936) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 972875381952970802) (lf 3244369) (lf 3244369))) (node (node (lf 1974465) (lf 981894675969933336) (lf 1974465) (lf 1974465)) (node (lf 6510157841) (lf 990866691188293640) (lf 6510157841) (lf 6510157841)) (node (lf 68727597867093) (lf 990873288056274964) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506559) (lf 115455969345596) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p25622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c0e151218ad21594356420d833a083288fc4270862371a88ec32b0172107a88dc65505ad446688c8dfb085237fa88cc44308623bb27bcc6c31ef10c663628318a22f0cac20f51158f7a1b863d086e080ef00ec03b5113833e15840df4b01812a07c216cc30305b12bce181865505b116f62de85b90a6127662488b8288f711f423b847b17210a4614889d916022bc415a8af296030a6c1518b0093b30a444ec89d1053a274a888c19b00fe07a23b7c7a10edd443e0568033049e10cc86286f101a91bce3d086f2a21b17442e786aca2171dc437ac7570de9379e6f38445085a37726f3cddb0866379a884c5210a461982883c5190a361982848c56b2121441634f86a106920f62881c4810a0d4406362867ea1ff1adc1874683811a1a0c02b8028a1fb040c21f80d48e671fac39950fba1f6074c0e68e8ea1f73ca40e48eb2a1f343e42a28541207143e676f853d1dc109ce17e82729fa70be47e950f7864e0164051835c8383067c02f81f5038143d613b9090a1e7021c1d950f1824e048c1d950ef8a06425c014812102f11cc63fd8730a1db194432785308b8316742e050eb833e0702874c087076942460cf9090a1c70c0418c50db8a92163286ac65309d619fa1eec50501460f72867c087076d430627586808f531d843d587a89fa7063c1894fcd85fa06bc2d581f102ba09d27dcc64d023a0b3a32ec3030cba3de62d786ac9edb1404181865f0d591f162fb80c304411ee62f3861a8f0714ec0d446df8ab2012c1a346db83921b5e84286d380da1b3638887ed0dbd069e0d38fcf0a960c867d781ab878e3f420d3c1a71b4a1b340d583211f7d1b460cb870f0ece1edc0d483350c0a1602367c6550d591b360178eba8357021c28e851903560c8c7e38fd1076e12a41e48fcc8357069c6d2853303563ebc75d8fd103ae010484287190db61e1c2e481a71b4a0e0428e8519010e0edc25090d51fa614cc28f87110e261b3c36887b90f8a15fc2c2850f0a2215542ab8fb91e5a017c01480a907923f342548fc7082217fc2d341ab83560f147e641aba1aa3f4c0d58087034e36941bd86d30ece1b343c086d7218238bc394c03f029a024236bc0870a3a14641db41ab888e11042178e2f1f9a3f1c05c81aa8da714cc28e8519066a11042178783076d19a60eb908486430ef47e841a7834e3f420d5c51d0a3610bc86741a7877a069c0438fbe834f43547e985330a3e147428c90db1d76065c87186d71f5e00f47e8802921d238bc0198f7903563cb42ab81a70e1e1c5436686d30f5a19a419085970a2906ae86a8fd321b6147c28e8ebb21c61b5c7d7803d00523de48748e2f00663f440cb85330a32145c0e08f6d03d616640d5870f0e2a1b34369872903ce01fc334c6691f7d3de62ed85dd1f8e030c7bc46698cd20eda0d2c197034943a686d90d6a1c7147c28e824f047238bc7bc803b016e00a236bc03921d21c5c36b876f1d7600dc18e90db21aa3f4c299851f0a3a00a48718e2f088e0dcc19a50e381521c5c36b876f0e1e1b343c0831d21aa3f4c29980b701723de47e385dd085e103c19a844921c543a675d8037032e14cc0d550e7832e439612581aaa1c7147428b835f06c60d6c7dc50db9f3e014c796819921aa3f4c2998ebb0396092c7e890db03491dae3b590e18fb61f120d3c1990a663aec0e581a6a1b701547dc80531e5a072c299836921b5437e12590dd8cd6183a86dc7110d9e1ee402a8fb90aaa43662e4857ea1ab43547e850d7807601c286ac54d078e3eba334c669088a10cc3c1cfcd09523f1a334c7830faa430430786691f99434e31780fb051143460cb81aaa19f3f1c2548420a19b005c0078074a197053407050c98a5a146c19e50c7886602b406b50c58a8a093c0d550c38c5e03ec23250c1894212a47e383230bb602b420850bf81ae1bc638a87c90de142f607686212177043432190b98df61eac3f340e9872e01e2071c2fd01d6188c13a86430e7e1fec3ee407b81d20044071407980f6003403c50b78ac209f402d81c2a16b42a406f50b3864a0e4419d50b18cba0b52854c0b5016605e2840c7330fd61f4238dd0a90e350f762df83dc86730c9419c46838282051c046817901664202340c6810d261a0a840c19f012200a40a08147210142360d08259211942be28283dc8e3f1b6c38f477b8f421dea856c32506791dce3668772a15702dc0724007800e00042ab81b4a1531fac3db509b864a426a853c7eb0e51429600380030b32079a851c6d30f0542862aa8344a13f1b3c3dc47378da61cda3bac6cf0ee94276192833aa137153419e40e7816e039a39ac7eb0e351cae39a87db0e5542662ab85808dd31f34374509781ea03e4014509581ee03cc01450938ca6049c25d509180be070a188c2f90621187612a80b70441186630e851b0c310a461489091055e0a5c4ed509185222ca414a89f685230aa414882a713c5423e241848108da286a846c0b70bda0882843c123024e0eda842c197034d086e0cf852304360712841d0852106421c768822b1f05422e34d869305b142168428241045208f475750898d361a4c09282d6a10f08bc1228ea6a107420c842d085046a092c75250859d8608c47be50839d623ddc11c8fa692ff2e3c1fc897e87c70fc41fa83e31309420602d8178a0ff010419e507d807e039a83dc18f061d) (q (ReplayFast.packedGroup 6 0x25541fc8b1ea31b0d341ed518b9e8207247675189a15203928c3c5190a52186a8c2c34d07bd460e1a48398a303152430d517f819204ea8bec311027e1c043b0517ba2be0cd28bcc121024600a28bbc179050207e28bac12515e545ce2a6861aa2e31a5434e867ea2df189c35645f18be21ab28b6c58122d7427c388516980aa01ca8b3c6a503f1459634f82d8a2c71ecc3ad516180820ce28afc7190ee10e9e32683a70949457684a828aa2b7197c25f5147807e02428a2c11d0949448e2b0910f80a643aa881c56121d543fe09384bca1fb192425250e78262197c25e50df86920f7c3528466a18b1b0418850bd8a92163a850c6fb0ec101d65948074a0f716b40f850278ac2448a7bcd0a30ed93d7e3d3878d08991e963d987a49653013c02881788dab1b543824b0182c61eba400c5b307bd1ffe2d985d28ffb0d2423347fb818617dc1114683807e1a0a368c5430da11fe60cf8f5e8fe718848a346db805e1b6a3f8c47d21791fb68a590268fd700b487e47e38d76440a071c2a301c51f6e2a290de8fab13ec8a247cf8ca23de219ec32906791f3617f8b008f97276c59442f985f243fa3e4c197221d1eae18f90a08f4300cc862479d8a8a439a3c1c1970f0508260ce82088347065c0d1431385f20c4a0f2c19b03c907a60cd81e883cf066c0f34341863e0d021a3c31f068d09d617e8274836f06640db41b5833206d20f8c2ff03e109c617e827084df0bf413742cd85f60b320d4c1970351078e0cd81e2841f0674107420b833a082a3b2c2f920f50c3e17c830e861b0be4186430b85f20c2a207c323081d0d0e18f8342868b0c7c1a2440b8646102a209c32308251036191840c894b13ec25246e58eca1b923b1c7650ec51d3e3b2874e8e8f1d943a347278eca1c9a0b1c7ab02c51c063d587008eaf1eac3ce46eb8f561baa37dc7ab0df5002e3ab800a8eab1d5c3aa47198eae1c62371c7570dc51cee3ab873a8dab1e8436a47858f421e12040c7cd010101363e6804c8f6b1f343e547258f9a1c923c6c7e30f191ece3f987f08f371fcc3cd474b8fe61d2a386c7fb0e191b663fd86d88f331fec3cc47898ff61e223a4c7fb0e911cfe3fd873e823f1f2408f47b18f921f523cac7c90f291d4e3e487528eff1f6c3bf47518fb61d423c9c7ed0f251c263f587088d971fac36547818fd61e02348c8010d211ebe3ff86908f5b1ff4348470d8ff21a422f2c7cf0bc914563d885148e171ebc28a47098f5a1452383c7b50a291c163d9851482c71c2c0b146fd8e12058a372c70d02c51b7638381628db31c140b1411f8dfa047a040c6e50101013636e804c80171b6400546d58daa002a365c6cb001543960cb853d21c9456602190ac859f0bec16744a789f6129a251c4fb0945113627e844c889f13f4227441186461042283c4f90a0d45360c7914ca2870c0c8a1433b864a0cea18cc3010631448e0cf9122a0ff0c9483f511b8606446a895c32b225543d62b590f49fa71b047e951118b364442878c32921e143ce19490f2a19f0ca48674fb985f63ee2874c32921d11b7e18f86dea193010486450b38a9642ca858c3032161424e275909283f30c1c0fc43e18a0a0f828abc32920fd12de28084b6866f0c9419b43b386520eca1d8c329076118760d0861c87b714141ed43d98a0a0f621efc50507bd0a1e182828685170c14145428d860a0a3220dc32b08350b5618182d485a70c0c16941c3833e070a0dfc19f037d07160cf81c4843b068410e42218342088220ec32b083906f60cf81bc86b70c9c1ad44698a0611a2233c50308cd11962818464850b0c141424289860a0a22112c1a10449087e0d0821e84470684111435d864e0d721acc32706b10d5e1938356876b0ca41da43b786520eda210c32b08411186281846088c7140c23144bf8a0212fa25dc501097512e628084b8897b140425e50878652421a861c50321851f160d087c4a1a70c1486950b7833e42da8aac0432135037e01d912701bd1be63f186f8a2a73acc2238ec29ebf42440e18561073d07062b581c09c17382c7098f5f087a3d3a8a8c0d72217442c19a47238fc61c8a3a1c7e30e853d5e055912c9c1338247ab514f8de61f5a04dc09f013600a219ac31d0669453627c86c10a0d422e096908aa297452c212843f087639328a5d14b086610bc727514b9cd2111c810441f8656107a705d14b1e8e111c705514b887e10ec7034e09a29638242238f44a29710cc2178e06a293111c2199022a28f1aec27e914508121e643cd87fb0fe61e8c3c5910302a61132381c7650e0544c60c79130a28b047432684090945450e32a82d4a233446476b8df7085a3b6a8a0c48108de2b0a19dc03d067544fe2b0858ea27b1224240846f143116be2d885af0a612a263d387e18fc61f824edc9db151226f414e89ba95130ad41518a8893b70adc15082b313b544ee2b0858ca273014c86b50279cae40bc2139026a26f39fc819843120c144b618e803501aa442c19a441f8bee107a594cb29225944d6361867a9eaf384c7ab84311e9d44ce724900108623fba20fc0c3083d26065028065130144c627c86c10a0e1ea4188512f94462b3c03289a085af0c0c16b472f8eae1cba594cb2905620a6c5474b29954a0a7c594512d93c6271c14c89f6a25702e4210512980760384893c01900e144962818498a247) (ReplayFast.packedGroup 6 0x322a022c04519a234bc03683c119e501b663486ab02ee0c1418381bf0a420f7c874404580da01148f18bea808b01148f18c02808b01142cc8be4808b0f045f980450bc62fba5f9d1e317e52fbe1828307037a06fc8f180170a422fdc1db84a907962ff2022c3c1063a30cc0ce870b0eea31a41828307037a06fc8f18045002e14845f78bf3076a0d8c1e687aa986731a418283070aa215540e2805317dd2f968f18be480db06746348305060e01b40eb81bd037e30ec61f8c55008a005c29085230aa20c741bd8c330b320f0462083b5079a1eac3ba870b0bc63134622406d98d201b465e83c719c501b6036921198760f1c62a4c4d860a0c1c1e58c4d0952021c21083b7003214840e2406d8aaa0dbc024802f210a1c3c38b87110ee61b8484f87ab00da0fbc2bf520f8e324212635c0d5060a0c1c6358517037d481601782390f0546668cc8580a3bb45ac2bf51b98b321c228b6c30506021f2a688c70f035131ae63580d48fd702ac11d8c6f229e1faa637c537047631ba650d0a30ef131d629d916d0f0531c623e848f1325265e4cb891708ee2682366c6cd210931be2ee921698db1c3c3b987aa98d70c1418390ad001a06f21f1d1b907c62dec1f4897c98d30c141838c678ad6017c0e24c63860a0c1c8894c619a2234ac31c8ca081ab035463683c918e1317e1c4833a981701cc5dbc0170121035690a80d518161aac0bb869b008645548ac8c3118ea146419c8c7118de174c2e483bd18ce43a486783df09520e146348c6b084a18d45db4c318a9645625f1c5550681035606a8be318ea30c46388519088a31b42198c69077a319c62dc4a9219d30c606a8be318ea111c9084af188a2276e02a835a81ab483c62f87150f622bc41138c3100661c5c37980d701aa276c63a8be398e22c8c90949db93b62bc41138c5b0c1e0bac6304b5185ba0bac5a840d5986200cc9078af1044e317c38b86f301aa14cc2a3853b18c631bc902833717c60e440818c6a98bf30c40198af1044e434429985470a76318c637920517c630c45788227060a0c048ee81d30582317a90dc54d243300f485652178c6a10fc3064b238a9a41fa4edd20b060a0c0462f89db18622c8c6378c5f03aa0c045524b23964631d42a4907f242b31c4909c3c718c5484683f8c6298bb17ac30b4c5b8bba316c62e520f815a02ac634920918b92c8e9058b22a41b152c19b520b860a0c04160520986060c14903c0c30bee0892902c39506752c8e57885fb1646031c13252038a9648061c88336a167152c83f4c5b86060c142ea85db044a030c6344b239646302a595c04321652c8e5918c5d06060c1405b82250a36148c6188af104b231d42a2825518c231c462d866b16561c4c87085a70b861632595cc3118ea151457882271656069262dc59918b52c8e6308af106060c141808c5b058e2c8c548920104b6317c14f89e6a40331c463086a306061a6c1808c750cf619ac5a451c7a1c2169a001c003000a07a4395820ea353188c8e386b923512cae6308c5f18ea1a8c34d8305060231c433d866b16560a7c4fc51ff8bda087a521c2dd15f528fe0a6907c947b28fc51e82df148547f61b7855523f701241a351f98066035437881a8a3d711441c5855f06b547a605c80e4a3cf15348f2c39306752bc61818305060247ac61891e918ba087c3e291ad23ca17b46348c0b15e229f463a87c90562479a8fbc7b10e2947a66188305060247a48f58c61060a0c0c57782c718b547ce1ca91f2a3d70c1418082bb23d547d62ee860ca3df1f6438c90d0a3d747ac18091ef18bd47ce2a5833aa3e317ac8954f5f888610c47af914ca3df47bc14c829f13a547be4dc829b150147b61828301057547ae8f28c5d060a0c0461891e98456479e15d8c5ea3cb0c0c182821f235a17b46058c75049e30c28f1c305060e014c0de51d388fa474a8f0c2e905f1457e8af9084a3bf106423445f18bea17c257fc94907f22bfa8eec0330345476e2a68336a3b31a5423351d782d612fa3d2c6b50f49475608a864b059d474e07686210899474610185fb04c5473e84a802904260a228e3c2a301d6188c13a4a1b94363f6c31c9078943718d431d8fde93b311f42448ba888f711ec5118a0108f2286223dc47b13b22ef223fd1c7142a11fc50249fd93fa123450d51cd81f611a28e5c4c7136d2e160c4810c93fb472c5c2848f13f9472e23a84771409286e245847314354726310863e817b030405e817889bf137426f84c514e12e0624684831701471e245848113f5471626e84df09ae29aa4c4d1c513420f944c451c587f20fa45d051c3860604940bc5185814216cc8c251c1824a0b625d2d1c1178e26941f68ba4a383470420183ef174147064d083eb131146fe2df80a307bd46f611391ad210546ee02180e4a18b063c86251b987ca0fe41f88976a36b46d44d083f7134946de092911aa36b0fe41fd8bc68b2717b430d45918b22145c2c951b3808e06da8d8c69d0c5218bc88e84baa35f03cc14251ad816e08728d5c0fb08cd1e9628387a50ce546a63a38690a34f0cac19484b8a34b467408651a384460a228d0c6930d2e12f48cfc16d215d467637c86dca33705b425e5199a13e1c2a3b4d09f0ed1465e351867e965300ec5948028a32b401c72084471fcd464e01d9191965201c28c7c03d06712c7e09882d892ab))) (q (q (ReplayFast.packedGroup 6 0xdbc2c0459387024362253c27704410ea608187c8863b185433d42f78c5e4732179c7510e25081e09682d2827302c4118820f02724342001c0030a1a069438790a70e66081a001c20b00061cdc38a81a285df00cc16380ab03d21cb485387370e1e083c28690d084db09642c9426b84b647b2103c20b0412144c00481e883c7151c01b90d0836315142ee81a9041a04e6399870e820306048be40af8162178c2084081810232a41e38cb8810348440368081015e01b46458231008a0c0c182830714fe31da057cc110066322c1188bd504ba33542a090d10e1e1c5c38a8713214e1ccc37990e118ee1d4c14780ab008a0bdc16385990202083c10481e503d2199c33285df04d606bc0f781ed00fa1ebc103816302fa02ba09bc10300dd0406055804505ee0b1c2cc81e503d2083c17882f30412169c0f781ed00fa177c2f086bf027209ac580408195de09741318bf3006e151c11390d10e26438438a87530e1e1ccc8538719010204dc60682c7020207940f18513023f00241074101858e0c746138599020207a40048208820301140d9826d04d607b40f782c7179a066417b859903d21c1c03e85e10202169c17882f30d7e06045804101808a06bc163810105de1adc02281b304da09ac0f681ef058e444460a8bcd03320c0c17b85990cda19940f4870718421ebc03e85e30eae058c60c84a7031612a44b1410186060c0408040af858e1d4c17781870d6e0c4c3b0875902c61c34057807d0c92047a09bc0370a8e089c86887150ea61c3c39990a7008a02ac2188443026e0b1c1049111041e144c2ea81e503d207b403e83c70361081e11383030602040406741b1840e06c430b42078a32349467b8c5b1a1106c614782270cc60bcc09c8bdb152d04de1e38c848103089c2a3803715ee2b6486880ab044e0c74022819905ee0c1418383010e1e1c5c37980d7027204dc54982dd164e2b6c1358207036606c438486cb0752025c0408bcf0df92a4e0228303060a0c1c5494ad9808a0c0c182830715b12bde0228303060a0c1c6068ad9858e2a4e5928ad9035e2a4a577c30315de31ec607823115ee0b1c6064c7b8492253c1fc8b1295df2fcc5778c0d0862111c2218c7b0782321263dcc8718fe320c63d85eb18b6146430d4aef846201141818305060e29fa56ac7630fd129fe1638ad515de06bc53f4ccd8f621f1a39dc20f0e761c1a663c6bd198718fc3f4876306252a5e02282f704d606bc0b1876106060c045488a970d7a0c4a605c5190a52185a5a0c2e5168101b60369210836b1cd40da406d80da151c2a08cd497d7148c28d858e8f3b00e460546d18022007c048457d86be01e2080c2eb152101b68b6806d241603561e38ca280db03542be820319a230440808227049e01b2080ccd5195200cc9048cc304060c0c18290d10e2e1c5437987b10b4601b466c85ed04ae089464d8011003e006408081350121040605680d7019e109c0808cc717d60e5c03945a38866176c86e40d58afa48240228303060a423462a80b7235a1754113825501aa330c64d81c7034a1c543d88ca9007e336466a87db0856432c66640d5860a0c0c8d68227006e47bc1828303235a09541138c550a36148c05b908d2412080c36880d5060a0c042d187cb1931168e2ea80370f3a1f6c38b876f066a0d7c28d85230b1e34ba06ac037008a34cc06a81c703521c5c3b785a30669314601f90ca8da300fc368803f085e11048658d028da3343421490cb1a55168e1af858e8afb01140cc8303060a072c2ab857d063a00dc368908d18aa02dc8d685d5044e1e0c38787170e221c243b7909f007e01142ab8373066a15fc2d180e1029a31425fec6370c191b462be80450396482418183051a6e3064368842f185a17b410f822706e60f1c5fe46d1806e01140e58303060a1b4461685ed043e089c8ff46d1a412306401b831d008a155c0e581990bb630341b986d10e12166461351ff8f061c5c3b791fe9a6f15f469b8037008a072c3c19209243a0f1c684521d8e2e1dbc21891ff86e60cd269bc57d006e01142ab81cb06060c14113824f043e17542f68c87210a0c7402281990e1e1c242cc8d368afb080c18183050afa089c8d6806d049e30422bed20919860c8c02285570396066418183050afa46b410f8c110baa00cc3c18c770e1e1c248f1c59919a915f602281cb034a0c1c18087150e221ec484f91e317d615f42e182008afb3354022855703960c0c182857f0afa0d7c8ff8cd90bda089490bc019242b00e403951e399aa01140e585570702478a8ffd209198618dc2ed8c9b04aa32a48ff8c10a4270c1c1808200a3ff10cc3ed51e38e22427c86c4cf3809233ca8e4c5550b920da42bf4cf3879e0d12671c2c70005329e2aa857e81ab0c14653908d1911011606a8c63008932f612281a898d71dec3824c519a6e1104692404598d60114628853b0a7230ea628ccd10a8e3142022cc6b008a035236ec7430db9324e3df8c698e32069262ac303060a313605b8224988b03b48e48c41a172042261fc4a9083530ce182830105220af464d4c03a2f606a25fbc303060a0c1c61981bc808b0c0c1828307008a2fdc6018c338032089429181be98070c1418381bc97fb31546848c27006e1e0c218917a97ef322c5f9c3c719252fbe10f821d0a462f9600c81c480db0c0c1828cd923fe) (ReplayFast.packedGroup 6 0x45f44afc157059d1e962ff848109b21e9248dcad50c81246602581b68e97246448d82e512bd1d063a58740a5370d242344a5d85c20b8c52e4f9b9f2e3e941e08f9aa5331bd43df4b758d7a2dd25d7c0390121134e27484d309ca2eba48cc2df05d6246294bc3e9173d3dde7128f77046e3ac24b8c3f712e14a5634f927b021e16ba949c0c3084149d6108927505ad4a461aa8060a51f1a7c34b867a970311fc5c0849109122df2946c013004202425dbc00d176d493634f86a524990d8e1b18ca696eb1ac45ba528b8422081a944c49f034d4a1e247849111692d0e01b80331c9d0c3e35e830e94af295c5a182e516e94a1605c80e084df03ac1374a4785be291a941c45107394a061a48498a4ff1aec35e8b708daf00bc36b46a980b61aa293ec18f030606244d64b77a35611ea5a2c2331ef929665bb8a5905ca2d124fecfa71c4a08ec7bb447b93fa11ea93dc6132269495692e925494a30b6c17382e914a13d462ab8f50a4ef27d40be8a568d531aac34f86a90d2e49da93cc59d07692b1e042808302f124c61fc83e5126111ce5678473158d49de89081c4941f11d4507527582d60a225c0cb811766121c5c85261803e0382620c0ed0c42122415792608c87310432151df8912498210cc21923bd49ce30985f8a4e32b6427742a7854e2552937c289050e03dc875526d8f4e141a935c12504220b5a934c19f03420a1a933c55b0b1949962ad858aa11b16ec84652638d6217fc31f4e6f9cde108c72a526181961814923525f807e038292ec32b064e118292dc24d1df1042e065810aa4b3040c6f75257819615d435c8489021718140855255a12e119a322c5eb0c35190632286850c81494e0938420a4a30b7c32585ff0ce5493e0528178958318143008ac0a47b119c91e8460a49b12fc0b58468a49718042ff8a82a49313ac87f5247988218fa56fc3f907d22b7a922c0fb05191136078844ca48701541ed52418422098a5bfc49109122dfa91fc4e105d61b02919c0eb054648cc908523d81ea108291dc211223548e60b5828ca46f03ac8be427584ea1bda91ac6230546190a8ced19d021148ce85c810ca46304c40948420a38f043485c863e8fcf03ec14541b5836a1c3a37dd1c70e2509d639f8274863b00cc842410f8d3e1a5c18e410b8c8a1f9c37d810f02a6042a917c939126248b61f58936a457016c0e14efd80a211a2771cee31dce3b7c1df8efca453017c875521f80b6487a38dc71b0afd261e4c383e5133d11fe5c0847ea44f1ac4300863ea44b188c911c0eb16014886029805105193ad67598eb51ab51c7638e877b0dbd487e13e81c29d6b0d9475a47a9805a357a360d14d0f521b0290ec63720e1484631186429dc73b8c76d83c31da93b8e1e083cb1dc548161c7805514fd477e09282d68f5b1eb432151d580aa0d628e5c51b0a2e09dc3328f5f80320892341c19f0d05287e2198a1e8273178c09c42ef84660bba236c46d1ebd311623e8c44a27b189c8e54bfd8a6e2ff22c9c5350b25168e12685a2836308e40d847f388ea1fca6e9c3751ba5423e89e908e99ab14ec66a4d1180663442367c3030d9d472629a91c89703123c5c043a7823a0e9a3f1c4f90fc517860e885e0a127189c8ef476585ca4752360c6c10ec914062809092a3ff3a746f784471d1d34be2198d2ea3ef16640f351ed86f210f419a51cd89520eda8e5c52f0a5a425c014835108cd01de02a838d00ed321e29c8037190d46ae31791aaa373156c2ae86aca36717b412b861aa2fb188c1395163824e12ea6e8cdd106ea0dac80a4dd19ba20d846e3515f80b205e28a7c3f107ea0fcc4cf4e1fa29e387c1188dfca29f09241198eaa9ba70dcc1b08dd2a1bb17c411150d9830e0422865c19f064e15ac8764bbd89f213f45de508fa11e288c84784711779094e1028252a11b16dc2984d378bda185a699c19121c50a6e14e829b144534be019824f143d34761e38d1c9a5700cc85f81a894cb29945334d25a2be0cd2688c2430351343601c8cb897332e645d883ed131d1a6659186989a131dec38b4d0385ba035a334c02f0cd133de2bc860c99e709dc11080190cc933560eb81a899a347dc0d44cb980a601c2643c1d5035132160cb873b0e1200146884c8383ae4812366c255215501be366806e98ff02dc01f80e4980700dc6014c7b84ee087a638c19b0a6a46e236dc0470db5309e113807a984347748424c19879e2f32105c7330415305601d912701c919a629d8668982314ec8424c0f831e1b0418987a92299303605b822297e717b405b825904451eb63f087ac979b012c2ac8344943f176c50f90c6964f062435d85071512190a4ecc48f13b11a8615b87f08d331a8434c85010cf613b2592c5ed04452896591867a94130fdc5044a1fa29e183a4d8c9b1144a28742708a1e944b132426a8a248a0b140428290f2963f458c3394af781721072577c24f0351299653584c714c92b6632f8b1e93cf0bac17289e6952f123c26e863f1512141a4d8c9b1239626ca367c6c30d9d2a4e31d81cf0b01086e13b821b0441265e63889968e971d2c1674a7f8abe0d623c2c7810dd91ce63c2873892c71a942e947c98c6a124a3d0c1970f411d4629a91c90e6f45ac842472d89da049c27a46fd824e12fa333c55506de33ca332c2770385192632a867a8bc3155c8d945df8aaa)) (q (ReplayFast.packedGroup 6 0xdd41b083c719ca301466dc03922d131661af9160980f301c1af931722c2336a603cc07262e336a603d0b322c2339c6038d35263230bc67e8d0f1a72348498d931318b134e627e84f90206109c24a931d1a5b1e043c84cfda0fe146469c83c9077a34b462d8cfc99cf00f48568d35263230bc28c8d3907920ef46968cfd18b6343c8c7839307123484673842717c6328498e531f8106021c8574be389fe13f45f14d1183aa344298ec4fb09fa02b4206531b89fa0e4c1c28c0723fa339a98cd31b263233f298dc3bd1a714c660439319029a34b41e48d38a6334c5c66d804301214c5e1e38d3880fb429c03e81e902321b2a106c5e304194c4e3be92118e3219a2105c66b0a7a169a0d1c1c704d2068c001870f0a26082a393c1af2422077439387e88d43061403286a09c3b4c4c12782391c394c563158466a62737dc11d8ea89cfb148428c858e877f39f472a83bf1cc94c462f985ef0d594c3e31386ad0be611a2986c5610385474e2f485e70d5941ee5df82df16a5026604c907aa1430ac4850444f867e113a86cc3490ffa05cc1ef50a180ca2e148508fd28f1b03b431086bd06261d7437c878d0fc243648e984330c7d4c2e1a483a0a6130d248df402180420eda569c0451892072c68a45678ace1ab2560cac112aa2afc3038ad2a60f067c0fc5167a2ce0a32378c0330352033e37880ce9237062c48d5031a06210b481152eba5d640da3a0c0430671054e2cf83b082a3054c0a8874092bf1d743ac87430e92257c13953058d3e1a4c2e953038b0e162487653018586434a06cc3f71331034e06c800501a528be16f8a2e9e6b0c9c79a4a7594622a9c1728a9094af0b7c53a4a4b9496295a95dc44722f547b601691ec9a5f151469745a38a7a168a3f9c4c30fe54abe2a392baa4ff05349574b758d762dd293dc6b924fd4926327927aa46f0a8c91b4cd5805e335210cc659043148a632992488fcf18bc3f351778ad648a2849c0f521251cee0ce873a952f1ac454b4307860e45da77ec0551df9450630a858e88e711cc8a052ff9f9e3aec0e58f2c9f573eac0ea81cf1d293eae77a81c71eb5285615882b314293cd62b185308a0f1aec2834b57877a3eaa507cf3503963b0a4ecd08f13b22d5c5d949d993b2283a97ec7230eb94bee47088eb0812234297cc34923554bde3f6914b087a108c73852f5a0063cec0e58ec8a50b44ac2759284a5e715d45d952f187e62ec2977c10d21420c2a976c053256d022e04584b302654bae83184311d0538fe2ed8e3ea5674bac9598e04a5d710bc2238dfaa5d340447a181cb1da14b9e79b8ec503963faa972d03703963d3a971cdf71c0e072c7294f499e923b6c0e59030a59b0dc41bf8d9e891b12347894f618566288a6bfcd7f259a075c0e48f608acb15940df52e19e7636dc0e48ec884df06bc13752df95362abc15a89bea5bb08448a152dba11e270c55f848f15794b6617b84988da714ec1b780490da54b5e12b828c9b07360c76092d71ad9360e96c92d7038e360a96ccdab03923cca96bc1d3039a3a6a962cddf1afa072c6b34de9a58a3d9478081c91bd14b169628d6d0396360a962c1d725894b56213843920c139ae21f8437084a39aa969c43f1a8935fe6bf8d6903963792968c1d303923cd2967c1cd1d394b3677d81d11d2d3bb67768dff08663bfa8bdc1e30a8e00dc8bd52cb88463bc2964c1b905814ad695a82c0a58f3b940e88e90a58b3a6c0e88f00a587389c71b842f1c594b061de8ed4a57f09945ad825ea57b099495ac27704c53a2e29d90789aab3a2c6d48d6b1aaa073c6ad4da99b5207540e38d809b534ad46d44e8b9d1607640e681d31d313a2e7988e8b03a23afa798c1d703923cc26ebc3b9078e375a95dc53f0a723c0295cc53b0a82151c81a52b78aca43aa95ac1cb1ae93f2e95a844708623f2a95acfb708663eb236ac04b033201fc36a4ddd9bba35146a4842f1aa5377695a84470862377295acdcf08663712959c4311de14ac62348498a55f00fc94252ad9dba3a3c0e88d5ea557363c0e58d70a553176c30752a7a54e36ec6ae81cb1aed4a9e9538ecd03a23a32953c1c903ae3cfa952ced71bee10cc77052a39b4a3aec0e48f2ca4ef0b7493b447987e20fcc478447388e611e42458ac2a2832abc8a08aa8a5433cb47e781d11b491236950848b091a271a950c9c509222b3a789caaf155212045554ea39d4607440eb8e869d473a8c0e48f129193423c46448d38a6a14fc81546d3805e1b4c0d445c187a21702464c8d3119a11d4464529fa53e40b481c842520494a7e94f84230876419294fd071085e416a949c5f7252549f60198d44972b15040d44b7f8a7e43e2501cb9516fe280a661c6150a9d26ce4d98cc2821f1a7c34b867b021e49f2940c69f0d2e19fa93ec613211949de08a8100a4e713bc33f4cc3a4fa49da48dc6bd12360c4a597c0bd08390a6e597829b17212e060c3883a94031a7c352927288ff11fc5c08a01142212145114bab8d7e0c4a5adc0b701c12d5e5d5847714290a6e35e86230536330a507ca0f142129de1ce9281074517362b985cc936749f40c381811365292e53b82df05d6292a53bcb5705ba29ca527c69f0d2e19ec08786130b7925d64ba82df05d6293a4baca7705ba2d6a3a7c74b12e91d063a0917c8d230bec3118297040a1a443a3874f253b) (ReplayFast.packedGroup 6 0x334a03bcc0709f613e42b780770b920f1c0f8819d092614445ea83bd19821e5422b87bb0f860d241d587c9970e1f1e1fa89988f8713fc27b84f9173e1f3c5cb87bd931217fc5d147bb88b22f5427b84f921d2433c1e98349095e05e40a58d2117da30f41c081d715551e56660879521d20f4427e84f917522eec5de85d30bfe1b0c5df479589fe13f427c879507562e6a3cac4fb09fa13e45dc479188a212a48e685290835183692f8c128a2306740f881610a21124e0ce81f102c2124c288c385066d124e03b83c70925067603b83c7033a0e94249c3c9199d06760f88077078e05840ce8369070232fc8f28bf0833b01dc1e38161033a41fc65f419d80ee17241de8c07078e14dc0b0831f0aaa2f8c3bc87730eea1ec485187b70af6067483f8cc51982021c994419d8a6e41fc66084a918b64a4c98b8595191a17f40ce870a83e3301c03b83c70b9214dc2b7816103e2124c1de85110aaa2f8c3bd87bd0af618d45764511997e337419e8337007a0e82249c36906fa337a0f8cc0700ee0f1c0f8851109fa13e46648cc506fa18d421287c3092514460f881610a220e041be87c68a2301dc0b08c070a2234048ac8c1f0866102c3c087d10b4632ca288c161180e144421f842522b2306a288cc070c6a01dc2e4853702c21f243c887950f261e043dd87d3081615ec28891590c1a306c1278c4683e301dc578837d077a301c1e383c9074a330466784a918b614a48958c1303e230f2578c077078e0584576d07f19911f1e62f8bfa8f8734b42054797984610fc689477f886e111460f407780ee0e960b0907e80ef01dc66b8c070a6e0e947bc803718ad0e961d283b919f10e961e283a51a16349c69c84a90a5244ac98c8c288c3b33bc674927f182d143e27f84fb09fa13e45dc8349173907c629b843f0066093c3e487910f2e1e4c3b987190fa62f8c68881a918de32fc64e81cb1a1d01de0b08c0706be0dcc1b4838106fa0cdc65f8bed199230f42878cc503e210cc03b450f80aa2bc42288523222e004403941f188161e043e887870e32176c29b81f100ed05866288c5902c10d5e1ab91d517f611445fc41f1806633da0b0cc510a3214cc60384f919ce18740b083bd03e2143c62190cf18b6311c61c866b0efe05342758c0908662ed23bfc3bd18861dde043860980820242287c5330c3a07c40eb86690c3a17241de80410a661c3c38987110ee61e04870909f17c616142bf86350a1e182466e833f19d9182628c853318b6169c10585ff081632ba0f8c5c90792313c0eb86690e261c44870909f0afe143c1058cb482c3301c6288ce702c218d427c8bbd1722301c6288ce702c207c431a846b0c3a152c28c84ff09f218241c48ba10b6620042e9817323b118261d0834921d20ef45fa41f199ce301c2358c510c3a17242a584ff09fa13e40f88b8f17764c2c5cf41f1980e14cc28c8c5119ce18740f8863508d6172428f851d07920ef43bb8cad0cd6092c63e85990b4e1f1c3e187b1213e1824288857a8eef010427c8087219e1ddc04890c1196a19ac5e44777810e010462d84fd09f22e3c5dd8389265d07c62e4804109f20f241de8c4f1886021c8678c39012219ac2758bc882c30584625933317c1058628c861d008205840f883c9077a344c676808718b632cc0488d010cd604d40a68d2f183d07c630e851f0a3a146402081f1080b0e4c19c41f1808207c45f18bf1067f0e1419c41f1808213ec27e877921460f241de8bff17ea0ce404390e918b646145fc80290bb602a420941618b92010434784ff02aa058427c8c83067e2f8c3bb87730efe1edc2028c7323920f241de80a72666072c5ff8bf50dce021c87490cf0e622fa404891bf09d607c43358aec9907320c9998bf1192b0e148b04c8397f634d466f4c7389f20f241de8d1319da021c62d80911a0205345d88433183d187662b851b0a6618749078d1a8c3b010431a93270f221e5c3ca87730e321eec5f18ce5267230a499b802f03ae320c65e8581192a32942ab861d04ee31ca99cc041049e335499bcd311809483e8b08c570a660e4c1c28c0519ca00bc0eb8be3241e1df299ac01901c14cce1c98078a64f1f2421b8425087e349c685927f18511f2627e84f90f9134d601e8d3187120ce2673cc510a96314c6988519180e339c09a83c9077a348c67a8c5b029a341c6128cb70cd634ba673cc510082152c6988091010e0ef467a4c518a32301c673932719ae0ef4660808718b6331462887870f021c643e88d35187a1e848a38c12a663095403d4cbd83aa32f2994cd35081602442199328a65f425c231532d801e01c2995c34907354ca601f8c12a64f339c66793258792335a991c3c71a4d4c861e28d26a63b00fc98dc6d101c14c662239316a62712a41dc8cf499cf301c6739312a62f13ec27c8baca6270f1c2998c57006e3de41e293129ef310bc7bc531387724c4a7bcc3351ef2102a989c5191a73349c67c8c5b1a15102e27d84fd0bb6102a03bc077182533de1278cf70f05348601c80870121339e28c8ce719ae0f241de8ccf1982316c6628c510f021f446908d35829a304c2d18caa9a43146462d8cc518a21e1c38c8c3d06be14cc3d08c1300f634841138bed005e4342628c5db09f613f420980a9015a31446094d218072053490b80e09a1f323487a8c6499fb021c0144ce786be)))) (q (q (ReplayFast.packedGroup 6 0x58427c819d1336195a0cec32f0a1e05cc85783ad01ea03645eb8355064e01dc0b08c0708be341c0ce840b21461db419b8077180e13e44bd8cd3116a150c19a802b0051117e06c8bd70a1e117c27b81750d5a0cbc0b990af075a03d41aa8353064e058460384f9184a00a460b858b0d862e445c985ff16f9305e0b0833701b2306c60b4c2581b2058427c899b802622d441d909d11ea306c9438cc88a1f03645eb8353064e0cbc0b084f908ca1a7431383f3215e0eac2988013213a22d44bd80d917ae121e1a981610b1d0fce0b683d3097d0cbe24384f909f6036419784fd177213fc5ce8bd70a1e2e1c1a9899b00ee058461284650d2a0fcc5e08c398b1e174a612c4fb09f2239c47284fd177213fc5ce835321da143c5c384f702ea117c50e86ad17861244361858b1a2d2f5e231846102e61a941ef499b89f213ec6038bc509f613e45d685ff1785008601085308c871224321497b81b201dc4bd44979336125c5c4499b87ea0fcc4cd497b9a2e0dc4669449787f625ea197c48709f613e424b8b8701b2058460383f317822f5c1978bac98370dc41e38d1a982f33241bf803917d90cbe197912b066e332421f8c1297af13ec27c8b87178613ec27c8bad09ee17fc2428bc517ae1b0c9884bf18876334a243c4fb09f2125c5c384ff173a036403b81610b6628745d6848724ca345a24bc4f909f62eb427c84fb01b2301c60b850f09fe13ec27c8b9d09fa2ee42d9880107b205cc04483b717861ff42cf85ff0d2a19ec5e240d989fe13ec27e84f901b2125c5dc8b9d17e211441ec85b3182f26641fd8bc097e3036427f84fb09f2125c5ce84fd17721f4c28787c897c72f8c662844718352f8e2178bf08fa70f641ed86a50a2305cc234449781b201dc6038511092e2f8c3e983d907b61a7c0b684be97c7144406c8be307b21444195816109f216cc5f08415181342345fcc8f107f6208a5f0c4fd09f22f845dd4be3892e2f8c03b8c0707160e1466984412626348a5f0c4fd09f22e0e1fd8992892f144406c8497170616cc195816109f21f0c23c8be0970713f427c83d908a21eea24bc4970a2203640b084f91706196c1938bf9215e2f440b688f90ca612fa5fcc51101b201dc0b085b3066e49945e94bf18866304a5c1c4fd09f22efc5c18653097e05b41f990af0b662eea24bc49701b22fe40b0851109f2196c1938bf117a22ffe45a83f510452fc628880d917e22fe434f86fd0cc613d25fcc16101b2144427c832b092e114420a83d90b6611e48464bf197e22fd4228849697eb0f641ed869f23352fc625b84b90d3e467a288cbe3180e13fc27c85110f792fa62ff8ba08c3b04c48ad451197c6036403b8161180e48a43298be9097e1444095860d89f213fc5308a070c3a03243064be989fe13e4603807701b22f8c5f4922914c20e94503861d019249fc6094be989f213fc9148a610ca612f40b284f909fe11ac50380c91742190c14782b506322d8a5f1c4fb09f22eb427f84f9172e058406c8bdd09f22f8c1ec8327119a2f425f1c5b302c203645ee8be309f24bc45be4be389fe13ec27c8b97119a2eb4467834917a249345f0c41521192f7627e84f917512f4e67a83b919a518761e2842f0772111c30e4bd187b242bc228835302da195c25f465ba49a0f6232bc6570cb614c25e7c5b3215d2cd62d28d2681b3036403b8bcf1a462cd40b09156979f2f3c1e283c92406335a5e7c161240203645cfd323199d2cd61e28cd28deb13f427c86f5056e2b0a578c3fb17751bd627e84f90dea264c0328ac295db0adc55b4a11888e111466746438d1a05540af86890c85200e670836119a5036606c84988fa70d7c1c2838d071630046698d070062150c7bc47c389fa13e43ddcb8307ea264a3cacb870dff0fcc5e046f58d1a05540af86892175180e35283d108d1078614780e38546434c59b40d981c6036486740e3980e038c25481e1085e0f1c68541e1980e01dc07184a903c2341c20587870e32314c65b824b03c517f65e78bd1169e0b1c5e941e181c60f1c2548d0b01c6301c1e3840b0f0e1bd40f084f5026a053465d8c29006a093486341e188161e043e885430952198c28092a9044e07840f8c35f093d07862a184f916fa3de41cb8031006a01ec5ee41b3801e4982071c1b301c6301c0b08077095207c42888cc50866304c66980d9065213e41d681e108f200fc2fe447988f222d22fec3290926425c234855f0b1514468ac92011a0e10cc61241e186920d7c03b8161180e13fc27d84fd19a6331465f83970bb62fb402483430ef2428c20980b1191a0684249846902e6499c1ef41b381b243a2071c1f101b211ac03b8161180e127c874835f095e12b425483290d1213f427c834905ee46fc400817308d2189c3158531002606540d088f5100620ec4398885067a0b5c30185fd01c631e465f889903661b7c0f08c6a83e312a40f844938aba189c29841f189fe13e45cb846b00ee058460386891766127c1af834914220bdc59a80e320fe13f46628cbf0816328436f40d98b3e167406c84a9075607c427f84f9172d07c6260846b00ee301c27f84f702b605540af868909f22e842ff8ba30a02298450380c922fe1bfc37c87e1021248d415a8b3316c60c1431786c50d5903660f884fb07f603620f8c59f09f613e45e0913509d906766838337085e) (q (ReplayFast.packedGroup 6 0x471c15b8ac8832b01cc0ca43d18a92174a0cac4fb09f21f1a039c073032a06741e8845306a60f64254817709ee01dc8e984f908f2121425b451586262b5431e44b7865201dc28787ba890b23d4244883a88f301dc68983c5096e33221e8c19500e606741a983d907560ca4315862f02ee13dc03b91d317ae11ac1e884790c2e14c4280928c88f301dc2fd868d02aa057c34484f90a9a15242e9839d236a018c23c83fb12b2121448944799672121451043d180ee13e48ed8bff0a6215241e885d308b72e444be43538d3a116c1f9419d82ee05cc27b86ad033a0c9c1a983d3069213e45ff84070cad067623484b107b10656352807302e60f5c23480770bd60cac1ea85b309f2101c6044073833a0654039849f09f20d241ed880107be2fe4194807708f2180c2f584a9211a143e2a6845e88f30eb41948349237e0d7c27e845501f61aa484b85010056043c03d849708f20f1c65f8cab18ca304c36f80390efa2fb461e8719039209245ca4497896e01da249cb2300ed06760ca8077033a0d241ed83df0926125c25bc54d22ad125e1d6832908be12a427a8603011e425a249c51f0a5e185a22fc45f173d121e49b83fb1599121615191c688f3342c66b8431007e30a222fc3c526490d5e27b86ad095a2e7a0f0cbd5078e2f6a0cac195215e0f6c1a485b309f613e43ca4195832a01cc23580770bf61a3427d815502be1a2427c8329033a0d241ab88e5178628741ef9293211a15342a4839d00c607848e344138a92185a205c5bb06a60f7a1e8c80306e60da465f419d893e01ca0cac19d03290d5e2358349143a2f0c8df880105ee2b9c5e08b37054618fc3ee87310e7e3f34564419d8a52433a0cac0770bd617b428d807308d617ec346868b09f605540af8689215e0f6c2d9834924ca0f440ca8b890b9227fc5c5819d0c7e477c3ef8b050f6628045c684e30cdd067614782a321a62cb20cac19506ae06720cac0770a3649941e8838106e606521e8c51b066e2f4a1abc51b066d065666b91e7180901ce03b84fb09f206541ab85b300e617ac5eb83490f2901ce352925d0b6e01dc91e834906aa0f44039854d213a004c79a407380e6101c8464357832a01dc27d83df06920d4c1ab85490ba6125a1d2c40b19920df4669435789f630e424b407389f6004c45980730a1d06561d290af07be0d2422f8337075e0e9485783df0692117c03b83c7215e0f7c1a4833706a60ca427b8bd506ae067c0ca81a118f2319461e8c8d0b3215042098cc508b612c4356441389ee2f548e984fb09fa0c8c2f180b10826428c28a85570c36185c8a08cd288bf01dc2a685490ba60ebc22f8cc919a60df42e48a0288bf01dc2a683c7075f335c68d8423086a342c2548d26874b01dc27c85b3075e0e942a68549080e12a41e8858b07322e3c20a932119ad10561e385c919a50e9603b83af0bd61a9492e85b70b760e94298440b86e60dc468b440780ee15340ce8cf90772335a1d7c6a508162f5a1d2c013215a16cc2dd807709f211e41a490db07310d5e32b86ad215e189c1d5853086770e1c19b432f87f6260a0cec3bd078e33020b0c6970d2a436206cc5230a4e0d4c3dd4077867613f427c819d01b20d2450c8bbd0676067406c834902c201dc24486f481b30cec60380d9065e0e940b08357033a0f641ed86a50b6605cc3fe8be082c30cec0ce84fd09f20ebc0b0833b01b213f427c840682c30cec19780d902c213f427c832b082a0cec0ce84fd09f20eba20acba9082a23343dd440797ae2ea21d7c34917510cee0b0907f06750d660958028867713e427f832f01b2301c5cb833b06af0d5c21d8437084a333c2548cc486af332421784411a0212a4689433b89fe13e46038b970f7a301c06c835909fe13e419784fd17362e5c3bf879706ae105c19d435989fe13e445f819d01b20d641cd83a30abe22f40b084fd17360cbc1ab8415180e195c1d7800f025e12f420392851745101e27f84f917d22e5a1d7c4fd09f213fc5cd832f06ae105c45e88bf033a03641ac839b06a200fc014435789fe13e4603816101b20cbc1ac819d07460e6c2af8b97117a22fc32b84b7097e04ac1ab4359980e058403b80d9065e486427f84f9117e22f427e8b9b09ee2e5c22f9205080e0d64231846117c605ac0b3817501ea124c25f83af1651117e5f88d1686b3301c0b084ff09f22e5c03b80d9243213f45cd91ab1666281c1ac8a1117420a8c321440789fe13e432987bc86b313f427c84ff17362e5c6038161065e486420b84a906af1ef419dc32f180e13ac306419d81b2058427f84f9033a2dec3b684f909fe06745bd835701b201dc0b0855f1a2e25ec1bf833a86af13e427f819d16f603640b08c0706b200341ab8ba109f213fc5bd8b97213a1214680842f19910d5e1ac800d23aa03640b08407213a117c1ab83751991067619780d902c2301c27c819d06561f0c20a8487116a2df484687bb08b60d4c29883ab215e05dc4be899b17230fec5c7499b89ee13e43e78b930bfe2e423ddd08d07b20f7c1d58173262a14c2243c0d902c2121c3b6c3370b17162c664836119bd162e1b38371197d121e0b0833712f6121c3e1433b867630020cec4fd09f206743dd450f88be33241ba8bfa88bf0dfc1b88bec833b0cbc06c8bd7033a1a94205c69f07a2475c232419d81b22f5c1a98327065e) (ReplayFast.packedGroup 6 0x19cc33880c70066065c21c8535098203643a687651f720b3c166815902ae056c0888119023616648be86910e8a1d1c2e2855301de15e40eb81cb0016034437686ef0f26137424a81550e121b2c2f2844b0099002e247847d02aa002c3bc877521460544385415590a622ac0c8814e8017002c3c3870702a310342f2400b8e5e002c0f3804d0b5a0d02077c033210a1c5c38886f3213e0344248857e81b3180432586b1040a0a5c06487ef0ce219cc31187dd0c7a14d42b7873d04a6489c128803312be035c17c874304e248dc8be81cb0aae057c07786910b52171406c843909c2122c06892990afd03665668aa10d8e174a06bc297040a0542064c73f0e924a7203bc79b0f1501ce27c84ff00e6036453080d700ee086450384ff09f22e5c5d084fd173617ec346815502be1a24064829b09120a3c0f08c1f166609b4869412f825e0d62170c03919f90a6e0648489248d086627c84ff0bf61a340aa815f0d1211ac5cb8ba1140e0324576924683c30a7c55b40d989fe13e403984fb173a036427580d700ee185c29485e90bd643a437e40d98926117a06bc4070a3243a4039c0d7080e01dc06b830f03c20b84039821902c213e43638b5d0a9a03642fd815508be12a4861847f05350c3e0f080d705c201dc2a4854d00e608640b080d909f22e3c1878415075e2df2187c40701af0784039821902c213e406b914f08b5035e03980d7061e01da10cc21909fa13e406b807300ee1bd4187c6c30c2d086627e84f900ee153406c81e1080e2ea41d783c7211e33220f0c07700e6036406b86970d2a078433c8617080e12a40cec49f09320d240ce41e188be01cc06c84972341038e86992932185036627c84fb096e03640718b6f05662b22071c4f909f601cc25b80d901c60d5c5c340e389f613e427e8bb9051e1a5c34a8349033a287494980e281b312dc06b807300ee17ec34684fb02aa057c34484fd09f22ee406c8b8706920584235863f090a1fa430b876306261b145b740d9896e01cc27d84f9043207845e286c50d862dbc06c8bc083c312dc1a987e90ec61f7439f80730d2613ec0aa815f09f20d5c5b781e1061d0d5e03984fb09f21b1c37f4219896e0d4c3f287b500e601dc2fd868f0d1613ec0aa815f0d1213e410c85cd1781086636186c7178a08645b7435380ee17ec34686890c7e0df431e42198d261f743ef87e90e7e1ecc3b1867103c3478417582df163629bc5aa908924d6080c8be8b3681b301dc2fd868d02aa1a242e4851481af13e406b84fb00e61a5434b80770bd613f45dc819d06921f2206bc0770bd601cc34b86930d2a13f427c81e101ae12ec8b1816b01b2119423c8ba914da139468284270846308c8aa8cce81b301cc349869700ee17ac06b84bb02da0f7c22f838523b5035e03980770cf21a4c34581550d1213f427c80d709ea086424c80d884332efc5d485fb0d8e18645b6821920f6180a0f0c3d907e642ba06cc4fd09f22eec5df8ba90bd61cb42d284bf075e346c6859155084e30a206bc07300ee17ac297852d0d2e1a4c34a819d06920fcc85783ad01b2119484b807723b619e427a8135005617ac2f685d509fa186423f822701ba32446808cc9183e02ac218840f0f0a035a0cec51107bd03661a4849e80e701cc27d84f9175a01dc06c807309f206742d983a4833b179c2f684f709f2474c7b685fc81b3078403984f906ae0d4c06c88cd07a242345e883ab0a6218ac0ce840a87a313e403980770a921ffc1d2cbb107f6263206cc1e100e601dc27c80d90a9a1524170918316f903660f0835706a601cc27b84f9119a03621a9c32b06520c9c32d40d9a11a03643dd86570a620eac857817706a61ab21abc073262d0b8603b854d0a920e920f0c07317b9043e1a48bd6819b1f84931407380e601dc27d84fd09f22ee4066810f03c229b4170850f0c2d0b862f485eb22c5078627e84f9177e13dc2738bd903c216cc8e983d10c2d078627e84f9177e2cd45dd410f80e613f427c80cd177e13ec5dc807703c215342a487ff1776043c20341e180ee033430b85eb0bd2130427d84f909fa01cc5dc84f50dfa455c27d84f909fa01cc5dc80770bd617a437e85e7019a2efc0f083570b662eec087c5a509320eba066c4fb09f213f40398bb900ee13dc329865f09d60b8406690af07b205dc1f991d30da2445a066c4fd09f213ec5dc840709d629b403b865311b62374846810f0bd62c6425f80cd025628fc35442e189fa13e403984fb177201dc32f84eb14da0b842a6854919862c64066807b0d510b8627d84f909fa01cc5dc80770cbe12bc2758a6d0ca619bc354915504da0b5c5a9876d16320b8465583c719751db627d84f909fa2ee41d5865311b6237403b8613021e1db4298466f89f613e427e80731772197c275866f14d91db627c84fd09ee07848dc85d30deb2e0c5dd46a980ee30a41e38b231825197e27d84f909fa197c5dc466f8192286232fc6530cfd190e098860d8cbe0b5a301c6030fee1d8c188460389c619ca0cac55f13b501ce0398195096f13ec27c8bc2832b01cc27d84f9032a122450e419589f213ec0398195170e0d2425b89988b170e6490c83a0896f01dc2fd868d09f605540af868909f228742c58b37054612da2c5c5fb05ee4a4c869828f096f471c0328ac8890b17ec2a6854907320e742358063143a))) (q (q (ReplayFast.packedGroup 6 0x382417187e8802b0bec271881b0bfe14b428e80230c2e009c1928015065616a4377874501c244da377c32706560bdc296851d0046185c27a8499027a05343da45a985f6138c40d85ff0a5a14740118617064a0ca42d4905320660f0483b45a9804613b21d3c64b031e1bba17dc02311f6008c3bc88590fe6206c3cb88d705f60c9c19484f90d76205c47784c310061e8c38685a9074e0f6446343a78986200c3d18799074d205e011881707ca231a40bc0230ef22164194832b0dfa1a7c19383d890071f8c0c488448fe70ca419586470c9a1bf44774779826a1fba37fc779104a0f9440b402380461bfc00a832b0a0202423f4c87110ea06bc42e46ff90561bfc473882108220fb445d46ff900620ac37f84c5027a45343d18799074e104440d813d116e1fcc3f448039056200c412444d881211323f4c7e9053a303a415c81b064e0ca41958839105620f446888f311d61fcc3e988e0907b0fdc1fd882490730f9c1f288f2905722fc1fb88c29037206c20888c507d220aa40dc8ff07f620aa3cbc327065618843cb42ab85560adc4aa481384220972401c4110ef11fde3638d328f170c9c19586210c461e2a3f7c023002a02423f4c3270656220417b88b88f2f188c3cb47df85d60402397c5e30fbd04f639787e9027a20f23f4c4890fd11cbe47b872f10851fa646a848f119d1f9680084231fdd1cbe241872e827b120441c41178302045c09e417182e21ab23efc0b1058e083c39591108f93049416947c78496092473c46ff83fe1dd237ac6ff0de91f0e7ad81c91de91ef60eb81d11d291eee2ac89188f6b0c94195914b205e1e9673c843120b91e6e34e867a8f2f224417b88e28eeb1db43ba82008f2b11ac97b477588221dd44514411864e0ca439e440f8822103a3c9c27f03851e2e44382f711b91e1e0b290e28f0b064418c476d83f61db23bfc6b90aea1a823bcc3f907d222fa3bac3e910251db60fe876d114622b41f788128edb16fc193832901460f823b2c16b02ce053a3a6d05f086239ea3a4d057205210bc8354745824e469a39ec5b307b11cb639688ce8e5f123c46a472d87f2206a385c24b1d551c1e09080db029d1bfe17583ac8deb0eb45288a428ddf0b7c3d246ed9c8e3b3c12790128dbb1b74125840e8dbb1b7470282351be11b76119824d1d5d1b2e35684b108bd1aa691f8a328d230844161468f891e03ac1518b848d1b2b1c927468b855e2a022f2c5470bc91a2624089c3091e2afa338ca590ce229341758b588ce30b7452b466f878e4b0232fcab907da2b3232dc0db04c518f624986038186430a300ced91dd610c46fe45fd848610f424a45e98bd610822f3d2b9255e3b7c29a8edc8bcb00dc69245df963a0fe44a945d59dea18dc77c45cda43a41b22e2d1950b8a38e421d8e488b8b10f421f8fee8b5b0bb45a445a38c5e0afa2a9ce57086e394228ac5151cee10ec7424515887a111c8384511904e0fa4460450f878e0ef480e450b9ca610fc81b44ff9c0208cc75644f787d22d8a25bcd3704b912be1f48ab688330c9c1a780f508ca106429844ad9d7e18d476141b3811a06ca24bc1eb22ed07a617c89f2823f0b1c08f81e8892b151c60140d3a216034a249c62f2489122e2549292890b155c54944798b3e12b41db445fa622108222dc5eb082b12a421044118472092c1278e1a881f103c11b82491f05103e72482311c4510361138ac0881740342238fe8874b03ac36e923686ab16cc1aa83de867b32c41d2800316460cf21d6ca3d14a22974522433d875a307419e83031a3e093462480330a8a102c86887150f62346433585a315f633fc9048c8f058e3202205c6a30d3619ea1d6c3ad1891101e2ab919887e7135c59043ad86060cf418291ad191e08c41d643d198d21f6219eccb1067a347c1e88c8f241233fc11383a5000634643358407183a31242ed843307e5101e62a851b22b10cf61e88c8f074a000c18183050a9a17b41128011067a34641de8cea87e7151401991ef0c1d0f46624822707590ebe5918262875b32c464082c7074a000c02286a306061a6c68c907f0a821664591854b0cf6347c68a8ad30bba19ac2ab88a119090e961e38d1886b3140c8b7435783e643aa17ec2fd01d61b921a0c34106a728841f38a0686830f94504433b82d60b5a080c6b7022e1354080430f8c520a2c14682150585002e171800a85f307fc48783fb14250b3e15c87e6859b12ac20d429b9f964b0a138d24b150d094e94982f684a30954161420d8162083210cd29323e2097a0f0ce1d1f0e08dc72b41b58a8e14ec7d941a39f5e3f1c2188e2e82bf148428c858c82b7149c28f858c82b346ac8bb87e682ab084c14240058a960cea001cca918ee000c16380048007000c002c06d1915000e619822718760114002920b1936071c13481a50a16000a002cc33044e30ec022870f0e6600140aa8c9a800b09a40d180050411055638791e30e66429c619822703d20204004825b02aa083a0abc5570afd05562ee8cd882a3054473b902d0862416a0a8ce6f087a109c812412b830e062c489411b8a0a33c41de8d288233005c99640ef88062ada06cc54519a24aa206bc0ad0866176c20840d182560312064c53b03ae19a48b585de809b06d4842400b852e0814311864b0d6218044af80c901ae1cf43ee87ef05f2094c12892270c7a) (ReplayFast.packedGroup 6 0xbbe94680250d8a435440f84fb0a2216ac3c2828f05fe06840cf8493103a20a4402847d0c421ae42ba87ac8577202c42d88790036004c038883102b6255414cc06505310a7637580a6853315d426d41ef8a22067c0d780651ae107b627e84fb11b104ee0cf83bd07723b3c7a0813b1fda072c8f9900e827704ec6de413187f221a2088cee7078e3b52084cfe3078e3fd204bc7572289009601281110212025c47c82df1131025e084813105be025a09cc51103d60802084c109027222a2088c109022222a4084813987f22042088c11111f204c61fc882c82231adc09887610eb61bac3d98111027213742888823012a062c05383c90277067c8c5413989ba21a2098c311218a2e02088c6b7004a04443398131113223d492888cc82631adc0c79131218a1d843ac86eb251a13e409c813107f2201a09cc5fb0342053413183f91016181c40c41318a220bfc0cf8f3d1d963dbc0f781ed03921c3405386331051044632581019132025e1fc880e80ff17fc97440258212068409882d505a618743238111024a0094458886f111e23b442b8299030201fc0808097094904063cf876306261af4482407f8a220094437861d111e06bc08488b105320684169812510ae044403f82e7077a04e204bc4c911f101fe0c0819f06163d043b08701078604fa012c1a105a6049430e81090a22040415d830d035e025c4268299004a0684169812502122134174884902620a7427981a1033e3c7c7888e971e5e04e42cc807f0cd60bbc7b1825b1c1900961748511026206bc09d8131058a14bc0d08025033e3d547488f0d1e3a15042cc832b08423d4a14ec6b310a1025e288810903420b4c09281010576187418681af05da025c09cc131058a068428f819f1d363c8c78a813b1eaa166c03f911105de429c708870f22b2078c7a640978262042417588a709aa0bb430e81a105a60494186866b02720a7404b413982620b1429781a1004a067c7438f071e2e15045918f0b006e04e42108f0e812f04c40cf80971d3a2c8c747813b07823a4209dc0150a5e147c29585270041025e00a859902620b1429781a10a3e14ac0cf85270a82025c7928b231e36078c38790a72222008478e40978262042445384fb03420b4c08882d50c8e0b14288832b09461e7c381813b05de025c17e88368657178c6718138861b21fc175884a8577218c1758846820304242888101057606bc195410183420b4c092861d026221fc441810110950aee0cf861d02120cac186822705260aec793432b83420b4c092813110c6219c0808846861b042409881a105aa191c1698125033e044428f84e7109a212442886b705320c343b0875b0eae1ecc359832b0cea43f42fd83c104c6456479b46b3899a213a273c1310d66139c26a88ca8d67067c79e813103420b4c09284f28c3b06840cf82d505a61a7491c41098d6607fc084882d08062402084c6f90c3a07fc359819f0dfe209c0c6815b0c7e04243368de882131ad40d0819f0c7e3554084887905c60bb444d87c910a9042614782b911fa20fc444848f021249b237fc3f70d651be60ff86b3100e100c43544db8342136a359c82310d220ec03281ff11f223d443488230036004c47886b300e220ec0c2815b033e35541478511034215d43f88d8111b606bc24988848ddf019441d46d59f564bfa358c1cd1d2918fe0cf92a68c4b124c24c460d8342067c24988c888ef22a441b8477114916a67998fdb03963b02292c18b1755144629281fd0b521834288461d8036004c038451d8036067c009815b0a3918361f383fb102916a605185bf260d14b60c286b9244901de03b87d48a4b20241fc88728a3b01c495344db9b1e0b1c6cb42fb9e863b440e48dbe826304c417d44cf857234ca16bc69d0d2a1e1c16b41098c4603ac37c87430fc2042491b863f018e4742265c5bf24f111b60a6844d810e451a208c44308623f221d3c5570a76072c2c043339626100c4a74331a2961fb43ca87a486571adc58f830c864f37441b8832686530744749432786fe0d9c6e04325899e139c26d8bc486370b9458142fb8342183214ec18102fe2042139c4bf0972194c27a426d82c21ffa09ec13d05d20b9c535413d962e0bac52040f18c4a1132066c16721c5009e0b582d2802b005420886fe8047195489a4015802a0ca4195883d113a1874479802725f60c9c194832b0045009e41e88f306560ca4193802711c2008e3e98022804f0cac1948325004e406c1de9024804f206c396883d002a227419583290c3a23ac26587ef11e6033431081250a5a1474013861b0c2e446c91d91b304da222c3c280f10eea11b414e8e2c819b188419583290c3a23ac09e85ff0c0a240c43d8655236e49ac101888b01e211343c787890e8e1e8c139914d0fc60a3c3ba817b0631009e194832b07724122011c3e51185005600a872c803b0ef47f1401585f614b428e80230c2e0b1440d8027003a0c6c1928525064e0ca419585ff09c6005411280cd0eda0714198881b05f6138c00a80cd0eda0b14013852d044a1474011861709ea16a419940cd874e1e2c06645a9829a098a066c6b1027a0e9c92888870fea0a7406643338046005417d881b0bfe14b428e86170b510cc682990612066410c7c88f751ec6178c0588331066615642cd86d48b53007429281c5004e0c941958a3f2266)) (q (ReplayFast.packedGroup 6 0x16c02b81788b6f05b487890870b6e0f7a253c0c30bee129a29bc53721311b9e3f3841e81cb007c07246e5828205e226fc4df181d1b6624786bb246a42e4347451d849e4aea25dc3b50766167c25d411b82361472369c11b232114b608d852c81e3046c078468d82361a32365c11b0d95117e08d845e8d9f046c8c446b582362cba359c11b261d1ab608d90dc8d33046c563468982364c42343c11b23a501d608d80748d0b046c85a4683823646e233ec11b221919d608d86ce8be3046c2f846738236470a05ec11b01790bf608d82fc8cbb046c8c9430782360c1a32bc11b0f9d193e08d9120859b046c166464d82361972325c11b2151191e08d86ac82f3046c0bc463f807201c22f7c5230bde443c14646338ab21c22281c1d518e90eee0f48a1705be27a208dd1250a06347466583bb0d32046a2f1c711213e329a107c5e3041d187628d858c8c1f176c638460da20607f489d46078a46186a2ded2110f7d16be211859b86f2179223ac913122211d448b45858abe0d72069c03501a5160e22586de8a63249448f84c7124114162988a5e8a07140c4ec43bb8a0a0f241dd8cfa8acf10842f5864f0cf914c65238a5285af279c4d582df1359033615c82d724ea0a2434980cc8a5b00e48c84483890627242478ae48907120424189ce8a5714ac3448abf0906271a295c9c5159e122455e4527a2ee46aa08fc5dd0a7a19ac2cc860f0fa2429c399811e89b72b6411240f589b603d423144d189ba134458d44a581d603b4252451d80ba457a288c3b70b3e19fa27dc4fb15851426768823b1d4d13f6050802889f70fe449a44f9811e023414c44e787de48b226dc4612356189c11043d18a8a09140ea83d117f9133e6358344898b194c33d44a58e3a1eea251c5850a12160a09bc02d026d03c62b1856680ef01dc0784015802a293a170c01505c111de00a8656825f0054097444f802a45e21d2c01522b90d5600a93028657005494a4311802a4232186c015239d0c2e00a85bc85fb005459442ef802a16ba166c0150d050b2e00a90ee8593005487642bb802a425214cc015212d00a600a802883df005429841ed8156177439d418f9d464aac6ab4171830e4bba0b7c4930581056e0b7817082171224085415586121bd2080c1011b5104ee2f982cc827302841aa41318a763442095c18f025504760798154813700540f585110135042e157810a821b062454b4109856e495a080c1d31e61025e0eb86d2804b10fc96a402185b62972009c015004a4a3400986c3021a14bc28f852b0a4e4354010809710d241fc09d8108812f009400986c3251a43540ff8101021a047432684c507f2204440390c50ec204ec04b411d87f2207a009c01310d6043428e40138a2204c404a928d004a04e436290d50202043417f81a10036067c00985ab03de124c0f6815b00e218fc433886d10ca20bc08e864d0d7203b43108185160107be08681ef0a3a217a0f7c5110b5604c404a8101021a0bfc0f784fb023a193428e886d0a5a20ba0f7d28d004a04e436290d5021a14744334131821a1474403410d85de04c415d830b058206840cf849303de0aec45284fd05fa1444177809505320bfc00d8013106e01c40c2806501da0b2436c86f708ee0432164c1a105960b246c3430b857607bc17e85110532068400d819f00260c2c0d7887f09262294457883700e211f424c92a2861706840cf8f09058e3c6217ec837056e22ba0f7c1ef05620acc42041ef83de0fe417741ef85de062c288809503de22140d782fd0dde029a17ec18b0dce1ba4398875f0f9a1a1c18941ef83de0a6417780250d864a3486a82fd023a239217ec0150342067c24981ed0a5e147c2958527004206840cf84930316144404a82ff0c1a236c17e86d90dca0fa43ac878f117a0c4c2d983d90d0a113a17ec1a1033e124c46d80ed10750bbe00a82bb053200940f786c3251a1444297851f0a56149c40890d50042207c40382ef035e203417e8823098a183460742fd85622012177c1a1033e0bbc1638f23077a3c72177c19f1e1a0ef478a4299834200948a1889f034200948a18299106904060d080252286040215dc1ff03dd0a660d0802522860a6435d889885330bbc0d080252286203c0f78299057621f2177d28d034200948a1828f056a1e1444942bb834200948a1819f0926225c31080ed05760614361928d05de21dc26788930f1a2252177c185034200948a191df11290a661518298857706840129143091e226214cc267034200948a1880f03de144400d819f002621840388065035e35d4102c1ff058107be0f781a1004a450c40783fb113507be012928d02721b1486a801b00260814267807102b607bc15d880d1066217c14c888c857714442d582ff0576201c4368867105e025435c862300e60474326818524450aee28885ab05fe06bc1fd881f100a20a427d864d235107be00d801300e2144417f882710d623a441f888911fa025427d811d030a0e9416381ee840b009494681390f0a0a3c36290d50a220bfc0d0819f05760bbc413886b11d2025427d811d040a222424988df11fa20fc23e80ed030a01948d242058a22068400d819f0a4e004c10242ef8272009494686c521aa0aec28881a10036067c293801307f6201c40f864d05de2034102c205035e3a241258f2521b63c840eb80711ae5) (ReplayFast.packedGroup 6 0x430c1c682f6869f0d3c16448c7807205040a386d2918b0adc4624871a39a14a420a4843896a222205fc0bf0176210c10f48238b3a0eda149c29313c50a561558295151d1e8e1fc8bb08e6f1b14438459d8b3a1e8a20ec4a908390a9e15383fb07ce2532243c48707f20fdc49c468b8a761cda153cb1d07ca2c320b8c17110461a2c15a82a68d171a2c55248c585422742461c80b06b1230691e89d8917f046492a48bd94460a7c59d48bb8c3a104a45cd02b1cea111c83745f98d4a1a7c2fc83108c3b148c30e48b785d62cfa32fca4914d60b7c52a40efa45e197c91784e701dd22d618883de916720b496f48b18d3a1a42457c011224d08de11b82490462388211bcf81046e3912128d13904a122b68bd902a84a3046401d8071074a0944910411f846a047a3c6c1870f191eb621f87ac8bdf17dc2f744db8bda136a00ac0130029213e2fa884e832b0e3c0ca48ab895214641db801f0a361082454c01303dd193e0d6864e8e4f15a4323419b85421c9a03ec19b00f91e36237878c861b49a418648a78296051429644e587d20fe44c48a0708fa2e6a271c4e509c629ca452d1c509ca299a451c2b712e52286124824b1c6d22760528178901b0f1c1dc8fc28f4b10d44064553913a1e942a9489da05240bc2228e4e9103220471384271f59224644e8890902b004c40a480d8876203244fc89707720f148254897a05a0f248144881884610f471647398bda2202057c0af0e720832413c827112d22761e283c91f69226e15a8a308f272afc54f82b5138511ce3c9847291330acc1588a0a904f209c15882b716e5225e5508acf056a271244acb6b05da29521d2d26907491dae3b585a691273e941e38f9691233f5c1e38fb0911f02fc0bc488785620b5c44344e9911e13a2443c2b1110e27b2447ca7505d60b7454c44e9947628bc51844e589ca13a45da400b951a2b445428acf00162a522d6ce1f1c823b2411b8f7e898b1a0426284ee86370c6c57a4021804216b214cc29908c9223616e8b4a902b0bbc40a488b82aa29d2444c0bd08bd221e16e881c910b0bbc323435986b2191a441c6c30cfd22062f580c490ff1ba4875487d8bd6098a43dc58903dd21e61de8dc28303060418948778d0e460243ad177073921ce8bb8d5490e3194c323486fa60a19fa3e1c0db01ba00a23ded2c50f7a1f0a436cdb70702400a435c86b03a60734746486b9aba071c6bb486990d221ac76681d31b7521ae0ea81d91ab921a67d18eb103ae367242ac8551d623a340e78ecc90ab21540ea81c71e7d219e22384331fc90d9e1b3837f06d63fc2431c04510c607340e38bde90cb0dac7694863808a2f9c0e48c3690c343ec6cf485f9d763f3c0eb8da490bb1bec868485b83a6071c6be464f808a193a42cc49322ee0bda42bc01908bd149e2938492905b20b44f782b31409215679381cb1f45214e7658db903ae4022428c41f0661213e16880bf0449192e6d38fd503ae3af2070c64b01c121365508acf152a28dc35e92768c571a1c30b4171855605c415282ad13ed05c60b88954869f18ac1a7484b9e523acc424c1cb1f65211e0e781d51d1d21160e38f6682e30adc15989d281db03b40b84843860605e2420c2130ded20fe36185d30d3e289238dc69b0d56174a261c4c314e117860e885570e36178241ec69512c51a461458691051920ee325925e9073089c30c483785760b0241ad2c71ac520ce28b85230c2d0d9e6d883671b6d20c615b82b114b520be2478b26905b0adc1588b5e9057004c0144829860a07bc31485f124dd209e7b089f4904b13bc26284f4904726e44de82a9138d208677a81d91acd207e07d862f04220a3240ec2d7136d206e34385f104c5206615b82a31255205e2478b12902b16840f74419a27a106484948118ac21ba43ba45438a86151c5bf8f04901f0cc417c480d8f4a39fa301c60321a519662af93148c9b0c0c323864d0cb1202e353817508cd202634e880886cb3ed46d583651f7520262d08628900f1a2488b42cb814a0b2a1adc11b06b5201637481bc8d532f94110447388e62a6c55886a91555200e2358b768feb193c0e147f384fe191a3f8c193058209f40bc47ef8c960bf207ac7c501e91fb63f68edb088a3b823f6c443088e3bfa3f4c0c50051196632c81ee86b30d6431581ee869f0d3c2b647e3831224322e6ca1b0b991f5634487d3817a445a3e7c7cf088611147db47cf9f62111c7ec47b5888238c23d9c43f0c6e419a3d6c447088a40a23d2c43d087e10e481946298c5a18a40f74475932e11d225ec12f09791e7e1fb879e8f47167c323479f87f2261a3ccc51520591e5e6b38ef506f63b623cac5f50cc11e4e3c98db106c236ba3c9c36b06ea3f823c7c78f0f26404431c90028f2718dc31d90068f1f3e9c7d186351f3d1e2e00987898d861e1e1aa867a8ef315a43c9427388aa09cc27747758386113c15d81788edb05b43b1c169029d1d6e0a5814502f11b8e371813686670ccc58a4759a56a0b0a3abc24323f11d1e7d3824f1c491d1613b8c668e87091c768473b809e490a396c58f05860b042ae92d68e3b15140198aee8e1b15042a28e848e130a642314703849e401a37fc5f1044112d625a815a8df311dc25e412d825a04a609480288def03cc06246f595b24a4a284c40f0a1237d2066c21101991bbe04d81f88dd3))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c2c485870ba2173c2b7892b002613e4445894d0d6607bc209865706aa19fc30f88fb226a13042fd88c5126e2b3c48d8aa0918b303c46244138d661f9c2098907043e420c47d800b07f224a24a6c17710c62004257490788261acc3a4478783fe248424c87e70f96241c03d81ff0ba2173c009808110ee1e1c14a4907924212643f385890ba2173c00986d124be0994040825d0c56136c1aa9272918b26f44178aa485c72a0454882e3154d222e009864d0d3a470214ac8fb1122224c44584f0830706340c1890685270a5414988c4925711ac490c92100ba24aa490c921064124d67d98d9f03ae3aca490c92103fa197c469847a926307f48bb492180ba170c1d1892112570e8c0ff81fd0f9622cc0ac847b11dd24860e692cd1aaa3c4a469c05d074507360e68fcf1b4a3f447968faf0aae234c1bd857f0b7a3aea48fc08f011a0e92445cad91115243634c8090902b43cc40a490383fa43aa451d0ad0022117a3c9c793142a07a415b8b6888271a1c20948299b7a0f1c6d7481d903a0ac4451481d921a0acc48b4809913227c23b5d0071fce10bc7fc474984be31341324295852a231237dc0db059914fe29f876b06691236246814d11211236226880c80bb01740ff81fd241a1234190882707e222ca246c47b0cbe05643e588fb091912be49884af126d017602e858920fd05ee4aa84810912275a08ec3ed162501762c3858906be173c2e881ff03fa004c1cd9177103a209c3e58171060a05644148227023a14a448f92db00ba167437d917102f6135c31591170e911bee00985cf0b120e6c0fe917703fe20743e58159104e05c42e885871052247c96d805d0b2a047418285c308da099422d87930c56054430086630a822d0c145c6fb21090176404828b02e60174481491f91ee0fe423a481d903a14ac190480d901a2d5c7da481d83fa0e6c8bb88fa85af0b5c40e89f905ba27b2259c9750965229e00c88a692333f0431a8fc4922317947cb49098d8e1ffa482c54d18b9240e85785849203157c1ad48ff88ee117a421c84302f123f61ef80a122051e963d28e27087e3eda47dcd83078e218247cc68303dd23de2f792a291d3152c89d41cda54207344748d7c91ab16fc46a48f5925e0fe455548ef91de377c1b98dc691df0e041ba902a839b073c0e68dde91d307640e68f5a919323244df485f853e0adc598482190be0abe41081d5055d235605181f89197242449d82b51259232654582a3155d231e4ee82a1140918c632380f10c61229e00b81330dd12256006933490b7059c18c47a5887610f471b4789a2ee0e823a3c0bb04491bae8bb839a8c230a844ef460b83923c9a286c6110a1a182a157c1d31bbd0a5614a89c7052e26ea14ac2af052917be42d85ee8d634b4476146af8dd2440a338c4d5133115a6861909108c2118c2b4922a8cbf05640de9177037e03e498a45ef8d62359a2b6c7471d610ab605d822285572b64867429385560ab4149454f87f60fdc4a840ed89d219c40768575096513665338b6705ba2d3a261cbab062649ec5e34325864a136426144dd95f20b7c59044b391aa2d1c1728b7882534a2c09482d2827b04f444a8afc80ff01fc187c30505810bbe3d2855284a33d1c76c81cb205501fe03f80788137231c32f8b4116d501fe03f809b0586095c1608119002600e46868071106e488418786950d3a20f4453867f082505ee44b917b078e3bda076c4e90ce215d44ba40a7a00a1724801409b80fe004c08c88af04020b0c12b82c10072343441b88ca80ff0b0c468828f01da0b048d5862f01f6232423580e90726026c982854f04a222bc08c801300c607f492091350bde108417785d30d5e00e468680710ada461440a88a7096602440a7817b131213dc18987610dd6029c26e88f3134624dc03f898c81370b048d580e90726026a348c3fb252d03b608c8013058223a40768395072e161c2c480391a1a0aec18781ef0f121a42463cb510cbd1e2646391288d2317442c485870f12098c13d867d0b3a11dc4ec84ed113d03b647482c10232004c147883d260a23bc89a80391a1a01c415d91850d2213dc4ec8063025626245ba80ec89ef13dc1fc83e512d513de27b896e81db0c4c3b086eb014e1374479891301da264a26ec3e5181e13744c540a7814e025456f48f393460b7c4b248a780720464453809089cb139423a48f18ba61ffc93c48ef83fa23a2476d2b3254923a608c88d1040246fc4748395072e057c01c83b50122229c4ec889e865f0f9c19748eb884a10fc6fd430b8616418c2138e828617109421f8e6c8137153c6868201115e046400980390576026c187830a91d32344476803d072601c40298201237e04644ec88eb0122229c1e488e886170c2c0fc48ed91a212641cc48cb8136459a195c32b0ba50fae46583eb13460fbc5d143eb87d6100c4c548e99eb23bcc474906691d73bdc8368f5d11d3072c07748e7807605240a186d291cb3bac6fe84331df1238e2a2907891c31dcc5e648df83963d3246ecee11db2109476b48db887610947f245098dba142246cc2371d99235e6fa843d1d8923564ba8a5a91a3015431f433b84220cec34844bf825e12fa350c6b90d41078e12481e2919f1a9440448c592aa23144aa8a7d054626e2466c2530931232e4d38bc907da2e9a447c03522a102ee05d888e9193) (q (ReplayFast.packedGroup 6 0x3b7237fc1a9172a238a095c12b0dfd26f609589bd030a25ba062c173018a13f2326c64d0f9d1bae89186ea8b3b17442ce49bd82561bfc4fa487990f23732088d17b0772044241ac3c1106923be1e583c11cc103d68d580f48fdb1fb46fb47e3830e062c48746ff831a1f8a25dc8ef0dfd12e625d84b8929325246078950823b2c2c08e894e86533bbc1948d6493770034461c01906990fae2168fac865f0fac2ff832e88c321d423088c293070e141ed48a5884637ea3f4c44f0fd1134e62e80c4864b134c1924727837e1594884872689c722948e284e287cb0f944c683e9172d0f961f283f9130500861828021052232624dcc1b30e5116162c2839a936f350c72281d71be90b5e16b80650e9526ae8038ff90866390225bc4b704c9269e52583f90e9525c60ec8de503aa35a21a5c34b1169259e04488b4916f0e748bb800a91431e0c29d91dc898f14ec649858087e70fcc263486f8ada30348414811a37a15b2177c46b05dd073643781cc8f1b0ad43c647b38142463239bc3010e6d1dd60cf88108e5b067c3ba44198a3610622e6c5490e5909ce0b58272899f0c7c2674511888a1eca11dc0870a2107b611d81ec899b0a3c2e6432594ca0c9426644c7898e2c4a1a9cba506a60cba259c8b70a36447204dc4b301350d361a689868307060c28342a3959e2a3415189c4912f10ec965486587f225c215ed3010579205e43288ed03ae37723a1d2930836108424981f30179060e0c4818282f705ec40b89d4859b06b402282cc8adb15b448c88970e8637d244bc241047e38122b6c56d11423b0c1268df290eb1a5444b487390ea35521cfc873073d24968df8690922324447584919848608f41228e48845f08bc4fe47c792323efa3a7c9d90e071c0c3e3925b1bf908d611a92a68e971d3c3a5896705ba2492436c9a710d923ae4758ef1084e38124d3c37d06fe36ea4cdce431d96093c80645bb869616ec1ec494ba38249c2381ce410e063b22478c8f112952666213843f2001236e8a788da932739cc835843320ad22de57b8127116d223605c87089087111444645f388aa114c42144618be61182268c4d107ee0fe44d3498789fa0f7a4bece39049e3fba478c8f112a60ffc58e48f188020ff44a848ef86060872170c4fd05c20f6a458c21111620b52453c8a721d5120680c86df1e9d0d4e240848906a5016602c80a48ec70f7c2db8762902f205c4aa48db92fe0fec1fb897c8fcb236c3f24031806200d469d46fb811a023c01442d3835a011437d40e784ee2fba05ac03f20fa039c05a82d2916f447457b85230df12276374827d11391e7e4e5806514f51a463cf8690911b110471c43719c92110c7f7420795b2081c1db42d186e223ba0adc27904f60b440ad81788a0b23c44c342e58a0a223417288b680430c04181802085cb0b141728504930f092c4accdeb03923d9a478c24b075b075c0e58d84846b264c4ac823511e23a240e88eac86373b3476486351da105560e58d3c80430c6c1d6815500410c6e0aa831b075926161ff83fd12711a46348898507ce261a3d7c5ab0f5d13f604e84fc932f3cdc0e48dae93274a9c4ac88fa885f3bac2178ef893173ab474481d11ab1252e584894b08062c1a1b8c37f06e20df46e5414983f60b0a0a1c149028605e2465c4931196430a4bdc2490496395a072c00f01c90bde24988cb05ed24be555892f08062ab24bacd790396372a4b6c9d90f7925ae4b6891d05ba25824b2c1c91b15258e4fb8a2b05d626d2259c2d7091212ca2fac5f523810b460bc82d10559257e15d828c869f1a7c1a749598462092c6cd81d71f251cbe6ed8d951b7236343978dd492af27740328956911b22345b044c7962e131c588494d83f20802495c9fb155201944bc4929a1862762490cad925260b5416985f32461102e2058e4280ef25944ac899900ee264a312c6250581133653984cd14dd213e5fb884e92373b846e781c91e9d241e6e38f4703923b62268c9a307f62f221f9c4d107e5213e0df8805109e193a045c0c1011523ee6b78f0303a23a72478cd6f046a3562465d29315b21fea462ce01049a3c0a44cc7150ea60bd2385c899118a08d438548c59f1e08c477c4899a00e3dfc11c8ec8912f1a7435286a706b102fe05f822091270ae403f46f58dea481a43ed29310fa10822efc5752045153e2a785de865f0cbc5cc488b856626d2404c89916ca0adc404468d8296051434641d983a6076477d486f845208f461a4865a5d64524736842f1ca51036361886e84e310341388954805b00b450f401d878e0072314c3ab0c5108be4328247045e386a432ce49045a3e0a40ec2c90cf50d861b088651abd0d861b083751ac11f3e05b86ac8f6b20744654787878e391a365c4530d95123688b829a839b30dc1188c8881f303e40e644139a96111c6f141cd81424a4202ec7cf1c4e1ed471b400b801607fc02e87cb0fce1274490405d80ba002c49585c3093e073202ec00b093e0172171c3f507e224da14ac897078a0f1c834400b83fe12340b88413125607fc6aa9305107a224440688930982021c47886c3052a247c8e082e3181e002a246c92103fe104c1ce832b0f0e1234406826504ba34dc24c8519069243a2195c0130d860caa0a9d1c115b2054a3c3c7cb0fce1262359c235049a3862209c78703fe248424c87e70f96) (ReplayFast.packedGroup 6 0x6dc0d48297074d06960d282ed05d62a020d2ca2d05d228c20d1c823003e117a071d187219d00560718151002a00b444884eb230e433c40640e382a2005434090c10596068c23589d902f6038c009808f011a053414c87c506b1068e0a8802d064206ac1658499093e068c3618015034a078a1acc22f042f1acc5a28e3683c7106c23487c52106153a0d5c49f0932068c36190c104a606961a4869081c711ac07189d8834719ec3288151005a203486090ce830f19442d04151802a1e140b84015835609740d284eb035601d43c2802d1986099430986790cee054424c8187034601b400a808f028a052c369800b04010056009801506b2168446a90f283472fdc3fa801922ea08920c3c499060a0f720a8c1a50356085c13285fb005a01d495c84eb2526089c3c2813503461f2c3c990c302a227641e3802d1686434438a875309d601d4331813520563f9c727902103aa0bd405684fb0de210240c38aca8347068c0f1847f13b214ac1af856922f6212479441e3834638bc7cf8faf1f8e2d0c0f180ad217d085e0d284eb252606ac03a8227005a04d41f085e71be63acc75c8ebf042e02b4447835f06ee127c75d441b802613e21f0c1a509d606ac3c2802d0f9645b43c9929304ca18a433c86770c0212641eec8cd0fce18bc8bb80150c8d085e6f98eb308623ae20d2d28100ea23bc046808f22e21e14016821700320c340d2421783561a04309876d25021e1412e808f00260234014894d040245d40dc822483571e14016814d22e20b4c48f81a58f962242016c02d0a9a028a088c2c3114901de1318954805b430494780750146458428c90cf107e00b41c283d90d2100b6340814d05964304009802d13b213e423292930a12098c0bd402d859601d441f90c10146146486785330d0243248b0814d028a023404784c1251e004c3318135005a13e43fe8690805b1c0c009841b0d2246d42a788c307b20f7485780c504ca00a41c487450152085c10987bd005a39dc1de8e5e805b1c0c2a78265051e01dc77c8d67005a3baa03bc1111a561bc4607878d15e201da088cd2b034a22644d54075835601d41f0808f022202340a692810b76152489d815f22e2220412d8785074a1a3487487748d1b004c27e894c8b77036c44041ab80ea044490985490026057c2c892670b1a06ac2af867f0b761a4233fc76321d10b2e34a879a8223430403a815f219e01d433f861d06be1a040a2814b242614b40a690c1251e023404783e100261bdc36281fb0cf61abc34e82cb07b244141c5841b13b20cc438184870222241a165c14b028a0234047868d0736157c08d82cb06b91a361c5849909f211a442b868c8def187490982010b621bbc0fc8775102a1d0c37b88cd073520561c5855f0c7a43da3bac7cb0582203233fc0750b2116c60f987748b2b19e433b86830b190f862a580a2861f249410041ab8cf219dc34388f88147023c8564075802601d41aa91351646004c03a83550d86161c2c481ab0a52028c86a88148357004c0f79249035508ee0fe91028147004c03a8355226a2c8c36181ff21aa01d40098355226a08ec0fe83e1230a440c2d985890b0e0d7c2e18663001646cc187868703de0b042ca84930c4a106c4ec85b10cfe393c8168ed9120e028a33fc3c71dee05447ae81c90bc916c66f083c71b8d0f861c7880102da05a40bb852c84771b0c009807506aa053433f407587c616c490686c3010201d489a86832179028e019828a80eb16c411d920d0102052c0a2808d011e16cc0ff801308f201d40bc83e109f2240203ac075241a16cc00980a309fa1abc00583d9138a24024bdcddd11da072470448dd92f623724f8c047039201ba4e2c49f0c7a0b0211dc5b30d86435400986810cfe1524164823b0abe1db41f045b18b6a05348aa89c5011e051c0a080750b6116d60a686808b6315242c7913f0c0e096c00541ab835607360ff82c2835706ac35585b5250216c40a5814510fe14b400541ab83fe23bc0e686c3002627c41aa8587226a21dc8c38305035527c689f881d80f2002a0e6c58902e211fc94441ab8d86004c40e81ef10ee163c14885eb0bda000c631835f193230dc64f800b039a45ec2118397035523be36185d2914b05c44ec8499034d0a2e2a0828a85e70bd401982f321a10efe1df88ef1ca20f0c725445588aa05e2256cd991b2219ac6cd415b895a18ec31c8f02817f056c05f48898a36145c67946298c5210f445246299dae109c6fb460f8646183a23ec4ab11110ad631484ee830f061c23e8621056a331a2c2c585074527be8f490c3057d01be017806e8dcf1b9c37a49ed809e029244bc8971ea240f24f3c27f037d278e0e8925888b3116424e49df893e377a467c8cf051925f64be8ee9049a37e24bec24b0492399a46ec97d1d891aa628b851b0d5117066b581031c01158e2b185c081f303e424e47d389324a0c24f445588aa1f4a44bc5550ab23d6a314c629119d220630e9180885f225c21788dc834722040d149dd9dea172477b4897912e23724edc37906ee35aa4ebc1d503a6372a4e9c29b1c12071c476425384a6434a2a1c54321f127460cf805f005125c67d884111c61192e4b8864a8c0f145c30347f383ea1fca4e7c54d2365271e124917a938b1a6c8cb49bf9b1644446e148d9838e3d2a27fc23709fe2362471cd5f0706))) (q (q (ReplayFast.packedGroup 6 0xcf630189d082eb0dbc81a40818c6e0122001c17501020ce400141758082000a040c003010205d41c8833d0d4e0e1c21640818e36484a001c003010112ee63186ae895319dc33c864e83031afc0c044a59bee4b8c70380e903923512225c4fd07b504de02381370c6a112a238c07f062a1b4a09bc383026d112e88a844a883b114420e44678c86450c278444b83a214da20ec41d003e1e42216c46713b1109e666850c8277219c899404d82760cc2012c04d004a1114216905c8833154c3d682ef088641aa204c31f0c650f3e1e78597099d0fbe8bb910307390db62aa836d0b010f863d887da87bb22ac856800f002221c21dbc54121a1022604484fd07690dbe1de850f0792413c1b78b2320aa14f41db8e631fe609343358ee50066434438990e109a2170c10585991ee50ede0a6804126350dbe2878b23251e23bc016804101224c7c348434d8a520dba00dc01b069900ae352802a86af015c1ab4151851e0542095c12b1379011600981ad008a1b0c44243b3828e000c3724305860a22721d8cfd309850e9e23588c085c300e417043798d96201a1b9c309110d0dbe2978418869b00341a64207a162081a1b1c3b712ce0ec2180c42b1a91069677681a51c0a10b477841a5885611146fd4107834a2a9c54382e71475032646c8edc80fb1d2c52583ff05c901be4c2892e809b00944c940499d0a0de4024807d06e6354c18083871cba0324709804d1c0901261b1807d06e6354c18083871cba01241c88e7906be38dc0838e050e1a01ba1b1c07d06e6354c1b18e3703a638121b1c07d06e6354c70281c90192384a181c02f210a1b6c38783ef11c10c06906807d80fa0c048c78d5280fb3a0c1808d531c0a00f403e83890726397473c80131d0a17241de8e67010e0f2473f8691237e42b428b88ab221e39c43848e130896072c562430186020c0c74143019d060d8c72e8041185a3a1470283010ad6017c1de83c91cce39fc0438777029645dc0f9872c86c73a0c1768e0480fb0dbc1d383631aa63814180807c874f3a141b18d530b8607f44988e5d1c0a0bb474183c92206061c73f4363874e38141b98e830766014c70981cb00aa39741b18017001a004c1c9883d1cf2495496d43b3876639741b183cd807a01c21d9c03922d20e241b743a7a31e0d8c66d8e5c86c7381472b803706e63a0c29d85c3074e1a2c1b143a79c0a0dcc74181d51c6e06fe0ff807e819303240fe83a681933a141d38561037e09dc0008267220600644f3819f06e6354c61685cf0ba219f47028509005e1504868870f0e6608341e38e711cae152c47f40958b3a057a03ed0b31d0501361af8e850e1a012418f802f051e30bc61586db039215644f89085009a0614252870f012a385c2cc80c900fa46721a1c22705850326024802f051e1c34742835f00de421436b81850e1e1c443b9909f068642cc7418ca7019247f42e38c448687012472b85af0b360f0473882ef08e2399c2548343010e0f341d943a791d20dba1bcc3c71cad0dce8f9836f9cae0f1c7424269883e09a400043038b923a12180ce1303a2155c74285bd0b2508ae11580008523155c450426ba42a1e7402780510eb5061e0d68045176e015c02d875a82ef1384338406d8b72061a010c89b1471000e909871b04d6000c8f9920b067a218c002880b25b5000e34d86a30e3605dc33d826b06060c14180800300da482c408825f052200844aa8ca3029a0f2c630426b808a06b4182830101d22cac160800a82ef05dc135836e82ef09ac5918045035a1aac0bb8301001625321b7d12901ab051c0a0852d22aa0c0418280030f9603521b4c0f5083d0d663148600868b211c425429992ca3c2a096c0130176088c05f812d22c902fe2f880be851715b44aa41e383d643aa015c69504f612ea003c97907f22df2000ceaf05163e4c0f18f250396155c0008d9b0cd23e54388909f0b2500061458f9300020dcc1b48f871a6a3e22000cf951d5e0a640198e23006e3e1c000802b0026078c792828b1f26155c0e5853b192e17242bf87b70ee61cd400381eb1a623e2460c83451f160f34043877713da16dc0a387ee8533078c792828b1f26155c75781cb0a763e542e48c2085170a647c3854b22b20a2a14cc28b078a0ee47c8846d1f150a2e711828b0532366c8f98f87087a03a47c742998516388c14c8f8b06b23e1c2a5920d215a0e4400780111f1e10e42138f9110e23e321acc3c71f290a6614c83b91f0d0a660f18f25008e3abc0e48e23241a00141af83911f1230647c786e30ef90a2e14582991b360d640028f8686b3078c7928eaf03920dd4284849485330a2c14bc38f19b50a2e0f18f251f12012c7578e23052e366c0e4836b05163e1c14c87170dc204dc9018f8e85330a6475742979f2a47cc14b4299853215047ca42999d5e0c74711428b8066151c19a87710e320c720f1c28b1f26078c0fe82991f290a2e7578d0d1b36075c01781e31ed607ac0fe81fb0cd21c3c7ca90a70b3207947c185c915460b7c14541e383c63e4c1ac85c91f290d660f18f931d5e45dc7c482ed1a1a366a176c53b03ae19a41b785e285d714ec0eb836f009201ba0f1c1e32206006413182d324bd078e7ca81e3053323a414bc3c71f0d078e0ff82c302e23df20dbc5cf130d06ae081843d06f2034a0d4c5570efa1dcc38f87190f6e) (ReplayFast.packedGroup 6 0x4343ee8ae916721cfc137445588aa37a4243445589a2133c2d287a2819f012406788fa84f325243558aff07f21374953412f870e03f4097863284e7099413180bb04f20892097c41b093103f61c3907f0a3e4324020909b22c2480c98e8bb701221ddc368812f0106260c25c865108aa09cc25f930501fa12f413c850904c60a9a25ec2650ada0a9a25cc4f5251e0b2c39b8192870f01041c3931b070e456428f851b0a32480c0208127028e023425c80b908aa13f404486568973049c8b184b90d3a1a7c0ce43878026480c0208c95070e2fd432d8bb70be212f232dcc95070e2fd49018657a1fe17c69828690870f325404387770b6e1db40a7819122ae14641da867f10020e1a06bd0131d9e403c6de81d72016035c19f44fb8492092c024442b879235fa171c2e311e908ae122822a884f1b44109865a81af3b3c06b8ffe87db16fc093865682ef109c7138e3502ee2c8c1f68048884f0f1c71a43ed8bf641fc2a58e331c4a15b4132866b162e20fc2e48b1482ef0fb40bb8b2300910fb60bb83ed1c5a0f2471883dd077a38aa1f6cdf322c21094717839107260e147198d41085638a20bbc3c71c4d05469018265260a20f48ac851b23821d2448f808f05a6426c1324143828613ec147814302ee1a3c0a885cf0ba217c40058c3104c905de2c4854b1039050e2e8828f1a66050c41381fd0f960564498837d0f6a0fb4404842682871744147868f1a661f2c2b081fd21d603dc00c893106ae173c0a886ad0b12050c2f8828f04c9050e009814302ee4b62356c561217a0b4c132468f83fe05c213ac6770cf214da0d1c4b1034503ae15b86230d1e03ac0d782748d572a046078a848d4f283c7ee4553883e1f9c3e24531839e3a72211c423223e371421e8dd8884735146a584231a9104de0e88136884f2acc54e8abb13821e3455a420b8cd6109c10544d5906a4ab21e1cde9254e35fc1e1897c89a7276c47144c99bfa111c77c44b5826605e2230c4d304c51106294846086f300bc93e40d78066035a06cc0d90a6105de1bc862b08be1be422984b481b305dc4ce84c91345035e38e87170de61c3c3c0824f01b2035c26a90c687af00fc156c0b7059a2d6a052c0a5002907de2358928814b110430a854d22ea0b0c2f6821f0446048400c801f00221fec2808bf303221b14871814f055a09ec00186770a6e07dc0ff80a507ae23341cd88da898711ac97c847e888317b430d8257002901ce03984c282c701cc0b143118c26185418844198ce20b021b8c84306e10bbe1778553083211047394007800e0fc41fa898c8d4702fc28441ef8a92164c0f7469b86ee14e419a46999a123352345c6292251138627084fb851e13943fb819121c6187434a8693115e0a3c48f852d23820a4c112814104b913963da83f9104d1386270828f0d160322270c079072647cc7d5803d1a6a004c1478071023213848c289bb04021a5c69944e180261a4441e925509c9120e27d8618853b0cfc4cc89aa819f00cc06790d083170e2c1c8837d072e002a0aec69909c22b8424189c91282062c34d8a791fa64284032876102ba0a7234dc69909c21a6c57246998d322b8a34dc2b314f11a661fb8ae089f7220436184fa8857172417640258856009473580488d1b1e0c37f43019bce01241808d4c885700944c98049085639a2064c0c910950d16343868d0d324ccc064c34501911a6634686872666212a346c6870d160f1c2d4468b878e1a2634481c703aa3d92344cf01039e3a6a343c07f062a01e408c838d03fe00e42968071175e16dc3d986908d0b45c494083d90e6e1802238d221057d000e0018470825b000c096468380061d1a070c00301c10256001809484d7000c135447d800611f22cac0030b2916c600185b08347000c0d1467d8006228a05fc003017d19ee001883a8ce3000c3f9465d800621fa326c0030c99195e00187268be7000c2f9465180062432327c003114d050e001814286f3000c1bc464780061f3a319c0030eb518c600186308c57000c40342ad80060ab2314c00311cd180e00189008c03000c41140bb800602ea2f8c0030c55178e001881a86b7000c1ad45d580061fc22e3c0030fe916fe00188048b7b000c37445bb80061b4a296c0030a5903c600180f088bf000c22f45b980061b3a2d7c0030d69167600186ac8b37000c34c459780061a222c9c0030d0d160600186848af7000c3414569800619f205ec00301790bf600182fc8a8f000c32e453d8006195a29bc0030c8d05e600181788a1f07d497644a380061f5222ac00308a9046e00181410f86051c08d433787420cda220c443088101be497806f126e1004566443b82322eba20bc3150585034620b80d0880b184c30a81ee870310ec21e804886fb16cc8df88fc867f0df419f8e450f0e38e42a5915686fb391c1de8e3c867f15bc1be89b71c8e17246a183811bea00bc3c38e3900822c8c0248c110ea21c4471d909f094618d419f8e4086fb1e1c71c803d080a1e1c71c803d1a6239041be8e470b921e1c71c803d1bea150471d85550a1e15ec31a909b0091143e2aa831f1c8e1e1c71c87b71c2a31c41de83c91c7a390c59183dd1c7e012227dc00310ed1106220804889e3152c8564229847a08a411f8df089c307fc56d44cf932216944c744c385fe1eba0adc15b0baa3aea1c3c5bf0401)) (q (ReplayFast.packedGroup 6 0x18644af870b03e612ec8bb83a111e10f3630c870b0a9d0ce60b7803f067227bc0b78339040a004c0a391ab01f6166c08d4339839a05040a3854702de2764009814d007e0ce41e1c1b302350ce61da833905290ed61cd90b3074105be0b78498876300bc1ce416f807e1b341d8803f0d9a0b0c06d82cd02dd0ec60a0814703f607fc00984f902f200fc1da8859057e036c1d843b5828e050400984f902f200fc05c83b189fa1a4200fc01f11190e1e33582f487074b8c12492e686f31b1486a434d9436133406743338332102210bc6930665035e06b82168643145c19042618c4e0d32007c00f04c1025e35f809686d700dc1bc43038a9a191200dc0190035073e1b583028353073c0d441a183421932066c0cd11610dde0eb89e286970c241d84129842204a219ec6890b510cce34f847c8643148c1a5431b8be6128a180c4d30f2d0b6613c82a7088e032213cc6a704f2075429842a782ee0a9c0ea81cf1bdd0a9e70081c71c1d0a7614e8e7b1ca610a4736429da062110c3a6428b83aa477409842818d06098a13cc8451e0509be56783f91275098600f86ee848b1794067843d02ed0906121823d0f0d08ee12382451c05043629c810c846b161c43d422d8f4a033a10ec7990a2a395421f903883df173c0f74203a2064adc2e941d98fce0cf492a41c588f6127406741b191b61cf41f141a787b2112c05b85f8814f029c0d3411d84ca0712053c1b1014e04748c78389072600f41e680170032014400189d908c644f404488952136098a0d8d18f072647cc01e81b119724bd20d8c07f03fe121a053c11d04aa0cfc4498227231e0e241c991f3007a004c05389d9115e0464001913d0e1248c411240a786be400c764803300e2014c97a8f3b014e0a4208ed18f07120e4c01e81b1215603d41b489d9139e0a743818333023a461403841b1982a00f40d8854d0f7211c403841b1867e00f48f9918f07260e240ec8509063605ec01990071efe02ac03882bf00a6099c97a81b083b32554284870301ea0da423a829d07f22eca0d3d18f07120e4c1af91f3007a01c4029885503b2089c84d878f0a56069a0ecd1f3231e00f41c98c15213607163c7828a834f225c80184c71d91069619f8f77048608b4753419f820a1d5a09bc383026d0546228838b23d600645f59116827b222489d412d90d6182c6ce410d86ee12143b4869a81fb1a5434e86a52382167206bc241047e0122067c321034e41fa062c97108220faa061c05b261a0a0407980fb01ae033c06280c3216e15bc474861d091a098458a89d5129e2a0c58786a112a9035e02d823a819f152402d860c818b158402d910303fa436c02d8561033e059c0b990b70166070c140803f0df6097c2c040c3844e016c88181f5090615840e18281216e420a03bc6dd00ed030611382be806300dc0184035806a00cc3d440bda21215ea04bc6bd0d6e2f2a048c36f20e502260609252805f480c64a802f01224ccc04480c3012e05cc3b291590a2e146486783db243e031204bc0bd018602240208013012200bc84d9203192a41fc04b8519219e033c383844b0189033e00981690322018437d84270581031606284ae817b02440178041213641fc04b851706ae02f40a381910eb102f60bc86730282472c1314091805e0104999909b012e0544009804120fe14649998089219e325484d8097005e099406d808588961a42041c21d0bea0882017c041012200bc1c990cc805f020c020909b005d020e02092030eee0244041916120fe426c4c1851b017a0212062c42b1bd102f634881ff032502160488083010a194407082730be20b6204bc0c30112480c0208c9520fe145c28c851b219e00bc04b8147017a42ac2dc8357046a031205ec5b508d644ac2a793050e7a470460680ce812f00bc044907f0a32433c28d851701864584901846b0d021db44c18097252610842848019017a0fcc0c88921054e05c40fe90eb04f1025e044907f0a32433c8b080c3005e1db44c1851b24063254235809701ad033e1f982a7019e1cba06bc68107e60a9c08e930506024704067c0c503b2033c42940978ada14243489305238231ec1e180c4805f01ec0618089038a010483f8519219e146c9018c9501ae069418080fd034a00bc340907f0a32433c299832521a21c3c3b9810d025a025c19f84331ff504b682890410cce41ca04bc66b16420ef41b783f9012e40ea086d077077a414a07ec10d0492093c07e86ec81af1a04101856d0a1204b409e899b0792035a096c315062e2edc04880830259080e5208b1716221f7c57e81ff0665071683f851b0da21082061c089018613ba097c2270d4615b2061c08901850436024833f021a0dbc2e483bd1bf2351c1768e58821b39947018e811aa2396c12586990ccd03f61de8ff6818700b42764089870e03f4275814d20fe147c28b8041213613049018c9508d62b640978089018603141ab92a71aaa0a3c06740c38d220f64225869f0dfa030c28482630a9d033e0ff873d09ee303c47983e917460b7c5a640c5895e1cf424340a1862e1b22044c041070e04bc04180fd15b213ac0a2814d026a41fc28f85190a66145c864909b240632541da808907ba0f5405080c50406033c96c821e819f02a48df846b044e0994213828f038a067430f883d236a11542438de909a217fc93185a5019e) (ReplayFast.packedGroup 6 0x962d78024826304c40b38049049634ea0b3c249049a35ba098c33f05f6093c6ae405b813a01140988169019e0df402d8549063216340b3865913b105a60c1837d0262152402d804500260c642c68169064203ba0e2c4cb0ac504c602d85490b1a08042af892481df04c4077418380b61642061c39b0b21016e02d809d008a2c8c46981190ba2173c2c98549175e01d430b405b808a02742a480790b1e44fc2ae855f03fe016c3f3828710060fcc0e282111166050c2f7827309d20d9a02dc47f01c90116187805b0b0e004c0f785290ba20c1412b82cb008a0a3c04e85490ade10ec5db81ff216207f410182c10a4e060c061861683072edc00985fb09822c8c2c281830446213452592e084470ad429e4183981e060c1fc897283071904544818280b7004c2a4861d0b1a499c0af855d0abe016c1114045808a0d0430c8c0b06a90d0602285490682186c1b18354868317ac3098340808b0df42a491b3013a0b0c160861313b246ac249862f219601121c8c54110b90d56009854913b221d41be84050c260d521bec01304450d8e0ff815e86ab157c2ad8737074d0d060fb82be861f0f8c2c885490b1e157c291913f002607fc45a81730b990c162a488810c0e186c8c3852f03dd0b2e0098075044715244198c0b03de1632062c0c502ed00d601a8df682630d0415b8ba4813b127c04e81310b0e0e5c1c88223059607f45db81ff21d6002c1be8624859702740988587002613ac1654223813a088c276409d813a22ec2c3809d00260b2a04ec013013a0d54441409d813a0e2c187409d8d8a004c1c590db0d220c8404e86848597302c0f7422380ea13ba061d1710a79016e34891bf04020f6439b836280470c14208851b004601d402d86d10445016e011851b251e0b2c02d807501862edc98644118a36008c94782cb0586016e2b0807503f61cdc88191130c9e006402d83152345102615c9112860b1024182826281870a240b880c28813008c8e5851b00ea1b4410f8223257a0c1603a931c8047146c0118591060a0e2c579816b059648c4958430580461584324865505aa1644845854b00ea2ebc5db91470ff2199495e856d060907c61af81f10ac242f403a81fd2226102498e92bc88130d7c0f88561217a173c0ff86c303fa444c88180f70032008c2ce82c305960a221f4c143018507c60f8827286b7375c43c432783d227a416e89ae84e7173c204857d06be483419382cb0d8648340058beb1cfa19d429b865300ea07fc16082c304e605a45db90cf179e29fa139c55f241a002c139816d02e60d6c14684650c7a0fa443e42738cf6098c13982130b3612d2140c2b9050110262be835f1cfa004c0f7855f241a0c9a1f9c17103890fae3d1898e87d3095432343db862a064a1eac06f00f50f1623f87bc83df17440f74395869201a61d883a080cf24ac033806b00d2243a033c93300ce270a022c549008a44ea1bec1310a9246cc005436d807222fa148c4ab0ad10a2e4d6888b135109a6134869111b60e3c8df912323e600e43488013090e22bc08c807109fa2ebc02884e10c662242134c69111b60e3c009807f115e0c541708bb70a5a16dc39d40bf862a02fa115c16d02d216ea0d4cacd07f224e200bc00d002e06e41d241318a92165445d410da2ee0df206fc0df07fe100451040df922a0ff448940378fca1daa014c0791e0a00dc0148fde806f043448c835f01be40e401b9079072e08748bd410d806e41e41ca903902320f143949076806f00dc0148fdf03aa037c81c835f0aae15547b4904722720e3402485fd20e100de0148fdf03aa037c81c854306be00dc02485fd02620a2c838870f07ce0e343b98d0d208e2f347b440378ade037c81c803700523f7c1af91391ed206a4823838d20e20d340868503253e089c2a9822a835344e47b480291fbe075406f9039006e150c1af804b03521eac1348711213e0f9c0ab426980523f7c06f90390076321c11390ab0455037e0148fdf06be0e4c69a839520e20d348239079078607541b687b70f7e1dcc39a87190262012489c8f690dbe160c3dd844904d24192014c01301be0a440148f6881bf34347b4868701bd0a461488049115e01bc92f4291872a41e40e58d35208e012c1af803320260924148878309ce31b206fc3d520f2072c1af903901be012410e849504921bb206fd03907aa41e40e5907101be10d4345907681bf0d7c24a822700de037a1ead1f300fe00e418a863f009e0f5403780e087ab404c81c835f009208744e343cd869a09ba1e1c5411d150ee669d84471add087e3a4821e876b089c437433993b2033a182c6c5058605c40bd80ce85fb02dc8dd422f8b3214fa06bc0d7045d069e4ac88fa8343155429d828a803b00747fa83b91fd900a64578119007a014c014416f862e01fa072c7cb0582033a042c48902b900ae12a80b700560682037c339007e004c0a6814701ca02e403780870b3612cc22e808480df00fc07291e901720ce40b780130282051c3e1811b05fa16f41da847f0b2201ba072c33901ca236a037c7bd00dd03960728147028214b40b7801307860ed2072c3d502de0afc0fb8147007e16e407283390d9a004c0a68141079a45c44af81f306ae45dc18285170a42148c3038363034d0f560b782bf03ee051c0a0852d007e16e407283390d9a004c0a685012362)))) (q (q (ReplayFast.packedGroup 6 0x166c2ea88a90266088403642618582094e00c8bb70c2a01140af82b903f606f412982a52202098446d42a582be09d4148869084a7057c34e86a522e2094c27785a104430eac348421b8032095c8a14019803219540af9143014a17b4368822115e605b413b821b250244044a6421b803219544a5401982be086c100821b00321b445928bb70b460afc2498859256e1cdc2f4421b80321b44592821a8033029400c821b83f60af200cc15f057e0294249820110b20de430385e9003243aa073c21b01cd004e00987e88537004c1b6401f8026007a0ecc01303b108d60098234852f004c220429380261bea148c01306210a2e00987c28237004c08d41b7802606da13fc013119d09be009898684c3004c1a74253802621d2094c0130251093e00987088473004c41b422d802611da114c013089d087600992548433004c164421780260aea107c1830286075c081420d88d6149c23d41f1807e083a0f6cfc10b923f0a0f0c4f50c95008e02d8022832f45dc12941699aaa016c0b48dad06aa35ba0b4d2d102d1060e6ae8829008213c44148dbd1b1216640a1853b032e0f241de8db91b660f74591802f1b6a36fc6db886d0646176c212863507a236740c192a7080e35da0c1cdbf028614ec0f0826704ee364411c8183041907866de83c71b5e42440cac06922c105ee7af81bc82bf05ec02d815e82f71b0c0ca882502f507065ae83f912d1057e41f81950876057a0d2c039049e0e620afc15f03fa0cac0e688b683330a94154826e82bf1b0c0af419580ea07fc00a832b058505ee340805b0819053e0a78707059a247a09bc53b0a6a3b3a08ec8c910be231a081cecf023a040c3a0833e820700bc764811d23b63b4421f80a71aba040c1bf89fa823b42cc01780a7074204dc59189b9023904de1e48eca823b3b440a1802f1d92029c6ae833f023a04dc3f58e8d21ea3a9a0a9c06f0899050e0a180a702a5050e8078143201e36ec766804106de0f2401787772012400c0a683dd21360cfc7fe83a9202105c6081833e82a7403c0a1c3c71fd503560a180d503fe005460a861902e2033c2b6817a828701e4009838d115e050c8c282e0828701e41cb84af1a1a0d1206acd0d0fee004c03c8195115e04640fe81990c5200ec06a87c304be01540a180130f8646140ac82610e12089410c815321cd050e08c89d9019e03940a1883d07490666132805b033220f448f419984ca09742f688af044a016c98291c0832b12643f387f700f20e4c1cb838d260a20f43e58199238206520ccc6291121065620d8469240e09720afc7ff07c5054619887928277051c0a0852c80430a2c4188020818743940af87150a260f8205ec26704ca088204ac499067101de0d2822902ee09241198ea480bf15141e1405d91d62392026c13b067d012e02580290406382c02e81d7008e017c026911303fa030a026c2ef04fe46ac02685690185017e848805f257a0c5c161405f8ad60d5c0e0805f0ef2424419882ef0a6e085c95e841680bb02546e78d45087e371a025c0290d0e0bbc1988e0b0a1e014c3bc816f0a6e12ac457845e808f22e41c0850a805306b402381c90052017405e815100964b940248033205e0874198807906be0e3c0ca81990b8a01dc1db846f0e1e1dcc240419986620874177848b077a407a025c1ad039202f40a885430396012c72981bf04d10656113836903c1057e335839080970874198843f006622e4025841f032a3e1480a85dd02be1c3c19985991ee1012e02582972029012e2ac804b0892057c38787730afa0d1a0afc21d21ca17120a8cdc725a6246a05ec543039607240cc81ad0d0e12944bd836b1b96246c6e68151088a37046e48559009602f42c8861d06be057c22481ec82bf107c61f8d930772370a05ec1c90396372c6e685cf0ba2165c05e8c3f06b502f60e481cb1b96173c2e8859702a237040258559033206b422484530ad212ac9498d930bba057c16281f1220e02f4330858f0b3e0d7c1e78dc283e307c40f6c6df1b5e1df438c90e482bf0c7c0f685990531017601481ad053608b402e82d905260d9c43085cf0ba2485c1484029808e00a40af83c70439057e0e4868702be111c1e38d5082bf0f1c6f64029835a05dc149844700160f1c01440958702104a023c37d074e0d84101868706c60744023854311da3b7477087ed1dbe0544009809502be316c33740959da6156476f835f0332173c2e88597046a0254229841f187e3aa476a83b98bba0f3a04acedf012a19ba1b0c2030d0e0d8c0e8854311da06641d38edd1dc21fb476f81510b223b4c1b0831f0ab2126c224845323f615a43bd84ab25263aa42ee87050b323a821d3c3a7078e3c121d3c447078e380a1bed15302ed0a46315845f08a60a42101c20309923b621b1c3b91abd0d560e38d8485270b644e985910c3a0d8c1aa829306cf0b64116839710c10d564e98363052605dc223835486c71f9c20f91af222d0a4e132829286ab0b6411686b1072e36b21a0c03d0b750c868bb910300d10c6621c843700910c3e2b9857704dd0b2e05282590c31083e95f807a816302c410742b580a6017c1d0428784ee0c5418b884e84e700f465c424f80aa01c2111cfdd1b5a3b0c1768fbc84070e046fb843f1dc1060e840818283df0dac8684183a3ea12b42864169a59e1ac20b3c06f20f9) (q (ReplayFast.packedGroup 6 0x1f6401849f055d012e0258de880b3246411d8f04809719ac01ec8fb075a069a01bc1c107e20fd44b7401d886202ba005c27509e90016002800b01aa10ea005c1bf0009001e2f18280800b07fc005803d008a001c00e8005051e00dc03781cd095e012c1f24037806e002c01e8045000e00742c38589000a1b445db81cd0582497c2c28263218618bc11640378586002a00ed0b30079001e01e800724060f8c01e85cf263e002c003823f008a057c0ff82c305821d641319241042609ec2b4801d00fa03e4149401d8306007423c808100cd00d601a81f8800f07f401e8007021a0f8a003c1ff00160b0c160803d008a001c945821104c600fc11c80cc800f00f40058045058642cc160815f000e098c02c803f00de05940b58650800f089c73e804504f609542b4879508fe00dc86184ab05de001a01bc0310b86214420f8067006e37846b380c31bc5016602282c321660b04147849304c611ec037819300fa180c9708472807b07fc00580db013609dc02c803d07460b0c13e80e900de07f40af9177011e0f8c0d880b307be16dc13783570a2e1182074d3050016036c04d827700b200f41d182d105aa057c2e182e50306050c0fe9177041a3fc41768ec881b7016401e83a3078a0b8a04dc205001501a626a836f03ae072c6bd83c11af1016602c806901b60f8a02cc09b000a24c40fe81ff260a20f400584af254e37a40af82c105860cec4d3808f011a08e402c86330855026e49881ff001620f40af82e307c64a9c16082c3093a1164146881f0272084c149807c807b00bc074803d0016026c1499161000a01a4257835112d903a601e800b01360a4c15a9160813707fc090806f02be0b04161821310822414131403d801607fc160916103fa2edc190815f00822edc00581ff0eee07f48b08267007a03a401787bd058607fc5db804102be04a404d40e9820e04a4274403d86be170c0c18143041e040c33481370bc21c4484f857f0aa243ac7a083bd1e71007e0c181d70285002e0ff84e5001642cc00f81950015007e005802f03fa45dc6aa852b019d002e005893103fa057c4488187220643ac28b88331372170c1118177096e007c13884471269007e01881230b8615b400f803d1d863ad47598e9f1d6219ac117403d8b8600f47db80c31f2d00f61ba917a803f3ed4760836522f50046091801f007a016c75980e91f6e033c23f89d906be0e3c2248fa92356409c79486df0efa1c643d08177002204ec92f403d8246007c03c8d0d1f663ed42e4835f1d6606d479480c902ae1efc38c831d101a22442368176803f048c0999333003e033c8f9803d077a2c8c3e3403d807a348406a822b0c7e01e4028819d93b2437c1a9401f8266048c69a819d003e348406a8691068246fc0c88200833b34d41de91f303da06dc0d48273033906de39e8988833b3cac75b81cb1f8104ce0919333024600f48f98273067a426c1e641238246367c6d583c9077a369c6d08b2307ba1ddc2368dad1b4604d40bb81830cd634bc6ad4123878e36aa07dc1ff01f604cc68682ce81f70b3c2b090db257a067415c90d304260b3c07d862f032203741ab81790246049c4e888cd04390676167856121b60ae486992bd0426497a0c5c4e303c105ce0eb8f4a82c30a3c0254037806e019c0c141518f3e250a088c10311ad007e2db87768023004400f410f8392073a072c7c908cd036e002849e81a718bc0ec40b9888e034a059c5b307c502061b8840a808706ec100402b82063b1200dc08102ed00160218005121209b405c8043000a242403f83a1074616cc00d82c3058220f42d9931f008220ac10b821312620a32002c02b0b66006c002804503fe0b0c16080b304c6084c14940b3800a42cc02180db0b66006c27a80b281b701143c540b3852a276431f932a800b07fc02180050b1216cc05989d90986043c1a481610f96165c39e8235075619f444840b3808613940674005808602cc002873d03fe0f745eb80b989ca0ce2059c5b30036010c2c480b3071e1cf402d85d1115e00ac06d81ff0171036e5eb8297082902e64ec862b02a2033a059c60d0015010e02181cd0315010e017883d0b66006c0ce863f0fa500ae01586c70d2a16cc00d931f007e20ac8a380b3017204ec03780db2536010c0889158808716cc00d800b03fa0fba015c02b0b66174c00d85890c1a07fc11f90d711a6001402180e4805716cc2e990b3007e07fc2d985d30b12161c015823f0582006c86b860d073603840b983d304fd0386037819301c1039640081b702e602dc00f828513b203920e6c09d0b12161c11f8253039a12642298263045b4a4c116856884a70e2c96c8204847f08fc120c06f263908fe24f858701d22cac005823f07d200fc0a381410b3616c432e423f893e03a4595800b0b0e225448142218442090475e823f1d95090612482431f4108867288dff048205da078c1f5040101b6078806d0931086e15c81fb037903c6309861500da01144ec821b1126088433b867904d6162c02a80f10c620a441ae422196460a5210dcb23008a057c1d188da80db057c022813300da006412b861304b600e408c841b04360224001421b8072004c77e804f0c6645c201ac6710b8d00c6018836b006904ce46d83950d2101b6129801904361b4412b86130c2a057c1008261092603ec0c981f30376) (ReplayFast.packedGroup 6 0x18c044815913b20254410408981f234cc34a8191137212640a781270215018e05d8015011e089c0af808d00b60c341d280390b7a45ec093808909da0312027c09d028d0126024807b009209640f8404982be17b402d80250092000c0af805b004a089c2f381ef0e2a1d4c07c8309044e016c00180bb020221a40a582c505e2198c0c54025800607b4012812302ee09247cb814306f621a44888245019610c422182eb1f3a08847cd841d1f3101260af805b000603e405d804902b220841cf847a809303ec24c40398006055a012c23d0341001e98d81b30515000e05d804900c601e4056807f06123434001805b087604ec0598135000e009459185e71e924b8c06783830cda0bca012c0a725cd001e03c82190c7e0154001805b0439000e024806300f202b410c835f007201fc0b7863f0006343418a8051009e015421d813b016608143398127000e1a9414d802501a6089c140917b0a36028c4ec825081a71d3c0f640cf91be40d2024c079019e043409b88bd08060122067c28f0432343406781d5038e3d6c08c803901a62762067c28f00b601e410c815f00bf02540f84059839a035c1fb80bb056e123c02c8579041e037406780bb00be15bc017887281bb02ec02c856f07ee15e410783f901ba1a1c1d886870af2083c2b7838514ee076206ec0f9091e0fdc02380bb0236018c0758139057207b446886bb01ba46ac0ca8c410419046e3c487bc80b303e41fc83f700b2135c1064059891e02ec15b83f701ba141c41787a70c4618843f08139032a190407d80590419042e15c8197059d04260fd8046810b043420181c4808f011c084808507f60512084c947010b021408d83f702a10216042805d0299021609986b90aea03e408589cb056e02b404282b903da04240ae4085939602140bf410b8266100c09986b90aea03e40ad82b70db202b4085893c826f06d415b82a1044504ce09b83f90265042e15c81ed021605720bfc94315ae0614919414d927e083c2018adc829706f40bd889500ed051e03d815e8283380470781c91a9d046e09b8065036d03760c6818902b5011e0238926812b037c06e81cf00b604f40a681b302360f5c0a081470dce093c0a58d3309ca02520a5c13d0d2a1a4c0a791c1043d037e18280de8253003c07c410d8352043415b82a1029503f610081688097012c95340838aea260203dc07b00de005430c80de802f0a4c04180fd002d037e01f90ab027901ae27d88c480bb04a406f835f0382017403c806b0922277a035c0df00d60b8a0abc9d7126903de16182d30eb103ce07980f70525008e01181ca806f00dc0ff8156806f07fc4b78b7302fe13dc01b89f50efe2db498480f882c305840af422b8eb209920bfc1a907f624b205fc317017d05f60bf817d02b507f651a8a69135e2474106877f14c507160da88bd054506fe98483e4827b097c84181ec825307f409483ff02790686121833e825f012440c815a80ef097403b81ec800f04bc00381ec833f098c0f6404d91da13ec026415f8ada09940f6415b837e0fdc48940f5813e0a4a06bc3f907ee06fa05ec21900f102b600881228153048c02fc01100f101762bc81c480b3057c302813c808f0fec0d4401b83f60b02000c0110432000402e820300360164115804680bb0e2410c80010022006c11380d700b203d402385c9041a107c02e40479c02091c781401b843200040ad82348003004448c821904760d3400d835f008e00041c480a900be08341fd83f704ca2542054c6370b92068481f405f877a08ba000c011043208ec1af834d008e00041de822c8003004411d863b06be08641a68047071218e4822801b0066017c48c823f033e1a3405480ad01561c3c83180010e6a17dc1398f67017a1eea11fc011047618e410c835f069a011c1398278808f246411f86390c76011c8bd9036847f08fc31b83c7205d08fe48c8047115908ee0088919046b09944aa422fa0de4134288843307ba4162116c6390c760c2c18c905507ba41d2115c5c90419087619683988023018c0088219065a18fc02a821c8447052c201890a836b0a8c15b8610821b043414f81b48093245c14f895c803705dc024801b0c7239d210ec2050731031688c829d03aa031210cc3971a1a0d1405d42018402262210bc1eb01f107f620083fd1341071618781a8833b35ac2e48d6c81c74bcc10640878cf2038c86a805b16463484043839d03f9021e02d867901c643545918d21010e071413a819d074607f20cec4570931038e07184ef014a11b4036825c800b00140ce40f1800a03c2021c0050085083e002897e838b00140e240ef800a03ba106c00507d508160028268835300140d440df800a037a04bc005012d028600280a08403001419741ff800a21920fec00511b507e600284d083db00142a741e1800a0d2a076c00501d907660028690839f001430e41cd800a46d20e5c005227507060028590837f001448a41b7800a27320dac005144d06c60028b38834f00145104195800a26520b2c005133d057e002895282af00145b8414b800a27820a2c00515d504f600289a4827300144ad4137800a2512099c00515d104a60028bc6821b001459e4107800a28a207cc005040103a6162920681b7001409e40d5805a182205dc005090d02ce01c843b028a000a04dc2190b4222a2040c14b0175))) (q (q (ReplayFast.packedGroup 6 0x352003c0031e0207747818ef5035a19ac2e088d5020e0f9c50640038006001c005801700b6420a00bc0bb0006001c0058073009a00cc0a140038006001c005805b0279000e05d81ed002e001c00180631aa9005e003800b00ed001e003802503da02ec005801b005e013c0018016803700940f6800b003601142b090b70102098c1ab83b303f6064c2cd91468037001c01281ed0016006c037808f0f92098c0368095011a01bc017800b0006010411c801f8fa6004a00dc0bb003e00940f6800b00062edc04b821b00da269c32190b10556248419284ef0e5e075c0484007800e00940f680bb0016017401a801b009f011412082628037000c6f480b30f7a45ec21e806902a6006a01ac02503da002c027806f0f92098c0368035012b07ec18a831705720fb201ac007004a013c03781ed0016098c03687c9011a023c07c80f1008208e40f982930ef208a431980130e72028401a8c0b0346198444f80d113b1013e01281ed00162edc10d804f008a0252027c003000e00942f381ed0176007c04b825b03de1c5c3b7870f214e01b402e800b013645ec60589a70c860aac49084ef009e108a04dc01f0016000c04d82c521620aac4df81d702e9026e00180ed05ae372a04bc1ed0016025698e8262800f00940f68007001601bc1d74041a59203e2003c04103da002c5db8b23000e098a012c0bb044e0f540124093813e1612012c00b081e009402281d7046d020620480f88067074c0194073800607540eb812280c700fc169931a80bf184c661809a809f227c8f683be809b000c0c1823d024500ce1188f7a804b002c0018183049208c469f400b801617b401280328017009400582fd001642cc01281ed09f6007c05d4033a2e6002a012c00b2166000c01780250066095c2a680bb03f635548bb83368067002c8598025009a02ec00f8255061200bc113800303f60a1c01e801b1bd2012c3de843f0f421c543d887530a1a0bd431a81350eee0dba012c02504ae095407c81eb006e002c0178227216602ec00f8759000600f400d8de90f7a063c21f80330f4216643878717214e1bcc8fb81e50012340a012c00b009a1534051800b009a15342f680f9000642cc05d8d5503ea00bc3bb8025013615ac19b4025801602ec8598003009a153412c8d55005e007c01b80251026424419b404d8006002c85980bb1aaa0104156815e804b0b5c012404993b2208201cc097062500360b88182801700e40f6800b00b6073c00680db009e057c04a80b50769003605d8039001a07b40a48003025a092c0b44039801600e402480030382013487a839a809b089c005805b0072095405d804902c201748bd804d0006150c0f787150f621c3c853800d03d6027448d80ad0fb6144c2ed805f240e0b140f2829880bf000c6e281c91e890136001800b00b600e41138255017601240b08031042209dc15c805d22f6027448d80ad0186013403a83f709b1013604e8003123602b433581f88093002c0e0800d071646fc0ec40398072002c02d805f04c900e6005805b04ca26e40068039071646fc077889080730704005402583060dcc091401f8006007a00dc0030125002e00580bb004a006c00640258006002c13b80179bd20f1c059400b801a002c01280b7002e41f2005c04904b2089c0068003001602ec01c810103e642446e986f50006040401c917b018a061c0e184a9009a0204149404d89e61b4426d400b801a000c05d81010372012401c8213044e01341498003001a040414181bb03ea07cc10885ed04b207ec0c9818b00160c1c661809b01160312026c05d22f50126132800301760f5c080400d8092018c039800d009a016c63f81ed000613ec46e833f088e0bec05d404d8092029c065804900c601cc00681ed0006013412480930175029e024806300e600340f68003014e018c0248073001a0132039c063009201cc05b816681970b2c99840b3816607240b940b3800625d2053c505017501ce02480f9050e018c0f6800300e6016c27d88dd00ba0cfc2f2851d05f501ce02480f9050e018c0f6800300ba013412480730bca024e0a081d702a901ce1c180ba809b000c95380ba801b07b425382770d5246cc02680b72156003407340638092095c2a18255044e000c07c805d06120ae414381ef01761c543a98063014e04d403980b322f501ce001891b013a0e1c05640638092089c12b825500ba03e418482b9050e02ec03181cf0006150c0f787150ea61ec418a8031008e0bfc0b0917b120e246c04e80ad0fb6030c33585d90bae176c17882f50a1a0b140be81150d72481c3418073101e393404980ff02c502b600180ac814f012412b825501f20ae414380bb0006029c059c6f512f5029e024822704ae095402e80f906120ae414380bb00c607041c581cf0006150c0f787150ea645ec106891b013a029c16282f10cd6405c6e6810f1e99029e07c82b9014d02b66e681c91e99029e3688224813b000c4cb40638006150c0f787150ea61ec401892a71bd2012c01e82f1058a481c40b917b0186143495485de8093012403d815f00b60092024c04901f2064405d8063013a099405b80ad012a029a056cd330d2e000c05d8015011e127c053838b222609bc07e40a780060b4c080409d800617ec2f681690b7e04940bd4063809203e4699869500ba000c05d8191042a) (ReplayFast.packedGroup 6 0xaa002c001001a011410b8005071603dc1a182c1033e0104079804700c20a4a002c3430002011400690b3000600dc05d854300ea0a3c2b7835f01ee0b04007820d0fc62eac3ae87610e4600cc00283bb00ca264416f8960801b0d0c01b8001008a0a3c859856f042e00341c58043136607843ae8723017600ac01483e4801b000485980450a8600dc147856f06be000c4d980bb0582012c3ac820d17561d743b0872300660014004c96b00ca0c9a002c01b003a0f2c380833f00120bec00d80050172044c09f4005867e44b400d4001801a000400b8015043200ec00280111a6602ec89c80710d2a3eac02880550859005e00091290002309c000800d000a005c2fd8021017605a4084889503c6009c316883310b60a2200bc00503e200060028015000200340088219061202ec68682a70daa04140f4843d2436032200ac005017635540068109092e0e740068109000a00bc05d804d009100360038019001a005441c805e801b006400380170032001c05d8037042e003443482db024600c401a82e705d200b429a859903ca429c3e085a70aea248c03289b4803300640f64013844e004a007c00f03d901a60f5808103d9019e0f681eb0111018e11380de80bf089c0a3404781ea011a001c0030405016611382f680af000c217405383d61baa027c227119501360f5865e809749040f64043a37e011a020c21303d900fe12a81ec807b000c759403580063afa019c00303bd00c60018ec0805b000c74f402b80060772013c1eb037900960018ec6804309640f6401f80063a9a00ec0031d9d006e001802a8033001c00c84e5002100662728007003202ec0018ec1005e0f1c49a40198006001c05d82271aaa208400c813509ca0b4c04781231d7e3b040bb815f0a6a06ac84d8eb2803302ec4348037003200843e582b105660b744b192dd13d500660018ec10746000c3bb83bd1d6d005e008800d833200da003c05d000a083c24f847f00062772002c00d0432069400b8315000e089c0068c15043234d41a0816b02da0014181854d08c646cc4ec85ac800b0014381401780fe0036003822700f6006400680250c32029400b80ba801b000c0038227003601ec017800d062e0c5400c80130a12181c30c8357243e0de40bc86330242159c88c8499057e06fc42c401b80362c8c1d1401b803201bc0068007044e1424009801e8017000c0054019800e089c00d801d00320096113807b003d006630c80190931007e00f80ba803b00746138006803b006c003822701760afc3de801f003a0e8a00fc003254e01ac098803d03a209346f7401780064a9c27f898b0466005a00ec30303ed006e003822700f60034009850903f6181c5db90ea80270a1c0f981f5017d00361a18006801700a48ff4007800607b400380bd0016017405d82b908d6004c10781fb008e00346f4819d0b92172c4c0819b12ad003602e820f03f6011c2d580bb05720a3c0d690910436159400680570e420f7c39880990f9a25da009c00303da001c05e800b01760ae40178012802f34ec0e88dee80270e748488016801702ec005849f000d003e10880270199002e07c800b11aa0762005c00b011e02340378007005e0b04020823904ee007a005c0f907b607cc33d800301f2001c160804303e617540f6802f03ea1d6400592dd00be021c24c808b223206fa005c003051e06b401b812b03c21d7439181dd03b60b0413b826707b6001c07c802f03ea07cc23580a10636002c0098ad901ca137c88c80e28017000c015833f1d4e002c76384a100390036001820f03b6020c0ee400b8016019406c86c1225e15d40b2400b93621b040d385751445001e00380ba8013000c0068ec8800f07b400388930012002c03c81fb062a06940018047068205ac0b680051d2a27740d780590361002e03f80068013014c10d807e800f000c0f6800704b6095400487bd1bd24a9c0c7898b007a047c21b89b91afd002600381ed00de002444a821a801303e40f98007007e0382003c00303da003c15c8317062a07ec0038257001201b400587c907da005e95683c71bd1002e001800703da003c12b80090bce0c040058bb70da2086c9568de9031e262c163801700d237a422d83cb1afd005e00192ad00620c041ac83350ece1ccc05883288027000c16b80ed1ad5003e00181ed000e095c00480f903d6179c180800b0582099c0078d6d1ab234ec6ab80ab058e16640f2872b0411003e12b806d058203e4007808f011a03cc00988d522ce124c04983e28027000c05080f903e601043bc84190c66004c77184b10c01003e00182d70c86081c2778ee28017000c0158ec902220cfc753800d1ead00265918007800e00240c140078006001c10183a300cd001e00181ed0206001c004c00303da098c6b68d6b1ace34ec6b78d570c6a10fc3358599041614342b887d10fae1f64853860f0de61d546b2800903d603e418482b901d20bc2004c599008e079c0f290a503f600246818036800f098c00381eb01f20a1c18b82b90f7a012c01e800b005a1312005c00b00063a642e081af13c9001e0018103051e011c0fd8037002e001c392875f001e000c7808f031dea19ac2e081070a4a056a00bd28f01aa08ac0944007851e011c0fd8007001f08ac3de804b007a002e1bb86351455001e001810303ba001c0d6928f001e)) (q (ReplayFast.packedGroup 3 0x42cc1cd805311ee03bc1a489d8800b000400190b300090036042812f0175002e00080032166139400240098006057a002c031078e00f2001c001040a090400080030716002400280450a12004c06080590931000e00480050002011428480132166000c38180c1017604c417c804f00ca11d2004c001216600140848069051e011405d800b041a0fec1fb898c800b01fc004806f000900261a18001039e0014022828f216615bc01f800d0582099c249800f0c4a02ec01b80c7223a015c0fe820d03021d743b087230e0200cc004801d0036007c01283cb022e02ba006c001006e0a3c2b781ad004626cc05d803925fa) (ReplayFast.packedGroup 2 0x176000403c8003038201746aa8005105a0474084849700f9001610781c1017602a40418034800700040e0800680030004102800100b60024002800300c60002002c003001604240028009027a02dc007800d00ce497a007c0bb0016042400280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25622 : (runProg 6 (evenMask 217) (s25622,get4 s25622 0) p25622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h70 h72 h76 h82 h84 h86 h88 h94 h104 h106 h112 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R Z7722 u94 94),(R u1 Z3 1)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z5017 u76 76) u112 112),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R u40 Z2049 40),Z6019,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2978,(R Z7050 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R Z218 u6 6),Z4440,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1381,(R Z5224 u84 84),Z1381,Z1381⟩,⟨Z2254,(R Z6330 u85 85),Z2254,Z2254⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7170 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z579,Z4726,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5540 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6655,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R (R Z7290 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4866 u72 72) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1837 40),(R (R Z5772 u106 106) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2671,Z6776,Z2671,Z2671⟩,⟨Z3697,(R Z7585 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4032 u72 72),Z7754,(R u65 Z29 65)⟩,⟨Z1285,(R (R Z5051 u76 76) u112 112),Z1285,Z1285⟩,⟨(R Z2134 u106 106),Z6154,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z7104,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4511,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,(R (R Z5264 u84 84) u112 112),Z1403,Z1403⟩,⟨Z2295,Z6478,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R (R Z7192 u82 82) u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4764 u72 72) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6687,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3508,Z7329,Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1869 u104 104),(R (R Z5833 u112 112) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6821,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3756,(R Z7639 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4114 u76 76) u124 124),(R Z7792 u118 118),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1301,(R Z5108 u106 106),Z1301,Z1301⟩,⟨Z2153,(R Z6202 u82 82),Z2153,Z2153⟩,⟨Z3095,(R Z7123 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z450 65),Z4638,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5297 u84 84) u106 106),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2348,Z6539,Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4806 u72 72) u106 106),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1786,(R Z5656 u106 106),Z1786,Z1786⟩,⟨(R u49 Z2548 49),Z6736,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3574,(R (R Z7351 u94 94) u118 118),Z3574,Z3574⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4929 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1930 38),(R Z5863 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2855,Z6839,Z2855,Z2855⟩,⟨Z3810,Z7664,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z139,(R Z4206 u84 84),Z7839,Z139⟩,⟨(R Z1338 u82 82),(R Z5168 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2236,(R Z6250 u94 94),Z2236,Z2236⟩,⟨Z3175,Z7148,Z3175,Z3175⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4684,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1506,(R (R Z5490 u106 106) u112 112),Z1506,Z1506⟩,⟨Z2364,Z6591,Z2364,Z2364⟩,⟨Z3357,(R Z7256 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4842 u72 72) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u40 Z1819 40),Z5716,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2624 113),(R Z6755 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3618,Z7392,Z3618,Z3618⟩⟩,⟨⟨Z1038,(R Z4988 u76 76),Z1038,Z1038⟩,⟨Z2029,(R Z5963 u82 82),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R Z6876 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3860,(R Z7688 u94 94),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3990 u72 72),(R Z7727 u94 94),(R u1 Z12 1)⟩,⟨Z1256,(R Z5033 u76 76),Z1256,Z1256⟩,⟨Z2084,(R Z6103 u82 82),Z2084,Z2084⟩,⟨Z2987,Z7062,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),Z4458,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,(R Z5236 u84 84),Z1390,Z1390⟩,⟨Z2258,Z6402,Z2258,Z2258⟩,⟨(R u63 Z3235 63),(R Z7175 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,(R (R (R Z4734 u72 72) u76 76) u84 84),Z588,Z588⟩,⟨Z1606,Z5548,Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R Z6666 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3464,(R Z7295 u85 85),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4881 u72 72) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1848,Z5780,Z1848,Z1848⟩,⟨Z2685,(R (R Z6782 u85 85) u94 94),Z2685,Z2685⟩,⟨Z3716,Z7604,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4042 u72 72) u124 124),Z7759,(R u65 Z34 65)⟩,⟨Z1289,(R Z5055 u76 76),Z1289,Z1289⟩,⟨Z2141,(R Z6163 u118 118),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z7109,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4538 u112 112),Z406,Z406⟩,⟨Z1407,(R (R Z5270 u84 84) u106 106),Z1407,Z1407⟩,⟨Z2326,(R Z6494 u94 94),Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z7217 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4770 u72 72) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5606 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6696 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7333,Z3517,Z3517⟩⟩,⟨⟨Z888,(R (R Z4904 u76 76) u84 84),Z888,Z888⟩,⟨(R u38 Z1881 38),(R (R Z5839 u106 106) u112 112),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2806,Z6826,Z2806,Z2806⟩,⟨Z3762,Z7643,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,Z7807,(R u1 Z92 1)⟩,⟨Z1305,(R Z5131 u106 106),Z1305,Z1305⟩,⟨Z2189,(R Z6214 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z7127 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R Z4650 u106 106),Z472,Z472⟩,⟨Z1453,(R (R Z5303 u84 84) u112 112),Z1453,Z1453⟩,⟨Z2352,Z6551,Z2352,Z2352⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7243 u82 82) u94 94),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z710,(R Z4815 u72 72),Z710,Z710⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u113 Z2569 113),Z6742,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3589,Z7358,Z3589,Z3589⟩⟩,⟨⟨Z973,(R (R Z4959 u76 76) u106 106),Z973,Z973⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5870 u112 112),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u40 Z2871 40),Z6844,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3823,Z7674,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4238 u84 84) u112 112),(R Z7844 u118 118),Z160⟩,⟨Z1343,(R (R Z5176 u106 106) u124 124),Z1343,Z1343⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨Z3194,Z7158,Z3194,Z3194⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4698,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1513,(R Z5503 u112 112),Z1513,Z1513⟩,⟨(R u38 Z2368 38),Z6607,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3395,(R Z7271 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R Z4849 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1824 40),(R (R Z5736 u106 106) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2635 113),(R Z6760 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3633,(R Z7397 u118 118),Z3633,Z3633⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z4995 u76 76) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5987 u94 94),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2943 113),(R Z6881 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3864,(R Z7693 u94 94),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u72 72),(R Z7731 u94 94),(R u65 Z21 65)⟩,⟨Z1262,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1262,Z1262⟩,⟨Z2108,Z6130,Z2108,Z2108⟩,⟨Z2991,(R Z7066 u118 118),Z2991,Z2991⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z4468,(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1395,(R Z5247 u84 84),Z1395,Z1395⟩,⟨Z2262,Z6431,Z2262,Z2262⟩,⟨(R u63 Z3247 63),(R Z7180 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,(R (R Z4745 u72 72) u76 76),Z618,Z618⟩,⟨(R Z1630 u24 24),(R Z5567 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2515 49),Z6674,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3489,(R Z7303 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4888 u72 72) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1858,(R (R Z5784 u112 112) u124 124),Z1858,Z1858⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6807 u94 94),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3725,Z7629,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4066 u76 76),Z7763,(R u1 Z39 1)⟩,⟨Z1293,(R Z5062 u84 84),Z1293,Z1293⟩,⟨Z2145,(R Z6170 u82 82),Z2145,Z2145⟩,⟨(R Z3068 u124 124),Z7114,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R Z5276 u84 84),Z1411,Z1411⟩,⟨Z2338,(R Z6514 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3265 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4776 u72 72) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1729 38),(R Z5615 u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2540 113),(R Z6703 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z7340,Z3536,Z3536⟩⟩,⟨⟨Z934,(R Z4916 u76 76),Z934,Z934⟩,⟨(R Z1918 u102 102),(R (R Z5847 u106 106) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6830 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3771,Z7648,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4170,(R Z7813 u118 118),(R u65 Z116 65)⟩,⟨Z1310,Z5137,Z1310,Z1310⟩,⟨Z2217,(R Z6222 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z7133,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z481,(R Z4664 u106 106),Z481,Z481⟩,⟨Z1492,(R (R Z5309 u84 84) u112 112),Z1492,Z1492⟩,⟨(R u38 Z2356 38),Z6558,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3322,(R (R Z7247 u82 82) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4822 u72 72) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R Z5692 u106 106),Z1800,Z1800⟩,⟨Z2594,(R Z6746 u118 118),Z2594,Z2594⟩,⟨Z3601,Z7365,Z3601,Z3601⟩⟩,⟨⟨Z980,(R Z4966 u76 76),Z980,Z980⟩,⟨Z2015,Z5903,Z2015,Z2015⟩,⟨(R u88 Z2903 88),Z6851,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3842,(R Z7680 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4316,(R Z7848 u118 118),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1363,Z5186,Z1363,Z1363⟩,⟨Z2246,(R Z6286 u118 118),Z2246,Z2246⟩,⟨Z3199,Z7162,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),(R Z4710 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1522 u22 22),Z5510,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6616,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3417,(R Z7282 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R Z4856 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1829 40),(R Z5747 u112 112),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2654,(R Z6764 u85 85),Z2654,Z2654⟩,⟨Z3641,(R Z7448 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R Z1154 u24 24),(R Z5004 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5995,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u113 Z2953 113),(R Z7040 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3874,(R Z7700 u94 94),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4022 u72 72) u106 106),Z7740,(R u65 Z25 65)⟩,⟨Z1268,(R (R Z5043 u76 76) u112 112),Z1268,Z1268⟩,⟨Z2125,Z6146,Z2125,Z2125⟩,⟨(R (R Z3014 u106 106) u124 124),Z7095,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4498 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1399,(R Z5257 u84 84),Z1399,Z1399⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z6450 u94 94),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3251 127),(R Z7185 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4756 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1655 u94 94),(R Z5573 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6682 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,Z7320,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4894 u72 72) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1865 u104 104),(R Z5820 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2707 49),(R Z6816 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3733,(R Z7634 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4096 u76 76) u106 106),(R Z7768 u118 118),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1297,(R (R Z5071 u84 84) u124 124),Z1297,Z1297⟩,⟨Z2149,(R (R Z6191 u82 82) u94 94),Z2149,Z2149⟩,⟨Z3087,(R Z7118 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),Z4628,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,(R Z5289 u84 84),Z1421,Z1421⟩,⟨Z2343,(R (R Z6526 u94 94) u118 118),Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7232 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z683,(R (R Z4781 u72 72) u84 84),Z683,Z683⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5647 u112 112),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2544 49),(R Z6711 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3560,(R Z7345 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z960,(R (R Z4923 u76 76) u84 84),Z960,Z960⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5853 u112 112),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2847 127),(R Z6835 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3794,Z7655,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,Z7834,(R u65 Z127 65)⟩,⟨Z1324,Z5145,Z1324,Z1324⟩,⟨Z2224,(R Z6231 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3163 127),Z7137,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z485,Z4674,Z485,Z485⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5447 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2360,Z6566,Z2360,Z2360⟩,⟨Z3327,(R Z7252 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4834 u72 72) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1814,Z5706,Z1814,Z1814⟩,⟨(R u49 Z2610 49),(R Z6751 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,Z7388,Z3614,Z3614⟩⟩,⟨⟨Z990,(R (R Z4977 u76 76) u124 124),Z990,Z990⟩,⟨(R Z2024 u104 104),Z5939,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2917 49),Z6869,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3849,Z7684,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4410,(R Z7852 u118 118),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1370,(R (R Z5215 u84 84) u106 106),Z1370,Z1370⟩,⟨Z2250,(R Z6311 u85 85),Z2250,Z2250⟩,⟨Z3215,Z7166,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),(R Z4718 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5528 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3434,(R Z7286 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4861 u72 72) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1833,(R Z5752 u124 124),Z1833,Z1833⟩,⟨Z2667,Z6769,Z2667,Z2667⟩,⟨Z3647,Z7573,Z3647,Z3647⟩⟩,⟨⟨(R Z1181 u85 85),(R Z5011 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6007,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2961,(R Z7045 u82 82),Z2961,Z2961⟩,⟨Z3880,(R Z7718 u94 94),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3959 u112 112),(R Z7724 u94 94),(R u1 Z4 1)⟩,⟨Z1235,(R Z5018 u76 76),Z1235,Z1235⟩,⟨(R u40 Z2050 40),(R Z6022 u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2979,(R (R Z7051 u82 82) u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4450,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1382,(R (R Z5228 u84 84) u106 106),Z1382,Z1382⟩,⟨Z2255,(R Z6334 u85 85),Z2255,Z2255⟩,⟨(R (R Z3229 u94 94) u118 118),Z7171,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z580,Z4728,Z580,Z580⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5541,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6658,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3458,(R Z7291 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4876 u72 72) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1838,(R Z5775 u112 112),Z1838,Z1838⟩,⟨Z2672,(R Z6777 u118 118),Z2672,Z2672⟩,⟨Z3703,(R Z7587 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4034 u72 72) u112 112),Z7756,(R u65 Z30 65)⟩,⟨Z1286,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1286,Z1286⟩,⟨Z2138,Z6155,Z2138,Z2138⟩,⟨(R u63 Z3025 63),Z7106,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4524,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R Z5265 u84 84),Z1404,Z1404⟩,⟨Z2318,(R Z6486 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3256 127),(R (R Z7199 u82 82) u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4766 u72 72) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5587,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6691,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,(R Z7330 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4900 u72 72) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1870 u104 104),(R Z5834 u112 112),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u38 Z2756 38),Z6823,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3758,(R Z7640 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4116 u76 76) u124 124),Z7793,(R u65 Z70 65)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨Z2154,(R Z6203 u82 82),Z2154,Z2154⟩,⟨Z3096,(R Z7124 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),Z4640,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5299 u84 84) u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2349,Z6546,Z2349,Z2349⟩,⟨(R u127 Z3292 127),(R Z7237 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z704,(R (R Z4809 u72 72) u112 112),Z704,Z704⟩,⟨Z1787,(R Z5659 u112 112),Z1787,Z1787⟩,⟨(R u49 Z2549 49),(R Z6737 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7352 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1932 38),(R (R Z5864 u112 112) u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2859,Z6840,Z2859,Z2859⟩,⟨Z3811,(R Z7665 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z141,(R Z4210 u84 84),Z7841,Z141⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5172 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2237,Z6254,Z2237,Z2237⟩,⟨Z3177,Z7149,Z3177,Z3177⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4692,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1507,(R Z5491 u106 106),Z1507,Z1507⟩,⟨(R u38 Z2365 38),(R Z6594 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3359,(R Z7268 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z4844 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,(R Z5728 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R Z6756 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,Z7394,Z3619,Z3619⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z4989 u76 76) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5966,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u49 Z2932 49),Z6877,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3861,(R Z7689 u94 94),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3994 u72 72),(R (R Z7728 u94 94) u118 118),(R u1 Z18 1)⟩,⟨Z1257,(R (R Z5034 u76 76) u124 124),Z1257,Z1257⟩,⟨Z2104,Z6106,Z2104,Z2104⟩,⟨Z2988,Z7063,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z238 65),Z4460,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,(R Z5237 u84 84),Z1392,Z1392⟩,⟨Z2259,Z6410,Z2259,Z2259⟩,⟨(R u63 Z3239 63),(R Z7176 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z589,(R (R Z4738 u72 72) u76 76),Z589,Z589⟩,⟨(R Z1627 u24 24),(R Z5559 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),(R Z6667 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,(R Z7297 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),(R Z4882 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1852,(R Z5781 u124 124),Z1852,Z1852⟩,⟨(R Z2694 u124 124),(R Z6783 u85 85),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3718,Z7611,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4044 u72 72) u124 124),Z7760,Z35⟩,⟨Z1290,(R (R Z5056 u76 76) u124 124),Z1290,Z1290⟩,⟨Z2142,Z6165,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z7110,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4539 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R (R Z5273 u84 84) u112 112),Z1408,Z1408⟩,⟨Z2327,(R Z6495 u94 94),Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R Z7222 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4771 u72 72) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6698,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,Z7335,Z3521,Z3521⟩⟩,⟨⟨(R Z889 u22 22),(R Z4909 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1911,(R (R Z5841 u106 106) u124 124),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6827 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,Z7644,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,Z7808,(R u1 Z104 1)⟩,⟨Z1306,(R Z5134 u112 112),Z1306,Z1306⟩,⟨Z2191,(R Z6215 u82 82),Z2191,Z2191⟩,⟨(R u63 Z3128 63),Z7129,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z475,(R Z4654 u106 106),Z475,Z475⟩,⟨Z1455,(R (R Z5305 u84 84) u124 124),Z1455,Z1455⟩,⟨(R u38 Z2353 38),Z6552,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3317,(R (R Z7244 u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u70 Z712 70),(R Z4816 u72 72),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1797,Z5671,Z1797,Z1797⟩,⟨(R u113 Z2570 113),Z6743,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩,⟨⟨Z974,(R (R Z4962 u76 76) u112 112),Z974,Z974⟩,⟨(R u38 Z1941 38),(R Z5872 u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u40 Z2873 40),Z6845,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3829,Z7677,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z161,(R Z4242 u84 84),Z7845,Z161⟩,⟨Z1355,(R Z5177 u106 106),Z1355,Z1355⟩,⟨Z2242,Z6274,Z2242,Z2242⟩,⟨Z3195,Z7159,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4700,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,(R Z5506 u124 124),Z1516,Z1516⟩,⟨Z2384,Z6610,Z2384,Z2384⟩,⟨Z3397,(R Z7278 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R Z4851 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),(R Z5737 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2636 113),(R Z6761 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3635,(R Z7422 u85 85),Z3635,Z3635⟩⟩,⟨⟨Z1129,(R (R Z5000 u76 76) u124 124),Z1129,Z1129⟩,⟨(R u40 Z2038 40),Z5990,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2946 113),Z6882,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3866,(R Z7694 u94 94),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u72 72),(R (R Z7732 u94 94) u118 118),(R u65 Z22 65)⟩,⟨Z1264,(R (R Z5039 u76 76) u106 106),Z1264,Z1264⟩,⟨Z2109,Z6131,Z2109,Z2109⟩,⟨Z2998,Z7067,Z2998,Z2998⟩⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1396,(R (R Z5251 u84 84) u106 106),Z1396,Z1396⟩,⟨Z2263,(R Z6442 u118 118),Z2263,Z2263⟩,⟨(R u127 Z3248 127),(R Z7182 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),(R (R Z5568 u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2518 49),Z6675,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R Z7304 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R (R Z4890 u72 72) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1859,(R Z5785 u112 112),Z1859,Z1859⟩,⟨(R (R Z2699 u84 84) u124 124),Z6808,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3726,Z7631,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4070 u76 76),Z7765,(R u1 Z43 1)⟩,⟨Z1294,(R Z5063 u84 84),Z1294,Z1294⟩,⟨Z2146,(R (R Z6174 u82 82) u85 85),Z2146,Z2146⟩,⟨Z3074,Z7115,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z434 65),Z4570,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5285 u84 84) u106 106),Z1412,Z1412⟩,⟨Z2339,(R Z6515 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3266 63),(R Z7228 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z669,(R (R (R Z4777 u72 72) u84 84) u106 106),Z669,Z669⟩,⟨(R u38 Z1730 38),(R Z5628 u112 112),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2541,Z6706,Z2541,Z2541⟩,⟨Z3553,(R Z7341 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z935,(R (R Z4917 u76 76) u112 112),Z935,Z935⟩,⟨(R Z1919 u102 102),(R (R (R Z5848 u106 106) u112 112) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6831 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,Z7649,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4175 u112 112),Z7814,(R u65 Z117 65)⟩,⟨Z1311,Z5138,Z1311,Z1311⟩,⟨Z2218,(R Z6223 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3153 127),Z7134,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z482,(R (R Z4666 u106 106) u124 124),Z482,Z482⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5312 u84 84) u124 124),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u38 Z2357 38),Z6559,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3324,(R Z7248 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z727 15),(R Z4823 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z5694 u112 112),Z1808,Z1808⟩,⟨(R u49 Z2595 49),Z6747,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3602,Z7371,Z3602,Z3602⟩⟩,⟨⟨Z984,(R Z4968 u76 76),Z984,Z984⟩,⟨Z2016,(R Z5911 u94 94),Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u118 118),Z6853,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3843,Z7681,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4354 u112 112),(R Z7849 u118 118),(R (R Z189 u72 72) u76 76)⟩,⟨Z1364,(R Z5189 u112 112),Z1364,Z1364⟩,⟨Z2247,(R Z6287 u118 118),Z2247,Z2247⟩,⟨Z3200,Z7163,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4712 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1525 u22 22),(R Z5519 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6618,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3418,(R Z7283 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4857 u72 72) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1830 40),(R (R Z5748 u112 112) u124 124),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2664,Z6766,Z2664,Z2664⟩,⟨Z3642,(R Z7465 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5998,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u113 Z2955 113),(R Z7041 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3875,(R Z7709 u94 94),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4024 u72 72) u106 106),Z7742,(R u65 Z26 65)⟩,⟨Z1274,(R (R Z5045 u76 76) u124 124),Z1274,Z1274⟩,⟨(R Z2130 u106 106),Z6147,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7096 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4502,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R Z5258 u84 84),Z1400,Z1400⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6454,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3252 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4757 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1659,(R Z5577 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R Z6683 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,Z7322,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4895 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5824 u112 112),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2719 49),Z6817,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R Z7635 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4106 u76 76) u112 112),Z7772,(R u65 Z63 65)⟩,⟨Z1298,(R Z5072 u84 84),Z1298,Z1298⟩,⟨Z2150,(R Z6194 u82 82),Z2150,Z2150⟩,⟨Z3091,(R Z7119 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),Z4632,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5290 u84 84) u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2344,(R (R Z6527 u94 94) u118 118),Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R Z7233 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4782 u72 72) u84 84) u124 124),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R Z1762 u106 106),(R (R Z5648 u112 112) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3561,(R Z7348 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z961,(R (R Z4924 u76 76) u84 84),Z961,Z961⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5857 u112 112),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2849 127),(R Z6836 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3797,(R Z7658 u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u84 84),(R Z7835 u118 118),(R u65 Z128 65)⟩,⟨Z1330,(R Z5146 u124 124),Z1330,Z1330⟩,⟨Z2229,(R Z6234 u85 85),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z7143 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z491,(R Z4678 u112 112),Z491,Z491⟩,⟨Z1501,(R Z5457 u106 106),Z1501,Z1501⟩,⟨Z2361,Z6567,Z2361,Z2361⟩,⟨Z3328,(R Z7253 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z734 15),(R Z4835 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1815,(R Z5707 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2621 113),(R Z6752 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3615,Z7389,Z3615,Z3615⟩⟩,⟨⟨(R Z991 u24 24),(R Z4980 u76 76),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5947 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z6870,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3854,(R Z7685 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4412,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1371,(R (R Z5218 u84 84) u112 112),Z1371,Z1371⟩,⟨Z2251,(R Z6318 u85 85),Z2251,Z2251⟩,⟨(R (R Z3225 u94 94) u118 118),Z7167,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4720 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5531,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,(R Z7287 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z4863 u72 72),Z758,Z758⟩,⟨Z1834,(R Z5764 u112 112),Z1834,Z1834⟩,⟨Z2668,Z6771,Z2668,Z2668⟩,⟨Z3649,Z7575,Z3649,Z3649⟩⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5014 u76 76) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6011,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2965,(R Z7047 u82 82),Z2965,Z2965⟩,⟨Z3881,(R Z7719 u94 94),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3974 u72 72) u76 76),(R (R Z7725 u94 94) u118 118),(R u1 Z5 1)⟩,⟨Z1236,(R (R Z5019 u76 76) u124 124),Z1236,Z1236⟩,⟨(R u40 Z2055 40),(R Z6023 u118 118),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2981,(R Z7052 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4454 u112 112),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1388,(R (R Z5231 u84 84) u112 112),Z1388,Z1388⟩,⟨Z2256,(R (R Z6342 u85 85) u118 118),Z2256,Z2256⟩,⟨(R u63 Z3233 63),(R Z7172 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z581,(R Z4730 u124 124),Z581,Z581⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5546,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6659,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3460,(R (R Z7292 u82 82) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4879 u72 72) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1846,(R Z5777 u124 124),Z1846,Z1846⟩,⟨Z2673,Z6778,Z2673,Z2673⟩,⟨Z3704,Z7592,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u72 72) u112 112),(R Z7757 u118 118),(R u65 Z31 65)⟩,⟨Z1287,(R (R Z5053 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2139,Z6159,Z2139,Z2139⟩,⟨(R u63 Z3037 63),(R Z7107 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z349 u72 72),Z4530,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1405,(R (R Z5266 u84 84) u124 124),Z1405,Z1405⟩,⟨Z2319,(R Z6487 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R Z7215 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4767 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5591 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6694 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3512,Z7331,Z3512,Z3512⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4901 u72 72) u124 124),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1871,(R Z5835 u124 124),Z1871,Z1871⟩,⟨(R u38 Z2767 38),Z6824,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3759,(R (R Z7641 u94 94) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R Z4120 u76 76),Z7795,Z88⟩,⟨Z1303,Z5127,Z1303,Z1303⟩,⟨Z2155,(R Z6210 u82 82),Z2155,Z2155⟩,⟨Z3097,(R Z7125 u94 94),Z3097,Z3097⟩⟩,⟨⟨Z455,(R Z4644 u124 124),Z455,Z455⟩,⟨Z1447,(R Z5300 u84 84),Z1447,Z1447⟩,⟨(R u38 Z2350 38),Z6547,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3294 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4810 u72 72),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1788,Z5660,Z1788,Z1788⟩,⟨(R u49 Z2550 49),Z6738,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3577,Z7356,Z3577,Z3577⟩⟩,⟨⟨Z969,(R (R (R Z4933 u76 76) u84 84) u112 112),Z969,Z969⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5865 u112 112),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2860,Z6842,Z2860,Z2860⟩,⟨Z3813,Z7666,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z158,(R Z4230 u84 84),(R Z7842 u118 118),Z158⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5173 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2238,Z6255,Z2238,Z2238⟩,⟨Z3186,(R Z7150 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4694 u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1510,(R (R Z5492 u106 106) u124 124),Z1510,Z1510⟩,⟨(R u38 Z2366 38),(R Z6595 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3366,(R Z7269 u82 82),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4845 u72 72) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,(R Z5730 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2633 113),(R Z6758 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,(R Z7395 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R Z1045 u22 22),(R Z4990 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5970 u85 85),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2935,Z6878,Z2935,Z2935⟩,⟨Z3862,(R Z7691 u94 94),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u72 72),(R Z7729 u94 94),(R u65 Z19 65)⟩,⟨Z1259,(R Z5035 u76 76),Z1259,Z1259⟩,⟨Z2105,(R Z6110 u85 85),Z2105,Z2105⟩,⟨Z2989,Z7064,Z2989,Z2989⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R Z4462 u124 124),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1393,(R (R Z5243 u84 84) u112 112),Z1393,Z1393⟩,⟨Z2260,Z6411,Z2260,Z2260⟩,⟨(R u63 Z3242 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z590,(R (R Z4740 u72 72) u76 76),Z590,Z590⟩,⟨(R Z1628 u24 24),Z5563,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),Z6670,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,(R Z7299 u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1853,Z5782,Z1853,Z1853⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6789 u85 85),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3719,Z7622,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u72 72),(R Z7761 u118 118),(R u1 Z37 1)⟩,⟨Z1291,(R Z5059 u84 84),Z1291,Z1291⟩,⟨Z2143,Z6166,Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z7112,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4544,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R Z5274 u84 84),Z1409,Z1409⟩,⟨Z2329,(R Z6503 u94 94),Z2329,Z2329⟩,⟨(R u127 Z3263 127),(R Z7224 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4773 u72 72) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6699,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩,⟨⟨Z917,(R Z4910 u76 76),Z917,Z917⟩,⟨Z1912,(R (R Z5843 u106 106) u112 112),Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6828,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,Z7646,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z113,Z4146,Z7809,Z113⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨Z2212,(R Z6218 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3140 63),Z7131,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R (R Z4658 u106 106) u112 112),Z478,Z478⟩,⟨Z1469,(R (R Z5307 u84 84) u112 112),Z1469,Z1469⟩,⟨Z2354,Z6554,Z2354,Z2354⟩,⟨Z3318,(R (R Z7245 u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u70 Z715 70),(R Z4818 u72 72),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1798,(R Z5683 u112 112),Z1798,Z1798⟩,⟨(R u113 Z2575 113),Z6744,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3593,(R Z7360 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z978,(R Z4963 u76 76),Z978,Z978⟩,⟨Z1977,Z5883,Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R Z6846 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3830,Z7678,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4246 u84 84) u124 124),(R Z7846 u118 118),Z164⟩,⟨Z1356,(R Z5179 u112 112),Z1356,Z1356⟩,⟨Z2243,Z6278,Z2243,Z2243⟩,⟨Z3197,Z7160,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),Z4706,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6611,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3412,(R Z7279 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4852 u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1826,(R Z5739 u112 112),Z1826,Z1826⟩,⟨Z2645,(R (R Z6762 u82 82) u118 118),Z2645,Z2645⟩,⟨Z3637,(R Z7429 u85 85),Z3637,Z3637⟩⟩,⟨⟨Z1141,(R Z5001 u76 76),Z1141,Z1141⟩,⟨(R u40 Z2039 40),Z5991,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2947 113),(R Z6883 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3868,(R (R Z7695 u94 94) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u72 72),Z7736,(R u65 Z23 65)⟩,⟨Z1265,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1265,Z1265⟩,⟨Z2121,Z6138,Z2121,Z2121⟩,⟨Z3009,(R (R Z7071 u85 85) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),(R Z4486 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1397,(R (R Z5254 u84 84) u112 112),Z1397,Z1397⟩,⟨Z2264,(R Z6443 u118 118),Z2264,Z2264⟩,⟨(R u127 Z3249 127),(R Z7183 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4748 u72 72) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),(R Z5569 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2524 49),Z6678,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R (R Z7305 u85 85) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z811,(R Z4891 u72 72),Z811,Z811⟩,⟨Z1860,(R Z5786 u124 124),Z1860,Z1860⟩,⟨Z2700,Z6814,Z2700,Z2700⟩,⟨Z3729,(R Z7632 u118 118),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4074 u76 76),(R Z7766 u118 118),(R u1 Z44 1)⟩,⟨Z1295,(R (R Z5066 u84 84) u106 106),Z1295,Z1295⟩,⟨Z2147,(R Z6182 u82 82),Z2147,Z2147⟩,⟨Z3085,(R Z7116 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R Z4574 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R Z5286 u84 84),Z1413,Z1413⟩,⟨Z2340,(R Z6519 u94 94),Z2340,Z2340⟩,⟨(R u63 Z3267 63),(R Z7229 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,(R (R Z4778 u72 72) u84 84),Z671,Z671⟩,⟨Z1736,(R (R Z5634 u106 106) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2542 49),Z6707,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3557,Z7342,Z3557,Z3557⟩⟩,⟨⟨Z940,(R (R Z4919 u76 76) u124 124),Z940,Z940⟩,⟨(R Z1920 u102 102),(R (R Z5849 u106 106) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6833 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3774,(R Z7650 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4178,Z7816,(R u65 Z118 65)⟩,⟨Z1317,(R Z5141 u106 106),Z1317,Z1317⟩,⟨Z2219,(R (R Z6226 u82 82) u118 118),Z2219,Z2219⟩,⟨(R u127 Z3154 127),(R Z7135 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z483,(R (R Z4668 u106 106) u124 124),Z483,Z483⟩,⟨(R (R Z1495 u85 85) u94 94),Z5419,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2358,(R Z6562 u118 118),Z2358,Z2358⟩,⟨Z3325,(R Z7249 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4824 u72 72) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z5698 u112 112),Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R Z6748 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,(R Z7375 u118 118),Z3604,Z3604⟩⟩,⟨⟨Z985,(R (R Z4972 u76 76) u106 106),Z985,Z985⟩,⟨Z2019,Z5915,Z2019,Z2019⟩,⟨Z2912,Z6859,Z2912,Z2912⟩,⟨Z3847,Z7682,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4372,Z7850,(R (R Z190 u72 72) u84 84)⟩,⟨Z1366,Z5191,Z1366,Z1366⟩,⟨Z2248,Z6290,Z2248,Z2248⟩,⟨Z3201,Z7164,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4714 u112 112) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1526 u22 22),Z5521,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6619,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3420,(R Z7284 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),(R Z4858 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1831 40),(R Z5749 u112 112),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2665,Z6767,Z2665,Z2665⟩,⟨Z3644,(R Z7485 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z5008 u76 76) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5999,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u113 Z2956 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3876,(R (R Z7710 u94 94) u118 118),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4026 u72 72),Z7745,(R u65 Z27 65)⟩,⟨Z1282,(R (R Z5047 u76 76) u112 112),Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z6150,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),Z7097,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4504,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R Z5260 u84 84),Z1401,Z1401⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6455,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R u127 Z3253 127),(R Z7187 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4761 u72 72) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6684 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3505,Z7324,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4897 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1867 u104 104),(R Z5828 u112 112),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2738 113),(R Z6818 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3739,(R Z7637 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4108 u76 76) u112 112),Z7788,(R u65 Z65 65)⟩,⟨Z1299,Z5103,Z1299,Z1299⟩,⟨Z2151,(R Z6195 u82 82),Z2151,Z2151⟩,⟨Z3093,(R Z7120 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z447 65),(R Z4634 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R (R Z5294 u84 84) u106 106) u112 112),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2345,Z6534,Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R Z7234 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,(R Z4800 u72 72),Z694,Z694⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5650 u124 124),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2546 49),Z6732,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3563,(R Z7349 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4926 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z5858 u112 112) u124 124),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2850 127),(R (R Z6837 u94 94) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3799,Z7659,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4200 u84 84),Z7836,(R u65 Z129 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5147,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,(R Z4680 u112 112),Z502,Z502⟩,⟨Z1503,(R Z5469 u112 112),Z1503,Z1503⟩,⟨(R u38 Z2362 38),Z6571,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3345,(R Z7254 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4836 u72 72) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R Z5713 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3616,(R Z7390 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R Z992 u24 24),(R Z4981 u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2027 u104 104),Z5959,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z6873,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3858,Z7686,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4422,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1375,(R Z5222 u84 84),Z1375,Z1375⟩,⟨Z2252,(R Z6319 u85 85),Z2252,Z2252⟩,⟨(R Z3226 u94 94),(R Z7168 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4722 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6627,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3446,(R (R Z7288 u82 82) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4864 u72 72) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1835 40),(R (R Z5770 u106 106) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2669,Z6774,Z2669,Z2669⟩,⟨Z3651,Z7577,Z3651,Z3651⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z5015 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2047 40),Z6014,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2968,(R Z7048 u82 82),Z2968,Z2968⟩,⟨Z3883,(R Z7720 u94 94),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3982 u72 72) u84 84),(R Z7726 u94 94),(R u1 Z6 1)⟩,⟨Z1248,(R (R Z5032 u76 76) u112 112),Z1248,Z1248⟩,⟨Z2083,Z6027,Z2083,Z2083⟩,⟨Z2984,Z7058,Z2984,Z2984⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4456 u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1389,(R Z5234 u84 84),Z1389,Z1389⟩,⟨Z2257,(R Z6346 u85 85),Z2257,Z2257⟩,⟨(R u63 Z3234 63),(R (R Z7173 u82 82) u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z585,(R (R Z4733 u72 72) u76 76),Z585,Z585⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5547 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2477,Z6663,Z2477,Z2477⟩,⟨Z3463,(R Z7294 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z764 15),(R Z4880 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1847,(R Z5779 u112 112),Z1847,Z1847⟩,⟨Z2679,(R Z6780 u85 85),Z2679,Z2679⟩,⟨Z3706,Z7596,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4038 u72 72),Z7758,(R u65 Z32 65)⟩,⟨Z1288,(R (R Z5054 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2140,(R Z6162 u118 118),Z2140,Z2140⟩,⟨(R u127 Z3056 127),Z7108,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4534,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1406,(R Z5267 u84 84),Z1406,Z1406⟩,⟨Z2321,Z6490,Z2321,Z2321⟩,⟨(R u127 Z3259 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4769 u72 72) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6695 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3515,(R Z7332 u94 94),Z3515,Z3515⟩⟩,⟨⟨(R Z887 u22 22),(R Z4902 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u38 Z1873 38),Z5836,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2775 u22 22),Z6825,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3760,(R Z7642 u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4122 u84 84),(R Z7796 u118 118),(R u1 Z91 1)⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨Z2156,(R Z6211 u82 82),Z2156,Z2156⟩,⟨Z3124,(R (R Z7126 u94 94) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1452,(R (R Z5301 u84 84) u124 124),Z1452,Z1452⟩,⟨Z2351,Z6550,Z2351,Z2351⟩,⟨(R u127 Z3299 127),(R (R Z7242 u82 82) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4811 u72 72) u124 124),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1789,(R Z5661 u124 124),Z1789,Z1789⟩,⟨(R u49 Z2551 49),Z6740,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,Z7357,Z3579,Z3579⟩⟩,⟨⟨Z972,(R (R (R Z4935 u76 76) u84 84) u124 124),Z972,Z972⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z5869 u112 112) u124 124),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2870,Z6843,Z2870,Z2870⟩,⟨Z3814,Z7673,Z3814,Z3814⟩⟩⟩,⟨⟨⟨Z159,(R Z4234 u84 84),Z7843,Z159⟩,⟨Z1341,(R (R Z5174 u106 106) u112 112),Z1341,Z1341⟩,⟨Z2240,Z6262,Z2240,Z2240⟩,⟨Z3192,Z7151,Z3192,Z3192⟩⟩,⟨⟨(R Z510 u106 106),(R Z4696 u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1512,(R Z5499 u112 112),Z1512,Z1512⟩,⟨Z2367,Z6599,Z2367,Z2367⟩,⟨Z3392,(R (R Z7270 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R Z4848 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1823 40),(R (R Z5734 u106 106) u112 112),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2634 113),(R Z6759 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,Z7396,Z3632,Z3632⟩⟩,⟨⟨(R Z1046 u22 22),(R Z4991 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5982,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2940 113),Z6880,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3863,(R Z7692 u94 94),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u72 72),(R (R Z7730 u94 94) u118 118),(R u65 Z20 65)⟩,⟨Z1260,(R (R Z5036 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2107,Z6118,Z2107,Z2107⟩,⟨Z2990,Z7065,Z2990,Z2990⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4466,(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1394,(R (R Z5245 u84 84) u124 124),Z1394,Z1394⟩,⟨Z2261,Z6430,Z2261,Z2261⟩,⟨(R u63 Z3244 63),(R Z7178 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z591,(R (R (R Z4744 u72 72) u76 76) u106 106),Z591,Z591⟩,⟨Z1629,(R Z5566 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2514 49),Z6671,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3488,(R Z7301 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4886 u72 72) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,(R Z5783 u112 112),Z1854,Z1854⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6790 u85 85),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3724,Z7626,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4054 u76 76) u84 84),Z7762,(R u1 Z38 1)⟩,⟨Z1292,(R Z5061 u84 84),Z1292,Z1292⟩,⟨Z2144,Z6167,Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z7113,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4546 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1410,(R (R Z5275 u84 84) u124 124),Z1410,Z1410⟩,⟨Z2330,(R Z6511 u94 94),Z2330,Z2330⟩,⟨Z3264,(R Z7226 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4774 u72 72) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1723 38),(R Z5613 u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2538 113),(R Z6702 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,Z7339,Z3525,Z3525⟩⟩,⟨⟨Z922,(R (R Z4914 u76 76) u106 106),Z922,Z922⟩,⟨Z1917,(R Z5846 u106 106),Z1917,Z1917⟩,⟨(R u127 Z2834 127),(R Z6829 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3767,Z7647,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4162 u106 106),Z7812,(R u65 Z115 65)⟩,⟨Z1308,(R Z5136 u124 124),Z1308,Z1308⟩,⟨Z2214,(R Z6219 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3151 127),Z7132,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z480,(R (R Z4660 u106 106) u112 112),Z480,Z480⟩,⟨Z1470,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1470,Z1470⟩,⟨Z2355,Z6555,Z2355,Z2355⟩,⟨Z3320,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4819 u72 72) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1799,(R (R Z5689 u106 106) u112 112),Z1799,Z1799⟩,⟨(R (R Z2593 u82 82) u118 118),Z6745,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3596,Z7361,Z3596,Z3596⟩⟩,⟨⟨Z979,(R (R Z4964 u76 76) u124 124),Z979,Z979⟩,⟨(R u40 Z1978 40),(R Z5895 u85 85),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u88 Z2892 88),Z6847,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3841,Z7679,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z165,(R Z4250 u84 84),Z7847,Z165⟩,⟨Z1362,(R Z5183 u112 112),Z1362,Z1362⟩,⟨Z2245,Z6282,Z2245,Z2245⟩,⟨Z3198,(R Z7161 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),Z4708,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1521 u22 22),Z5509,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6615,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3413,(R Z7280 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4855 u72 72) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,(R Z5743 u112 112),Z1828,Z1828⟩,⟨Z2647,(R Z6763 u82 82),Z2647,Z2647⟩,⟨Z3639,(R (R Z7440 u85 85) u94 94),Z3639,Z3639⟩⟩,⟨⟨Z1142,(R Z5002 u76 76),Z1142,Z1142⟩,⟨(R u40 Z2040 40),Z5994,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2952 113),(R Z7037 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3873,(R Z7696 u94 94),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u72 72),(R Z7739 u118 118),(R u65 Z24 65)⟩,⟨Z1267,(R (R Z5041 u76 76) u106 106),Z1267,Z1267⟩,⟨Z2122,Z6139,Z2122,Z2122⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7081 u85 85),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z314 15),Z4490,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1398,(R (R Z5256 u84 84) u124 124),Z1398,Z1398⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6446,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7184 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),(R Z5571 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2525 113),Z6679,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R Z7306 u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4892 u72 72) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1864,(R (R Z5819 u106 106) u112 112),Z1864,Z1864⟩,⟨(R u49 Z2706 49),Z6815,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3732,(R Z7633 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4078 u76 76),Z7767,(R u1 Z45 1)⟩,⟨Z1296,(R (R Z5069 u84 84) u112 112),Z1296,Z1296⟩,⟨Z2148,(R Z6186 u82 82),Z2148,Z2148⟩,⟨Z3086,Z7117,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R Z4624 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z5288 u84 84) u112 112),Z1414,Z1414⟩,⟨Z2342,(R Z6523 u94 94),Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7230 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z677,(R (R (R Z4780 u72 72) u84 84) u112 112),Z677,Z677⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5643 u112 112),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2543 49),(R Z6710 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3559,(R Z7343 u94 94),Z3559,Z3559⟩⟩,⟨⟨Z941,(R Z4920 u76 76),Z941,Z941⟩,⟨(R Z1922 u102 102),(R (R Z5850 u106 106) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6834 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3793,Z7651,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4186,Z7833,(R u65 Z126 65)⟩,⟨Z1318,(R Z5144 u112 112),Z1318,Z1318⟩,⟨Z2223,(R (R Z6227 u82 82) u118 118),Z2223,Z2223⟩,⟨(R u127 Z3162 127),Z7136,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R Z4672 u106 106),Z484,Z484⟩,⟨(R Z1496 u94 94),(R Z5439 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u38 Z2359 38),(R Z6563 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3326,(R Z7251 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R Z4828 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,(R Z5704 u112 112),Z1812,Z1812⟩,⟨(R u49 Z2598 49),(R (R Z6749 u82 82) u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,Z7387,Z3613,Z3613⟩⟩,⟨⟨Z986,(R (R Z4975 u76 76) u112 112),Z986,Z986⟩,⟨Z2022,Z5935,Z2022,Z2022⟩,⟨(R u49 Z2914 49),(R Z6861 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3848,(R Z7683 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4374,(R Z7851 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨Z1369,(R Z5192 u124 124),Z1369,Z1369⟩,⟨Z2249,(R Z6310 u85 85),Z2249,Z2249⟩,⟨Z3209,(R Z7165 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4716 u112 112) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z5525 u106 106),Z1553,Z1553⟩,⟨Z2401,(R Z6622 u118 118),Z2401,Z2401⟩,⟨Z3432,(R (R Z7285 u82 82) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),(R Z4860 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1832,Z5751,Z1832,Z1832⟩,⟨Z2666,(R Z6768 u94 94),Z2666,Z2666⟩,⟨Z3645,(R Z7567 u94 94),Z3645,Z3645⟩⟩,⟨⟨(R u88 Z1165 88),(R (R Z5010 u76 76) u124 124),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6006,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u113 Z2958 113),(R Z7043 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3879,(R Z7711 u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4030 u72 72),Z7747,(R u65 Z28 65)⟩,⟨Z1283,(R Z5050 u76 76),Z1283,Z1283⟩,⟨(R Z2133 u106 106),Z6151,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,Z7102,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),(R Z4506 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1402,(R (R Z5261 u84 84) u106 106),Z1402,Z1402⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z6470,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,⟨(R u127 Z3254 127),(R (R Z7190 u82 82) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z643,(R Z4763 u72 72),Z643,Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5582 u112 112) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z6686,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3506,Z7328,Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4898 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1868,(R Z5832 u112 112),Z1868,Z1868⟩,⟨(R u113 Z2743 113),Z6819,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3741,(R Z7638 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4110 u76 76),Z7790,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1300,Z5104,Z1300,Z1300⟩,⟨Z2152,(R Z6198 u82 82),Z2152,Z2152⟩,⟨Z3094,(R Z7122 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R Z4636 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5296 u84 84) u106 106) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2347,Z6535,Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z7235 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4803 u72 72),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,(R Z7350 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4927 u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1929 38),(R Z5859 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2852 127),(R Z6838 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3800,Z7662,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4202 u84 84),Z7837,(R u65 Z130 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5156,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z7147,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4682,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1504,(R Z5484 u112 112),Z1504,Z1504⟩,⟨(R u38 Z2363 38),Z6583,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3352,(R (R Z7255 u82 82) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z737 15),(R Z4838 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1818,(R Z5715 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2623 113),(R Z6754 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3617,Z7391,Z3617,Z3617⟩⟩,⟨⟨(R Z996 u24 24),(R (R Z4987 u76 76) u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5962 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2927 49),Z6875,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3859,(R Z7687 u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4426,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1376,(R Z5223 u84 84),Z1376,Z1376⟩,⟨Z2253,(R Z6326 u85 85),Z2253,Z2253⟩,⟨(R (R Z3227 u94 94) u118 118),Z7169,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z569,(R Z4724 u124 124),Z569,Z569⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5538 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6654,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,(R Z7289 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z760 15),(R Z4865 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1836 40),(R Z5771 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2670,Z6775,Z2670,Z2670⟩,⟨Z3691,(R Z7583 u94 94),Z3691,Z3691⟩⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z5016 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 Z2048 40),Z6015,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2977,(R Z7049 u82 82),Z2977,Z2977⟩,⟨Z3885,(R (R Z7721 u94 94) u118 118),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25622 ok25622)
