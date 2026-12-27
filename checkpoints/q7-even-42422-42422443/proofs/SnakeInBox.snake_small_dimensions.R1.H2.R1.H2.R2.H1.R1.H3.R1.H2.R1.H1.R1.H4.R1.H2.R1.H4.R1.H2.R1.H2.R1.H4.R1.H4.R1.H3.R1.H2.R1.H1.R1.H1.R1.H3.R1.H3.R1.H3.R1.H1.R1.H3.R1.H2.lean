import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s21188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117005970372755534) (lf 90117) (lf 90117)) (node (lf 1071961176664227982) (lf 1008919579114192960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076883) (lf 101160975794184) (lf 51133264076883) (lf 51133264076883)) (node (lf 141304224719037) (lf 990906273405468708) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537246853) (lf 927847081589604368) (lf 10537246853) (lf 10537246853)) (node (lf 8120639529) (lf 122608163454984) (lf 8120639529) (lf 8120639529)) (node (lf 68725718491165) (lf 828739301008506892) (lf 68725718491165) (lf 68725718491165)) (node (lf 3473693) (lf 990889781536456754) (lf 3473693) (lf 3473693))) (node (node (lf 14698111123) (lf 783718699239850024) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 122607492595762) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 1098955282677825548) (lf 8121098345) (lf 8121098345)) (node (lf 3277139) (lf 9002902928456405270596) (lf 3277139) (lf 3277139))) (node (node (lf 1400995) (lf 8855301942174068244526) (lf 1400995) (lf 1400995)) (node (lf 59929625469003) (lf 134148204101727) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135043461982863588) (lf 81370840498196) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 131954482479120) (lf 115455969394770) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 1597587) (lf 136354475827320) (lf 1597587) (lf 1597587)) (node (lf 1089973376620322978) (lf 1117015865776078912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045637) (lf 990899676335603720) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105567) (lf 9002857875967457067046) (lf 2105567) (lf 2105567))) (node (node (lf 82209907356971112272592904) (lf 1117005965339246608) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103916399648923) (lf 134148203995144) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 7231952416195958210572) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 891813887195267128) (lf 3162411) (lf 3162411))) (node (node (lf 121508719730843) (lf 8855274917277769089064) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834057990151) (lf 107759119622212) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408036) (lf 7231925398996240449556) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539291) (lf 9002956971651933814852) (lf 3539291) (lf 3539291))) (node (node (lf 8486322021408760414342) (lf 9150548926545760272430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 765693303332175880) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 828755793682972708) (lf 16577781943) (lf 16577781943)) (lf 1135014319756378152))) (node (node (node (lf 107762072780933) (lf 864783491727163408) (lf 107762072780933) (lf 107762072780933)) (node (lf 7852236857) (lf 1117012562409111628) (lf 7852236857) (lf 7852236857)) (node (lf 1108007568553951382) (lf 114355115524104) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8657969217) (lf 6936804531906789441586) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312389) (lf 1135043453861691408) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 1004406080929234964) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 882782498684698636) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 7305793462074738245692) (lf 3391803) (lf 3391803))) (node (node (lf 270359) (lf 8855364989270316662824) (lf 270359) (lf 270359)) (node (lf 5973352517) (lf 122609103339594) (lf 5973352517) (lf 5973352517)) (node (lf 8855513644349823500462) (lf 846758099712180244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3252619) (lf 945864780378947654) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999369) (lf 123157516746806) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523155985) (lf 97859890610184) (lf 44535523155985) (lf 44535523155985)) (node (lf 140754200477940) (lf 936849882931986468) (lf 140754200477940) (lf 140754200477940)) (lf 123158390030390))) (node (node (node (lf 9597722763) (lf 1080959575597105168) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 136354475212884) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 666609713080860684) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 891810588660383794) (lf 3252619) (lf 3252619))) (node (node (lf 101165808402580) (lf 9297996768450533867548) (lf 101165808402580) (lf 101165808402580)) (node (lf 516143) (lf 111057050353700) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 9002920912068589207564) (lf 7852564549) (lf 7852564549)) (node (lf 3375433) (lf 936852083566051388) (lf 3375433) (lf 3375433))) (node (node (lf 1826967) (lf 7084369475098456277038) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 115455701016658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 891794097328144404) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 990902975944425546) (lf 3359103) (lf 3359103))) (node (node (lf 12617859212) (lf 1080966172667117626) (lf 12617859212) (lf 12617859212)) (node (lf 50033618231379) (lf 882798990016725000) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250203) (lf 107758045659172) (lf 16846250203) (lf 16846250203)) (lf 123158188548160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461201) (lf 981890277923520576) (lf 4362461201) (lf 4362461201)) (node (lf 51132995625029) (lf 891816085010481160) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975676) (lf 115455700910116) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3154239499) (lf 1080969471201902608) (lf 3154239499) (lf 3154239499)) (node (lf 136901614297257) (lf 108858027065352) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766813) (lf 936825693676011532) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408159) (lf 1098976173398753330) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 1008901985317273640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 122608163684412) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820840) (lf 846758097832935444) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490133) (lf 8117477227315245695044) (lf 3490133) (lf 3490133))) (node (node (lf 30239724216359) (lf 1080959575597350958) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162629) (lf 846753699786227720) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554908754148) (lf 990873289130475540) (lf 138554908754148) (lf 138554908754148)) (node (lf 878301993364799516) (lf 1098993765584830546) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 1409359877) (lf 783712100156669968) (lf 1409359877) (lf 1409359877)) (node (lf 4094107699) (lf 113255335444556) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632900) (lf 909835981346619400) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056415) (lf 891803992664358950) (lf 2056415) (lf 2056415))) (node (node (lf 10403094675) (lf 136347495596048) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 1004406080392364044) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890896033) (lf 828739304498331660) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522863) (lf 936849883469054008) (lf 3522863) (lf 3522863))) (node (node (lf 103914654638221) (lf 864783493069537320) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 1098986069003329604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314358860) (lf 7748434233061047418900) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3318163) (lf 1098986069003272260) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 1135030263077634094) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 882786895388639240) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440295513) (lf 882803388063301668) (lf 66528440295513) (lf 66528440295513)) (lf 878307492130979886))) (node (node (node (lf 11208351879) (lf 963862685005709328) (lf 11208351879) (lf 11208351879)) (node (lf 4093943829) (lf 1117024657037197388) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882133) (lf 115455700910088) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249050817) (lf 9002839868166017318962) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838921751) (lf 7084306414808068325404) (lf 5838921751) (lf 5838921751)) (node (lf 12953559227) (lf 936830092729516052) (lf 12953559227) (lf 12953559227)) (node (lf 1892515) (lf 9002893890470824935436) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8117450201319434911804) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 1116985074618368040) (lf 778263) (lf 778263)) (node (lf 5973254153) (lf 945870277333106768) (lf 5973254153) (lf 5973254153)) (node (lf 7584194641) (lf 7305793440084505690132) (lf 7584194641) (lf 7584194641)) (node (lf 3473785) (lf 1098987168514900038) (lf 3473785) (lf 3473785))) (node (node (lf 1507497) (lf 1116992771199762486) (lf 1507497) (lf 1507497)) (node (lf 7583965261) (lf 108856349065224) (lf 7583965261) (lf 7583965261)) (node (lf 140754200477880) (lf 1098979471933243428) (lf 140754200477880) (lf 140754200477880)) (lf 927848738104918074))) (node (node (node (lf 11476787339) (lf 100060658843664) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 1008926177660452950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 7231790286609372577804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 909824988243640370) (lf 3350935) (lf 3350935))) (node (node (lf 12349341846) (lf 8855301932278463594524) (lf 12349341846) (lf 12349341846)) (node (lf 1564847) (lf 14965997604) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 936825695555420172) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 1098981670956761148) (lf 3293515) (lf 3293515))) (node (node (lf 4362346513) (lf 8855256906177794457646) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 120952655151192) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880275) (lf 909808495569223700) (lf 16577880275) (lf 16577880275)) (node (lf 107212852920336) (lf 945870276863344720) (lf 107212852920336) (lf 107212852920336))) (node (node (lf 12617859212) (lf 9150666026733141884986) (lf 12617859212) (lf 12617859212)) (node (lf 102158438020456222141603906) (lf 1098971775351734280) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329366109) (lf 1098986069003108388) (lf 68727329366109) (lf 68727329366109)) (lf 1135014321366990912)))) (node (node (node (node (lf 1335429) (lf 981902379597906006) (lf 1335429) (lf 1335429)) (node (lf 7583834153) (lf 1135012667535818816) (lf 7583834153) (lf 7583834153)) (node (lf 46734814781461) (lf 990895278289027080) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056891) (lf 120953259130916) (lf 1056891) (lf 1056891))) (node (node (lf 11745222791) (lf 119852807847952) (lf 11745222791) (lf 11745222791)) (node (lf 16711688377) (lf 115455096930312) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520860) (lf 1098955282677268492) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195173) (lf 7305793459875714990136) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280084) (lf 7084369471799921393704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681115943859833552900) (lf 1004413780731969604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742763) (lf 936830091722522644) (lf 7315742763) (lf 7315742763)) (node (lf 3424599) (lf 936856480538820676) (lf 3424599) (lf 3424599))) (node (node (lf 96218610196615) (lf 1008919577906233390) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162573) (lf 936825693675814920) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986667575) (lf 1098959680724369428) (lf 7986667575) (lf 7986667575)) (node (lf 107212853379100) (lf 7248609368) (lf 107212853379100) (lf 107212853379100)))) (node (node (node (lf 2483134469) (lf 927827290380009488) (lf 2483134469) (lf 2483134469)) (node (lf 4094058533) (lf 119852807913548) (lf 4094058533) (lf 4094058533)) (node (lf 48934106587159) (lf 990900775847247880) (lf 48934106587159) (lf 48934106587159)) (node (lf 1958111) (lf 828755795830571050) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 1117010363385823248) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 76972190007308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564843680) (lf 7748479264659274694668) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375413) (lf 945857082723811384) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 9150449844055423057960) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047012421) (lf 108864469794886) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 9002812830075578630164) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 107759388131396) (lf 3342691) (lf 3342691))) (node (node (lf 57727112241161) (lf 7600923349557583544374) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 945837291111350280) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926621024345) (lf 945853783786012708) (lf 70926621024345) (lf 70926621024345)) (lf 1080959579020197934))) (node (node (node (lf 13356032135) (lf 1134999473395925008) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966112292) (lf 1008923978100293710) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1794139) (lf 7248478216) (lf 1794139) (lf 1794139)) (node (lf 17248952545) (lf 846774593728774194) (lf 17248952545) (lf 17248952545))) (node (node (lf 1761431) (lf 8855193845887406506012) (lf 1761431) (lf 1761431)) (node (lf 12953559197) (lf 122605479329812) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 891789699013197836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 7453376421863937851452) (lf 3506497) (lf 3506497))) (node (node (lf 1319055) (lf 8855419032465845207080) (lf 1319055) (lf 1319055)) (node (lf 7047094281) (lf 114356189388880) (lf 7047094281) (lf 7047094281)) (node (lf 17181843694) (lf 882786896731209748) (lf 17181843694) (lf 17181843694)) (node (lf 3219847) (lf 8117504252211544850506) (lf 3219847) (lf 3219847))) (node (node (lf 12550791339) (lf 864793388674187322) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353743) (lf 5905874952) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389615707) (lf 103359999082532) (lf 8389615707) (lf 8389615707)) (lf 1080971125435793466))) (node (node (node (lf 13624500363) (lf 1080963973643681808) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 76972189384712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 666609716570521612) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293453) (lf 936846586276347954) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 1134992876326453276) (lf 6107144219) (lf 6107144219)) (node (lf 106115557171361) (lf 134148203995172) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 990868890010189836) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 103361341620284) (lf 3359055) (lf 3359055))) (node (node (lf 1581217) (lf 837765193303277614) (lf 1581217) (lf 1581217)) (node (lf 8634058124478159274122) (lf 134148203995224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 8117504222524730900500) (lf 16309182643) (lf 16309182643)) (node (lf 107214866432016) (lf 990906274210873424) (lf 107214866432016) (lf 107214866432016))) (node (node (lf 91277957943849737030778894) (lf 981890277923455040) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361377491) (lf 936846584397053960) (lf 133605361377491) (lf 133605361377491)) (node (lf 114852675792889672658288700) (lf 108858631045156) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 119859854393420)))) (node (node (node (node (lf 1597575) (lf 1135024766928781398) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 9150548936441364922432) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 891820483057057800) (lf 51133264076821) (lf 51133264076821)) (node (lf 115457138689183988937637950) (lf 134148204068900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140957193) (lf 138546787221520) (lf 1140957193) (lf 1140957193)) (node (lf 94902964506261946789871642) (lf 12818645000) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 8117369110137863028748) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 882806687940509752) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 9150404808059149271080) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 107758515585092) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250187) (lf 1098959680723779604) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 9002947964452679057476) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 1080959575597416494) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625468941) (lf 76973061799944) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130743) (lf 891803990382395428) (lf 16712130743) (lf 16712130743)) (node (lf 878304193193394216) (lf 1098999263142936668) (lf 878304193193394216) (lf 878304193193394216)))) (node (node (node (lf 4630814725) (lf 1134992876326060048) (lf 4630814725) (lf 4630814725)) (node (lf 7852154917) (lf 123159664312396) (lf 7852154917) (lf 7852154917)) (node (lf 135804116164807) (lf 111056580591624) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067569) (lf 891806191687614506) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 136354475212816) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 1098955282677751820) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 7305793435686459179020) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 101162318233656) (lf 3424567) (lf 3424567))) (node (node (lf 8117288054694580748428) (lf 1080956277062467624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436399625) (lf 1004418179181199434) (lf 5436399625) (lf 5436399625)) (node (lf 16175194287) (lf 7748461254658811691028) (lf 16175194287) (lf 16175194287)) (node (lf 3260781) (lf 936857580050448454) (lf 3260781) (lf 3260781))) (node (node (lf 57727112224777) (lf 8855301946572114755638) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 81371108376584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445145505848) (lf 97863783039012) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1135002774548742190))) (node (node (node (lf 1138699) (lf 95662612267024) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 1080983764853276756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 1098999263142838280) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 7674728338052042227762) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 1008901984511967260) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 122605479460884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 909804096448970764) (lf 7047258149) (lf 7047258149)) (node (lf 3227973) (lf 909830485801779260) (lf 3227973) (lf 3227973))) (node (node (lf 1269903) (lf 1135030262674980904) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1098992666073096272) (lf 1663051) (lf 1663051)) (node (lf 17181843664) (lf 9002893894868871446548) (lf 17181843664) (lf 17181843664)) (node (lf 3441021) (lf 9002956974950468698186) (lf 3441021) (lf 3441021))) (node (node (lf 15772115115) (lf 8855301948771138011194) (lf 15772115115) (lf 15772115115)) (node (lf 131956429430990) (lf 134148203511816) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980599019) (lf 1098981670956531748) (lf 16980599019) (lf 16980599019)) (lf 927848738507571264))) (node (node (node (lf 9887580933094851559428) (lf 102259682131984) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120639543) (lf 6375637000) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 9002677717688710758412) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 9002956961756329164850) (lf 3293461) (lf 3293461))) (node (node (lf 10537361547) (lf 1135030261869674524) (lf 10537361547) (lf 10537361547)) (node (lf 9445602264933595545760) (lf 882798991828877354) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720617126) (lf 990868890815528972) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539279) (lf 891820484265033796) (lf 3539279) (lf 3539279))) (node (node (lf 319523) (lf 7600923345159537033262) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 1099000919389798492) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121131093) (lf 945837291514511380) (lf 8121131093) (lf 8121131093)) (node (lf 117660831105040) (lf 1098992666073170000) (lf 117660831105040) (lf 117660831105040))) (node (node (lf 131403384938639) (lf 1135012667535753280) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380672499858) (lf 97863514603528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139105067245789) (lf 990902974870536228) (lf 139105067245789) (lf 139105067245789)) (lf 138551552344140))))) (node (node (node (node (node (lf 155653) (lf 1135020368882270286) (lf 155653) (lf 155653)) (node (lf 4362461225) (lf 9150512907644345892928) (lf 4362461225) (lf 4362461225)) (node (lf 48933972369477) (lf 101162049536008) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304224522429) (lf 114356189265956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85771370446980) (lf 105558753935376) (lf 85771370446980) (lf 85771370446980)) (node (lf 106115288719529) (lf 107764957872136) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492372788973043788) (lf 846753699786424332) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3490077) (lf 990889781804892210) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 7600842277067709333544) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 122607492726834) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1098955282677858316) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293523) (lf 7674755369545411149892) (lf 3293523) (lf 3293523))) (node (node (lf 1466531) (lf 9150449847353957941294) (lf 1466531) (lf 1466531)) (node (lf 51132458688525) (lf 666609712007053320) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135043461982863588) (lf 81371108933652) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 138551552344080) (lf 1098993765584666706) (lf 138551552344080) (lf 138551552344080)))) (node (node (node (lf 7158066364012550996100) (lf 138553499082876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1089971177395601554) (lf 1135030264285593664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995510293) (lf 107759119400968) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105535) (lf 7305793449980110340134) (lf 2105535) (lf 2105535))) (node (node (lf 5570207763) (lf 1135020364117164048) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 666609717040283660) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 7453313345080875483148) (lf 1827031) (lf 1827031)) (node (lf 3195179) (lf 891813888269008952) (lf 3195179) (lf 3195179))) (node (node (lf 88521223348365) (lf 9150422822457658785832) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 122608700686404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144652) (lf 7305712375291212873748) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178845) (lf 990899676335767620) (lf 3178845) (lf 3178845))) (node (node (lf 8486322024707295297670) (lf 9298122879135705120814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 801722100888010760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 891806189405683748) (lf 16577650871) (lf 16577650871)) (lf 819750800632234030))) (node (node (node (lf 1105927) (lf 92364077334544) (lf 1105927) (lf 1105927)) (node (lf 3825508373) (lf 131956428636236) (lf 3825508373) (lf 3825508373)) (node (lf 1108007568553853078) (lf 114356189265928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050873) (lf 828760193877082162) (lf 17249050873) (lf 17249050873))) (node (node (lf 85771907383428) (lf 6420223628153316507676) (lf 85771907383428) (lf 85771907383428)) (node (lf 8389140541) (lf 882786897200971796) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 8117450174931155845132) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 7453367414664683094076) (lf 3440955) (lf 3440955))) (node (node (lf 270351) (lf 9150512894450206359592) (lf 270351) (lf 270351)) (node (lf 7047094341) (lf 122609103372362) (lf 7047094341) (lf 7047094341)) (node (lf 1974385) (lf 846758100785922068) (lf 1974385) (lf 1974385)) (node (lf 3375481) (lf 990900775847395398) (lf 3375481) (lf 3375481))) (node (node (lf 12349415590) (lf 1080963973643862070) (lf 12349415590) (lf 12349415590)) (node (lf 7583965263) (lf 101158828146696) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410315284664) (lf 101160975794212) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1116999922186387510))) (node (node (node (lf 10403029131) (lf 1116988373152940048) (lf 10403029131) (lf 10403029131)) (node (lf 101717107859607) (lf 138553498501204) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 6272559594774731063308) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 891810589734125618) (lf 3285391) (lf 3285391))) (node (node (lf 10738647188) (lf 864776895462899740) (lf 10738647188) (lf 10738647188)) (node (lf 1581247) (lf 114355585286180) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 936825694213242892) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 936852083834486844) (lf 3457353) (lf 3457353))) (node (node (lf 8191210140627507527822) (lf 819750794793762862) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233316286277107722) (lf 122609640210514) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 9002902902068126203924) (lf 16846332147) (lf 16846332147)) (node (lf 3383707) (lf 111057923014730) (lf 3383707) (lf 3383707))) (node (node (lf 1540266) (lf 1135009369000869946) (lf 1540266) (lf 1540266)) (node (lf 63228026216531) (lf 891806189405683720) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846119099) (lf 990899676335603748) (lf 16846119099) (lf 16846119099)) (lf 123158390112320)))) (node (node (node (node (lf 1106053) (lf 131954482479188) (lf 1106053) (lf 1106053)) (node (lf 7583834159) (lf 123158187900992) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045651) (lf 909830483788398600) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153060609606779068) (lf 120952453791780) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5301985295) (lf 1116998268757737488) (lf 5301985295) (lf 5301985295)) (node (lf 16711622839) (lf 111057050353672) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 990868890009763852) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490079) (lf 1098976173398786098) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 8855220874082240544808) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 122608163815484) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 882786895388770324) (lf 7449976939) (lf 7449976939)) (node (lf 3539285) (lf 909834883848290372) (lf 3539285) (lf 3539285))) (node (node (lf 88859811084653856798556166) (lf 1116988373153185838) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 882782497342062600) (lf 44535388872717) (lf 44535388872717)) (node (lf 138555110105316) (lf 9003001981259928535060) (lf 138555110105316) (lf 138555110105316)) (node (lf 878307490923020316) (lf 120953259130968) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 2483101701) (lf 837755296490422288) (lf 2483101701) (lf 2483101701)) (node (lf 3825623077) (lf 123159127375948) (lf 3825623077) (lf 3825623077)) (node (lf 102762974726248130400518164) (lf 936857579513495560) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023663) (lf 936839988938145830) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 138546787287056) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 882782499154460684) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714698912) (lf 9002839847275296391180) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211569) (lf 936849884542795832) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682637) (lf 7896071247040891846696) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 1004413780866187334) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 801722103438393364) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 990899677141106756) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 9150666020136072118318) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 891794094777597960) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528306077785) (lf 891810587452260388) (lf 66528306077785) (lf 66528306077785)) (lf 95668451049518))) (node (node (node (lf 13355835527) (lf 123156576927760) (lf 13355835527) (lf 13355835527)) (node (lf 7852236837) (lf 1135039055815114828) (lf 7852236837) (lf 7852236837)) (node (lf 8120901719) (lf 1098993765584617480) (lf 8120901719) (lf 8120901719)) (node (lf 17249018097) (lf 7674692309255023198258) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237139) (lf 756690504405811228) (lf 1237139) (lf 1237139)) (node (lf 106115557187741) (lf 945837291984273428) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 7453376395475658784780) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 882808888037507132) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 1134999473396285480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7046995977) (lf 114355585351760) (lf 7046995977) (lf 7046995977)) (node (lf 8657969257) (lf 7453367392674450538516) (lf 8657969257) (lf 8657969257)) (node (lf 3506553) (lf 990900776652734534) (lf 3506553) (lf 3506553))) (node (node (lf 1400875) (lf 9150548930943806783542) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 111055640756232) (lf 5436448785) (lf 5436448785)) (node (lf 140754200461496) (lf 882808885621522468) (lf 140754200461496) (lf 140754200461496)) (lf 107214866645050))) (node (node (node (lf 13624270987) (lf 927841584031383568) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 1117015867252473942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 7305577262904345001996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 9002920932959310135346) (lf 3293449) (lf 3293449))) (node (node (lf 12349341844) (lf 9298023790048298139676) (lf 12349341844) (lf 12349341844)) (node (lf 1581121) (lf 120952655151140) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 9002947933666353479692) (lf 7047274567) (lf 7047274567)) (node (lf 3342667) (lf 990895279094595644) (lf 3342667) (lf 3342667))) (node (node (lf 1319069) (lf 9150404811357684154414) (lf 1319069) (lf 1319069)) (node (lf 981897982089117834) (lf 122610311200856) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577880243) (lf 909808495837659156) (lf 16577880243) (lf 16577880243)) (node (lf 95668450738192) (lf 990906273405534288) (lf 95668450738192) (lf 95668450738192))) (node (node (lf 1540236) (lf 927847081589702720) (lf 1540236) (lf 1540236)) (node (lf 102158438002440724053245970) (lf 882803388063301640) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329366077) (lf 909835981346619428) (lf 68727329366077) (lf 68727329366077)) (lf 5637767203)))) (node (node (node (node (lf 1597573) (lf 123159665205334) (lf 1597573) (lf 1597573)) (node (lf 7583637521) (lf 8043744292016778559552) (lf 7583637521) (lf 7583637521)) (node (lf 64327135158293) (lf 103361072824328) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056887) (lf 120953527566372) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 15033008144) (lf 13892706439) (lf 13892706439)) (node (lf 16711622825) (lf 6376062984) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 9002758782482003574796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3227941) (lf 7453367412465659838520) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280076) (lf 819747496258879528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15302435010) (lf 936856481008582724) (lf 15302435010) (lf 15302435010)) (node (lf 7181262891) (lf 81369766330388) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 8117504248913009967172) (lf 3490135) (lf 3490135))) (node (node (lf 127005338443943) (lf 9150512897748741242926) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625468997) (lf 76971719622664) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130803) (lf 765703198936973348) (lf 16712130803) (lf 16712130803)) (node (lf 963877533110681628) (lf 134148204068952) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 4630618117) (lf 963856087935844368) (lf 4630618117) (lf 4630618117)) (node (lf 4094058517) (lf 15033073740) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038939215151174) (lf 108858631045128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1958079) (lf 7305793452179133595690) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 1135024762163740688) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 122604942458892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 846753702739410956) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 9002956965054864048184) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730837) (lf 9298023796645367906344) (lf 121508719730837) (lf 121508719730837)) (node (lf 4765294601) (lf 1098987168514957382) (lf 4765294601) (lf 4765294601)) (node (lf 16175194347) (lf 6936804515414115024916) (lf 16175194347) (lf 16175194347)) (node (lf 3211625) (lf 1098986069003403332) (lf 3211625) (lf 3211625))) (node (node (lf 3825541157) (lf 864791189650931766) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 81369766199304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500640313) (lf 97862440861732) (lf 66527500640313) (lf 66527500640313)) (lf 1080971124630487086))) (node (node (node (lf 1140924423) (lf 819750793317302288) (lf 1140924423) (lf 1140924423)) (node (lf 11363716799950966112276) (lf 123159664312404) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 134148203937800) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248952513) (lf 9002857882564526833714) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159251) (lf 9150341751067296202780) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 990873288258060308) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 891789699281633292) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 891816087292264508) (lf 3522881) (lf 3522881))) (node (node (lf 1564833) (lf 9150566937645734903848) (lf 1564833) (lf 1564833)) (node (lf 7047159817) (lf 122609505992784) (lf 7047159817) (lf 7047159817)) (node (lf 16175186128) (lf 8117450179329202356244) (lf 16175186128) (lf 16175186128)) (node (lf 3375485) (lf 936859780415881290) (lf 3375485) (lf 3375485))) (node (node (lf 11745452171) (lf 7896071256936496496698) (lf 11745452171) (lf 11745452171)) (node (lf 131956429430990) (lf 120952453365768) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389615675) (lf 990895278289027108) (lf 8389615675) (lf 8389615675)) (lf 1116999922454822970))) (node (node (node (lf 7453250302387237781643) (lf 1116992771199516688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 122604941836296) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 8117234002149041668108) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326221) (lf 9002947954557074407474) (lf 3326221) (lf 3326221))) (node (node (lf 3959644179) (lf 123155771981852) (lf 3959644179) (lf 3959644179)) (node (lf 141300197728441) (lf 1004413778718703654) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 76972793987084) (lf 16577781959) (lf 16577781959)) (node (lf 3440975) (lf 1098981670956924988) (lf 3440975) (lf 3440975))) (node (node (lf 1843361) (lf 1008908582789791790) (lf 1843361) (lf 1843361)) (node (lf 44535388921925) (lf 134155384815704) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056519836713138) (lf 936830093333495828) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 105564055535632) (lf 990906274479308880) (lf 105564055535632) (lf 105564055535632))) (node (node (lf 96218744414351) (lf 123158187835456) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 945853783786012680) (lf 120410953375891) (lf 120410953375891)) (node (lf 114852675792889672121417788) (lf 108858899480612) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 15033983052)))) (node (node (node (node (lf 1204363) (lf 123159933640794) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 9298122889031309770816) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610181) (lf 909834881834975240) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105595) (lf 134148204101668) (lf 2105595) (lf 2105595))) (node (node (lf 44531361882121) (lf 963883575726948368) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 6980100104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 801717706465624076) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 882806689014251576) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186389) (lf 7084387486198430908456) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 990899676537126980) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 747678907909849108) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 945863679793578052) (lf 3391835) (lf 3391835))) (node (node (lf 6715398561535624495238) (lf 1116988373153251374) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344237589254090412032012) (lf 1098955282677071880) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880279) (lf 936839987327189028) (lf 16577880279) (lf 16577880279)) (node (lf 878307491728326696) (lf 1098999263142969436) (lf 878307491728326696) (lf 878307491728326696)))) (node (node (node (lf 10000375941) (lf 783718697226534928) (lf 10000375941) (lf 10000375941)) (node (lf 7852154901) (lf 1117010363385823308) (lf 7852154901) (lf 7852154901)) (node (lf 135804116066455) (lf 111057654333448) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067521) (lf 9002947950159027896362) (lf 8658067521) (lf 8658067521))) (node (node (lf 5704491029) (lf 138553498501136) (lf 5704491029) (lf 5704491029)) (node (lf 4094124061) (lf 81370236092436) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 7453367388276404027404) (lf 1925349) (lf 1925349)) (node (lf 3506487) (lf 1098979471933505592) (lf 3506487) (lf 3506487))) (node (node (lf 8117414157133615939732) (lf 1116985074618302504) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047159879) (lf 111057050468426) (lf 7047159879) (lf 7047159879)) (node (lf 16040943791) (lf 9002839851673342902292) (lf 16040943791) (lf 16040943791)) (node (lf 3342701) (lf 936857581124190278) (lf 3342701) (lf 3342701))) (node (node (lf 3825541129) (lf 9150449851752004452406) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 1098959680723648520) (lf 1712209) (lf 1712209)) (node (lf 113643749955257345633878072) (lf 1098976173398310948) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 878304194132918326))) (node (node (node (lf 2885787659) (lf 95663149137936) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 1117012562409111636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 7248609288) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 882803389405626418) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 8855220867485170778140) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1099000914557960212) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 8117477196528920117260) (lf 7852630117) (lf 7852630117)) (node (lf 3260741) (lf 909830486070214716) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 9150666016837537234984) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 115455096979538) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 7453376399873705295892) (lf 7852679251) (lf 7852679251)) (node (lf 3473789) (lf 111057654448202) (lf 3473789) (lf 3473789))) (node (node (lf 102816082649227) (lf 9298023806540972556346) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430990) (lf 882796790993436680) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980599003) (lf 891820483057057828) (lf 16980599003) (lf 16980599003)) (lf 107215269298240))) (node (node (node (lf 9887797105876965343236) (lf 1080966172666970128) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023607) (lf 14965571592) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556749) (lf 747674506507878412) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326229) (lf 990889780731117618) (lf 3326229) (lf 3326229))) (node (node (lf 12550643867) (lf 6715398561528040243240) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 936842187357421610) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 990868891083964428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162451) (lf 8117459212916736180292) (lf 3162451) (lf 3162451))) (node (node (lf 352291) (lf 864786791604420654) (lf 352291) (lf 352291)) (node (lf 51132458688581) (lf 7248609375) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389566549) (lf 8117513229723985657876) (lf 8389566549) (lf 8389566549)) (node (lf 15033720848) (lf 1098992666073202768) (lf 15033720848) (lf 15033720848))) (node (node (lf 855780147877691534) (lf 927847081992372288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089988771729391762) (lf 97863783038984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139105067245757) (lf 111057654333476) (lf 139105067245757) (lf 139105067245757)) (lf 113262784577614))))) (node (node (node (node (node (lf 90119) (lf 117660831105108) (lf 90119) (lf 90119)) (node (lf 3154452497) (lf 9298086860234290741312) (lf 3154452497) (lf 3154452497)) (node (lf 64327403610195) (lf 1098979471933243400) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664395965) (lf 114356457701412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3154255887) (lf 963875879145439248) (lf 3154255887) (lf 3154255887)) (node (lf 12953526455) (lf 107758515421192) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 882782497342259212) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522845) (lf 9003001997752602951730) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 783718699776720936) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 882808887433527356) (lf 1614019) (lf 1614019)) (node (lf 7584161833) (lf 801722100888141844) (lf 7584161833) (lf 7584161833)) (node (lf 3342675) (lf 7748542345840383574084) (lf 3342675) (lf 3342675))) (node (node (lf 10773348921001831055364) (lf 9298023799943902789678) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551710733) (lf 76968229961736) (lf 59928551710733) (lf 59928551710733)) (node (lf 138555110105330) (lf 1098959680724205588) (lf 138555110105330) (lf 138555110105330)) (node (lf 878294296783290396) (lf 9003002015344788996178) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 1089541) (lf 1135043458626453624) (lf 1089541) (lf 1089541)) (node (lf 1089973376418857106) (lf 9150666030031676768320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045589) (lf 107759387836424) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056439) (lf 882796792335859750) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 117653516222480) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 76972189581324) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 7674674273965792755724) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 909828285704781880) (lf 3309867) (lf 3309867))) (node (node (lf 103914654638229) (lf 9297996775047603634216) (lf 103914654638229) (lf 103914654638229)) (node (lf 963883583311200390) (lf 107759388057668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408012) (lf 7453286327881157722132) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3244381) (lf 107759119564868) (lf 3244381) (lf 3244381))) (node (node (lf 1384489) (lf 1080987067549089838) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 828743699054886920) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150697582724241866934) (lf 828760191729549348) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837765199141748782))) (node (node (node (lf 2617319431) (lf 927833887449874448) (lf 2617319431) (lf 2617319431)) (node (lf 7852204069) (lf 136354475212876) (lf 7852204069) (lf 7852204069)) (node (lf 9076798001593970114710) (lf 114356457701384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050865) (lf 828760194950823986) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237015) (lf 6715371533333206204444) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 909808494965243924) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 882782499758440460) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 7748515319844572790844) (lf 3506491) (lf 3506491))) (node (node (lf 221207) (lf 123156577288232) (lf 221207) (lf 221207)) (node (lf 5436383241) (lf 1098989367538212938) (lf 5436383241) (lf 5436383241)) (node (lf 62129856946281) (lf 846758101054357524) (lf 62129856946281) (lf 62129856946281)) (node (lf 3424633) (lf 108858631192646) (lf 3424633) (lf 3424633))) (node (node (lf 1384614) (lf 1135007169977614390) (lf 1384614) (lf 1384614)) (node (lf 5436465169) (lf 103358119837704) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315284664) (lf 101162049536036) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1135014320695902262))) (node (node (node (lf 11476770955) (lf 1135002771930857488) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 1117024657037197396) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 6567707499954620760076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 101165808402580) (lf 7896071240443822080028) (lf 101165808402580) (lf 101165808402580)) (node (lf 1564859) (lf 115455096930340) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 8117504218126684389388) (lf 16443547845) (lf 16443547845)) (node (lf 3162443) (lf 9002956967253887303740) (lf 3162443) (lf 3162443))) (node (node (lf 2214830097) (lf 7896026214343152943150) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 122609640243282) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 909808494495481876) (lf 16443662547) (lf 16443662547)) (node (lf 3473791) (lf 1098989367538286666) (lf 3473791) (lf 3473791))) (node (node (lf 1392780) (lf 1080966172667183162) (lf 1392780) (lf 1392780)) (node (lf 50033618214931) (lf 93464394285064) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298289549712696230074) (lf 107759119400996) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1080969474624847936)))) (node (node (node (node (lf 1138821) (lf 136352529055828) (lf 1138821) (lf 1138821)) (node (lf 7583686673) (lf 1080969471202066496) (lf 7583686673) (lf 7583686673)) (node (lf 51132995624981) (lf 936852081955274760) (lf 51132995624981) (lf 51132995624981)) (node (lf 1139548161054572732) (lf 6980042788) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11745222795) (lf 1135012667535654928) (lf 11745222795) (lf 11745222795)) (node (lf 12953526441) (lf 122609103093768) (lf 12953526441) (lf 12953526441)) (node (lf 138553499295962) (lf 76972793561100) (lf 138553499295962) (lf 138553499295962)) (node (lf 3522847) (lf 846777890921480248) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569877) (lf 9150368779262130241576) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 891820491177246788) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 891794094777729044) (lf 8255283307) (lf 8255283307)) (node (lf 3359063) (lf 909834884116725828) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120682653817520134) (lf 1135002771931103278) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625501773) (lf 891789696731021320) (lf 59929625501773) (lf 59929625501773)) (node (lf 8121147479) (lf 81371109064724) (lf 8121147479) (lf 8121147479)) (node (lf 107212853313564) (lf 120953527566424) (lf 107212853313564) (lf 107212853313564)))) (node (node (node (lf 4630585349) (lf 864776894657298448) (lf 4630585349) (lf 4630585349)) (node (lf 3825623061) (lf 1080977167783411788) (lf 3825623061) (lf 3825623061)) (node (lf 1761367) (lf 945864778902454280) (lf 1761367) (lf 1761367)) (node (lf 2023647) (lf 1098969576329019430) (lf 2023647) (lf 2023647))) (node (node (lf 14161191059) (lf 123159664312336) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1004410478438940684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 7231970430594467725324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244337) (lf 936849884811231288) (lf 3244337) (lf 3244337))) (node (node (lf 121508719763613) (lf 1008911880922071080) (lf 121508719763613) (lf 121508719763613)) (node (lf 5436399685) (lf 945864779774967878) (lf 5436399685) (lf 5436399685)) (node (lf 7584211023) (lf 801722104512135188) (lf 7584211023) (lf 7584211023)) (node (lf 3162467) (lf 990899677409542212) (lf 3162467) (lf 3162467))) (node (node (lf 2751782921) (lf 9298239972726016966702) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967751) (lf 909808493555515400) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077753) (lf 909824986230177828) (lf 66528306077753) (lf 66528306077753)) (lf 107214061338670))) (node (node (node (lf 11208417415) (lf 1080956277062172688) (lf 11208417415) (lf 11208417415)) (node (lf 7852236821) (lf 1135043453861691468) (lf 7852236821) (lf 7852236821)) (node (lf 8120901717) (lf 120952453791752) (lf 8120901717) (lf 8120901717)) (node (lf 17249018081) (lf 846774592386596914) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237127) (lf 756690504942682140) (lf 1237127) (lf 1237127)) (node (lf 12685107357) (lf 1004418175557320724) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 7748524300655548481548) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 882808888305942588) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 1008923975550156840) (lf 1319067) (lf 1319067)) (node (lf 7047159889) (lf 990906273606893648) (lf 7047159889) (lf 7047159889)) (node (lf 7584161873) (lf 7674728321559367811092) (lf 7584161873) (lf 7584161873)) (node (lf 3539321) (lf 1098987168515031110) (lf 3539321) (lf 3539321))) (node (node (lf 10994736874783047434250) (lf 9150666024534118629430) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843418129) (lf 114354578292744) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056315) (lf 891816085010481188) (lf 2056315) (lf 2056315)) (lf 963877535123947578))) (node (node (node (lf 11476885643) (lf 963870381587218448) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 1117024664016584816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 7453151215494289850380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 8117504239017405317170) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 123155771916316) (lf 1269787) (lf 1269787)) (node (lf 4362575929) (lf 14966128676) (lf 4362575929) (lf 4362575929)) (node (lf 7047274535) (lf 945832894810177548) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 990895279363031100) (lf 3375437) (lf 3375437))) (node (node (lf 12953329821) (lf 9297978763947629002798) (lf 12953329821) (lf 12953329821)) (node (lf 1053955576127045770) (lf 6980100184) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846315731) (lf 9002920916466635718676) (lf 16846315731) (lf 16846315731)) (node (lf 107214061027344) (lf 114356189331536) (lf 107214061027344) (lf 107214061027344))) (node (node (lf 1433647) (lf 105558754033728) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 891810587452260360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68726792364093) (lf 936857579513495588) (lf 68726792364093) (lf 68726792364093)) (lf 13086916684)))) (node (node (node (node (lf 1138823) (lf 1080981571400237142) (lf 1138823) (lf 1138823)) (node (lf 7583834129) (lf 1008923977160769600) (lf 7583834129) (lf 7583834129)) (node (lf 51133264076869) (lf 103361341259784) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007735) (lf 1098999263142838308) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 131948912148496) (lf 13892968591) (lf 13892968591)) (node (lf 1116998273120780456) (lf 120952655151112) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138553297944732) (lf 6789203536828359393292) (lf 138553297944732) (lf 138553297944732)) (node (lf 3309861) (lf 7674728341350577111096) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663780156267462668) (lf 1008906383363850280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13222035588) (lf 945863680263340100) (lf 13222035588) (lf 13222035588)) (node (lf 16040943819) (lf 81370840072212) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 936856481612562500) (lf 3539287) (lf 3539287))) (node (node (lf 100616656707719) (lf 9298086850338686091310) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458639373) (lf 990868890009567240) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 846767993437601828) (lf 16712130791) (lf 16712130791)) (node (lf 123158389817372) (lf 134148204101720) (lf 123158389817372) (lf 123158389817372)))) (node (node (node (lf 2483200005) (lf 123155771523088) (lf 2483200005) (lf 2483200005)) (node (lf 7852236851) (lf 136347495596108) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151126) (lf 108858899480584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445859000902036996286) (lf 882798991359115306) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 1080983764853276688) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 122604942589964) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 846753703007846412) (lf 876647) (lf 876647)) (node (lf 3359031) (lf 990893079266000952) (lf 3359031) (lf 3359031))) (node (node (lf 121508719730829) (lf 963862685006004264) (lf 121508719730829) (lf 121508719730829)) (node (lf 5973352519) (lf 936859779543466058) (lf 5973352519) (lf 5973352519)) (node (lf 16175194343) (lf 7231952420594004721684) (lf 16175194343) (lf 16175194343)) (node (lf 3178861) (lf 1098986069003436100) (lf 3178861) (lf 3178861))) (node (node (lf 2751766537) (lf 7896071254737473241142) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125297806) (lf 990873288056143880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445950943288) (lf 990889780730806308) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1116988376039227438))) (node (node (node (lf 2751602697) (lf 837765192095219728) (lf 2751602697) (lf 2751602697)) (node (lf 11363716799950965997588) (lf 1080981565829988436) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 104576584825608357357961242) (lf 120953259130888) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 7305793456577180106802) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429642899) (lf 9297915703657241051164) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 1004423673115541524) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 7674755338759085572108) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 7748542341442337062972) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 1080987067146436648) (lf 1826977) (lf 1826977)) (node (lf 12101532535098593296452) (lf 114356457824336) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 140753663541456) (lf 882786897804951572) (lf 140753663541456) (lf 140753663541456)) (node (lf 3391869) (lf 9002947967751213940810) (lf 3391869) (lf 3391869))) (node (node (lf 15772016811) (lf 8043645209526441345082) (lf 15772016811) (lf 15772016811)) (node (lf 15034097870) (lf 6979616776) (lf 15034097870) (lf 15034097870)) (node (lf 8255135803) (lf 103361072824356) (lf 8255135803) (lf 8255135803)) (lf 1135014320964337722))) (node (node (node (lf 1155085) (lf 1135007169977434128) (lf 1155085) (lf 1155085)) (node (lf 4362543159) (lf 81370235961352) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 666609717644263436) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375377) (lf 945853784188928050) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 1080949679992766492) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 105014501244966) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 76973062422540) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 7453376426261984362564) (lf 3457359) (lf 3457359))) (node (node (lf 15101075617) (lf 8855274920576303972398) (lf 15101075617) (lf 15101075617)) (node (lf 51132727140427) (lf 122610311299164) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727597867093) (lf 936830093601931284) (lf 68727597867093) (lf 68727597867093)) (node (lf 107215269134352) (lf 9003002014245277368400) (lf 107215269134352) (lf 107215269134352))) (node (node (lf 131403384971431) (lf 1080969471202000960) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 97862440861704) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852565098911132447113276) (lf 1098987168514752548) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 131954482479180)))) (node (node (node (node (lf 1335435) (lf 1135026965952036954) (lf 1335435) (lf 1335435)) (node (lf 92487031319406406267060242) (lf 1008926176184057920) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48933972254741) (lf 936856480001851400) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105591) (lf 7231925408891845099558) (lf 2105591) (lf 2105591))) (node (node (lf 2214731789) (lf 981897974504865808) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550600218) (lf 14966128648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 801717706734059532) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 882806689282687032) (lf 3227943) (lf 3227943))) (node (node (lf 121506572230805) (lf 837761894768394280) (lf 121506572230805) (lf 121506572230805)) (node (lf 5839118407) (lf 1004423676336767044) (lf 5839118407) (lf 5839118407)) (node (lf 15772246187) (lf 765693306419363860) (lf 15772246187) (lf 15772246187)) (node (lf 3473755) (lf 8117513256112264724548) (lf 3473755) (lf 3473755))) (node (node (lf 8486322024707362447522) (lf 1008923975952810030) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114897932) (lf 81366276538376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880247) (lf 91266444738596) (lf 16577880247) (lf 16577880247)) (lf 107213658619944))) (node (node (node (lf 13221601413) (lf 819747494782369808) (lf 13221601413) (lf 13221601413)) (node (lf 4094107685) (lf 123159932780620) (lf 4094107685) (lf 4094107685)) (node (lf 1108007568553951430) (lf 111057922768904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034801) (lf 93465468403754) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046450943836164) (lf 1117024657037197328) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107771) (lf 765693306889125908) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 7674728317161321299980) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 1098979471933636664) (lf 3522871) (lf 3522871))) (node (node (lf 8117414157133615939724) (lf 1134999473396219944) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5973270537) (lf 122609103208522) (lf 5973270537) (lf 5973270537)) (node (lf 16040911023) (lf 7231970434992514236436) (lf 16040911023) (lf 16040911023)) (node (lf 3285391) (lf 936857581392625734) (lf 3285391) (lf 3285391))) (node (node (lf 7046897705) (lf 9298023804341949300790) (lf 7046897705) (lf 7046897705)) (node (lf 5436465229) (lf 91262015537160) (lf 5436465229) (lf 5436465229)) (node (lf 136905775554745) (lf 846777889042399268) (lf 136905775554745) (lf 136905775554745)) (lf 878307492667850806))) (node (node (node (lf 5033271307) (lf 963865983540641808) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 1135026961187029076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 134148204068872) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 882803390479368242) (lf 3195139) (lf 3195139))) (node (node (lf 12416376981) (lf 7084387479601361141788) (lf 12416376981) (lf 12416376981)) (node (lf 516155) (lf 93464864047140) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 909804097522712588) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 936852082492309564) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 9298239969427482083368) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 122609640079442) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 891794095985967124) (lf 7852679219) (lf 7852679219)) (node (lf 3506557) (lf 111057922883658) (lf 3506557) (lf 3506557))) (node (node (lf 8633913991695749628042) (lf 102260219150394) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107962577) (lf 91266444738568) (lf 16107962577) (lf 16107962577)) (node (lf 16980598971) (lf 909834881834975268) (lf 16980598971) (lf 16980598971)) (lf 963877535526600768))) (node (node (node (lf 9887797112474035109892) (lf 1135009369000722448) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4362543145) (lf 105014500835336) (lf 4362543145) (lf 4362543145)) (node (lf 51132995575837) (lf 765688905285795852) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375389) (lf 97863514914866) (lf 3375389) (lf 3375389))) (node (node (lf 14698127515) (lf 6862972514117985091624) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 122606955855914) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584161895) (lf 9003001976861882023948) (lf 7584161895) (lf 7584161895)) (node (lf 3195219) (lf 891820485338775620) (lf 3195219) (lf 3195219))) (node (node (lf 417827) (lf 7896071250339426730030) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 14966161512) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104933028083) (lf 9002956945263654748180) (lf 139104933028083) (lf 139104933028083)) (node (lf 15033982992) (lf 990907372917162066) (lf 15033982992) (lf 15033982992))) (node (node (lf 1071961176664260774) (lf 7896134310629814681664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970752647314) (lf 1098976173398310920) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139105067049149) (lf 111057922768932) (lf 139105067049149) (lf 139105067049149)) (lf 963883583041880142))))) (node (node (node (node (node (lf 155659) (lf 119859854393428) (lf 155659) (lf 155659)) (node (lf 7583686697) (lf 963875879145603136) (lf 7583686697) (lf 7583686697)) (node (lf 48933972369429) (lf 882808885621522440) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153060609606975708) (lf 1098992666072973348) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5301739535) (lf 123158187737104) (lf 5301739535) (lf 5301739535)) (node (lf 12416639145) (lf 108864469516296) (lf 12416639145) (lf 12416639145)) (node (lf 123709890977949) (lf 909804095509135372) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359007) (lf 97863783481394) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 7895990182247599030312) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 936852082962071612) (lf 1630403) (lf 1630403)) (node (lf 8121032745) (lf 828743699055018004) (lf 8121032745) (lf 8121032745)) (node (lf 3424597) (lf 909834882774548548) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 123156979875886) (lf 1368103) (lf 1368103)) (node (lf 51132727140421) (lf 801717702841434120) (lf 51132727140421) (lf 51132727140421)) (node (lf 136355885498596) (lf 990873288862040084) (lf 136355885498596) (lf 136355885498596)) (node (lf 783715955829489692) (lf 1098993765584797778) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 872488965) (lf 756690501989793808) (lf 872488965) (lf 872488965)) (node (lf 8929061901273685835922) (lf 9298239982621621616704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 1098986069003108360) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056431) (lf 882796793409601574) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 131948912214032) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 122604942032908) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474257) (lf 828739303156154380) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326251) (lf 909828287046959160) (lf 3326251) (lf 3326251))) (node (node (lf 121506840682645) (lf 864783492532666408) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 122608700719172) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788191944845590604) (lf 7674647256766074994708) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277149) (lf 107759388000324) (lf 3277149) (lf 3277149))) (node (node (lf 2751782949) (lf 1117015864568119342) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300615) (lf 846758097832804360) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039929) (lf 846774590507466788) (lf 2039929) (lf 2039929)) (lf 864786796906020910))) (node (node (node (lf 4764803079) (lf 92364614205456) (lf 4764803079) (lf 4764803079)) (node (lf 7852204053) (lf 138553498501196) (lf 7852204053) (lf 7852204053)) (node (lf 5973401685) (lf 115454627168264) (lf 5973401685) (lf 5973401685)) (node (lf 17249050849) (lf 828760195219259442) (lf 17249050849) (lf 17249050849))) (node (node (lf 3691175943) (lf 6862945485923151052828) (lf 3691175943) (lf 3691175943)) (node (lf 8389107741) (lf 1004413777510744084) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 882782500026875916) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 882808886963765308) (lf 3522875) (lf 3522875))) (node (node (lf 188431) (lf 1080956277062533160) (lf 188431) (lf 188431)) (node (lf 7047159877) (lf 1099000918181838922) (lf 7047159877) (lf 7047159877)) (node (lf 7584194665) (lf 9002857866071852417044) (lf 7584194665) (lf 7584194665)) (node (lf 3449251) (lf 108858899628102) (lf 3449251) (lf 3449251))) (node (node (lf 12349415590) (lf 1080963973643927606) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434513) (lf 107756703219720) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905708437688) (lf 101162317971492) (lf 136905708437688) (lf 136905708437688)) (lf 878307492936286266))) (node (node (node (lf 13624254603) (lf 864791188308672528) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 1135039055815114836) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 6936642381429482881036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 909824987169898546) (lf 3318163) (lf 3318163))) (node (node (lf 12349259924) (lf 1008911880116764700) (lf 12349259924) (lf 12349259924)) (node (lf 1564855) (lf 6376063012) (lf 1564855) (lf 1564855)) (node (lf 16376438980) (lf 936825695286984716) (lf 16376438980) (lf 16376438980)) (node (lf 3244363) (lf 103361073053756) (lf 3244363) (lf 3244363))) (node (node (lf 4362346525) (lf 1008906383766503470) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439435) (lf 1099000918718709842) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 8117477200926966628372) (lf 16443662515) (lf 16443662515)) (node (lf 3539327) (lf 1098989367538319434) (lf 3539327) (lf 3539327))) (node (node (lf 12617859212) (lf 1135030263882940474) (lf 12617859212) (lf 12617859212)) (node (lf 63228026183699) (lf 93465468026888) (lf 63228026183699) (lf 63228026183699)) (node (lf 2072701) (lf 107759387836452) (lf 2072701) (lf 2072701)) (lf 1080971125838446656)))) (node (node (node (node (lf 1204357) (lf 138551552344148) (lf 1204357) (lf 1204357)) (node (lf 4362412049) (lf 1116998268757901376) (lf 4362412049) (lf 4362412049)) (node (lf 64327135158341) (lf 103359999082504) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609204125884) (lf 134148203937828) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 13892706443) (lf 113254932774928) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184553) (lf 114355585286152) (lf 136902151184553) (lf 136902151184553)) (node (lf 123160135155868) (lf 76973061996556) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178789) (lf 9002857885863061717048) (lf 3178789) (lf 3178789))) (node (node (lf 85837127537679366701088780) (lf 9297942731852075089960) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5704884293) (lf 909834883244310596) (lf 5704884293) (lf 5704884293)) (node (lf 7315742795) (lf 909808493555646484) (lf 7315742795) (lf 7315742795)) (node (lf 3408215) (lf 9002920942854914785348) (lf 3408215) (lf 3408215))) (node (node (lf 100617059377319) (lf 7896134300734210031662) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132727140365) (lf 909804095508938760) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121147447) (lf 1098959680724336660) (lf 8121147447) (lf 8121147447)) (node (lf 927848736091652124) (lf 1098999263142838360) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 1409392645) (lf 85767007469584) (lf 1409392645) (lf 1409392645)) (node (lf 7852204083) (lf 117653516222540) (lf 7852204083) (lf 7852204083)) (node (lf 48934106587207) (lf 108857557303304) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023615) (lf 7231925411090868355114) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 1080981565829988368) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 891789696731439116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005126304) (lf 7305757406889440149516) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162419) (lf 9002947957855609290808) (lf 3162419) (lf 3162419))) (node (node (lf 103914386137229) (lf 8855301938875533361192) (lf 103914386137229) (lf 103914386137229)) (node (lf 5973270597) (lf 1004423676470984774) (lf 5973270597) (lf 5973270597)) (node (lf 7449927759) (lf 801722104780570644) (lf 7449927759) (lf 7449927759)) (node (lf 3309923) (lf 9003002007648207601732) (lf 3309923) (lf 3309923))) (node (node (lf 7046766631) (lf 864791189114060854) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 936830091722391560) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305946681) (lf 936846584397053988) (lf 66528305946681) (lf 66528305946681)) (lf 123156980588590))) (node (node (node (lf 13355901063) (lf 1116985074618007568) (lf 13355901063) (lf 13355901063)) (node (lf 7852040213) (lf 123159127425102) (lf 7852040213) (lf 7852040213)) (node (lf 1549304248486510676) (lf 6980042760) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17249018049) (lf 846774593460338738) (lf 17249018049) (lf 17249018049))) (node (node (lf 1499287) (lf 1008898685977034780) (lf 1499287) (lf 1499287)) (node (lf 16980091067) (lf 81370236518420) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 891789697939456012) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 9002893916859104002108) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 8855401018067335692328) (lf 1319063) (lf 1319063)) (node (lf 5973352457) (lf 1004423677142073424) (lf 5973352457) (lf 5973352457)) (node (lf 140753663541456) (lf 7748515297854340235284) (lf 140753663541456) (lf 140753663541456)) (node (lf 3187075) (lf 936859779073704010) (lf 3187075) (lf 3187075))) (node (node (lf 10994736881380117200906) (lf 864793388137316410) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7583965201) (lf 115454224138248) (lf 7583965201) (lf 7583965201)) (node (lf 8389615723) (lf 936852081955274788) (lf 8389615723) (lf 8389615723)) (lf 981891933633462330))) (node (node (node (lf 13624369291) (lf 123157516566544) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 1135039062526099568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 7674512144379207122956) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 936846586007912498) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 1080949679992700956) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 14966161444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 9002956940865608237068) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 9003002003250161090620) (lf 3457357) (lf 3457357))) (node (node (lf 15100813469) (lf 7084387489496965791790) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173196812426) (lf 7248535640) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846315699) (lf 936830092259754004) (lf 16846315699) (lf 16846315699)) (node (lf 107214597963792) (lf 1098992666073038928) (lf 107214597963792) (lf 107214597963792))) (node (node (lf 3154468903) (lf 963875879145537600) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222074355730) (lf 909824986230177800) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672658419772) (lf 108857557303332) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 117660831105100)))) (node (node (node (node (lf 1204359) (lf 1117010368419266646) (lf 1204359) (lf 1204359)) (node (lf 1369155863667130408) (lf 8855401031261475225664) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 64327672078421) (lf 1098981670956531720) (lf 64327672078421) (lf 64327672078421)) (node (lf 1007727) (lf 7248609316) (lf 1007727) (lf 1007727))) (node (node (lf 927837190347636870) (lf 136347495530512) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1531963) (lf 122610311200776) (lf 1531963) (lf 1531963)) (node (lf 138553499295900) (lf 7674647252368028483596) (lf 138553499295900) (lf 138553499295900)) (node (lf 3326245) (lf 7748515317645549535288) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736230924) (lf 8855256902879259574312) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357547602052) (lf 1004418178778546244) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943787) (lf 81371108507668) (lf 16040943787) (lf 16040943787)) (node (lf 3211609) (lf 936856481880997956) (lf 3211609) (lf 3211609))) (node (node (lf 100617059360903) (lf 123156979941422) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 76972793364488) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130775) (lf 882796790993436708) (lf 16712130775) (lf 16712130775)) (node (lf 783718705078321192) (lf 120953527664732) (lf 783718705078321192) (lf 783718705078321192)))) (node (node (node (lf 4630683653) (lf 1080949679992307728) (lf 4630683653) (lf 4630683653)) (node (lf 3422855189) (lf 138546787287116) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038939215052822) (lf 1098987168514752520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067577) (lf 882798992432857130) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161436819) (lf 131956428636176) (lf 14161436819) (lf 14161436819)) (node (lf 4362575931) (lf 122604942622732) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 9002857861673805905932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 101162049798200) (lf 3408183) (lf 3408183))) (node (node (lf 6936696433977169445004) (lf 123156577222696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047094343) (lf 1004417079669555274) (lf 7047094343) (lf 7047094343)) (node (lf 16175194319) (lf 7674674278363839266836) (lf 16175194319) (lf 16175194319)) (node (lf 3244397) (lf 909835983628353606) (lf 3244397) (lf 3244397))) (node (node (lf 7046766629) (lf 1008911881861595190) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125265038) (lf 81370839941128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955258445950812216) (lf 97863514603556) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116999921649516590))) (node (node (node (lf 9740061023700435124228) (lf 864786790262095888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 123159932780628) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 120953527566344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9482761497348356702400) (lf 7453367409167124955186) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12282159239) (lf 7084333436405832597532) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 81370840555540) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 7748542315054057996300) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 8117477222917199183932) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 1117015864165466152) (lf 1269911) (lf 1269911)) (node (lf 12101532535098593296392) (lf 122609506025552) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 140753663541456) (lf 882786898073387028) (lf 140753663541456) (lf 140753663541456)) (node (lf 3416479) (lf 945866979670638666) (lf 3416479) (lf 3416479))) (node (node (lf 12550758539) (lf 1008911882130030650) (lf 12550758539) (lf 12550758539)) (node (lf 16107839694) (lf 7248052232) (lf 16107839694) (lf 16107839694)) (node (lf 16980599027) (lf 103361341259812) (lf 16980599027) (lf 16980599027)) (lf 107215269232704))) (node (node (node (lf 42333143965709) (lf 864793387331960848) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 122605478772744) (lf 3825655849) (lf 3825655849)) (node (lf 51133398229021) (lf 666609717912698892) (lf 51133398229021) (lf 51133398229021)) (node (lf 3457297) (lf 945853785262669874) (lf 3457297) (lf 3457297))) (node (node (lf 10537361555) (lf 1008926173768138780) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 105014501376038) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 1098955282677694476) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 7674737355146901635140) (lf 3490127) (lf 3490127))) (node (node (lf 303139) (lf 864786791067549742) (lf 303139) (lf 303139)) (node (lf 59928820162635) (lf 122610311331932) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389599349) (lf 9002947938064399990804) (lf 8389599349) (lf 8389599349)) (node (lf 13086916624) (lf 114356457898064) (lf 13086916624) (lf 13086916624))) (node (node (lf 131403384971407) (lf 1116998268757835840) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 990889780730806280) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792886373586534460) (lf 945866977925742628) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 136352529055820)))) (node (node (node (node (lf 1597579) (lf 131956429054064) (lf 1597579) (lf 1597579)) (node (lf 837769598262853778) (lf 1080987068757049408) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610133) (lf 107758045659144) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105583) (lf 828753596807315494) (lf 2105583) (lf 2105583))) (node (node (lf 2214731785) (lf 123159127375888) (lf 2214731785) (lf 2214731785)) (node (lf 103916399648939) (lf 7248535560) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 9002812825677532119052) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 9002893914660080746552) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 1008908582387138600) (lf 121506572230797) (lf 121506572230797)) (node (lf 5839052807) (lf 107764958167108) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930637) (lf 6936777493816350752788) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490139) (lf 945863681135755332) (lf 3490139) (lf 3490139))) (node (node (lf 8486285992611741450374) (lf 8855401021365870575662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 747678904554258440) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 91266713174052) (lf 16577781975) (lf 16577781975)) (lf 123156577935400))) (node (node (node (lf 13221666949) (lf 837761893560287248) (lf 13221666949) (lf 13221666949)) (node (lf 4094107669) (lf 1080983764853276748) (lf 4094107669) (lf 4094107669)) (node (lf 999917328870719638) (lf 1098989367538040840) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034753) (lf 1098971775352274986) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537312403) (lf 1135039055815114768) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 801722103908155412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 7748515293456293724172) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 1098979471933669432) (lf 3359035) (lf 3359035))) (node (node (lf 270363) (lf 1008919577503580200) (lf 270363) (lf 270363)) (node (lf 7047012361) (lf 1004423676739420234) (lf 7047012361) (lf 7047012361)) (node (lf 16040714415) (lf 7674692292762348781588) (lf 16040714415) (lf 16040714415)) (node (lf 3482023) (lf 945864779305205830) (lf 3482023) (lf 3482023))) (node (node (lf 7046766601) (lf 100061195894838) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434573) (lf 93461307228168) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956283577) (lf 891813885987192868) (lf 141303956283577) (lf 141303956283577)) (lf 107214598144054))) (node (node (node (lf 5033517067) (lf 123156979630096) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 131956428636244) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 134148204101640) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 12416458901) (lf 8855274910680699322396) (lf 12416458901) (lf 12416458901)) (node (lf 516151) (lf 107758515421220) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 909804097791148044) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 8117504244514963456060) (lf 3342661) (lf 3342661))) (node (node (lf 1564823) (lf 9298275998224501112872) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 1004423677276291154) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7718199347) (lf 891794097059708948) (lf 7718199347) (lf 7718199347)) (node (lf 3539325) (lf 1098989367538155594) (lf 3539325) (lf 3539325))) (node (node (lf 12684976269) (lf 123157785182266) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 1098969576328445960) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 936856480001851428) (lf 16846315739) (lf 16846315739)) (lf 981891934036115520))) (node (node (node (lf 10537246859) (lf 105558217064464) (lf 10537246859) (lf 10537246859)) (node (lf 8120705081) (lf 122607492284424) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 801717702841630732) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 1098976173398622258) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 7084333443002902364200) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 936846585403932722) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 76973062553612) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227987) (lf 891820485607211076) (lf 3227987) (lf 3227987))) (node (node (lf 1368227) (lf 1008911881324724270) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 134155384815720) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028069) (lf 990873288056700948) (lf 139104933028069) (lf 139104933028069)) (node (lf 131952334995472) (lf 115455700959314) (lf 131952334995472) (lf 131952334995472))) (node (node (lf 1071961176664260750) (lf 8043708263219759530048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 882806686598234120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224719069) (lf 945870276460675108) (lf 141304224719069) (lf 141304224719069)) (lf 123159128334414))))))
set_option maxRecDepth 524288 in
private def p21188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52a823c4c50b05411606880e28e271cac38946b98e8e1ae2821c5390aa14106067829501cd40fe0b580e2a07b03ec09b503b82da0bea81cc17105f540de27a85c2a06b05cc074503380a213dc195503181220234011502f85ce1664067826c9a9f40bc202841f0836353a817d02f0826103c6a8502f9af2109c78d43fb86160fea816c0ef02211a1636a8684a05703d42ea83e108a917762ee82aca053112450a50278a6a14cc268502585ce033c13447458e8e1d12670c37d072e3382811cd591e52101c7904cf799de31e42038cf6a0431874312860687f715c41fd501f81f201fc09b501d82e603921fdc0b707f5406e24f81730c8e12b2157c2e5055d40660a6815701c1405e0b984ac8d4f1b243535015815a0ff2809c4a109460fda808c4f509e218d2807c1d1055940361068982a0170c2c05683faa0130c2c1fd466b8e5219aa803c0cf04dd401625b818d0cd21cc2158c2e50561400e17285dd0561400631b85770be1080617482009fff0b8c0b682f49ffb07f47fdc53d0a7613420e7c17b00b6073a7fccff91e4a0cfc77c4ff986960ccc7a242fd8caa0bf27fbcff71ff2330c1be8cfa9ff33fdc7fc837b198d3fe61c08ff799be336c1c98cba9feb189430d85c89fe703442204ff187060dfc7964fef80663fa27f6c14d02ae038a7f5c17b00be073a7f4c4dd06211b7639486dc9fcb05340ab80e88cf31ca433c467b8d9219ea7f0c393072a2e627ecc4c3098a1792653c4f7194d3f3e05d81109f9719540ba82fa85ab0b5432482fa9f6318ec1774ebb80fe183c02480229d731ccc3474eb5860e1294251832a81d719540754ea580be0732357c74f0d5d12c6103821110ad03ae24f81750961039e073814f01d50ffe05b83fe84b70b7c12d4e8d860e012c04a832a9c87097c6534e3180ce0daa70fc4a301aa008c07b81628cff1d5c33f45d981a203a22ebc5d90bae13420cfc17f033d3396033836c994f05fc7d846a1994e3c5c3508f02994f329c1bf837d19d1329e7a9839719a91cde17182fc8dcb03c422b46a1870a0df465e43b5894a02541da46998d323c5c1ca8ce88d330e4c1cc8cbc8cdf33947b983971e2519860678171050a03a232dc5d501ea0a6a18bc03f062d17ae2b880b70445172e29c85548a4300ec04140599d6e3ae460085211c3e01142768dc3037205dc7e58fe100b23a9475d84d3098212f40c2868f0cb61a64396818d1fb2095c2ae8e431f9d14866008dc303723f8402c8ea509a63ae428781850d26198439b85cb0a8e14822e5cc011b8606e47f084d30b963ae40c286930cc219bc347865b0dca1a8402c8ea50a1e05dc7e58ebb098212e42f485eb1d6a3a347f28ca7007a04d40ef81c91c62017c0e681ed033e3f9e00a80829fcb17a475a85e70a1e0c0402e838506c601f4228810b09293f8e26981848b973f2c27345c78b9618742e34fe18056370a7efc6450c0d016602c8c01097e12ec1b68fdf06a23aa27efc3a7067e3a827e2cfd10d253f0601d813101053ac60dc818480b330040338ca7004e01c4718817b00b2006c00a8fcb1d76134c25f84b91b863ae40dc8511030a1a3c349865b0cc21cb433787371fb63aa47ee8eb51f8a3ac4181855b096e13ac7e08ea09f8b12fc25e8fc49fbb17a41cc85269fb7009c1c8809b00f53f66180850f096d390e2ad855d1d6202dc7214fd78a1e148a7eac17101c93f4e0b580e49fa31d0439b4fcf8446390a7e6c1b703093f2e2728fc99d323adc1a58c009f8f168c06d826c9f8b11641fe4fc38dca1d3c36b4fc1874e0c9a7dfc56f0bc608927dec5a301b611027ddc539040114a635a87630e85149624f84b081530c2405444b38a5212cc2924fb981be156606e81628aa7154c30f85589f5b143c1c0852681531474038836c814f02a40538162876b14fc1da41ff85d207fa7d2c4a50a7e0ee2307c119024601fc0b180a71f491836306861b0c1d3e960bf8083004604640918fa48d3f060c7d646698cd21a7a7dbc74f0dc91bbe39f86ee8dd30c1437447338e9e1a82380c0d102c5198e33187008cbf197c3994fb58dce1d0437f46678cce1a9239ac5270dca1d3c39a469b8ea21a6a374c4e5063107ee17481fa8ccf199c37446778e9e1a6206bc73f0ced035606a80d90045034e06b80d300453ece06680cb00450bee17182fa9f6301440d04919859605b417d458b8156088a2c2c58b097a1612488c91104fe09d413e8918922324444dd82771261244613c828112213eb6055856704453b960b58ea7819e03a2749c0f901fa0dba724ce491d4e0e5c7494e49870a0dfc74e413d82a2056409e4da586620d2c1a38c2e830b05dc0c2422f9b4a39241178dd90456394a6d2cda5048208a411e8dba996f0c2c1828ee5196e3b3c77983970fda1fc41f087ee8f67188c30d80fb055d08be11782451b4d1db63b687e70f031dd410687a88edb1db43d982090f0139267d68da59c9208d41258da49c9337241188e489f5f082c10a88549f5b36f472082391d1d3eae2a4854d1de10f0e7d583c9078628aa7d5ca431f530f2c1de889e8edb082c10a876c9f4f01247d2c04d02c53e8e1058fa1842a218a7cfc03d06313e7601d80c29f1b100c20a8d7a805f00bc7c68027005631827c6c02f173a00c45c1402f805200bc01a8b8499e333c467a83951f1933c61cb839319e1) (ReplayFast.packedGroup 6 0x43863258550a10315bc8404dc18b1e086c13c82589a6f34dc757824f1b81426e01190312135437e03b8165022543762728f9ea1b707fc10081d50326134286cc17301a212b430e8442a107022c84150d78c3a18ac2a842f582e20bd286ac1070bc611a2869c64d1fb9434607785d305350bee16882faa19f1644064825ca1930a3c86450cd8d721b0a828c48120a1432e62d81b51c2d43263278736a0a30afc8284bc3978606fc0da8dc49787300c0db8bc29ec316342db4f099fee1cfc78483971ec102c605a80b102c53d767ae8cf506fe3c9a678ccf11e45431e17280fb02c5431607d82b0876f14fc04a83b6a143032485050c3a15208ba536c8b914da0f3452250c184ea21ca85fc5670b0d400e07d9002a17b02440cb8200a15f42bc080821ea17701140c650b987ae42de29f90a2a15f17ac8578220a16b195425650b385a23f2a858c2c91f9542be2b784689f7f18947df826ca15b09a42ce8224a157086c32d50a98156087a853c0db0885429604380851325119e185830908cd428e04a8200a143164412d506fa0de1bca84fc75f0225427634186c4a0a303bc2e990510225426e0e981fea0ef0b2483b4fb1812a3ec284ccee91a82109c763509789e60ca284acfb301d1424e08986830da105be323816ea12319142e55077a0ee074417d814d02a241d2847c62720a93ff63238ffca0070744801429d81de0a72846c0f701f2008a845c0d108850a7615f829ca11301f429386730e75421e2cd8634a10b0d6c841c531074542062b58634a0ff194c17d507d82d603a283dc653207141e63249038a0ef074430d861f0562056482a5075a0aa189c158429d8ba60a72380c4a30e0141ce39886cca0e3030405f8022a033406409c506f8e2210da836c65520a541ae01e8314a0d3061c0e246978d2e1b7a833c485095941962ea835b08ad418e069826ea0c3022c1d2505f8ca6414a82ec5e308d9414e0b89052a0b7125c23540e182a205740705059819e09b27f4c52d1fd1415e25e8222a0ab07440ff5053851a1cda344c10708d519fe33f8688a0a317cc3afc6850ebd413e0e581e4a09b05440ae80e282df05bc24584aea05705bc292502381fa11aa807c4f70651401e14e81cb03fd3ff62458fdc9fe3033c14a4fef819e03927f4c08707453f760b784ac8ceb1bc433a4fcd8a7207fa7d8c53f03fd3aee03a81e49d4b198c36d468d8ba2115217ec2e305f91a2e353868c801300243454767811a07ea3b2c53903f91d8e05b857104491d86005801701851d5e39885f68eab00ec75d475185ce401a3a7c2e91ff91d1e6a790228d33136c7ee466f8d3219ba3a0c49920551cfe1c28ff08e7b0e5c7f7472b85d2403a258c21309611ca616d8fb085ff0bfc7f4471f8a263a92372c4990dc91b5626c8fcc839b05ec0e6436586020d9212ec2df04b906360bc818c831705e40c5436186020d8212cc2df04b107c617081f0843b05f410e42ef85b60bba188c2ff06210fae18183ea87d30c0c1f443ef86060fba22bc49908ad0e8e24e83a28d0f1b5434346d38daa1b4a363c6d50d8d1af636a86bc8d531b54354414b8e56052a384c72b0e111a0e39586828def1cac37b46c98e561c7a34bc6c90d2d19ce364867280131ca400446718e5219c2381c7290e051bd639f86f48dc71cfc37147078e8e1c1a359c7470d651c463a387108e631d5c3aa471b8eae1c6a360c7570d811cb63b1872c8ccb1d8c33247198ec61c62386c7630e191bc63b186f08d7f1d8c35f46b58ec61ad2393c73d0e4d1c963a087248dcf1d0437346ad8e821ab238bc7510e2d1aae3a886aa896f1d3c25b46598e9e196237dc74f0df518663b286188e5f1d9c30c472d8ec2186225bc72d096d1a3639884b68d171cbc25b414b8d16052a343c68d02951996343814a80131994004465d8cba002232cc65900110a6616e829885370b7414d429d85ba0a7222ac49908a910ce24d8432886b126c21a4437893610da1d0c49d07410e9624e83a486c70c041b1435f86020d7a1f6c30307d93e3620e8f8c8bbb0b942ee42fd82ea0bf280bc49f202d3fce2518ff2a02b0c2c80a4e4389ee390a7f5c5131fd538c61848e3087ff15c41ff4fbf83063efa32dc2dd0cb533961848ce4862f0c1418b4f9f860a3e7a7ddc2e91f7507f617481fc877312941dc44658942119218ac30506290c66182831886270c14189437186120dc21b5c30906d50da618483688b17060c2c543b3894a0eca1dbc4a5076d09ae173826a84df0b9c137427185ce09c21fbc30b07ed0ace17282b2855b0b9415642ab85ca0aaa0d0c17f034106760bf819c834705fc0d1421f8306087a111c18304450fe618583f8833705fc0cd4329860e0ca2222c4a30889110e25184428883128c220426985ce09a2136c2e704d924661728918844f060c113422183060882112c183044907760c081dc86570c1c1954327860e0c9a191c30706450c96183832486db0c241b6436f86120dba1fec30b07f910f6251843c887f128c21f42f785c60bda17cc2e305f10bd617182f4895b127c256446d894211b2234c4a108d1119e250846688d712842354e9386123a4a255c49f095512be24f84aea0670c1c819502f851640ba809c30b20250b560b682d49f7b128c7de45eb830617aa7e3c2e71f8d412e01f86e8a09302b406146898d12)) (q (ReplayFast.packedGroup 6 0xf401f8025001a002c2728009008e101c2098c5300160034012804708260f7c02b8cf680f30b5c0f54057801600340128047080e104c707800b001a0094023840708263e4c0dc84d3030a1a543358671013202ec02b800500f1014e02e838500f5011e02391231b01011e0238bbb080a2eca023c4bb09a6011c029817902ee35b41b6833f1ac60e9c1a88d7682ef12ec26984b902ee05f42028d6482fb0dbc1b681b9030a1a3c19f84510df610142ad817d07de10b41948d5c82fb0cfc20280071aba06e40c286950ce23f6c1d38d6e82f335ac1b6833f1ac20e9c1a88d7480a7014c6c884051b05014e0298d1902ef10146894053870a143c02e81b9030a1a3c34a86931f6e19c47e8818d06c63f6c03e85230a4e0e7c22884730216150c2f383d7092a35c2023cc79080a31c2004c4bd0976134c25c8025001e0034005830307be449c0048179008e31dc6308c7902ee156c029868f0e661bec1258c6702fa31b428784b709d631ac194823918ca07046318feb1f7a0a5c11341c1897a003c14f8fbd044d05f61b7845107d20cfc216832918d5014e0dc8fe2808f011c1a98d82808f12f425d84d30972011c02983531a25014e1a8817d1aee014c6b6836d074e0cfc6b14053837206143498fd10d2a19c43478fb702ee0c0c02e850f070a014c18f83e706c505f60dc81850d263f4434781770606156c0be831f067e070218fc50f070a12dc27e852283830f7c6ad83291f7a088a0bec55b0372061434786fb06de11441f4842d06520cfc1a98d5c808f12ec26984b9008e1a3c75883511a323444682855b014a05f4687836d074e0cfc686417d80ba143c1c2833f1a1a0c9c194839f085a0d847da83ea808f12ec25c83030df6070468c8d050ab605f4052911707d61144216836f0652343c686805d008e19620e0c6fb0976134c18181770372061434a8671038234c4052911700a611441b78d6c83833edc1a882391a4e070419f8d22838312e41939121073e34940c6c05d0a1e44aa0bcc30317722e745dd8b830ab605dc25e84d30472092c1228ba3174e2e94111822504be0a5c14f8b9f174213b4288868b21cd002625e84bb09a612e4012800f001a002c051818d0ab605e41278bd7170a09345e280090e0a1a9c11d8bc1044a0a5c14f90e7177d002618183eb07da10b4228832906de2f245e584eb00ba143c1c287eb063e00220bcc4bd09a605e40e0824f0ab6028c0e7823b06a212ec25c8daf0cd21bfc37386a5070a36b41b683a70cb91a961a88daf09720cfc6d5832722420e7c6d6805d0a1e0d82334c3eb085a0ca432ec33f1b55073e11d8db88383093c32e855b014612f425d84d30972093482b82250362070419f8303039e1a9438183eb07da10b4228832906de19a20e7c1cf04be2f0a32ec4b909a6093c2ad80a3097a12ec181824d048e088c112865d0e0a0fac1f6842d08a20ca41b7833f0cd30a5c6df8dcd1be637ac12f829f070a36646d187eb09da29f232ec29704ae1a9c334865d039e097c6e38dbd21ce0a7c6d041cf852e367c8738d95053e364a0bcc55b060605e40e74bdf84be068232ec4ed217505e6127824d048e088c1128c8f1906320412b825f053e31ec63e817909da06c402285112009073e11d824f18fd063625e84d3004a003c0e78c911736063411b8c9e831b32441218cab0372088c12b825f192613b4022818d223e06120e7c0a3097a00940078303039e386c62f81770372090c75f82371d16092411182251de6095c12f829f1c5a38fc276804500b6063434d865c839f12f42698025001e3d7c5ec823704922ff460b8c05044a2f7c14b829f0356073c5f44c058486088c12f8c049ebf028c269802506060d4489681770372061434786950ce2014c7af83531edd014e02e83850cb2014c03d4f5f86a60cfc7af91211e9144b61a98e0ea2570e141b0512984be088a893c4bd0972003c0059129224e3e4c1278e0ca253363c68a8bb71b0244a4194833d1abd073e28881851d72073a894c3df1f7a08e41118d2ca24f0f7c89383291f7a44a470c823704463a22894c23b049e088c6db5127a24e37c41278f4ca24f0cf462e824f17a94496068843ea247101c2028d8ea24312ec25c83a7064e1cd600a836c8d5b017428783850e6a0d8234ec6ad0d39447e34d8690a23b116480a511b8c7e0bbc88cd1150b6d445e052855f07d94456369874ca22719dc0c55111801e006c041510f8036087a886c4cb04411a662888698a217114c1b14fc59f8a148a7d6c07d08f23eb2541c4cb03b929f6289868b1fd5054e0a98a8314f9442632f8508a20f0854106897a9663042c24b4b1f85ca0b9c1748a998442087c262801703452a0e5418b1f16622a6287dc06503b92cc687d833316612c3609a81e2950f016c03d4a83961a2a0c87d8331150d2c3687d833f06962c32882c51d00e207720a9ca7d02a60ba417384b90346002c18a5103842a08344bb5101801e0c6287fc87f10b2082c44a50fd89860db287dc2e705d243e627b8051034543de1d380a8a1eb017c2898362a1e7017403e50f189aa43be2a38522a1db159c11050eb826243a60338082a1cf14440e7415382be054c18c803f01c52bde0988f9c95eb1a4432f86931fa213642a38523096a142253ecaf514fa0d4c57b50e585861ca234bc6970309438e0c0817f03f9) (q (ReplayFast.packedGroup 6 0x5ee0bd871e83672f0c0d981bd17a9016e02d8511039919ae22c836e8cd304cc0614663814e030a32fc5a3214d0bee0b682fa8cbb163c12d465981fa11a2316c62b0c4e15cc813460989de0c9a2f6c6330c56128c06c84430a9f012c0b144e99f52224c1e28a2a879f0f3c45b83c911250f3e1e783cb148506ee0dd8bc2896f12dc69582311a2512de12482331b650cb62a7832d09d20cfc25b432d8a9e0cb460e83371845153e2f684e90a9e12da2f6c32d1831153e27483511ded149e70183391be112de25b8f1489d30d14274452389da062a28ec51d046e093c739451d9aee08e469345098a1208e411b8d628a13348c1278e6489d713ac744824f1a5913ae11c82371b1d13a61a583331e7512de1a883391df90cb61968c43066230aa196c343065a30ca24ac34b066638a2248c49107260df476b44919d920e04761448f8436094a246cd711c02093c7ba43ff82ea42d21f5c06f08c20dba1f2c61f0c4e181a1f1c6430b810efe327849486e303b40ac90068643159c89443038ace160a180c70d0e8505e61df893e821b3ae47f5407d8156030a02ec131091d009e3488184800f10241bd81788007000c1b88eba8007000424f84a1000e1a94013803106ba1a54338810d1686056c24786290c4201742918609021601f4001832082b7127c250851c821b000426c803106ba1a4432f81b70a8e0c0c0ad810d168e0c042844303870a143c02e830286bb00c436a402786ba009c53d435d95de1a9400380010c6218842a883e30cd2128c2508b390a8e2a3404c835c87c71354287838507c619cc39d90ee87c70e1402e849f094201f4085848e86c73edc0c64303893e128434a86930ce23f4403e85270216179c248410d821a19a459c86950dba0c0c0018b1086070c0c39e8403167906c627680450362062a1aec8a7116a0f84457432186fe2c9a0bec4d91d61058626c8184821b04cc24f84a114d1010e3028588800f001c0218ad5158e0e0c56d80010c42127c3168ad10b8216ac5224043800e010c0b0810d070619a4310862d094217040be832108a6100452d432196ce105c51a417d870612845ae845314810436021800702c219a424f84a102fa2dcc5b38401021905f600086290b562d74205817c860316ac59e416180022cf41a98a8c82b7128c25284ed09d62bcc8198b2a82ab127c25283d4821b114c52b4043800e2cfc3348b5f16ee0e145bc80010c4218b42e08b6b080a16ac51a400780020554825815b000e2c741bf80330002135c32e8b5f00ba0c0425184a1094a05845178a3114521fac18883e307ca0d7436b8659096e010c190810c82c319745af840316d5001e0ad862902c2135c1b183eb000d0fb624f84a108ea28f21f5c65d082a2d72003c65d000e2d921b1c40902f905861c1865d093e128458b84531479056e32e8b39167e2c442048395093e28ca0aacac715aa197456684530706127c2508a3c800f0e6401983110dae1b7c36c8fb70ce63f44003410d89d23ad459740a38ace026e0558224800f0174287836300ba3eb2001d0dd093e05540ad84a12096153a000c09b16822df4287816116460df42468b7507fe2d8c22984090002028c5bf855b07da001c00183631f860bfa051c0a315d900061be850f0dfe198c37386db06c6000417f40a381462b640b08b23091a2dd41ff8b630812026c5a0845316fa13741be850f00720bfc36b86d91f6e1bec7e88363222e017c5818afd0ace02ac112829f161617b429340a382c22c8c2468b7507fe2d8c204809b1682114c5be837d0a1e00dc05182ff0dae1b7c7db867b07d60d8c05e8ab500be043457e81df16150ffe25184a106160ffc581866915b208dc576448d96fa026c5a0816116460df435386290c42127c250848d091e042c3368ab5026204d456c8609006e19ac32e82ff14622d8c36f83e50cf602f2336c4a1093e123c2468b7d02c22c8c26e809b1682143c02e80330cd9058624f84a102c2123424787030d4905860b08b630d162dfc5be809b168218a431084a116ea181c20584530bd229720b0c16102aa19a40714a7d897a4402345c16102aa412c071409b8942129404d8e311569026e1b8807515da026c0f4466d8bce2df4085868b2111148e24f84a10919026e51c8ad916fa127c250809b07322dd428ec133091d026e0188b7d09be0dc457e805b0a22026c33686730ce21ccc39d8695039a148c103818486e3128425280710a3a0dc204dc031093e12945438a9d01360f545a94a698c0a1242528c567044928e605c86a48d17127c250848d091e2df431486210d162c8c3828b41070a2ad409a90dd0c111c1625084a506d60da400684bb06311a2e345837d16811a5e01c869706211c0e31486210266412c30446a7893e128c25084a514a229a451c835b16820da41b5868b0976003418c8b228d4b05840aa80e28d1712842528e31156a0e5c5be466b884e10445bf865d16c519a625184a109f919762b290128a9f04dc24744fd815a0fe2269c5e3020e0ac224ac17105221cda232c051201d114632585c887df0a1c13743eb80ba0e0c88543e78d820a6a1cfc39f047208ec5ce439f9746093c5e04361853e097c10f431f8c961704315854e82fb0f7c237817c8383176c232417d88ca114c1c18a3082f3114c5184177898a068202bc0250625011e28e836e804b) (ReplayFast.packedGroup 6 0x39cc4dc49bd937a2c2c44549bd84fe43024ddc97918d625f24cac9bd130a28144dd8a1a92db25b44ca8c6b13453a1e10688d69d03289c10689849c5b219c71688709ce708344b04e498aee15e445545298b1e27f450290a10a522a1a63fc2c3058220e24ddc08b18fd25962c7896492d742944b5820913760f14501496ba14a25ac4c98c7f13411dfe0a684ae8ee71dfc10587729c7f08244b44e2d8416214a715c989041227d2714c865041622fa6fec3331e9137d684583ad0a4937ce4bb851f1309285e50b8dfd10b9378e6f98de2942f38a41068209142d37ce6fa82151be538a64be8215133d378e6f188b69c0b216c441820b114d37f6442820b115d37e64d38209144137d650f82091349377e6ef8df5144a08244d54df59f4640326efcddf117937ce106897e9bc7217c10588869bbf3e8c445401d802200740414ddd999e0cfc6794ddb80163f9a6e6d1110449371e31b8a229b7f3a8475b83311d312d9e3198631015e2d9a6c3cd871c2208dc7404db9859a079a6d9c1d700e536b632082ee9b4701b46cc4da18c7e0bba68bc4ef0655311677185471dc1073e0e78d168a9315242a6854718891526621854918b5367e2b3822291bf237c4ec82bb11d1360e11c8d2e8b7318fc2dc4c4191be360a617cc411b3e0d4419b8c2e9b3f313c19c8f449883310479c833f1ed91aae3558e0c9b3b36741a38353180d367676583491825366e7738ec70696303a6ccc51703b936566208f1106963db26c9c4ef0645360e51388e9057e27620a1c58f0285238615b82c1058623826bac1e503d60b340ee4d0f83020792003cf4f1e223da40038f6a9a1b34342258d0e9ae313c40e249fb940e26cc2c889fa9adf059c16090931939237e16082b711bd26ee50c8a030b2226ea6b1c6330c4e18c430f8d6299ff18cc31386310c3e33fa6b6c51506d935967a583331e55358e0e481c5050e33fa6b0c06300c2058a63ec00b001a025a150c0b30542087a5b9c04b064d10de2c6831d16e610da515c21b21411c5622581438b2231f40a18a2b0e2917b630f862b211617b42564d0f888e283a686ca19089a281a2f6c4ef0bd933fe80881a299ef07140c381f099570d2c5c941118ba211e40788110994714047c84bdd8b0a3e525decbbd037e2f7264fc0ab15ed2dde0b985350a6e187c315908b095a17b65bb85ec993b059c16082ee87e30fc42b94c8182ce0b1439491151901324e23680a905650446088875f8ebe40025bfc47f16fd324607782bb1f9d321e0bf818304d532163b18fbc99070eec1d24c818c6e15d42db4c7f878a16420bac175219131f60648a2898f70a4c54640d9888210f406c832698f309347074c77847636ca636c5d501ea1152635c3c5010e16425decbbd17b9319e2b28586837718142c241b3837606ca2f6c323064e411400b85ed023a030a631c29308a131862ba85f08eb31d643ae87450dee16dc2da833b20c130d62bc8577129530161cc8cc097d315e45264591819216425bfc5f10ebe04422c8c31d0b222dfa5eecbd1036e313a5e1c4951c4d2efe0db81a717b92ee62d68f6c974b2e945dc4bbd836a38325dcce03034e38aa5d2c1b7035e366a0d6c1bf035a06d46ce4ba18912408a33ac67501412bd606d827095a306d468a44eb89d62bd45d08e188a3b14747038d11047636ba1cfc39f15a12e8611d824f1b6d2e7e5ea823917f12dfe83783a496fb0c3c23e8cc296f337940da8c2296eb2dd40df81b717992dde005832696eb380c0da8c4295eb13ac68a45098a122bd2235c48508d52dce0a383a4959b3fe45664b6b979a377c1a58e0296cf02cc0b147578eae1b325b2ce49195232841be8ca284df036c13746e1874a1bc43704b63a2261a3a2ddc44d0aea16ea5afc33d1e752d767b18cff06fe3cc2355cd81046e39f2013c6ab004d2d4e0b382c50e512d1e38d86cc968302c41fe4b3f977208dc5fd4b3d9d0e08dc6c64b399656314461a832f18492cae5958eff067a3c9a595c33306923d1a1cfc39f177608dc5fe411796562eda08ac115027e045a597c3bb0a492cae11b8bf8964708e464e4b1d8636110a58bc327012207ea588cad900a214fc3044b0b84f2219a581c04d03412bf613a891695eb37d4686823b1b552bce7ee83d895df1d8c1384aed9bce323c1bf8dfc95b7041c15947558eaa37f46f3837b1c252b66028819e95ab2ef40d78bd484c701341314ad1873e2f622dcc2ef222a16e2566cc4f1b4a307a55acc3718ba0cc46134a9d956a2a72563c21b0cb92ad62a685491b192a766ba85471ae52a3630f862b0b912a1e31b85770b6d29a637b874a84c7098c0d04a4194d215245204a699c2e15347024a5d8076038a3a4c74914ba2f1c1978bc894bb0cf41a48dda94b705cc2924a418a8e380a3a4cbd11bc20ccc6f7402980522f1a371c6e30e9128ae36982ee94530c7421b493f868e314a45ac53f07b11fae30f862b0b810fbe0c783ee80a719c402947558eaa378c1c08ddc8eab0df41c98df88e7b15dc524473b8e7637741c28c848e770e5c1be8c868e3f3cd47b3837f1a051c3605782228e070ea467246fb82fe1d5236fd0e321351b767fd90da8db706dc57a46d78062061236ac08b21091a9e07a90648d17194c39b417d805605f21f6c47d07d90fbe06783ee8cf70afc868466d859e400a0dec1730bb1)))) (q (q (ReplayFast.packedGroup 6 0x2bba436c61b0c4a1702138c0cf04e114960b9864d0a4921ae0da86d690673e4c19f8f488c1f232449982bf123516de30785b689af138c26b446b8bb611aa381c53120c11b5e26f86d68d43176c5d0426f8b4609ba304c4f715b113c628a8702875b13c45884377875a18221b9c6a106e60e241c8837719750de61bc883307120e446504833994a0e5c74a43799d5a3a741c58ca886e70dcc1bc838b1e190dce663837319bd1c963a38d4f083a100c6be46d98e4a1b62418c47714ad1d660378463021105e64aa8179126d1d5e278819c8c1f183c1018211134916de2db892c8e2b0d2c1998f4c8e13101c20c8f848df3107c20b84051af506b60d68bbf15a9137669a8d3b081e34e226bc4dd09ae385a36ac4d909be138c79846898d12109c2088eb28d133a7c2098e968abb156c2ae8bf28c33112c22688048c1f287c103897e8b6f255410589088ae3255c294c44b129910ce6aa8345176d10a62148f271e6a101478f44298852100c20d8f8888533e542078f80816f15c405b40b181620fe206cc62b09de03646c943b18b1e0962180c58d08650ac60e880fb059a0ac216dc1d1059e078a0a1c1730c3e18ac6fa409f85861d5c64e409d8762183c04f860f0c56227c71f83b1013a2ddc0b985370c3e414c295861902860b6c4ca8301078a050c30f9053076214dc04e8b771c7e18640b982db0a56265418085770a6a0c8c2148279136a0c7422585851e9110a60a1861f20a60ec429b809d16ee38fc30c817305b6343430f9053076214dc04e8b771c7e18640b9814305b614ac4ca83010c1e258458e82e1010e12742bb86370c4e14ac29489b511ca163c3ac82c70b6e1d2c3a186f70e121cb484185d106b2284c083868908da11bc4f783df0bee27ec1be84288a5318dc2958a02860315dc31b86270a5625e44d889fd05c2163c13c80c90936112c29485b704321d2c3a187130e5a10d42e883df192627fa16dc61f0a5608240b4827f0c7e25b4872857705861b3c36886cd0e8a1bdc39889650a4a12b41dd846f0be218542da82db010e0cec1d242db8896263a0a1c6191c7e02741d8861f20a6183c4de8b770a6e187c8298143111a220443388850b1e03242258a2906022a1a0a1c1730c3e2cbc5bb85370a560b6c58e852b0a6e31fc38a85770286112c22688a4828718fc0a186d510da20cc2c7911919391b5631f8a02828718fc429814310b90b6e31f82db1146226c435857709361634064844b1ec21d2c3a1874d0e261cb436984350ba232741ef889d1062121c86a4619876202745bb85370c3e414c295861912d6343410488b28c330ec429b861f20a62284431808b013a2ddc4588873161614ac2c8844711510976359848e813b02741d8860f013f14cc0f281dd002a358a04ece3f0c1e187c8298ed714d2183c315889f10de3b5c1d885370c3e414c77189b91bf2366c16f858f04f2027404f897f1ce614dc30f9053140212746e386270a5618ac71685eb08860c6c83086f90dea1aa430c85d1143a041c15981cb19ed027e29b8df90a5618ac104816921ca264436886f70886154c18d8c82813b0ec4739861f20a609744bf83b10a6e28044378ee31b3626e42bb8df90c1e1b5404e809f0b0a2e6a36ac9f304f22854064858f05be189c36a902914151b5624d8a870e961c4c37b814b086a420c36a80ed07be0d642368a1c84bb187c829886f1dc6366c13c858f137208240b490e5133a1b3c06486b920d2097258ec2cd03d521be437860f1dae187c8298a6983d60b640b58ea690df183c315886f113f0a1c75a486f8c3e414c443886f0c3e414c4de8ee31dae0ec4307885f1ce614dc44f863f0a5618ac0f582cd106a327436886f7163a4182437c61f20a6221c30f9053137a3b8c31f88ad10de29a41668835193a1b3c35c8f09a0d2433a771c61f20a622e2763c223099a3eca1d8cec702e6183c1d88ed71d4d15061998cc08763183c0f28ec70c1e3b5c28b81730c3e18cc31881eb0546058c1d885409daf03346b1407382ae05740398fb29d9314541d483689d4f368c0f243e787ce19726b8c173050e3a9a2a0cd710a810ec61d885249d8f187c8298de29b4718cc318851703ba368c03481629d870b742c7827904361cbc35e86c71d77197475cc14505353ad682c8eaf83ca0a7c0f54e819d5e08547404e3f8c1e0b3c0f5473f9fee3c2439f8399072a3c3266ac2bd139d29a630781ea8eaf12043ab4a03863a112c5348f6093270d6c66a48a19142264c1048a029c5b18ac2204a6994d24182649c107192526e651182091351268e1618e3e85730ae441682bf10ed0f9e1f386b6934326e471649959436112c4ca496d92da112c4d1499b80ca078a475c2bb057a23aa459c96b1342111c4cd47158c7e21d445188b30b1e1c524b2c2090c7e3d844b285b69b8f18fc6e34df9810e02144c84d9b936e08244b348b99bf222e2088c2c7022120ae6ce8d9a85730ae4162882a9d6304d47ee4eaba20e3aac5064eaf9d0208244d64eab84122662754c48111253a8675585ab1d5d2ee67548bb91edd27562e889d49ce70eec2a9460f9ce605ac04086330c62358c0e28019019a012430780e29c5338a44464e3f857a27624dcc9b9042a38fa739cddb1ac531ae1058828961722841de8896940b033c81a40b7816e0ff24ddc4850c0d25864dd89609373) (q (ReplayFast.packedGroup 6 0x365e45e820f144935ee4538d7b128d364e84c8d931a7a106c6a34d93883a107c7674d7da16e02a26bdc20f1419356610982151251276e16389da988b3eac6224523921a083442745119ab2105c6a941cd9c562252002c1ef0a22148c00281cc9ad7355420f8f32911322241028203110522264bd820f10b5218668a82331b6d069e0d38d97035e37920d3c1b7034e389a351c4cb0d4512c6258888910c1358e10989f49aaf083c101885891130814101888890c3218410789809a7337142d58dc89a6314e404e499b933607aa692c05706292bd632290428b47168c57a47438e8637a2358c1711fdd1a8e0ea874e8d370af410d90ab219a428222fc6b12065016e14390f8801300241cb8d251c3a117c1c88e59070a395c5f58045067e016c72a90f71c5d016e0d7805b03de1a8c34d85229a4b117c1c283970012395c1c88e591a3e348672a833f17d5347e1d384f688bf0e5c0048e5c87cf01ac1d5836a804b117c1f34009913e0e641c28009004a347c19e8d2a9a3f00241c883851a3e34845fb889f1a4d348644f8d229a3f227c6924bf7a2420e9c18c800b001a43f419340098012003c18a40099a42347c5fb80b900ea0c4c64c8315001239d41a98e769a3f34c468f8bf7070a0e6469c8bef06a639a2698c3991b6a093c6984d219a3e0e141cc8d211a7239d42098c991cfd34e67338bef1cf5348668f83850732107c2038d211a622fbc64c8e6a9a6332647424d21993239e268fc4bd06252fde1c2839900492fbe22c83fc804b0c4c18a84bb17ee2fbc00680250cd62fca685c2390496093c68f4cfb99f608dc1248e5299f7351c1188d3099ef0a3417a4cef858e15dc2fb411381de0afc08942f78c9e0bda663c4bb19ed2fa66ce8acc97372e6c428821512652e6e10882131119237647088eb11b906c60f781b080b707bc02d4b6389960ff2251c4a3210d2d3e169907e968303bc14c4b0b82da342a54bc615053527fe1698b0a8ff312e426285888feb0af405e47f1812a15b45a046898b32172226ec68909b90e2e1c58d0319920e24675479d93fe15ec5f4438f871e0e34663438b8f3a0e2c1cb8f7a8f3b3cd41c88f1888a712fc266879d0fee1fb43fa87f90fe2140c2ba858108a50e1e1c48386950f04cc0f547439452397c11b8d588d87100c20d8cee8d633ef465346798cbe1824137463185d2194429c863484a709fc161857704a517be81385508a8b137c7e286d680a7014c34a4387861a19bc1c5838719f505562a28155169d15160008351152d123e31886210aa104fe01e808281e72d8c0c240bd84f2086c2c785d30c6e15dc5cd86b10e861d4c2478251150e16d42f885ef0832135409f86c30cf60a6c0798507006a061434a8679017904fe2bb85d30c6e086c13c8b9b0ea617bc2f8846f0b1e1d0c2da86b1091e2a1c20c82510172227409f872904ae169c35c82590cba06ac06281491d8614ac2a28d211a6a282c1468fd49a6b05cc0714d219a420ffc14a901c9a4325544968c938ca6154209fc279043604fa5cdc6b50d7e3aea38dc21b0cf602ec12ec25d0d851c3e304809509ed11560a78736886b184c30883e1086a115438d870e8a7b0ba429e8634970b2e1c5cd8239170904160828c929a170b4483f4cf78996162266fc06b06d932a6068903e994b03f40b581389903427c2f8427b84f6320217bc29105ed328642583cd12a93266272831295af2db420f8ad699270404011451386ca144a645cc8b0836105c2028b1b08b22c52645cb19081e10845ad845916d12e865d08b18990b191c52d4c83820e41723bfc647090a1dfc23545e18bbe178426845558c8a155263fc03d21d130d65618bbf849e2b7a5d0c417163529d6549841f14e9144e569841f16d10d9620b8425159d017e24e849900be144c1b2472397422db41a78a9a86bf0d7c391848297430d341a88a9296e715ec356455b883610845b444838932120a1f4c4990936156c1f44b2f849e2b0a287c40516310bfe24c849b081e156c28782fe890717a4241450f9d4a0fa21afc49d0932143c1af47239f6e1c8a58ec5971fe52c4601d90ea9617192417b4aef8c9a405a56cc2e70b3218d2023c071008d13de02884f695ab05cc2554a699f4e068a514ca29049e08e46904a579c6638dc19f8be0946b322c11c8c9889ef13dc1934509873e0cf42844a299a1608ec6d44a03a102088214ec0ef053a427486f4a019b12355c1bd8d6a93f702a44fd836c8adb15b42b4863493ff28dc2bb8a3493fb194c82149fb811a07fa013c027042d158e2b185610c6927be2ca859309a126f629c90e093732784109887881b7168c06d43ef8b320fba4d8c3d10a6e19442ab436786ce0ee24cac6430c0d26462be83e29217165c22143f587ea11b2105c20b12162134104892e931f3aac702496d8646364c4b5c4f30c6922ce61a88b292cb3fb409c49619e5237f4629420b92c20854105883a92c323fc1068840929b1194100853f1b25239632684ac81f3030405f82e92062058c07c9070916725242bd895e916324c4427821512b5114e7b28f9908a63e1a454c447101922962c6844b1451228e2628b729143060c06580cf1d8d227e01f831487cf14641b4413f828204fc1f3489d8d9e1b2c35c86bf1d72096a44dc2d320f121ce313861b0aa121be6428fc681b7036c32f8fbd0c12) (ReplayFast.packedGroup 6 0x131e07d82aa8917138c34b4467849609246c2441185ee028216ecf5d05ba3c1c1c28cc087670a2c11143838042004c33442dd86fa0b721b8c01f0026020a16ec39719b10436086818481eb0c1c1828acc81db307c61c837d18a1035e067828b206902f66c284111f05028600c876d0fc602f405087e905be0b743ec40bd817a007c009808301421fa408582d701ae122c3f140d787061f8a050c7e301421e2c72987df0fae1f6c06b82df0fb20d6c07640d78fae1f9c28f87db0bce133425f83050616162421440a18fc61f5c085801f060a004c18480f50fce264c00c87a905be1f6404587d70902042c00f830500260c1c184830b07761dd4041816500ee0dc41ad87df19061f1c3ed8113061e1a0465c8cc101ae0cf405042df860e0c2429b83d1076503d600c878081db1f5c3ec8305060e0c241858686818b12140e040bd860a0c2439f87d6803303d405e80c501da0064859907705a20b5417d864f05be33dc3d042df90421fd467b879882970b2c3d940198032095c26381a5034206b207ecd0b19f503b612b8019098e03b40d081ad0f0903b614682fd0f29031605e80f5018a365c85982850f81031626680210f1241dc11280ec817b03d407e871d20ee119c71f80bd010e200c3e483bf018a1fd440040bda0ee119c23780bd018b059423784cd00420efc11280c501da1f0c3e287bb0c6e15dc2e982bf190201dc3df40ed82e20a140678db504d903160108309061603b407880ef0f9e1eec2368285019e3efa05ece3f018a41dc184830b05be02f407680f101de1f3c3ea87c908da0efc2e6861b0fa60b1c31b858f20021d4c396852d20861f42062c3070616126c24e91250ff902f683b8165077e052c06280c90cca1dbc1df8769057e02f44104665860e0c2c21f87cc82970b7c332814b0cfa1aec362867b0faa0b1c7e787ca8cf719ec4128279158d19ee10d867a8edf38bc40c4769877e03240628fcb056a1da43e680bd102d1da6183830b087d1c7644d80f48e370b4c7e544678efa3f2c15a82fd04e6195417d907705a61da43b887830eee15ec38d82850edd111632782fa81fb03d407e844488a7385411b8e84888b0ffc3be40fd81ea11141688cf705f6193c16a810b05a238ac7e58b0b01fa38fc18283090616114c1ec8467103a3dcc78986f586fa3d42222c0f5003e004c04184448d4f28d467e41c186120c2c0e0446787821ffa222c30506121cfc1ff87f287c30b4c0f5416f8f2a11fc40440f581ea14e40b740f59c7e1f643ba830906161f5c07a87c719061f7c1ad83e106e201dc6dc43e19c7e1f6407a87c70fae0c2c1848c830fbe0d6c00f830500260c1c0419055056205743ed8625088a1f741f0830f1e090dc618283070612332c65d832f19b103d63f1816f01ea0dc43f484670f160b5c1c144678fae1dd400f83050026042c03b808316fa1f6a1b8c0f50fc61dd471f87d90fae05bc00f80130612174c6fc878b0106059403b8481057e044c66d867d06b61afc1b884670fbd03d63f187751c7e1f643eb8305060e0c2418582dd0fd203d40b2878b1ca61f7c3ed835b0d0f0c3c77a831d224a1f7216ec7750fae007c18280130612122c242878b01061f7c3ed807706b60c3c65d40f588de0b7471f87d90782021c24e830706120c2c2e980f50f1601dc07782bf053a044c0e5867d0d021afc38c866501ae1a9c06280a10fbe0dc40fe846d0c4a11143ee80c90f7a063c02a879a81eb11bc16e8e3f0fb20f04043849d060e0c2c72987df06b61a9c07a871d0e421a1c37a80c5074210fc18e87dc822701dc0894e558c36410a6dcc1d11b721e2a5bfc0bb0af62dfa0b7ce3f02de1f8a4c9c08306e505be3eb87750fb21f9c1e38305060e0f5c0b787e90a3e3cf478b83311eed05be3eb8775003e004c184816f0efe1e2c04187df00ee264a729c48701f938fe29f8307061202541dc4e33899a12fc2c4440f9efa3c8c2078f8e9c5f0c1c18591248f1f0c2c226844710422c7440943839c560c1c6fc838321b21e4a1c1c651003e0c140098307061205cc25783d10f1a020c3c7830f063a32e477d83831de903f607e8466903b11ec238881c9c5b0cfc77d4e2b8f2238ac40447ad8f5a08344054e2b8eee3f2c3ed82151bf2202a713c0951f491ece3d9903a91cb05ac47288089c3b12e426285ee9c2f0a2c7f74e05994e42da576c16b218d1cee39d8aec8e1f1c3c0ff473782e2194c14287369baf224c10789f29b7711fc4764db7801e003409081089a8b36dc49c4d05963a1d8c81746e39a8a375c1278ef2846b08d41258cfa846b1b8c68c82351a091b8e119824d1b750d5e37183569aaf3f2c1ee49779aae25dc102887e9bfb15b41fe4dc79b8e210a6fcc6511fb937d64848209125937a6166903c9bcf379c4aa4c7d875e31f26d9c285204928a60818db2918b231c46a87f511890a9628d82a503b91d0e51487429bcf212c10689089b8f249c10489009b6f150c6b18215108534ae6c28d13047234aa513c8bf041e289a6dac61d0e6d220e1088882943f083c50f45738c3615ca36ad0b71ada1b526d4c211041e22526b1c87f1ac6249a6cec8370412236a36ac0a903f915962b283fc89af1b5426b8de709aa37926cdc57d0afe13426cbc2d11ffd16b670685ad1c1d22c66cb88b081f305ac07c80e49b2f365c10982111115))) (q (ReplayFast.packedGroup 6 0x1c7e0098e1c8d47004c35145e1802617822f7c0130bdd041600981048e3b004c8464709802627ba37dc01320c51b7e009909480e7004c039462d802618b236ec0130dbd1b0e00986dc8d63004c838469780263fea343c0130e9d1a0600986fa8cff004c70f45d78026175a069c01301a519ee0098fb281ab004c06a40238026008a268c01309a119d61628b5320e610c20a6c6cf0d961ae435f814c8ccb07d40f245278a4e2f522abc6270aad0e8620b83a0846b0ad411a438787760e1a260c1730981172e32985ca8c630a1435843f5893e18c2080c10107e9164e2c989908c9f1c8c56446198e462c4a2fbc723151d17d63918b508bdb1c8c5a645dd8e462bfa2e6c72315f516ee3918ae28b071c8c5aa45818e462cd22aec7231691138e3918b58899b1c8c5a544c7802607b40109030813f18ec04f4437889610da260c1430bd912fe31b85ba896311f44184495883e1c22248c2b711d51156010849104121152248c7730041115610687e485f3194452d42f78e462c1a156c0ef16fd09ae068890a804309ac01082ad0f3e0bdc40f90e30ef6187c10a90530fc10bde0bf81810ec90ab6010817f03021d94135881f04261dea135c02121c6007430f8fdd1a1e060458640218042007600e8d0e804309ac3d7802108de37e2010c2ad0f4a09a415a82d70f721dac2e980210f4e18ec0b482f70d9a1cc42f8857b0f550bde01087a70586060c0bf872904e609d481287a2855b060c0c082cd098d09ae3d880210f4e08543b542698302078a0d4c26b04d2187422a4021830605fc0108db30f4500861df81a900421e940c187b5055a086c3fa82791c820b4c3dc42ad8f6a05c401087a5051a1fd43dc82ad169e1ec2156c0210f4a1ed43fa87b904361e5c0d481830a060b4c72741a980421e9415d82bd0f720b543c3414d952e096a010c1830302008416485dd05560ab40a6861b05f21ee42488787058e133c260817f05ee0a342c187971c4237640d48c16892315dc14887b488eb0a442c244318bee18442fa442f8a7e35b21d9c0670a4102f66a787470e4a02f219ac33507660d041978c2a885314848224411858623c2202ca5d010510062ae8bfd0abe312a19ac3b318320cd460e43b3867a0d3c1a48ef68743106c2028f1c8707105c20a84011e41082e258820a86e335ec6ac8883108d0c2e6b18da91a890c265e18495067e388a182c64b0b810b7e1a58e38859719342e441c18e3e33847878385199105be2488edb1d9a0dec77640f5984230c41988c54814314dc2a840439a621542010c2cb098d006615f902c802703d471780130142008400c804315de20240e0816f1045070600c804315de202405087950042004c0e0881b08ea0b7a0b7c16f05bf030c00c830506163e346a984071e390286021801921a602841c141c785163b92050c44700322392021c3b30c32205a00cc0190f1e202200fc293038d006600c8e2f08220dc200cce2f06e2111c00c865105be010c03a801f0026020c09a812b1ca640ac83f85cd0ff61ddc1dd80a106b6021c18e816906120e841a486748033006471783710767112c45440199c5e0dc422385a7101600643bb43719026010c182830b07660dc40988e330e4a20121d9c043003e004c7fe808287071e3c402430786923022062c29301cd010e1c180c50085044e0f581e50592077200cc215041a006405083bf0f6d010e02187f2818b0c14183830b018a044c1848385076632fa062c30706160314271837f19da10bc66940438706010c208c4470fd9010e1c18043088e1dda1d9c42f19710c26182830706120c2c3324113872e0df420840c5860a0c1c1858f1f085e3bfa021c3830086111c3fd8e3f05be1eb2021c38308de0c2418580431906031472984bf00ee0594043849b060e0c2c223831d0f96203c6668aaf01de044c218867e80870e0c216804308520ecc2e6835b0c9e0c1c1848447063a1e4409982371ab510a6182830700ee104418e8cb906fa334a208c30706120c2c665842f19ad0e0e717830506120c2c402881307061e4c7298ffd10221fbc20882df0ffa0d6c1878f05080a38cc78744119ffa20643f78305061610a440a4383900a113440b84110ef21fbc03b830f060a0c2c6568cbf0706101c6344411856a10421d9c3b31ffa12fe223879087670ecc223880e8767112c1d987f70f1a0bdc05087ed0af6394c71982c3196d0ece26684bf076620342c0867b0d0215ec34343b387660bdc16180a08b9b111c40344298a3e38cc21444e3860e0c241858f57085e3cda1d9c3b309c60dfc2e6441185821042343c30506120c2c7ac837f1e411a061828307080610142178f008cf70c1418586c3197e10146644043808607aa332cf05085e3bd2327c30706120c2c6f5842f1bed1736182830706163b142178ec089c70c1c1858caf085e32c21d9c30706120c2c768842f1da9010e7178043099a008425f8383100a186440683b30b121734111828b09c517362e6864f049e19921d9c6030c0a010c30c880d100a133401083b30cca088c14585990b890ece0218619101a20141c187ed099a008418283090e76093c12285cd07662d92332c307061639e42178e648c9f0c1c1858db1085e36aa2e6c307061634a42178d2289c7033c07281731011010e010830500260c2c02186690e49010e26684bf0085) (q (ReplayFast.packedGroup 6 0x199c12482311a59199e72782371a8505ee6fd8e69046e35a20a7c17b0cce43d209bc14f026d0ab615e82ac8be30b1c2f846c3883e1eaa0afc15f0f7d1a8e25d86a2853b120414e4687803a1b0a2efc01d0d0d076e04681da878f0f1c7f441018bbe04021fec45909760dbc00d84bd07f912c60c384b0857f18dc677429d857e0a72403c16b12c91fbe3f788f28f8725dc6e345118492092c69d4415882a1f0a20cc80708321442403cf231e5210946a847c388361f0a400c889100224a23bbc7771a6d2006423820912091ffe3ff82c310011e0e3c18bc5037e3752402c1e51d5e0772401c015033d200616388e68fff23e41608a228df7321c37d47fd84fe09e44d747fb8fde23e423d88f28fef0b3c0ee47f38166058a3f8c9f70aee27e21f6c3ed14c1170e32585c28b93435c2e447ef88fa120453147ed922a25644ab87f5123d0c260f7830917b512de25b8d411ba208dc72647e99352259c4d387f512e51f9e31b85770b69124624889da81ab035422047879f163d0c19f8c4c8e3f191438f85510a661e1a3f2c7e5171e0df45cc47e5872e0dfc61e460f91c2183a3f1c1b51c21128e251848e8fc3192c38f475796ce087a1b5c5390ead01be037836a8fbf1c3c0cf47dd99321faa305c6270c151f6e6078ee706a23b723eccc1306763022258c15309611f5e19f8bcc8373374c60881b91dd51f5617281628fa734542068e108fa3013c068832a8f9f12e4823433986a22f2219bc33706722f523e6c7eb0aa11f2e7668c1506963bc23e4c29303911e1e39187ea8eef1e1c3bb82451aed1a2e0b8868a8b3b167482c47c7812a25341ee83b68f8b10e424747c38832362a2a0cb930a82333a2e2c62b0c3e17123e0c7090b811efe05785588f7b178c56d45578c36155a3ddc0010651025e00d80968b0f158c2c384b90b49180e387819a84f7163c13d45fd8bfa180a3dcc2e903fa07fc02487b28e5b42dc1ec459f8b3e1cb456647b798a23c9c1a58f908f6b190c31444318e6210c23d9c4b10341167e65c8cc5067e2e2a1cdc4770735128e251859f09a1040e695810318ee383a396c3470e5911ce2398a1c8f6337745c947af82ba054407447ad85d203e474643f18bc20fc2301c603091d1eae21384251e45106620e841f08323cba3d4c0f9064d16862d08d55176e0ccc6af45a18b420d2c1988baa8b432ea419f8d488b3b16842ce84d08f4f190c0f680210b7a14f439147a58a32123a3d1c64d095d1e862de85bf091d1e7e2f591248f372f44706834b1bc11e661a9833b17191e5e3a1839f069613aa21dc04f087518ce03480968c47188c31985508f2b2f9471e834b1c690b7e52b879505be2f8a3cac33106662f9a3c9ccf3195633023c8ca8d21c10dce05483728e3b186c15740d383421c7406981628f1f3ec41eb478d82b2054409d478b96d61e2c5e383511bc91e2e1a1834517a91e26095811f02c51e1e3bb8d108e0305ac38047859d1e093c6994783836e06d460947818ac613423bec25f21f1091e1238dd88ef712c40d146078156008a2e8c0f10ba232022ebc5d70c0d11a633d8fd2820b041423447798212058a3bbc243048e381a3bac85f0406221a151c1e5054607aa3b9c3bf04151dc61278ee88ab31564111476f840a083c4be41039a56093c11b8e7e81ff040c07f8022887710ec84b42e785ce033c0b1468d8526281207ec0fd0d1a34220edc1db020641d23b6c29f0ec51dae323906688bb10e422d845d091e00041bb40e581a20392387c04d0092058a1d6c3ad0e1e18223b4c6210232058a2a7c06d02c50006000854e81f3000407c47058002280a352c0011bf91a060008aec80270004009453d800214f2058c001016119a60008d608adb00042b645638002158a331c00112d918d60008a688c53000456c46218002198a2acc001210112c60009010894b000434044a180023ee224fc0010ab1029e00080a6891f000431a41638002058a1bac63718c1056e0b5901882ab080c102888480bb00042a78326800713142c3400182b601741ba815500022a0453d8a7f049229dc0558af7000629ca000c00100ba0dd40aa8ae9091e000c3528b01193e2aca247c249161100061a9800088e302ac334405d88e208cc118837502aa127c25086a5000601745534471947211c40adc6a506ea056c0aa447195820dd40aa849f0942000c02e8aa887db112c529437588de18a431083ed0c160dd21f6c3ed05ae0dd21e9c16911250dd61ba849f094228f4523847314650dd6238848f093e12941e98375071a0e0459b437596860dd45ab447189421294718870508e22c9c1cc8aac88e30e4c1ca8ab687db127c25083ed11e623b423888f687db127c25083ed096228ca376c62b21c1115e1458688873703c41ad839b0dda1bc438c83a30c2e115a3a7c53f094a0ba43f845f18af611fc2f841cf839e093c6c1409f84fe15dc28f809e8e8f082410789088e7717ac64145b98c8a1542277c58d089616e222ac47909dd007600e845500421cec3bd82090fc11cee168826888ab115400e472d865e334222ac4551a1e1944758826888ab09a416884548e4b19ec071454f809e153a2f7c57d0bdd097612e90aa8d1b376411d8da68127024c01142ad8ba60ab2277c0f10d1a2d1c5a94053813200ac029886a81f313bc4b54013802603e2391c0131b35) (ReplayFast.packedGroup 6 0x1b4113460789921f822e8c01d0d45060e0c1860681a705fc06945878c3a161a23cc4790ba11da601d87688a230a1c7f74137826e40fa252c69703fd091e85e81970c561bea120c20d10ed08fe0c38153094908f6288823d047e091c684423f848208fc68c45118f0a14446e4824d1a0d1f6e46e8925057623523bbcbb91d4216bc2d98f788ee30f641e18776847b090c11e82451a8d119e057821e869f1dc42338c791a25018e041806300c212821a6c7db069a0d3c60947719a821dc46e84a73913227e410a8a4a88a7114c6c54a6f842a3a1a535c201041529a6275851d06a20e7a513cb9b144e2572471c21511c5104e6bf8f8f08263df2419c83318a5280e0c88a0294c744a42628bde815342dc0544a619a7a093c7674a5d85ca087a50bc1d3142d02a6054842e94af355411b8e5c8caf0bcc32b4a539cb60ccc7304a478bbe43e251aca3506a60d247854a39849e1682198c33117d928d66148c3b0662306a406c80d121e25741068850929b20f441f87f510a120ae7408e288bbf3ec42ef409583a21e3a048c94d012202541924491892220aa512cd4d1ae60d2c5d745df8bbe13dc25c8b1694330074392473b8e760882462cd7d22090e3e1c782490462349a3abc8c511a507e654c870503f21d5a50bc4c703f5280e0fa86dc93df06fc0db8bd293cf230c03b8900901f203c48b49db938229144ef87f5148d272e1098205134927260408724934f234c03b884e812f1d8431080970185264e6ef8a170892263a204c56d081126460df81b7178d26266bf824f1f1d25f65da809918e51d9e32687c0815302a43b349779f62011c7134289838a0a2487c496b80fe020401146b180fe020435848f784be2a62358c16b0d621c92463c269030e054c040807f02d61c9405f84a4914711947de90f880b7016c0e2460f856e231a15ccc410c1e2e6c10982b88bbf3ec427b85df114607ea470c18f038922a60c381528c6b0714144863488073fcc3178402868322a41a088e1068e0d4c60e48e186823c541a48c4291bb0b1c47b423384663442248c8dd11c2124247bc2bd118d232e45d83cd14dd024e047809284e309c414a4825889a111c53547ef87d623da3e2c12701c5116e080821e86830d3c1a0834d1845049e093811d02c502de2d180b71f790f261e483cb1099102680a845b0f8a1022276c4ed01e515be854858b0ade4312251c01717bd10262b6900a87430e8423f847d12790e8646a847b11950e0e1d08383081210844b5440987061024794440f904a0b0c15b89e688070344220861d09450e8620783a11e5e100c7c2447388e6288a3acc7ef1465128e312862b0945134e2c582230196038a05bc0b709a61d8a05ac0b50eb125b668a824d1c3102ce059822292d7102c78d437f86fe0e5c7b14013819e004a28cc51919c91fce3f984968b3b12e426184c5013616724b3cfe1184a0e645c54915922a154a38acab50e2a3c0419f8f328bc30c3c3e1446d8bc211b248fc91f04fe09d44e4491f936609e4507491581420f52486c8c900ee2102485cdbb148d23ee0b98651095923e68888f9c8ffb23b4427443d939609d450c405d8002058c02e808f004501a6000816300d2008a0e1c1c308791cd63fe89f68a9f01a42a7432386460c9426187348f271e4c47c8b97068e2e2a47cc34906a6331247bc3ab02c51f7e1cb8c208e032ecc2138c528cf30f2c425443d91f2061c0a990d710e63f9438087af1fca19e486b855310e623e43ef90430c8a10f42328acc8fbf1824566467990e6435c47c818702a63f94380868b0f5e3f9447b90d708a221cc2a988f90cf2410c322843d036615c2380c65102e60fd43ef443d830e054c21e908b0e02329c68f905920b602da47cd0d708a21a2c3a889111f9223de47b8e9b06a62ffa47bc3470692300a479c669010523b649888eb8412243233cc9110cf215c4140827d1441239e2e3904b01cd1f7e25887de91cb00fc31048bd86a6306221dc43b077113a66508936800f13a400348a99b2a22a46278343183d22a61a883451e4922265e8833f1bdd13d6232843d9f7a329c21e843f09ea2c0a3c2c7851b79221e66a89f891070adc16189e290d735446f082371cb508d62df85630469105620a8418906339bc11b8e0290432084194482593ae0af4511466f98ea08dc64d438f9c9608dc69f43878cde0e1c1c78f2d0722330a2f2cd031646323a11ac5e50f4103f611a80fc882310444fc82c711c5104616084109047199c6ea48219fb203e20abc53f1a2d04de0ab81368fe704b40908162815f02bc3f948159d7a08e472246898c9a1a223dfc7bf1029207e0f2851b03d5207626583688cd719ac2658bee90373abc16c47d59b3e159c059c0b3015e1f5411045158a2a0dba3bcc2e305e20b243bc47a58592441228ac5150f490fe622c83f88c5318a43d9451b83a20b6228bc51b0a2e1e8240ccdbf102f205c74d832f1d45205e19d83471d211efe28387bf144920563df892e902719341ec42a79c0a0eda113c2a71506089a3d5c1d50f5501c603881e690233c946c084271f25202e109880a881310247c1480b8422221a291c80b0a45203e10688fa901b2034103821310c9203645f82051359202e40582070426218a405c9ab040a22f2291c52312b52026102821313111efe282850112611eae0cc84d08ccf))))) (q (q (q (ReplayFast.packedGroup 6 0xdf4795838520d633e2264c37f06fa37941bf838520d63232252ca991c190dfe2648cdd06fe227c2648cdd06fe35a46fd8c99094913262648f0b1eb60d2461d44c9807a0c646fd84e51eca093c7b28d69101e04bc1258ed8894b093c7b2443b8c561322216c2e90ed10e261c4842c871f133c1c743098c8e0c22130c62b04c10d9e315843a811f023c1b3419b809218ca0bfc1a1098a05fc25c84a5033513ce31a81c889e30b443bc428985120722034c18100d11326317858683f32c7c0fc43f1899216721c7c4c507e10dae0c087aa8613176c4dd42fb8dda318a171c64512290b7e04380f106b6043c33e86f10e320e8c30b86e4804f009c8358c93004e14cc32990430226003418a4027992614d429b817105c6038c3e882fb0e6e417c1b583bf20f606b46498b0b05922d3c1b585530ca6410c175854306022b3459c85a1071e13cc16f85270b3e13c454c84d7146a00d4013837d0611149e03b875689e7077c3d2879301321f92171d07b0d1605c406e8c930ca6410c17182c91b4613cc0f242fb8ca60bec83d82c919260344329904302e2368c39b905f06d614dc83d82e3208a149c0f2442981a219a4214452783be00ec37a44f3807604bc4794441807e412219cc60d209605ba19bc52708820cdc19c44418fae37b2193c441087e13cc1934343976e0d0c5d446419462190431d8a4a946327d431c89f8945f093c79947f783d61fdc0f249dd892a104a4dfcbbb137e363a4e4c1ed114526fe1a98d848e7708ac36b445b8bd61cec641845a907b3cfc623833f1efd010e328804282a7061c0a98ddb009201343c443f18b360fc2407d11101851e7e407883c8deb1d9404b462391d229bc416406385d200ec03141cda1fe440c0e642e985d20b8c37a862304150fee3cf83fa8d630074358469f946e28c44ee89bf0d3628ba313c1f703c915ae00e807f139113e60b5801d203e272409b413b82d63fb409d42af855e0b9681f80cd02d600743588de8855f2b0406e82e5018200740b580bf01f62b1c034829305161a04263860301260b342b582af0c4a189c43684f90a2e07ac0988aef07aa0cb22b5c28b05220a4c0b584d30d3e15ac2e0864b04152b1e560828b158d2b065608ee5158f0b342b74ac182d603040eb8ab7803a1b7a2b7c0fb0ade0aaa1dbc091076d15663fc903687ef0fdc80a904484c318741308558956b202c45b472ba11e1caa541c52101cd18a67fa8a8d0c5129de1ae85ab0db51b5e5fe86d71d11291e0ef8a468daf0d4c73f469188b2011a25ac6d70a8a1a4425a910880b7016c0e4493f9402317449f8c26940328041a4834b1f25280679983531e51145628a801b0d4922a613484e5115117ce03c812b026201fc0408a8284d30b5c03c80810c1a04c4134807f0be522a603c884981020c6236cc3170c1516ce5008a771aa60e046a543118db20c42037ce3100de04e221dc15d087516be69c85b30b5e3862381d00907051bd645481c4894712f425c84a322511bce2f590d5215d198e59c87e5067a0d2477a8385197112ae25584ad0ca20f5a305cf9f100d16460f2899b03ae0b621cac39519e1115e78b8f0307023c4a216c3930de90fd630f860a872b0e546028f268603212c32885510602130442443018aa60eec31190d710e610b422b884f109619441e883f50cc62114421883b063a112c38188470de60c3c38883011a4a3be222bc64b208620ec2a88537108a022c29585530776211c223859108ae20f2559c01d0e3d0e561ca839319e92abe24782610e0910f6223843c904b3e740f543ed904a0fb2554cda506922aa22f0c5e110012ab67f6817300020f440b9904506492aa61978c32821f059403b810e953302bc54c8bd48ae718742b94aa785a207aa3bdc48f04ca1dea540ca8117e239bc1a58e5894c3093c7014a3994c2372a38ac74914721c5254cc33d1be12a5e2758547039d16965c3800917f510e621c84f30ad21692541c2690e49127e08d849e853f0a7c233427b889a09ea3e0c4e70f811e060568af68a2f13942df85170f0103e607c832894bb0d241a38bd480e7037403947e58fca297253fca7f0a8e361a0e7c1cf1d16386c11b8d90800712e40014073808201ca540ca8117f20d0c5f54a8186a20d1472e49ef8122016a430c8190e92091438a482393861fd44f046678cce2184411446188c201ba1bfc37f070a3c2a1c7c38f159922265e383531bc920ce44488328e1327bc384488995022a3c19e8a82906720cc54b88891c192a5e057823917ea0cfc7304a8f973e3172541cdf11e9a08e47314a8186760d4c0578bed047230da49acf93111308e473e48059d5e443440240af91120d4c19d8bc880af0cec1a98057185901b60b180af00d90e3e49d844b126908ce1c78daf0466373a3ecc7d906a60cf47694a7f9c26362411b8e8294f7248447e820d107d221e101888a9107220c443499193222de253bc39306fa359a52ecc2518360e145c5479f8cbe1e7a2acca5d0ab11eb63d68200924b27cc4498209130d23766298bf504722f4246ac20513052176067903e8fc741347e647098fc6315229ec7230e1214f23adc4b103451bbe0aa885c8be705ac392439d873a17cc377875a8fc302fc11f4785836e06fc5ce463383e618ca351c13111f106be7368edf04623802002c1af0009089e861823c80db) (q (ReplayFast.packedGroup 6 0x225c44a88690b1e051c3f3825b04b2094c12884fb09fe031c01a80f2850705d405486f1029a052436786b90dda3ff416b866d0506225c44a886910f231146e0854307b2061c851428381520a3c0ba866d05ae1b0c378814d02921b2c35f86cf0d721bb4139868b042a051c52489e1076242ac0c38a3f216e174424486a107ea27ea0a6c1750d8602a415b82c314e619b40a6414981520a3c13982831ffa0f4c0a4428381520a3c37681750d861bc4139864105de05a444b8a7310d21fd443c8217859a07ee0e881e2829b0c2c10a8878829336b45214147815205d410c821b029a0b3415540a98d86052433581470bce02a20a3c6c3029219ac14781cd14e61bb40fd868b042e0a4c4fb87f5028e273a10bc28f039a0a4c36181490cd629cc0fd82150dda1a2c52487f5028e27820fdc6c302921bb4539828f0cd607344348293112e1fd40a38878829b053443c414982ea194c328814903a2062e7d8814f87aa154a0a4c2830dda194c3228651148a27040a487f513bd052605488f0828f02a42f385850d8602a40a881750bce07447d881490316187c32082c703da079403a814708f207ec236814e83f71e3c0ba414f9c76053c7aa418b8a7610bc672859082a3179c3f885770e7a085444b414982ea074482a815102ba023420281e4815305d40a482db02921b0c0548175139e21e410a8af513c1052636186f1029202a420889f913c629340b38da10d9e1ae4539817503a207343b28fcd030e063c0ac89c50762086472a82b2829b08544f040a98dca02a436181750dda21a457a868a829309cc14740a98d86095c3788147015209d439a414782ca059c43f40a98d86086c15d80ef02ea07b42aa814910fe225c2c7865d1b42370444e81470da21b2c0c386170baa1bdc35f90b711220a6444781cb029e0e8c3b281fd07760f0c054877e829303bc15d86c30aaa086c0ba81ed02921b44365814d0dee1afc0a3829921560a6c0e5814f0c2a185c7d88259030e1d940fe81fb015205640c582150cf9062e51f8a2d08d60f0c1d14149843603bc15d86c30aaa42843098149018e1ad436286f706b2062c6d68da1148a292451d84c10b71062e36181cd034a05d40f689f71b82061c85b89eb03163b0c31e8af513e9062e296852f042e1a740c5435984361b0c0ba86110c2a1754177825913e22bd40ba8187216e27ac4fa83c706b20f5c3bf89f28d6b086c15d80ef02ea0a64855829b0396184430a82ef04b227c40c381fd03f602a40ac846b13e5155610d86c302ea07b435d86b70d6a1bdc36086cb053242ac14d81cb029e184430b8fb105de27ac43f83c7010e27d41d1853907761552309c65d04b627dc3098c9c8de30a3c14981cc8dcb1b0c0e686e5149a0a4c14746e593f2059c15d80ef0c7e09fc17786cf0d961ae435f86e5138a1bb60e68287051d1b960ba821b1b820a640c381cb0eca29ca361c1cd051a0a3a345c9af042a270a33ec3c713d519ae47788e3105d19a600d8a1686170b0415b88ef0cda2782147c1c9039b0a3c49b81cd03650a3e0e6828f05fa0c2a0e6c28f061619a414781cd02ea0a1483b889b0cd619f43fa89b88cfb22641098a4a8cd7270c10988688cd30a3c0e681750616226c1429077127a244c3fa891c851f009c1478937051e375a329d04302e918d63288550851f05d43289042839b05d40e6893b112e084c1078a4913fa27da0e6c1cd050726f40ba41cd877e0c2a0bac1cd004e07341478895101224e431a8a4b148605d417e8fcb14920a0c16488228c6b226c0e6428f839a0a3c31a889b131918d61478859042624040e6863512e20b2467b4635930e05d417e898b05061fd44b1428f839a083410388430c6a0b2416988791132194c1478283112e1fd4434465385fa224a31ac20d040e210c67b81cd839a18ce31987c300862492319c1cd05f61f0a191c3a7064518be5688bb688db296c1e1441d883610744df43ab804e0a521c4c2e90246441446281f3014e08fa1bdc159075611b219cc3891ea60dec7b941af835e08cc19c8755046239641c98e70846b0ba411a8584860f0c1c19e832f180d0c1e1838ec08c1b350c5d383531a810d8e1b1868e8b5f10844df45ad93da284428f8a0c8557074415581590e5516762d785ad1b85161e7e089be8a8714e445a4527857621da28ac5f90bfe12c2267c3a719c913261c28fd6892b0e3c268442593ba1254212840d1f0511c64c28933040a2232231c4190d8610542118f8e886703dc2318b631d250e4622c8ec90a290d0e5128433144a0d441a141a79932069c1c883990486133c2648471007e150c5fb8f711c06092c2938ee08a87090c1c884cf099211c401f8df107323d2c1258ed30a4f04cc03e82390011133e7bc8bf71e9913261278391048629845fb8df088e335cc5fb8d5e834f069c64643fd87fa0c64006800f0cd5069e0d38471049e31d2238c4c919ce0e3467c904b1a0200fc238406b80d6024c1b644c999e6090c5fb837f99a20cf45cb424386fe0df41c2810d198a1324121889f18e911c611c824b193611c46594243849e069e64c8d00821b0dfc1be906b099e132426f85271e661a8c6aa8035049208dc1218ecb1cba3a6c0ef8e370ace04d48888a5122520a5c0d3810c8a4f0dfc1be906b0992149c1278d548a4f1a8c26740839336020a267c37f0702) (ReplayFast.packedGroup 6 0x3fc469a4127998e08d2047cb0d03c9015e0b58057011e049c44f8ca91fda182c25c8358824f05ac02b84ab15aa023c1d384fb02d60074358807f0102000408c8724811f015c047903f100e033435840e9823a2b32047c05721b205ac25584ad0c3e186c57783ff1ffa007405f80c1113e161404983b9011e19641c18047024e03a4216846b03d1049e44f8aef019e037448f8818811f030400e80bf01260ee40b584fd0866023c038c67b02c5015e24383f700e2015c172411d9552047202bc16b00e20074060813300ae3b9436f81d70add015e098816b090e101c12e807101f6015c06e812708ce0cd41f386630151047608e833d0676308a08ec8bd1df901c612e816b090e057c1758ffd045204c4099889f00e203740938467066a0c1c1f38663110501c60388229113e04cc09880c104ba057c17584871ffa05ac00e87af01d23b9436f80cd0682129c1e3881704c60fcc08e83d684c7247c226843c823b171420940718452227c08e81330262030412e815f05d63ff40b5801d0ff20d64183888304c61b7c038866284c73ff40998131018202fc0b580dd08ce131c28b422984ba05ac243840702be3ff481f8fed00ae0d0417683d70452161407382eb018a1fe46638263046a14e40d68301100208242238906845340fc06686b102d6121c203825d1fda015c11480bd207e0d0417683d7094e033c82680e71ffa167c18980cf080e0074217862d0aa10c4e13984bb06d22ce451a83850d3d015e18a83131a4a12e41ac80571e820cf462442ed85da40fc067904d04ba05ac7fe82290b0a10bc28442f9a08240fa176c9b1207e03340af82eb090e3ff432680c5078e25dc105425d9ffa05ac00e825d0262047444f82ed06b212e426187f906821d9c49f832305ba1e72176c25d113e04cc0af8be905f20bb402c42f9913e0cb4098848702d6037423383e705ba02a212ec16b090e101c7f682f9159a08a681f80cd0682129c2438ffd05ca0f1a0afc48702d609740af8ca91fda101c11482f98626349425c8359107908a67fe848704ba42cc0af8ca9207e03340b584070682129c11482af078e2b32114c3411fda08a405e8a0f05f2123c2d68ca314190be6508857712c108a63e783591599057e2438ffd02d60304098889f087e0be4260832d02d63ff4243825d21660304098889f087e0be42608ee501d204cc02c8be902be1cd4157888282bf2ce40998be902621504253848705ba0e5c7648c1f02be08a452944c181d2033400e86df0f5e0d04253832314520f1a21fc487098210fc09344c1817e030400e816b01ba119c04984c7113e04c412e90b3090e0cb41f383d705ba18ca12ed0b304b9049e0b5801d01ba02fc060811d024e024c0008324880f13f482680b087ef05ac21f83f684bb121c27f825d01a2110c8928ca90b36405212ec4c104e6121c7fe816b1a1a0abc06b82930a5a0574058842f0a5e111c50d8885142626d449589d30af6015415e821b04ba101c5f9452f9422281c50489d10d3626ca296d03f0a4f04c45434517998e051c0f444ff890e3ff40b584ff1a1a193415783c7019a012c23344ff890e10fe068801d02d640fc23380bf01820474025809300ba0c9c262901487ef034421f84430b360fda260c0e705f234342928ffd01ae0abc326848702d603040988133113e2adc00a83c720fa05741f983d7151a104e03883b887e7070c2ac89bd03450416293882c81d703ac1f9829102090fce07583f30f2226621f9c85b01d60efc88342f982d61762082c293100103ae4cb82f9020a03ac01383d685f32004021898e81d703ac17c84c0820b265c08289b11331041642d841312f641b410989048047008c1f9810489f71cfc05444f3872e02a2212c63920a10bbe14d82ee8817102c21286f9137d13b611b86d6898325ec4cc8413842a216a205c425082626fc2058d78885316dc6fa830085d30ba4214439185d20e42250c2e90a9d127e1748628891f0ba4556447985d22aba07cc2e901f111b6174877a88d70ba424f446985d2239214fc2e9053d119e17487c488bb0ba428b442f85d2119a036c2e900d91026174840888470ba43f9412785d2049a04bc2e9012d104617487ee880b0ba427943d385d21e22034c2e900d10176174805c878f0ba441043a385d217f21acc2e90f750c2e17487a885df0ba43d942db85d21e82158c2e90c050aae174845c85370ba438740d385d2034a000c2e900010a661748704851f0ba435240b185d202c2141c2e90ad9096e174856284a30ba4310421785d219fa0e6c2e90941029e17480a682eb0ba4247416385d2058a0a8c35316bd05360a68065150505360328181010211a40c080650cf605ac05f842d0b0a331c26382af028d052621185ae828f0ba42a781dc818f028c073405980b2300407383171d320d2c75b40a9818e1b0c0a386c3018e05244fc80a902ea1bb44d782170fea273a0a4c0c701521b0c7fe89f2828f1bc44fb40c782ea031c29c85b90dda05d4063904302ea02a4378861b0562031c32889da81e7003433440c782ea073436186f1051e09cc0d281ed0dda05340a486cf0d661ae43a2828314e60544079868b042a051c524865d04a60ec4128858f018e00d43f3825989b213b2079c6c30de205d40e6828f050629cc0a8814d02921b3c3a286b90d661bb413981a503da))) (q (ReplayFast.packedGroup 6 0x1bcc03583d90786110c1fd858b174a12f42918529062e001a07fc76100fa03fc38e90388707192c40940a18c9602821bfc5390a6a14dc4018d6c86f30e1c05442dd86a60b7200cc5d30ebe00621bbc4df09690dce315843907710dbe2b381530b110da6067870c86cb16142bd89be821b14941e1403781522d941bc90f7102d00d60868d8c805300dc01a8028853b072c14e4123875e048a1b1c2431f2d0d8649b835f92b211ec4a243598492092c4df435584be291a19ccbcf06a23822122c2450e75020e01e8082866b3f7c27d85db008d0cbe2ed836f09f50c9e3d78200864b151c121402d8d5200b2191c5bd023e15f42bf8696833b06740d643158f0a18ba189c373015105d62fc85ff02e90bb61768775109501460558360804740cc028802286230b24185c79f0a4620343fa8a7a861305fc0d640f9863a1b841aa404f809e017683580e8809f192c027805d08a21a8c03190d31229017600e859501f201746ed404f8c96013c1bb8550809f013c81f8dda860f0c1c1a4834718b50c1e798835318490bfe52e888881f318942cb80f885ef1e641bf42d785ae112c45c42d7942a22b4104899c85ab086c36b42bb9312382a155c08100810a6e41a8ea9117501b619c8456809301240364269872e122a112ca6f18d5057e476820f11a9041615a821702be237c10982110209085e0fd820a82bf057c46482bb1235057e160860e82a7054c16790ec82a7057c0a986010bf60b3c2b38225002e06be07c80e882bf3ef4167876282a7159c1678225001e1ba209ec2cf0ace034c6e6412b8962067a010c1ed00421a5a016c02d0e5d047e30085fb02e9034e06981c905ae0b5408f83f5035e16e409e820a823f0b5c2f940d3823e034c0d6815f05ae07ac098808103c6266c13485f90bfe00747fe867b07a604ac3368af5216e07dc27483d908f208ca095c2d5023e034c0d68ffd0851047e0e280d382be0b5c0f5812b023e02040f1899b04d217e42ff801d0a2a054c14d81d503e607d43d380d3042e05d40c7843a8537067c23684050139057e0af81af85ae231c0f5415f85ae0fd42dc82d502be04f616b83f50b7222a41348ffd0cda07f485b8201027a1e341c480a301520f641e181ae851f1d542d9824902dd098e81987ac824b049423540d383e6034a12ec29b0341052620a841908c605246bf418d99ce151c6744123864e0c92019c64b0afe00742f7402d8066048c016818c82472a4c016c12315360d240164123868e00b60168a85005a0d4c590405d809e005c01d81190246017202fc001061500e62cb825c806700b45428313164100c61cc80a8805b32641318031005a00cc551824f154900b6835802c8067227c016c263006600b45d0802d0066156c131402d80660a3c01c802d0692098c02f8b68851f098c592803316360aac587803115560bdc1d9812f051d0bde61a8262807300e454242ab87020d7a01cc03304c6156c01980391529017e02f8b6e80732a7c131805f007229e202fc4e100bd05f61c980a880bf0e4c1888482806700cc56f826300662cbc02f878102f9017e131803300be0a3e582824b15bd017e0be8033051e2b0c1318307162a0fa437f86e703be2be402f8b11161d0a3e0198bbf04c500ce0198a93031b0d2c5b6403386922a7c155826308360cbc1a48a8902fa00cc24e8a8b16220e9c26784c30fa234d4527417d80622aac0188ab100620d2453840338bea13341a985f6806305f41318583006217b42dd84cd0066157420b83350e4e1ce4125869904720bdc2e6876d0bb900c60be82630b0613340188619069217da018c0330aba0ff42c085bb093a06343758673070a00cc2ae8031049e43cc147864e806700cc6928618806700cc17f417d86b213cc1b28363064605f41ac82630706227c1848abb15a60cd4393873904961a6411c860d157a1db455f430984c60c8c1b18365113e0da41ef8309049e0c52184c17d06b2098c2f48399066a1c9c39c824f0d322b740238a37061228ca1c1c3df08de227c1fe8315049e2b121b2c3630646098c1b2889f06d32b141278ae086cb0d8c5fb8d2516c20e0c548436384c60d640be8323161e02a41b18b1507322c6c03a869103c90d8e1f486fd0e2e2c641b185ab16410d8e24d844e86470d641c280a8851f042c220417d84c60d940be855b0a26227c58d417d86b2098c1b4828f02fa227c0568363161e447419183f90ad2422a1b1c49d09b62dca0bec28f078e107c24e8ac307fa2aec56b8ac514ea0d8c0be43c79632227c573824f159d0a3e20d8427159e02b41cb8033061a136c24e83c7094e15ec3568b3b08b23b2414743c789b6127424c8a3d19162cec0c686eb0ce61ab487985e716610da61b483070066106c5ad82ff872e0bfa1b4c89f1a4a0da420f8b5a87070cfc59643699a4a2b2a1b2c263082e10841b2889f16310d665b78a9f06a62dea19ac39909050c8e1d38c8b103a447218acae115d60ff4572431386a62c62183c50f16290bb63a3892d040a25fa131c26317010aae1be80a884c72bc41318b2915420d245b8426384c641ac55c42639542098c599833d16e1098e55084e317ee014c5a2425d9fe6422c0b9864d15de0aac29242358ba627520cac59908a101b6026819500d908a610f8a7d044107a688284fa82bf07141054071803a131c0e980708267) (q (ReplayFast.packedGroup 6 0x31b41ef840a82df288c1398585051605bc4db412180ae034c09b816b024206ac2c287f905160a4c496825d035905be50e856502dd06ae02b80d3144604dc0d58293050e28844db87f5031106ae000885d00ae282c0698a230af600044db8295055e275c10d86d70bd608a405e419b936e0a8416a4189859a275a0bcc001100d05be58e869b14290566000815a828f0004073413b8fea3fbc4db4137800204da097c0d314450496000813a823706fc0db8bd68233017c0bc8776816f259c05b40d18002018a060c0d30b0902fe0278552816f2e543ef8c56812721040c4885680d30b44003c4f90003001c553801d017e030405b809302b201a40b5800705a241fc22281ab00ae04c44b5800107860f645d280d111520cb2068c58511660d847ba40b78232001c16881cd05e901a600387e1154d001e05b80070fc206ac05f80c102d607940f5811b00d22ada05bc0070fc202fc06080b7003a024c0cd8064816f04940f54007800e01960f1812f03c9001e05f80c102d6001c08c8070800f149c00380c102d602dc097816f03820c6425d81ad028e077406e81ab00ae05ac25080cf01a2171c03241c18a4e02dc097904b02df001c0f440b7800e4414293805703d643ec06984bb109202a4207816e80d301c425080cf056101962b8891100b1001e07d80c102d602fc56080dd038201a40d582af000e0a5416680b700ca00740e6809300ae0fb41ea8c2e83830b340f140b7803a02fc06080fb1582073404982cd0fc2066c0f040658cbe01a405b400781822b0416682850ade001c03241afa15a1d420d5c1ab017e07ac11f81c48357007405f80c103920494049812f038a066c0f24119823604640f5416d8c8605b20d4c00b048d06661e081988343054c181419f89ca319a0ccc47705bd063e0d5825883030bdc3d8414b83021172051c76f0ddd026e1dd834c80d70bfc3cd405f80d6257c4ab805f00ae009c42788d312b6059431c8949055a42c4491406b92ae1c6c02fc8b112ae017c02b88d280bf213c035895f12761ff429c805f20aa07fc14e892280d724ec0858931109e255c4d3806b0136250c04380a3090a25244a9830f0735028e47d89568137213c4ab83d1212223aa035c84f12ae0f044d8894280bf252402f88d30bce0234054830f134e16142bd806b0176227c4df406b88fe179c2c2857b01763cbc2c38cc880bf015c4ab405192161d62012c3a707aa118401284a9094e017a01dc51f084900de41f891b042a2482008c051006e01ac0088287007e0422008c051002201ac01b8265007607940f5809b007e14e4060881f023e0e8c19a406b818201ac00881c5007607ac04d8051006e206c40f85a3014603fe86b8270814700ec0f581e5001a0a94008803f0016192c0d7406b807607ac16780110c8a07940068af51b321542008c09b014600ec0f280c101fe075440f8011216e00ec006806b07b502d619183e2802300ec060809b007e014407f881f03ca07ac05180370022003c132818f0cca047c1d184fb1a3e02d425e865f0e060dc205ac19903e6097c0e885d706d615cc06f80b505cd042630480e881ff014401b809b050e082a04dc051050a00da028c03f068200dc0288109035209bc01f81c301360b246ab409b801603fc04d84c50651042602881c9006e03fc304846520ee21ba07fc03f01d1014602880a3807e0d02028c1c9006e00fc01d800b019e01440518fc7204a09b4232861d0c4a04ac82188b1036620643a4859f045609fc3df884101322fe2051c051039200fc01d80ff06e222c42bc8eaf014624fa07fc03b1d5e00fc0e180c1039200dc01d800b07e2067c04ac5390b72207a028c0370b3240bc02880950146170a04ac03b1d5d014601b81c904160254817803f014634140488860806f00dc02881c880d71fdc85c8c8480a303740288173006e41b4060803f007607140ec81eb03ca207c0e881f320361dac6db816280a300dc01f803b01fe052c0e280511a6216e414680c1103e0762028c0ff007e00ec0f28037038a07ac028814b0022003c006828d0182037406f81d903a207540c981f305b2058c084806b0342070430284fb1a3e0de20ecd0f901d101ae3e3806a8383139c24a41a1a24a422c03580b506e5052e07f8293006d03fe0e48037807600dc07f81eb059227fc0d982fd077e1fb207fc037052200fc07f81ad194e03a207fc03f006e00ec1f080e9194e0034005800f0022037423a80ff0986044c36a80a91166070207fc4e703d60eac164821f07c207940d081ad0616075485b84d101fe0cac07440ff85e6100c1c782830c4e13c201bc03f007600440f581e501fe00dc14a80c1041607440ea82d90646190c3e0403781fe082c01d81e503d600fc0e881d5006e206448881d90b8d00de01d81e503aa07440f5803f194e052c01b81d98022244406082d90c8617ec0b6c57f0a79052e0a589110b8a0c9a0a5c03f007600dc0f240ff807e002c07f81c30342329c3038911103103fe01d81eb007e004414a80c101ba037c4de80e90aa61c7c63e82d90546058a01bc03700b101ae1ed831280cb060403280ab0cc2037406f80c30b16128434084cb098e044a032c14b01fd001e032800716161482003c1d920ee019401d8fcb030203fc09881191232052c222816d0c3a02ac4508163047e024c034828d050a) (ReplayFast.packedGroup 6 0x3b2a119cecb0466094604d8ee0848f051c0734007800e31fa119c30d01523bc412183931dd600945f4422389ca06820f4cb9119c60d2410c8c6f03d233ac1278c8883d332240f58cbd09ca0864637836f046e325a07ac0f51aca0d2c7164151985e0544615833b1885033e067814781662bbc1ee8218819f02cc57783dd028e0a4c148820b044607a40a382930522033c81780b3003a0a9c08681e50a3a074427283230db20b62111c14705260a44067902f007a082c153810d0dd214720f4c14705260a44067902f01662bbc1ee81e9054e082a0f4c10d046502d640f80b50646408205ac0b5103d051e07381470f5e11a2067c1e90166413470b80cf01ce0a4c14885eb08160dc2067ce170fa902ce1238189209a088c47382470516007406780b30faa132c25e85930ece125a067c00f019e05cc1ee422391ce091c0c4828b02d60abc826842e819f239c1458247019e0abc11440cf848e239c14580cf0b26088411191111d5d033e292849311ce0a2c123800f05260a4422d8c7f019d003e128800f0dd2192c3e64251848e239c1458d9f04c20c12123c01d11ce1f7412890e1048d09462de85bf09ca05d412d8cc70ff21342123c8e705260a44145886d048e227c3ee83dd02e619348268fed05de29aa123c89f0a4a091a126c8311ae5075e40281e503ae443a04fc09f0151091e1e7851c847f08fc6138ba9083e307a120c811083a35aa086c3bb021908fe20e8700846b05241b8422d804a03a208dc11b219508ae280850500bd08961218b5c815f02bc2524219913e0d020ffc1c900bd07a601f807c83c300440c1419b833625bc120819b13b107763a1841d0205076604181ea839b07344df824b17390736124824d17b105960b48167106d04be4648205105904465d4823717d501b61e18ce500d9041e008825080730f6401c40f182e60ba205cc3cd0151007e00f83bf0171007e53280b901e2299c00f907713ca1fd452f812f138d007e00f8019114e081407540f1913602e61b8801f803e28348368a5e803f007c0758209114d007e00f81cd07de076200fca5f003e29940f086cf0d7202e452a8d711e12271a00fc29305d6229c00f864318f6171c3d7825b0afe1a1c755401f817229540ee88f514ce2d4c52f86cf0d1a1ae44e390cf030e007a05cc0b90526165c1658a5e817302e40b98a5e8173297c82280b914ca0784368868303ba23d4453810714ce406c3b5846f14b203c405441078bce411405c8a6503c21b3c35982530b0a086405c81dd11ea229c0b2811114b2176414389c70fea279408385e3056620cc0e8805a83c318fc0ee8c9d11e9077602b8a5e83b309d44e341cd84fe29920c7c2230f7903c6078810e823f047c16c4045808a063a0ccc0010881050e2f3836481af0b3400340ad8ec2094406180ad02450326064833117f10326199834b1cc500e61e1816e80330064468805712a9006601c894f0192017c2c68947089221340b2857912aa006449782c104fe446a064c9550192006449780d715f9032601c894f128e0324223805881932bbc2378019125e05cc01c894f128e213414589170192111c0a1895d0ed624e44a8807701e210d46b74143858202ec31d8b530af61b3c36886cd0cea1acc38386830e62095421581150be20c3c2e78544807325540b98019125e050c4ae8199163a0f7c2ec827308aa00e44a8419992aa0064497805f04fe06644268955003224bc0a1895d128e11fc1628b530da21a0c08a80771271066605d89468287251c0a18199089a017a0ccc95502e61dac4a889390c8e00644a3884d163a02ec0cc89410e9e082a0a1c84d12aa05cc49c80770ed6254408582e9190a406c3238947039a2c742cb826b072233641ad80bb128231c40a18408839b25540b9876b12a203c4426893900ee406c2378019125e017c0e3c63f04fe35ba067c81f041500667e58655109a059415a82d30592257449083bf00be1fd448b8285019e405c80e846f017200620c6c549013206320e0c00b002a065c37d41ab8c4608946ce419b9f5e25d4104887a8313004403ec00100f905be03680a882b70f942dc40518ff6014201dc16500ee00ea0accd310b7104ee09080d30273048402b835e826f000417c412182020e84466848112950406080812108fa2512097c28505f90486467810188de406a07dc215119101e6000816b0ad601e207bc1a506110396000903e80f300040b58057026e0ad450580f701f61c843638079055e275c0808a1d194a11bc2448a230af60392080c65b2156086481789b680f303dc000815b00ae288407d87190ea604dc15a846f00f2288c80085d3031103ee02b812f00ae03dc505800102d615ec07d846f02420abc4eb813b143a0396080813901ca015c4f982af141615ec07b8137056a00040b58a151c2e275c4db90ed043628ac64a86b7001210c209cc0570002071c4db8277018a24b2080c05713e60abc000816b003a26fc09c822d0dae385c3b1821f085e0884114801b098a132c25e810106da0dec1c5413b8e8231b450a83df163904e60008057055e275c07b8a0b038e26dc10d86d70bd608a426e412180ae03dc09b800102d62884166813b13ad03ee0ac80f780ae282c09b82b5000205ac0698a230af6048409c8ca501ee03ec50e8473046a275c0b7819b051628841ba875d0d92)))) (q (q (ReplayFast.packedGroup 6 0x9428d80b4804b02d4007801d077e01b4167802506e102d60f580a1877e003c082800b00520efc007808780c2078a03fcd9306e101b6008904900160074074806d0516329a036c00f077e002c03681050b7a0074074801101e6035403f876102ad01fe0fe81d1023e0182036c01d01d20efc00787eb010e01fc22f864300da07f2043c7eb10da007407483bf001e42dc7d88ca703a21ed4009407f8b8221b43f5859704c501b60e88012803b002c145806d0016003c1df80cf016605ac0b9801d18fe0f741da810d02a1007600e81ea80db0efc0078147194e42dc00783d7001e06b400c8a9d019e05ac03680bb06e10136036801880270ae416c806080173fd40438fb103aa42dc2e3816d0016187402683bf0382004c03f404d810e42dc0078ca701ce051c074400b893e002c00b804d01ce03940614087877e171c5468ff5010e193402b86890f7207540b6807e810f003c1ed8a8d010e1ebc27b8200810f003c123832c80c31e0c0304081843e088400b817680ff053440f4075885e07dc14c406d81f6209a007c64b0aa21fac32585510a6e26f400780110002025c06f85c8801f003c374864b0aa2181c03a830100da14dc1df80e90fa2038c0b9892c801f192c2a889bd001a14cc303825900ea0c040368553009e044c6ba880108e2232405d847f0082003c4be407580ea181c4de819c80eb0a2c0ca406f877a02a2036c553137a08240508903041201b404383bb02d22acc487864b0b921544139852b0e521b4437b83a506360c74135890680db0b0416188c301a6243a030c20b03a200dc00c80070a9a151c2a581eb00ea1f2c18680830152034c09d8a270ba60e72022c8bb00da0bf4460806d004e22fc31e80610e9a21d4022858f051a21442818e490b6901b645d8875111a015c46082b50b1e011441c816711563924226911a80c321d402288c1056a1b4c030888d1b42059c45d80571071018645d887500ae20e435e8685008a2304164887d043619740a083ff115611bc648404584f22302015c1f30d0d00a60158001025215aa011c045005604d400081290052082c0ef808100fe3ec4030806d0f460f0c067802280db082c7d8838315e5018e55a880b143d018601480450056082c0ef8fb101a602a409a800100ae0f0c1ec8061091a2dd409c4061818200aa014c02b01a600a414980570cad00a61498028804705bc196806f0a32008c36a40298056034c2c2802880bb066c4158ddf0fea2682014c02b059a04a4014828703f20712014c02b03be011405480d3026a000409481cf00523f7402e83d88053147425788cb14da0e34014404585a200ae01582cf006641ac002806303be376c0e28045065a1e2c1a18355046e2a02022c1c507ba0f5c3238fb111ee1e5c2fd80fe805700ac835800500c601148888061038a0c84232817c80c307142328714808b001403181df050e0b64022887321ae01842f58ff280c33fb41594045a222077c00280f1092e0b64143906b0152011402ecfb11bc501161e183d900da05bc265818f1c6100d605f804280570a3400240298aee114a012c0bd0ec60772002c05d0152018413080b500c600140148035004a35ca014c1df00c6177c304800500520d4c1a3906b175100a65d98d131a3a346c6c0802b03de0112002c1df00c202d4002906b0bbe182405484d7005201ac1a08795030a0094347867701da03dc1218f9081ef0d2c0d88e24800b177c30480a920d6135c014806b06820c1c0c2802504861a3c1a983470e6619dc5f0800517b5018603181df035a0c545de83ad153204740da81b7007a1ba462e81ad023602a46ed8c7f027e090c03081bf036e03dc12f823b17810486413820d118502d603180a9024209b40a48c7f0e120d8c05a8019017e017c15d85ab06a6316205ac547016a384c1278d88829309b4090806303be1c240a4826f07fe2512137c8010fc60dc2136c12121ba09b41378f2b06923e2a137c35306963c8a136cc4d18aa0d1c61041218152048408d83930702264463f8243037e06dc5e542618cf20f241de83cb1362211205acf9b1c36317c0da8120803b007405a425d803a0c8a011c01d0045004e00e801280e70074039416d803a05b212dc01d0805035600e80d484b3007439141c3803a19ea0bec7490193168411b80c8826337cc4c0409b982a001c26a817d180e04c45c4809b0a8e2f141ae86931fa213240e1417d84b604c604d8c1502fa30440548131180e0df41168c0a826305f46088bc501064374098825882fb305404d817d180e02a41c081c398162fdc0e1417d82fa305212dcb8909e6305212cc60d049e305a12ac2370c19026e04d8c0c83871f64607415b9d7e08e4723412b804e0bb2019c55305c600cc2548b4f009e034c6ed815b20d64444322904310e604ac0e18af70265056e171801d0e3e010a09ec27d04fe017a019c03307ea16e2019c13d039200ca09ec0330c8a056c2fd80d31bb6410c0e280ff850e1d6a019c15b01a6376c12a82d304b204f401980fe84b3034c6ed8255038600f4374815a84ab19140ad85fb208604aa064c0c91a423972019c04f0066155c4ca42538486316a128cdd1178a08ce1a980079de2001c1198252834f02a419e81a684673bc412a8c1304a22fdc769833d1dcd001e6598259000e08ca12ccef104ab090c054425389e6) (q (ReplayFast.packedGroup 6 0xce10982111059009e002804c801f08c436b4005801e002c013800f006600740028094806700140078aa7026d00c603a80e6800b010c002804f063d00160188035004e003c0998137008600cc0028051092e1ffc77781b91165010e01a80d1017e009c007904d026e010c019800f21ba03a400e85df20aa077c24840438a7202fc02a403581ce00c600088f8804b0094117400f8392003c0188033008600d424b40438062154c83580d10052013c01980430152053c02880f5074e0a3a018c1c900622bd44fe800f103d00c6018805b01d100c617d905f00de435c0ac81c9001e023c0488031011a060404c829a806331440188b92811f417c03790d7011e024616b805b2115023e0e4828703d602340eb8787037620ca046c1c5051243e4232877d1f7a227c0cf810280f301e446b408b80ea02a404580d1113e0082045c21900ae0ecc054889f02e608b42558395016e0e9c1a4833d16563bec1cc8cb8810f0044056407f87d6104466f816280eb05cc3d78057020d0086010822480df0bec021406d8052039a033c7c90015012e0ae804a80cb015c078405d801622c202ac09d0039012e025812280930644024403983ca01d40eb401580aa0a1c01c800f01a6015c0008ca905ca017404883dd076e005202ac13700730a4c005400f8002009c00782f900ae003c0008ca907da41340a785370072023c4f780e907723494348883c801f0a4c0074045800e0d2c04d4039824a00040b5802912c9008616e87e4802b0f0c0a8401393360782006c01d002a074401080450072005401081df003a0744006802500aa42a4142801280ab007400a81d10fb600e400c802103be1b8c2a380068073005400e81d1004200e4022d11114a100e600a801d03a200840ef8539001a002c01283ab04be42f47dd81e12099009611e8227004700440d481828043007401080230b96207a011c019109602e4425818d0043212c00a8021003a074400980190fb600340118025007218c40708171053d00e600e801503a20bc4179807504be1cb2012c01d0022060c05590a90386065c14281ae8047001c04d8547013232d2010c01d13fa207a00ac01d031600340058585003a3ec40f281e3004614843b8400d803a005404680f303a605fc1338021003a02340e98fcd1f62003400a801b0dba03cc33281e300ce108c01c4021803a02340e98fcd1f620054079801b14c6002c0f183d90446046200ec021004e015400e810903590076010806500aa007402280250aee24fc005801d004201142c24021803a082c7e58de70416226c4068069004200741038205106e0b1c3c140658042002c02f815f110d015600e81eb007a266c0e180e501050086005805510c60194010801d0a0e217c7e58857008a2194161800680ab0194010801d001601b47e5815f00de18d4054837f00aa141c129406f835a0082036c12b00cb008400e820b1f96272c42f402180422422022c03303d5008600e8fcb041620ec054813b1362240c005805f11fe18fc02b802113ce04f464e81c70d9e051404b8711114a241a00ec01d00da2c2c032401d80da00740058045041e081403780270066235c0af80a900ee01542838b9680df00740228205041e01b4005806f004e260a037c06d004e00741408045040a083c03684710aee18dc03782ed1362025c4bc80a300aa0f14283831d06ae0302037c01d00da112c05080a2808b01b400e800b010e0114431806f00fe0b240058863050221942bb88570c6e327436787450016218c43286370182028c04b885e80ff219403f82d880df00740058863050201b401382cf10ae18fc64e86cf0e8a01bc40085790182036c051406f90c60a0401388570c7e327436586bf059e215401982b510a6086c0614045803a080c037804505920b3c4464045803a002c036820300de02d41408087056a022c0228027006621dc433809304360ec435b86c10187413c5a0408b801601b400e8203016a009c17689b101b622040aa8d0d01521784298808b077a141c07c406f803a080c036800b00de02d6013888a80df02d431b8577003a0a04101806d004e0554060874b0e261bdc17689b1110214c403784368183112c7b040b580da009c050c2ed012f2ddc31a408780da00744148203004e04ba036c01d04160b4c164880d00da002c291820b00fe081c43d87f510e20a1417e88b680ff21543fa8853050a0bf442f406d8016148c109820512ea1fd44b4820b050a0bf44e5401d803a01b4105801905a20482036c01d004e0084032c05705d9008646188c90412209a00ec01d004e0074085800b00be20042bc80bb05da26c403282cf004202a4077810101522004005805f0bc2113421583010e161a1408740659002002c012814302e6004404b40259266243c10488508043246c47e8209107d0076005820b05a60c44142820b05fa379a005c00f0ee600840008021001e00741df800b01a6289c036802500fe08d4096806503a60aac50c406580ca023c11a406d80420efc007806c801700841df800f001601b616682168017003c1df802101a6289c0128087001e002c00e802100520794074834101a60f5c87b83dd0a7e13ec2438126804b268c15e82c3006e084c43b4021877e007400580a1004a207c2de859304ba15fc01081e705b605d40e981d5065d009605081e5077e) (ReplayFast.packedGroup 6 0x1c028800c802700b40098051001200140178a8f0692001472e82391e65004e0168029001200140e2802314ae005c009834500a6093401e8d1f02f500b6014828d001200b4028802f033200fc0e280250526016c89280ac805f001449a402d8052002400b80050046069c3554017800a2cf2009c0050cdd0026146801301a2002400b402b8462095200dc0051ca209246974017802e00141a984b6802707ac004c0290026002400880e9038a009402d40138012004c02183470035004e004800500dd00260148009033200fc02881c509b20014009823900562e142008c5f18960d742a380a50d1e1a4c0f280250d5e3f442648c3f220a0a5c10e825721f220ca015c009002608e419f8199007e01440e280250526016c89280ad1e91004e0048051005600fc0e28025002500ae00286d7170a23745fd85a514ed00960f281f31406037c05340138012066402440098052069400484e5038a0794009819303ea0744015814b0ac206ec0bc811e8027069401781610d263f4434786af0396002402c81c509b2009411b802d006a006c5c180390a8e13242af80a5175a441414b821d04ae43e419d8012805b06940048059038a0cfc1a988a31ab9009601882e1034a00bc0b086931fa21a5433881c5030e001402b803500362e1c2d290f1004a1b6c285850d03e216c42d4802c80af0164024c1c5000a0cfc1a988a31cc10026014802f02c21a4c7e8800500ae073c4df85470472319400483770aee12ca022c005048a2052021c005022100f600280c8807300145d8823717e500d60028b3e8047001408b401b800a01945d94017800a026c12482311745004e0028bab046e2fb2007c34101160202006c0050496003a002c013002e00140d982fd13fe365c00640058026005c002801b007a007483b803301e60a140b890a91431006e0c481eb002e0bc417982c90c6200e200bc017000a13940384017800a005c01e801b00fa01b200dc005002e00f4014807d01cd005e0098017003a079475781d301ce008c85440178312004c031800b0166010c09981ad1095004e03481c9038a0114009806d0642005c00d800504be43b40f181fb055233fc0d182db006a1f3a009c1e30026037c024406d86b202c41a74069839200a4022c0050392071401bc25f1d5e08a2012c085011201ea002c069004a011402880050f06092418a400580f2009402280510ace01b403481e303f60884318803700c60adc0024079808a01b403488e103f643b2022c069008a01e400080ab104901e61ac8783000e1b8c2a38018808b01b403488e1038a064402290a903b60782012c06d00d2266c0f181d1018e0092036c06d003901c603390be80db01b40e2877d01d101161ac8045147101b60e4801c80d3062403481530ace039c03680710342128c0d6836901c603940b9800c80e3002c036c06902a603142c2406980da01a40388793127e093c18a8269047e0d2c120406980d2030c5008353049e3542030c00b00c101d6039805c80d32ea41278c2680b3019c0cf4057849e13b2020c0a3109500ee83b8031803a00ec83680570062260c054803b000603044c2804100f2120415f404180ae00ec00189850152010442b875d0d06016403c4031806200ea02cc07709020b1c08a404181d6015c05d80788077015c4bf80410075015e02b805905d601a40018075016a027c05b407580ce3e8402c405780ae01d406989a880eb00040b5805700ce00742f3851101ae1fa2018c01d052600c2034c2eb0141016602c80750006024202cc01d00b202341438a050121016602c809500d203aa02cc091003a0a4c13a8059003a0a4c07581bd088e0262034c27b011e015c048403b803a024c8368069017a26a442f809111b200ec4c3409390aa024c065821512dd032e4b9906d003902f63249053003902ce1078215003102c6119809a8147000c42886cf0e8a01cc25f884681070d644b64065846e2fd2031c08300c60192041c00b011604cc0734065925a015c49680031266006402e892700ca147c00185a70aee2f72032c019125a000c49989270a3e243402e85a7125215d4224892b00ca161468140738b4e033a038c3070f6d01be1a5835310d501561cf84eb06a6040a023c24502b501061648cf70039000e0458c85203612140018041074612a4071808306ce011c073802903c90106642901b00de000c30284850952015416980e7209a41140718fed005201cc05880cb008201c405e80a280ab406c05980550006406c073802901660b4c09986650389000e7fe81d900ce321480d84a9209a3fb417380cd098a000c26980fc819b321480d84a901c60334822832901d1033e2838060818728bc6aa406184560062002c00500c103060028130817f00140b2401f800a007a00cc005003100de00280368173001408240b7800a06aa031c00500c502d6002882a815b00144c9405d800a0172051c005131d02860028de2813b00144f44099800a267a04bc005115d025600289aa812700144ba4091800a2692047c00511b502360028968810f00144e64083800a0f5a040c00507b901d600289ac80df00141d4806f1d910146825805080df12141ec40518002037406f80e9010e0d02027c02900ae020a026c1b303fd010e7578032806b22a409f403384be0202013c027000a00cc474820f106d))) (q (ReplayFast.packedGroup 4 0x2a008c00f0006007402a8001209a390c011876d0015003e033802a8007003c0f5800301a20722007c001038a000c00881c9003606644e4802303be0092005c01701b2003a001c00b0392006c00181c521ba00a453483550009000e00d800b0026019c0f5802103760164001801e8043006c0e4800b038a00dc534400b8392002c00d804f0101002e0e481e5004207140008465006e015427280591392002c12d402183ca03a405490f7004100ae015804c804b00940184001800202ba00ec1ed003900ae000859c8053000419b40238bbe00c200dc00100d5005e85b803080270004520400f840200c2006c0011b89002e0ea8030801300045e04007827a018a002c00104a207340418353069d000e0008003067200141a88b9d081a2f4a002c0010fa5000e0008d111bfe1034700400180060004073904b001d000e00480010366006400280450a8e011a000c0a90012003409d8019001600140008051000e06ec53f400181520024006813b0016017c00c801d000a004c06880df01ba00040f581e503a2075400183e1050a1d5c4a683cd00ee07a42f286a700fe0c92009c009001a00640028a96801b00140da81b7001a0144547400d836a06dc01140078056006c2a380068007018c16c80b30006212a004c1c90012004c003c0050cce) (q (ReplayFast.packedGroup 2 0x1c0028001001a0a5400a8265017202fc27780971fe6016400d40098006018c02e863f0166019c0038005001a0054013804119390016001807300ce08ac00e80750076027403081ad037e06cc01982850012086c04340018002003c0f580d1000a00060018011003600040cc84f5035a006400e80130096) (ReplayFast.packedGroup 0 0x100ce000c44d85848007000c03180090422019c0d680b300ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21188 : (runProg 6 (evenMask 217) (s21188,get4 s21188 0) p21188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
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
  intro h24 h26 h36 h48 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1180 u88 88),(R Z5728 u48 48),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2137,(R (R Z6824 u68 68) u108 108),Z2137,Z2137⟩,⟨Z3216,(R Z7274 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u86 Z290 86),(R Z4851 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1409 26),(R Z5988 u68 68),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2368,(R Z6905 u82 82),Z2368,Z2368⟩,⟨Z3455,(R Z7627 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z657 79),(R Z5213 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6432 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),(R Z7035 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3703,Z7740,Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5461,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1932,(R Z6711 u118 118),Z1932,Z1932⟩,⟨(R Z3012 u106 106),(R (R Z7164 u108 108) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨(R Z4040 u72 72),(R (R Z7835 u108 108) u118 118),(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4716 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1283 u90 90),(R Z5748 u48 48),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2153,(R Z6844 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3251 127),Z7352,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z375,(R Z4881 u72 72),Z375,Z375⟩,⟨Z1479,(R Z6027 u68 68),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6972,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,(R Z7655 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z707,Z5255,Z707,Z707⟩,⟨Z1783,(R Z6559 u116 116),Z1783,Z1783⟩,⟨(R Z2775 u22 22),Z7097,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3741,Z7758,Z3741,Z3741⟩⟩,⟨⟨Z967,Z5497,Z967,Z967⟩,⟨Z1999,(R Z6733 u68 68),Z1999,Z1999⟩,⟨(R u127 Z3062 127),(R Z7190 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4252⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4773 u72 72),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u26 Z1301 26),(R Z5809 u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2238 u108 108),(R (R Z6864 u68 68) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3273 63),Z7567,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4903 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 Z1512 26),Z6128,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2529 113),(R Z6996 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3591,Z7688,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z727 15),Z5289,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1829 36),(R Z6620 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2855,(R Z7123 u108 108),Z2855,Z2855⟩,⟨Z3854,(R Z7784 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z990,(R (R Z5621 u48 48) u102 102),Z990,Z990⟩,⟨Z2034,(R (R Z6751 u68 68) u82 82),Z2034,Z2034⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7231 u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4456 u48 48)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4810 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R (R Z5848 u48 48) u106 106),Z1371,Z1371⟩,⟨Z2330,(R Z6884 u82 82),Z2330,Z2330⟩,⟨Z3322,(R Z7600 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5137,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z7015,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3652,(R Z7715 u116 116),Z3652,Z3652⟩⟩,⟨⟨(R u79 Z753 79),Z5432,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z6663 u116 116),Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z7143 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3880,(R Z7813 u118 118),Z3880,Z3880⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5677 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2084,(R Z6783 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3164 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4538 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4660 u48 48) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1190 24),(R Z5733 u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2141,(R Z6830 u68 68),Z2141,Z2141⟩,⟨(R Z3225 u118 118),(R (R Z7280 u82 82) u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4856 u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1429,(R Z5995 u68 68),Z1429,Z1429⟩,⟨Z2384,(R Z6910 u82 82),Z2384,Z2384⟩,⟨Z3462,(R Z7631 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z669,(R Z5218 u48 48),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6516 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,(R Z7042 u82 82),Z2669,Z2669⟩,⟨Z3713,Z7744,Z3713,Z3713⟩⟩,⟨⟨Z922,(R Z5478 u102 102),Z922,Z922⟩,⟨Z1936,(R Z6720 u68 68),Z1936,Z1936⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7168 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z4140,(R Z7842 u118 118),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4753 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1289 26),(R (R Z5789 u102 102) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2157,(R Z6848 u68 68),Z2157,Z2157⟩,⟨(R u127 Z3255 127),(R Z7367 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4887 u72 72) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,Z6060,Z1491,Z1491⟩,⟨Z2495,(R Z6980 u118 118),Z2495,Z2495⟩,⟨Z3543,(R Z7668 u108 108),Z3543,Z3543⟩⟩,⟨⟨Z711,(R Z5261 u106 106),Z711,Z711⟩,⟨(R Z1815 u100 100),Z6567,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2779 u22 22),Z7101,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3756,(R Z7762 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z973,(R Z5505 u48 48),Z973,Z973⟩,⟨Z2006,(R Z6738 u68 68),Z2006,Z2006⟩,⟨Z3079,(R Z7217 u82 82),Z3079,Z3079⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4778 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1305 26),(R Z5814 u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2245,(R (R Z6871 u68 68) u116 116),Z2245,Z2245⟩,⟨(R u127 Z3294 127),Z7577,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z531 15),Z5062,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1528 86),Z6143,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2533 113),Z7000,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3613,Z7693,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z737 15),(R Z5296 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1833 36),Z6631,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u24 Z2875 24),Z7128,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3862,(R Z7790 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5636 u106 106),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2042 36),(R (R Z6755 u68 68) u82 82),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7237 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4829 u72 72) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,(R Z5853 u48 48),Z1388,Z1388⟩,⟨Z2344,Z6891,Z2344,Z2344⟩,⟨Z3328,(R Z7609 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5145,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6216 u82 82) u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z7020 u118 118),Z2594,Z2594⟩,⟨Z3668,(R Z7726 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z766 15),Z5440,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R Z6675 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2952 113),(R Z7149 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z3980 u72 72),(R Z7818 u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5705,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2104,(R Z6792 u68 68),Z2104,Z2104⟩,⟨Z3194,(R Z7256 u82 82),Z3194,Z3194⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4676,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1200 24),(R Z5737 u106 106),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2145,(R Z6835 u68 68),Z2145,Z2145⟩,⟨(R u63 Z3232 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4871 u72 72) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1439 76),(R Z6007 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2397 u106 106),(R Z6916 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3489,Z7643,Z3489,Z3489⟩⟩,⟨⟨Z694,Z5236,Z694,Z694⟩,⟨Z1737,Z6540,Z1737,Z1737⟩,⟨(R u49 Z2707 49),(R Z7046 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3719,(R Z7749 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z949,(R Z5484 u48 48),Z949,Z949⟩,⟨Z1940,(R Z6724 u68 68),Z1940,Z1940⟩,⟨(R u63 Z3037 63),(R Z7172 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4164 u106 106),(R (R (R Z7846 u108 108) u116 116) u118 118),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4760 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1293 26),(R (R Z5797 u102 102) u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2193,(R Z6852 u68 68),Z2193,Z2193⟩,⟨(R u127 Z3260 127),(R Z7429 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4892 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R Z6083 u108 108),Z1497,Z1497⟩,⟨(R Z2505 u108 108),Z6986,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3563,(R Z7673 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z715,Z5266,Z715,Z715⟩,⟨(R u36 Z1821 36),(R Z6590 u116 116),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),Z7106,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R (R Z7766 u116 116) u118 118),Z3774,Z3774⟩⟩,⟨⟨Z980,Z5600,Z980,Z980⟩,⟨Z2013,(R Z6742 u68 68),Z2013,Z2013⟩,⟨Z3088,(R Z7221 u82 82),Z3088,Z3088⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4783 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1310 26),(R Z5824 u48 48),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2295,(R (R (R Z6876 u68 68) u108 108) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3298 127),(R Z7586 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5070,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1540 86),(R Z6152 u108 108),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2540 113),(R Z7006 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3618,Z7697,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z744 79),Z5304,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1837 36),(R Z6643 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7132 u108 108),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,⟨Z3868,Z7799,Z3868,Z3868⟩⟩,⟨⟨(R u86 Z1051 86),(R Z5656 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2064,(R (R (R Z6759 u68 68) u82 82) u108 108),Z2064,Z2064⟩,⟨(R u63 Z3127 63),(R (R Z7243 u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4504⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4835 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,(R Z5955 u68 68),Z1393,Z1393⟩,⟨Z2353,(R Z6896 u108 108),Z2353,Z2353⟩,⟨Z3378,(R Z7616 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R Z5164 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1644,(R Z6231 u82 82),Z1644,Z1644⟩,⟨(R u113 Z2633 113),(R Z7027 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R (R Z7730 u116 116) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5445 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1923,(R Z6687 u108 108),Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z7154,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4004 u72 72),(R Z7827 u116 116),(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩,⟨⟨Z1155,(R Z5720 u102 102),Z1155,Z1155⟩,⟨Z2121,(R Z6811 u68 68),Z2121,Z2121⟩,⟨Z3200,(R (R Z7262 u82 82) u116 116),Z3200,Z3200⟩,(R Z4604 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨Z2149,(R Z6839 u68 68),Z2149,Z2149⟩,⟨(R u63 Z3247 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4875 u72 72) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1468,(R (R Z6018 u68 68) u116 116),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6967,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,(R Z7647 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z702,Z5245,Z702,Z702⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6551 u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2743 113),(R Z7052 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,Z7753,Z3733,Z3733⟩⟩,⟨⟨Z961,(R Z5491 u106 106),Z961,Z961⟩,⟨Z1944,(R (R Z6729 u68 68) u118 118),Z1944,Z1944⟩,⟨(R u127 Z3051 127),(R Z7179 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4208,(R Z7850 u116 116),Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4767 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1297 26),(R (R Z5803 u48 48) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2229,(R (R Z6858 u68 68) u108 108),Z2229,Z2229⟩,⟨(R u63 Z3266 63),(R Z7458 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R (R Z4899 u48 48) u72 72),Z459,Z459⟩,⟨Z1504,Z6099,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6992,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3575,(R (R Z7680 u108 108) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z719,(R Z5282 u102 102),Z719,Z719⟩,⟨(R u36 Z1825 36),Z6608,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2841 127),Z7112,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3814,(R Z7777 u108 108),Z3814,Z3814⟩⟩,⟨⟨Z986,Z5605,Z986,Z986⟩,⟨Z2029,(R (R Z6746 u68 68) u118 118),Z2029,Z2029⟩,⟨Z3096,(R (R Z7225 u82 82) u118 118),Z3096,Z3096⟩,Z4366⟩⟩,⟨⟨⟨Z194,(R (R Z4804 u72 72) u102 102),Z194,Z194⟩,⟨Z1363,(R Z5844 u106 106),Z1363,Z1363⟩,⟨Z2326,(R Z6880 u68 68),Z2326,Z2326⟩,⟨Z3317,Z7590,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),(R Z5098 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u90 90),(R Z6160 u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2545 49),(R Z7011 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3635,(R Z7709 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z748 79),(R Z5309 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z6651,Z1871,Z1871⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7136,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,⟨Z3876,Z7807,Z3876,Z3876⟩⟩,⟨⟨(R u86 Z1058 86),Z5660,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z6763 u68 68) u82 82),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3152 127),(R Z7247 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4524⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4840 u72 72) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1398 26),(R (R Z5963 u68 68) u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2358,Z6900,Z2358,Z2358⟩,⟨Z3418,Z7622,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z646 79),(R Z5189 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1655,Z6311,Z1655,Z1655⟩,⟨(R Z2645 u116 116),(R Z7031 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3688,(R Z7736 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5456,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1928,Z6700,Z1928,Z1928⟩,⟨(R u26 Z2981 26),(R Z7158 u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩,⟨(R Z4028 u72 72),(R Z7831 u116 116),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩,⟨⟨Z1174,(R Z5724 u102 102),Z1174,Z1174⟩,⟨(R Z2131 u106 106),(R (R Z6815 u68 68) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3209,(R Z7268 u82 82),Z3209,Z3209⟩,(R Z4620 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4648,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1187 24),Z5730,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2138,(R (R Z6826 u68 68) u116 116),Z2138,Z2138⟩,⟨Z3219,(R (R Z7275 u82 82) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4852 u72 72) u106 106),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1425,(R Z5990 u68 68),Z1425,Z1425⟩,⟨(R Z2369 u48 48),(R Z6906 u82 82),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3456,(R Z7628 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),Z5214,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6440 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,(R Z7036 u118 118),Z2665,Z2665⟩,⟨Z3704,Z7741,Z3704,Z3704⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5462,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1933,(R Z6713 u68 68),Z1933,Z1933⟩,⟨(R Z3013 u90 90),(R (R Z7165 u108 108) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨(R Z4048 u72 72),(R Z7836 u108 108),(R Z4048 u72 72),(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4720 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1285 u90 90),(R Z5749 u48 48),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2154,(R (R Z6845 u68 68) u116 116),Z2154,Z2154⟩,⟨(R u127 Z3252 127),Z7353,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4882 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,Z6031,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6974,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3519,(R Z7657 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z708,Z5256,Z708,Z708⟩,⟨(R Z1812 u100 100),(R Z6560 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u22 22),Z7098,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3742,(R Z7759 u108 108),Z3742,Z3742⟩⟩,⟨⟨Z969,Z5498,Z969,Z969⟩,⟨Z2001,(R Z6735 u68 68),Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z7193 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4318⟩⟩,⟨⟨⟨Z88,(R (R Z4775 u72 72) u102 102),Z88,Z88⟩,⟨(R u26 Z1302 26),(R (R Z5811 u48 48) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2240 u108 108),(R (R Z6866 u68 68) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3291 127),(R Z7573 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5058,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1513 26),Z6131,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2530 113),Z6997,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3593,Z7689,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z728 15),Z5290,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1830 36),(R Z6624 u118 118),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2859,(R Z7125 u116 116),Z2859,Z2859⟩,⟨Z3858,(R Z7787 u108 108),Z3858,Z3858⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5622 u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u36 Z2036 36),(R (R Z6752 u68 68) u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3119 u116 116),(R (R Z7233 u82 82) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4811 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1375,(R (R Z5849 u48 48) u106 106),Z1375,Z1375⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,⟨Z3324,(R Z7602 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5139 u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6207 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R Z7017 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3656,(R Z7716 u118 118),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z757 79),(R Z5434 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1896,(R Z6664 u116 116),Z1896,Z1896⟩,⟨(R u113 Z2943 113),Z7144,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3881,(R (R Z7815 u116 116) u118 118),Z3881,Z3881⟩⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5679 u102 102),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2095,(R Z6784 u68 68),Z2095,Z2095⟩,⟨(R u127 Z3166 127),(R Z7253 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4540 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4664 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1191 24),(R (R Z5734 u48 48) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2142,(R Z6831 u68 68),Z2142,Z2142⟩,⟨(R Z3227 u118 118),(R (R Z7283 u82 82) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4857 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u76 Z1430 76),(R Z5999 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2390,(R Z6913 u82 82),Z2390,Z2390⟩,⟨Z3465,(R Z7632 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z671,Z5219,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6524 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),(R Z7043 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3715,(R Z7745 u116 116),Z3715,Z3715⟩⟩,⟨⟨Z940,(R Z5479 u102 102),Z940,Z940⟩,⟨Z1937,(R Z6721 u68 68),Z1937,Z1937⟩,⟨(R (R Z3017 u90 90) u106 106),Z7169,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z4148,(R (R Z7843 u108 108) u116 116),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4756 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1290 26),(R (R Z5792 u48 48) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2162,(R Z6849 u68 68),Z2162,Z2162⟩,⟨(R u127 Z3257 127),(R Z7380 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4888 u72 72) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,Z6063,Z1494,Z1494⟩,⟨(R Z2502 u108 108),Z6981,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3546,(R Z7670 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z712,Z5262,Z712,Z712⟩,⟨Z1817,Z6572,Z1817,Z1817⟩,⟨Z2806,(R Z7102 u108 108),Z2806,Z2806⟩,⟨Z3763,(R Z7763 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z974,Z5506,Z974,Z974⟩,⟨Z2007,(R Z6739 u68 68),Z2007,Z2007⟩,⟨Z3085,(R Z7218 u82 82),Z3085,Z3085⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4780 u48 48) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1306 26),(R Z5815 u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u36 Z2250 36),(R Z6873 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3295 127),Z7581,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5064 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1529,Z6147,Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z7001,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3614,(R Z7694 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),(R Z5297 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1834 36),(R Z6635 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u24 Z2877 24),Z7129,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3863,(R Z7791 u116 116),Z3863,Z3863⟩⟩,⟨⟨Z1023,Z5641,Z1023,Z1023⟩,⟨(R u36 Z2043 36),(R (R Z6756 u68 68) u82 82),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7238 u82 82),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4830 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z5858 u48 48),Z1389,Z1389⟩,⟨Z2345,Z6892,Z2345,Z2345⟩,⟨Z3357,Z7611,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z5147,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1606,(R Z6219 u82 82),Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z7021,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3670,(R Z7727 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5441,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1919 u102 102),(R Z6676 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2953 113),(R Z7150 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z3990 u72 72),(R Z7823 u108 108),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5717 u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2107,(R Z6808 u68 68),Z2107,Z2107⟩,⟨Z3195,(R Z7257 u82 82),Z3195,Z3195⟩,(R (R Z4593 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4680 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1201 24),Z5738,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2146,(R (R Z6836 u68 68) u116 116),Z2146,Z2146⟩,⟨(R u63 Z3233 63),(R (R Z7288 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u76 Z1440 76),(R (R Z6011 u68 68) u108 108),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2398 u102 102),Z6931,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3491,Z7644,Z3491,Z3491⟩⟩,⟨⟨Z695,(R Z5238 u102 102),Z695,Z695⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6543,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z7048 u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,Z7750,Z3722,Z3722⟩⟩,⟨⟨Z950,Z5486,Z950,Z950⟩,⟨Z1941,(R (R Z6726 u68 68) u108 108),Z1941,Z1941⟩,⟨(R u127 Z3045 127),(R Z7173 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4168,(R (R Z7847 u108 108) u116 116),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4762 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1294 26),(R (R (R Z5798 u48 48) u102 102) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2210,(R (R Z6853 u68 68) u116 116),Z2210,Z2210⟩,⟨(R u127 Z3261 127),Z7444,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4893 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z6084 u108 108),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z6989 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3566,Z7677,Z3566,Z3566⟩⟩,⟨⟨Z716,Z5267,Z716,Z716⟩,⟨(R u36 Z1822 36),Z6599,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2834 127),Z7107,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3794,(R Z7767 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u24 Z981 24),(R Z5601 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2024,(R (R Z6743 u68 68) u108 108),Z2024,Z2024⟩,⟨Z3091,(R (R Z7222 u82 82) u108 108),Z3091,Z3091⟩,Z4360⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4800 u72 72),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u26 Z1311 26),(R (R Z5839 u48 48) u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2300,(R (R Z6877 u68 68) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3299 127),Z7587,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5071,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1541 86),Z6155,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2541,(R Z7007 u118 118),Z2541,Z2541⟩,⟨Z3619,(R Z7702 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z745 79),Z5305,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1838 36),(R Z6644 u116 116),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7133,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,⟨Z3873,(R Z7801 u118 118),Z3873,Z3873⟩⟩,⟨⟨(R u86 Z1052 86),Z5657,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6760 u68 68) u82 82),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u63 Z3128 63),(R Z7244 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4508⟩⟩,⟨⟨⟨Z244,(R Z4836 u72 72),Z244,Z244⟩,⟨Z1394,(R Z5956 u68 68),Z1394,Z1394⟩,⟨Z2354,Z6897,Z2354,Z2354⟩,⟨Z3380,Z7617,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5174 u48 48) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1645,Z6264,Z1645,Z1645⟩,⟨(R u113 Z2634 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3683,(R Z7732 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5450 u48 48),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1925,(R Z6688 u108 108),Z1925,Z1925⟩,⟨Z2961,(R Z7155 u116 116),Z2961,Z2961⟩,⟨(R Z4006 u72 72),(R Z7828 u118 118),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩,⟨⟨Z1167,(R (R Z5721 u48 48) u102 102),Z1167,Z1167⟩,⟨Z2122,(R Z6812 u68 68),Z2122,Z2122⟩,⟨Z3201,(R (R Z7263 u82 82) u118 118),Z3201,Z3201⟩,(R (R Z4608 u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4696 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1236 26),Z5742,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2150,(R Z6840 u68 68),Z2150,Z2150⟩,⟨(R u127 Z3248 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z366,(R Z4877 u72 72),Z366,Z366⟩,⟨Z1470,(R (R Z6019 u68 68) u116 116),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6968 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,(R Z7649 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z703,Z5247,Z703,Z703⟩,⟨Z1765,Z6555,Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z7063 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,(R Z7754 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z964,(R Z5492 u106 106),Z964,Z964⟩,⟨Z1946,(R Z6730 u68 68),Z1946,Z1946⟩,⟨(R u127 Z3056 127),(R Z7181 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4212,(R Z7851 u118 118),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4769 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1298 26),(R Z5805 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2235,(R (R Z6860 u68 68) u116 116),Z2235,Z2235⟩,⟨(R u63 Z3268 63),Z7473,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4900 u48 48) u72 72),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1506 26),(R Z6103 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2526 113),Z6993,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3578,(R Z7681 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z720,(R Z5283 u102 102),Z720,Z720⟩,⟨(R u36 Z1826 36),(R Z6611 u108 108),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2847 127),Z7117,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3817,(R Z7779 u116 116),Z3817,Z3817⟩⟩,⟨⟨(R u24 Z987 24),Z5606,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2030,(R Z6747 u68 68),Z2030,Z2030⟩,⟨Z3097,(R Z7226 u82 82),Z3097,Z3097⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4806 u72 72) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,(R Z5845 u106 106),Z1364,Z1364⟩,⟨Z2327,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2327,Z2327⟩,⟨Z3318,(R Z7592 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),Z5099,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z7012,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3637,(R Z7710 u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),Z5310,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z6655 u108 108),Z1873,Z1873⟩,⟨(R u49 Z2920 49),Z7137,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3877,(R (R Z7809 u108 108) u116 116),Z3877,Z3877⟩⟩,⟨⟨Z1063,Z5662,Z1063,Z1063⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z6769 u68 68),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u127 Z3153 127),(R Z7248 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4846 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1401,(R (R Z5964 u68 68) u82 82),Z1401,Z1401⟩,⟨Z2365,(R Z6901 u82 82),Z2365,Z2365⟩,⟨Z3420,(R Z7623 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z647 79),Z5209,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1656 u88 88),Z6323,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,(R Z7032 u118 118),Z2652,Z2652⟩,⟨Z3697,Z7737,Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1929,(R (R Z6703 u116 116) u118 118),Z1929,Z1929⟩,⟨(R u26 Z2984 26),Z7159,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨(R (R Z4034 u48 48) u72 72),(R Z7832 u118 118),(R (R Z4034 u48 48) u72 72),(R (R Z4034 u48 48) u72 72)⟩⟩,⟨⟨(R Z1176 u88 88),(R Z5725 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z6816 u68 68) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3210,(R (R Z7269 u82 82) u116 116),Z3210,Z3210⟩,(R Z4624 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4652 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1188 24),Z5731,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2139,(R Z6828 u68 68),Z2139,Z2139⟩,⟨Z3222,(R (R Z7276 u82 82) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z308 15),(R Z4853 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1426 76),(R Z5991 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2377,(R Z6907 u82 82),Z2377,Z2377⟩,⟨Z3458,Z7629,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),(R Z5215 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6495,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2666 36),(R Z7040 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3706,Z7742,Z3706,Z3706⟩⟩,⟨⟨(R Z887 u22 22),Z5463,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1934,(R (R Z6714 u68 68) u82 82),Z1934,Z1934⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7166 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z4124,Z7839,Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z35,Z4732,Z35,Z35⟩,⟨(R Z1286 u90 90),Z5750,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2155,(R (R Z6846 u68 68) u118 118),Z2155,Z2155⟩,⟨(R u127 Z3253 127),(R Z7357 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4883 u72 72) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,(R Z6035 u82 82),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6975,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,(R Z7662 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z709,Z5257,Z709,Z709⟩,⟨(R Z1813 u100 100),(R Z6563 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2777 u22 22),Z7099,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3745,(R (R Z7760 u108 108) u116 116),Z3745,Z3745⟩⟩,⟨⟨Z970,(R Z5503 u48 48),Z970,Z970⟩,⟨Z2002,(R Z6736 u68 68),Z2002,Z2002⟩,⟨Z3068,(R Z7215 u82 82),Z3068,Z3068⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4776 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1303 26),(R (R Z5812 u48 48) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2241,(R (R Z6867 u68 68) u118 118),Z2241,Z2241⟩,⟨(R u127 Z3292 127),(R Z7575 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z512,Z5060,Z512,Z512⟩,⟨Z1516,Z6139,Z1516,Z1516⟩,⟨(R u113 Z2531 113),(R Z6998 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3595,Z7691,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5294 u48 48) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1831 36),Z6627,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2860,(R Z7126 u118 118),Z2860,Z2860⟩,⟨Z3860,(R (R Z7788 u108 108) u116 116),Z3860,Z3860⟩⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z5624 u102 102),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u36 Z2037 36),(R (R Z6753 u68 68) u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z3120 u108 108),(R (R Z7235 u82 82) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4812 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,(R Z5850 u106 106),Z1376,Z1376⟩,⟨Z2342,Z6888,Z2342,Z2342⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5142,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z7018,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3661,Z7722,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z760 15),Z5437,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R Z6668 u118 118),Z1897,Z1897⟩,⟨(R u113 Z2946 113),(R Z7147 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3884,(R Z7816 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5690 u106 106),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2096,(R (R Z6788 u68 68) u108 108),Z2096,Z2096⟩,⟨Z3175,(R (R Z7254 u82 82) u116 116),Z3175,Z3175⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4668 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1192 24),(R Z5735 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2143,(R Z6832 u68 68),Z2143,Z2143⟩,⟨(R Z3228 u118 118),(R (R (R Z7284 u82 82) u108 108) u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4858 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1437 76),(R Z6000 u68 68),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6914 u82 82) u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3467,(R Z7638 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z690,Z5220,Z690,Z690⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u49 Z2705 49),(R Z7044 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3716,(R Z7746 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z941,(R Z5480 u102 102),Z941,Z941⟩,⟨Z1938,(R Z6722 u68 68),Z1938,Z1938⟩,⟨(R u63 Z3024 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4156 u102 102),(R (R Z7844 u108 108) u118 118),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4757 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1291 26),(R Z5793 u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2189,(R Z6850 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3258 127),(R Z7397 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4890 u48 48) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,Z6064,Z1495,Z1495⟩,⟨(R Z2503 u108 108),Z6982,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3547,(R Z7671 u118 118),Z3547,Z3547⟩⟩,⟨⟨Z713,(R Z5264 u48 48),Z713,Z713⟩,⟨(R u36 Z1819 36),Z6579,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2814 63),(R Z7104 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3765,(R Z7764 u118 118),Z3765,Z3765⟩⟩,⟨⟨(R u24 Z976 24),Z5507,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2009,(R Z6740 u68 68),Z2009,Z2009⟩,⟨Z3086,(R Z7219 u82 82),Z3086,Z3086⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4781 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1307 26),(R Z5816 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u36 Z2256 36),(R (R Z6874 u68 68) u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3296 127),(R Z7583 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5066 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1534 86),Z6148,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),Z7003,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3615,(R Z7695 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),(R Z5299 u48 48),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1835 36),Z6639,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u24 Z2878 24),Z7130,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3864,(R Z7795 u116 116),Z3864,Z3864⟩⟩,⟨⟨(R Z1046 u22 22),Z5650,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2046,(R (R Z6757 u68 68) u82 82),Z2046,Z2046⟩,⟨Z3124,(R Z7239 u82 82),Z3124,Z3124⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4832 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,(R Z5869 u48 48),Z1390,Z1390⟩,⟨Z2347,Z6893,Z2347,Z2347⟩,⟨Z3372,Z7614,Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z5161 u48 48) u102 102),Z618,Z618⟩,⟨(R u24 Z1617 24),(R (R Z6224 u82 82) u116 116),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2598 49),(R Z7025 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3671,(R Z7728 u118 118),Z3671,Z3671⟩⟩,⟨⟨(R u79 Z787 79),Z5442,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1920 u102 102),(R (R Z6679 u108 108) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2955 113),Z7151,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z3992 u72 72),(R (R Z7824 u108 108) u116 116),(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩,⟨⟨Z1129,(R (R Z5718 u102 102) u106 106),Z1129,Z1129⟩,⟨Z2108,(R Z6809 u68 68),Z2108,Z2108⟩,⟨Z3197,(R Z7258 u82 82),Z3197,Z3197⟩,(R (R Z4596 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1202 24),(R Z5739 u48 48),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2147,(R (R Z6837 u68 68) u118 118),Z2147,Z2147⟩,⟨(R u63 Z3237 63),(R Z7289 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4873 u72 72) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1442 u90 90),(R Z6015 u68 68),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6959,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3495,Z7645,Z3495,Z3495⟩⟩,⟨⟨Z696,(R Z5243 u48 48),Z696,Z696⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6547,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2738 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3724,(R Z7751 u116 116),Z3724,Z3724⟩⟩,⟨⟨Z951,Z5487,Z951,Z951⟩,⟨Z1942,(R Z6727 u68 68),Z1942,Z1942⟩,⟨(R u127 Z3049 127),(R Z7177 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4176 u48 48),(R (R Z7848 u108 108) u118 118),(R Z4176 u48 48),(R Z4176 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4764 u48 48) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1295 26),(R (R Z5800 u102 102) u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2212,(R (R Z6854 u68 68) u118 118),Z2212,Z2212⟩,⟨(R u127 Z3263 127),(R Z7448 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4895 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R Z6092 u116 116),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z6990 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3572,(R Z7678 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z717,(R Z5279 u102 102),Z717,Z717⟩,⟨(R u36 Z1823 36),Z6603,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u127 Z2837 127),Z7108,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3810,(R Z7768 u118 118),Z3810,Z3810⟩⟩,⟨⟨(R u24 Z982 24),Z5602,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2027,(R Z6744 u68 68),Z2027,Z2027⟩,⟨Z3093,(R Z7223 u82 82),Z3093,Z3093⟩,Z4362⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4801 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u26 Z1314 26),(R Z5840 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2318,(R (R Z6878 u68 68) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3300 127),Z7588,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5072,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,Z6156,Z1542,Z1542⟩,⟨(R u49 Z2542 49),Z7009,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3620,Z7706,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z746 79),(R Z5307 u48 48),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1839 36),(R Z6647 u118 118),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7134 u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3874,Z7802,Z3874,Z3874⟩⟩,⟨⟨(R u86 Z1053 86),Z5658,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z6761 u68 68) u82 82) u116 116),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z3140 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4512⟩⟩,⟨⟨⟨Z247,(R Z4837 u72 72),Z247,Z247⟩,⟨(R u26 Z1395 26),(R Z5959 u68 68),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2355,(R Z6898 u116 116),Z2355,Z2355⟩,⟨Z3392,(R Z7618 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),(R Z5175 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),(R Z6274 u108 108),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2635 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,Z7733,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z794 79),Z5451,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1926,(R Z6692 u116 116),Z1926,Z1926⟩,⟨Z2977,(R Z7156 u118 118),Z2977,Z2977⟩,⟨(R Z4008 u72 72),Z7829,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩,⟨⟨Z1168,(R Z5722 u102 102),Z1168,Z1168⟩,⟨Z2128,(R (R Z6813 u68 68) u108 108),Z2128,Z2128⟩,⟨Z3202,(R Z7264 u82 82),Z3202,Z3202⟩,(R Z4612 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1261,(R Z5743 u48 48),Z1261,Z1261⟩,⟨Z2151,(R Z6841 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3249 127),Z7322,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4878 u72 72),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1471,(R (R Z6020 u68 68) u116 116),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6969 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3501,(R Z7650 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z704,(R Z5249 u102 102),Z704,Z704⟩,⟨(R u36 Z1770 36),Z6556,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2745 113),(R Z7077 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3738,Z7755,Z3738,Z3738⟩⟩,⟨⟨Z965,(R Z5495 u48 48),Z965,Z965⟩,⟨Z1950,(R (R Z6731 u68 68) u82 82),Z1950,Z1950⟩,⟨(R u127 Z3057 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4771 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1299 26),(R (R Z5807 u48 48) u102 102),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2236 u108 108),(R (R Z6861 u68 68) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3269 63),(R (R Z7480 u108 108) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4901 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1507 26),Z6111,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),Z6994,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3579,(R Z7686 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z721,(R Z5284 u102 102),Z721,Z721⟩,⟨(R u36 Z1827 36),(R Z6612 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2850 127),Z7118,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3823,(R Z7780 u118 118),Z3823,Z3823⟩⟩,⟨⟨(R u24 Z988 24),Z5607,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u36 Z2031 36),(R (R Z6748 u68 68) u82 82),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3101,(R Z7227 u82 82),Z3101,Z3101⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4807 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,(R Z5846 u106 106),Z1366,Z1366⟩,⟨Z2328,(R (R Z6882 u68 68) u116 116),Z2328,Z2328⟩,⟨Z3319,(R Z7594 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z594 76),Z5127,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6175 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z7013 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3639,(R Z7713 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),Z5311,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,(R Z6656 u108 108),Z1885,Z1885⟩,⟨(R u49 Z2921 49),(R Z7140 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3878,(R (R Z7810 u108 108) u118 118),Z3878,Z3878⟩⟩,⟨⟨Z1075,(R (R Z5673 u102 102) u106 106),Z1075,Z1075⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z6776 u68 68) u116 116),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3154 127),(R Z7249 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4532⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4848 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u26 Z1405 26),(R Z5966 u68 68),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2366,(R Z6902 u82 82),Z2366,Z2366⟩,⟨Z3451,(R (R Z7624 u108 108) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z648 79),Z5210,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),(R Z6340 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2653 36),Z7033,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3699,(R Z7738 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5458,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R (R Z6704 u116 116) u118 118),Z1930,Z1930⟩,⟨Z2992,Z7162,Z2992,Z2992⟩,⟨(R (R Z4036 u48 48) u72 72),(R Z7833 u108 108),(R (R Z4036 u48 48) u72 72),(R (R Z4036 u48 48) u72 72)⟩⟩,⟨⟨(R Z1177 u88 88),Z5726,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2134 u106 106),(R Z6817 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3213,(R (R Z7270 u82 82) u118 118),Z3213,Z3213⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4656 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1189 24),(R Z5732 u106 106),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2140,(R Z6829 u68 68),Z2140,Z2140⟩,⟨(R Z3224 u118 118),(R Z7277 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4855 u48 48) u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u76 Z1428 76),(R Z5994 u68 68),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2378,(R Z6909 u82 82),Z2378,Z2378⟩,⟨Z3460,(R (R Z7630 u116 116) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),Z5216,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2667 36),(R Z7041 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3710,(R Z7743 u108 108),Z3710,Z3710⟩⟩,⟨⟨Z917,(R (R Z5477 u48 48) u102 102),Z917,Z917⟩,⟨Z1935,(R Z6718 u68 68),Z1935,Z1935⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7167 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z4130,(R Z7841 u116 116),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4751 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1287,Z5751,Z1287,Z1287⟩,⟨Z2156,(R Z6847 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3254 127),(R Z7359 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4886 u72 72) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R Z6036 u82 82),Z1490,Z1490⟩,⟨Z2494,(R Z6977 u108 108),Z2494,Z2494⟩,⟨Z3525,(R Z7665 u118 118),Z3525,Z3525⟩⟩,⟨⟨Z710,(R Z5259 u102 102),Z710,Z710⟩,⟨(R Z1814 u100 100),(R Z6564 u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2778 u22 22),Z7100,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3746,(R (R Z7761 u108 108) u118 118),Z3746,Z3746⟩⟩,⟨⟨(R u24 Z971 24),(R Z5504 u48 48),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2004,(R Z6737 u68 68),Z2004,Z2004⟩,⟨Z3071,(R Z7216 u82 82),Z3071,Z3071⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4777 u72 72) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1304 26),(R (R Z5813 u48 48) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u36 Z2244 36),(R (R Z6869 u68 68) u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3293 127),(R Z7576 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z529 15),Z5061,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1519 26),Z6140,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2532 113),(R Z6999 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3596,(R Z7692 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z735 15),(R Z5295 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1832 36),Z6628,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u24 Z2872 24),Z7127,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3861,(R (R Z7789 u108 108) u118 118),Z3861,Z3861⟩⟩,⟨⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z5635 u106 106),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2040,(R (R Z6754 u68 68) u82 82),Z2040,Z2040⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7236 u82 82) u118 118),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4827 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,(R Z5851 u106 106),Z1381,Z1381⟩,⟨Z2343,Z6890,Z2343,Z2343⟩,⟨Z3326,(R Z7607 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5144 u48 48),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6215 u82 82) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7019 u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3665,(R (R Z7724 u108 108) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z761 15),(R Z5439 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1912,Z6672,Z1912,Z1912⟩,⟨(R u113 Z2947 113),Z7148,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3886,(R Z7817 u118 118),Z3886,Z3886⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5704 u48 48),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2102,(R (R Z6790 u68 68) u116 116),Z2102,Z2102⟩,⟨Z3177,(R (R Z7255 u82 82) u118 118),Z3177,Z3177⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4672 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1199 24),(R Z5736 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2144,(R (R Z6834 u68 68) u108 108),Z2144,Z2144⟩,⟨(R Z3229 u118 118),(R (R Z7286 u82 82) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4868 u72 72) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1438,(R Z6003 u68 68),Z1438,Z1438⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6915 u82 82) u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3488,Z7642,Z3488,Z3488⟩⟩,⟨⟨Z693,Z5221,Z693,Z693⟩,⟨(R u36 Z1723 36),Z6539,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2706 49),(R Z7045 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3718,Z7747,Z3718,Z3718⟩⟩,⟨⟨Z948,Z5482,Z948,Z948⟩,⟨Z1939,(R Z6723 u68 68),Z1939,Z1939⟩,⟨(R u63 Z3025 63),(R Z7171 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4160,(R Z7845 u108 108),Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4759 u72 72) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1292 26),(R (R Z5796 u102 102) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2191,(R (R Z6851 u68 68) u108 108),Z2191,Z2191⟩,⟨(R u127 Z3259 127),Z7413,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4891 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,Z6065,Z1496,Z1496⟩,⟨Z2504,Z6983,Z2504,Z2504⟩,⟨Z3553,Z7672,Z3553,Z3553⟩⟩,⟨⟨Z714,Z5265,Z714,Z714⟩,⟨(R u36 Z1820 36),Z6588,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2823 63),(R Z7105 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3773,Z7765,Z3773,Z3773⟩⟩,⟨⟨(R u24 Z977 24),(R Z5599 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2010,(R Z6741 u68 68),Z2010,Z2010⟩,⟨Z3087,(R Z7220 u82 82),Z3087,Z3087⟩,(R Z4354 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4782 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1308 26),(R (R Z5819 u48 48) u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R (R Z6875 u68 68) u108 108) u116 116),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 Z3297 127),(R Z7585 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5069 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1535 86),(R Z6151 u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),(R Z7004 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3616,Z7696,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),Z5300,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1836 36),Z6640,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7131,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3866,(R Z7798 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5654 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u36 Z2049 36),(R (R Z6758 u68 68) u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3126 63),(R Z7241 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4834 u48 48) u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,(R Z5870 u48 48),Z1392,Z1392⟩,⟨Z2348,Z6894,Z2348,Z2348⟩,⟨Z3375,(R Z7615 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R Z5162 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R (R Z6228 u82 82) u118 118),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z7026,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3675,Z7729,Z3675,Z3675⟩⟩,⟨⟨(R u79 Z788 79),Z5443,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u102 102),(R (R Z6683 u108 108) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2956 113),(R Z7153 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4000 u72 72),(R Z7826 u108 108),(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩,⟨⟨(R u24 Z1130 24),(R Z5719 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2109,(R Z6810 u68 68),Z2109,Z2109⟩,⟨Z3199,(R (R Z7260 u82 82) u108 108),Z3199,Z3199⟩,(R Z4600 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5740,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2148,(R Z6838 u68 68),Z2148,Z2148⟩,⟨(R u63 Z3238 63),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4874 u72 72) u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1447,(R Z6016 u68 68),Z1447,Z1447⟩,⟨(R (R Z2400 u102 102) u106 106),Z6964,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3496,Z7646,Z3496,Z3496⟩⟩,⟨⟨Z697,Z5244,Z697,Z697⟩,⟨(R (R Z1761 u100 100) u102 102),Z6548,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3726,(R Z7752 u118 118),Z3726,Z3726⟩⟩,⟨⟨Z960,(R (R Z5490 u48 48) u106 106),Z960,Z960⟩,⟨Z1943,(R (R Z6728 u68 68) u116 116),Z1943,Z1943⟩,⟨(R u127 Z3050 127),(R Z7178 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4194,(R (R Z7849 u116 116) u118 118),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4765 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1296 26),(R (R Z5801 u102 102) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2214,(R Z6855 u68 68),Z2214,Z2214⟩,⟨(R u63 Z3265 63),(R Z7450 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4898 u48 48) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1501 26),(R Z6096 u118 118),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2524 49),Z6991,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,(R (R Z7679 u108 108) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z718,(R (R Z5281 u48 48) u102 102),Z718,Z718⟩,⟨(R u36 Z1824 36),Z6604,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2840 127),Z7111,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3813,(R Z7774 u118 118),Z3813,Z3813⟩⟩,⟨⟨(R u24 Z983 24),(R Z5604 u48 48),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2028,(R (R Z6745 u68 68) u116 116),Z2028,Z2028⟩,⟨Z3094,(R (R Z7224 u82 82) u116 116),Z3094,Z3094⟩,Z4364⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4802 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1341,(R (R Z5843 u48 48) u106 106),Z1341,Z1341⟩,⟨Z2319,(R (R Z6879 u68 68) u118 118),Z2319,Z2319⟩,⟨Z3316,Z7589,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z555 79),Z5091,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),(R Z6159 u116 116),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2544 49),Z7010,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,Z7708,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),(R Z5308 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1843 36),(R Z6648 u118 118),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7135 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,⟨Z3875,(R Z7806 u118 118),Z3875,Z3875⟩⟩,⟨⟨(R u86 Z1057 86),(R Z5659 u48 48),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z6762 u68 68) u82 82) u118 118),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3151 127),(R (R Z7246 u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4520 u102 102)⟩⟩,⟨⟨⟨Z262,(R Z4838 u72 72),Z262,Z262⟩,⟨(R u26 Z1396 26),(R Z5960 u68 68),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2357,(R Z6899 u118 118),Z2357,Z2357⟩,⟨Z3395,(R Z7620 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z645 79),(R Z5183 u48 48),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),(R Z6282 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2636 113),(R Z7030 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,Z7734,Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5455 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1927,(R Z6696 u118 118),Z1927,Z1927⟩,⟨(R u26 Z2978 26),Z7157,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R (R Z4024 u72 72) u106 106),(R (R Z7830 u116 116) u118 118),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨Z1171,(R Z5723 u102 102),Z1171,Z1171⟩,⟨(R Z2130 u106 106),(R Z6814 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3203,(R Z7266 u82 82),Z3203,Z3203⟩,(R Z4616 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4710 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1282 u90 90),(R Z5747 u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2152,(R (R Z6843 u68 68) u108 108),Z2152,Z2152⟩,⟨(R u127 Z3250 127),(R Z7338 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4879 u48 48) u72 72),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1478,(R (R Z6023 u68 68) u118 118),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6970,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,Z7651,Z3506,Z3506⟩⟩,⟨⟨Z706,(R Z5254 u48 48),Z706,Z706⟩,⟨(R u36 Z1774 36),(R Z6558 u116 116),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2767,Z7096,Z2767,Z2767⟩,⟨Z3739,(R Z7757 u118 118),Z3739,Z3739⟩⟩,⟨⟨Z966,Z5496,Z966,Z966⟩,⟨Z1977,(R Z6732 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3061 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4238 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4772 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1300 26),(R Z5808 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2237 u108 108),(R Z6862 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3271 63),(R Z7488 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4902 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1510,Z6119,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6995,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3589,(R Z7687 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z726 15),(R Z5288 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),Z6616,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2852 127),Z7121,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3830,(R Z7782 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u24 Z989 24),(R (R Z5618 u102 102) u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2033,(R (R Z6749 u68 68) u82 82),Z2033,Z2033⟩,⟨Z3110,(R Z7229 u82 82),Z3110,Z3110⟩,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4809 u48 48) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R (R Z5847 u48 48) u106 106),Z1369,Z1369⟩,⟨Z2329,(R (R Z6883 u68 68) u118 118),Z2329,Z2329⟩,⟨Z3320,Z7596,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z603 76),Z5135,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z7014 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3641,Z7714,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z752 79),Z5312,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,Z6660,Z1892,Z1892⟩,⟨(R u49 Z2932 49),(R Z7142 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3879,(R Z7811 u108 108),Z3879,Z3879⟩⟩,⟨⟨(R u86 Z1110 86),(R (R Z5676 u48 48) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,(R Z6778 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3162 127),(R Z7250 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4536⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z4850 u72 72) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1407 26),(R Z5980 u68 68),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2367,(R Z6904 u82 82),Z2367,Z2367⟩,⟨Z3452,(R Z7626 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),Z5211,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6423,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R (R Z7034 u116 116) u118 118),Z2658,Z2658⟩,⟨Z3701,(R Z7739 u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5460 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,(R Z6708 u116 116),Z1931,Z1931⟩,⟨Z3002,(R Z7163 u108 108),Z3002,Z3002⟩,⟨(R Z4038 u72 72),(R (R Z7834 u108 108) u116 116),(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩,⟨⟨(R Z1179 u88 88),Z5727,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,(R Z6819 u68 68),Z2135,Z2135⟩,⟨Z3215,(R Z7272 u82 82),Z3215,Z3215⟩,(R Z4636 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21188 ok21188)
