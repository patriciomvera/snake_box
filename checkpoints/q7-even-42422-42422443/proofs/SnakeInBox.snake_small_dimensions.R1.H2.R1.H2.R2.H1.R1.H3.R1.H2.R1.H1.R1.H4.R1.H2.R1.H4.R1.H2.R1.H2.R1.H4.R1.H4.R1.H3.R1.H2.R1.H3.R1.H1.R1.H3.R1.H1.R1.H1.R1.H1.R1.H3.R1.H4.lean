import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 1324114369164140550) (lf 113261912113206) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1071978770998050958) (lf 12818677820) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332435) (lf 8560199078488010473528) (lf 8255332435) (lf 8255332435))) (node (node (lf 1138699) (lf 1080969474624847936) (lf 1138699) (lf 1138699)) (node (lf 33538661834773) (lf 7600959378354602573878) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272585) (lf 9002677715489687502856) (lf 6510272585) (lf 6510272585)) (node (lf 16846250171) (lf 120953527566416) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 14362001432) (lf 5570453523) (lf 5570453523)) (node (lf 12886417588) (lf 1135020364117508174) (lf 12886417588) (lf 12886417588)) (node (lf 1843423) (lf 76971183226892) (lf 1843423) (lf 1843423)) (lf 3211529)) (node (node (lf 33537319477269) (lf 138548935098396) (lf 33537319477269) (lf 33537319477269)) (node (lf 13490495621) (lf 81370236370964) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044900) (lf 882796790993616934) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227975))) (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (node (lf 15772115115) (lf 138551351017536) (lf 15772115115) (lf 15772115115)) (node (lf 12396716473473078722576) (lf 107759388057668) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 68727329169461) (lf 9003056044246666379320) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7453250302387237781643) (lf 131952335061104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 7600959383852160712768) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900407449786155080) (lf 8117396129536604045320) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 141304224719069)) (node (node (lf 83418980840616371656237074) (lf 1135006070465789976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9224227823600260169882) (lf 1008923972329013334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 9002776801278559600660) (lf 942187) (lf 942187)) (lf 3473693)) (node (node (lf 720662262378037388) (lf 8043618171436002656284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7047028807) (lf 105014501015590) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 93463857561642) (lf 7315742795) (lf 7315742795)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 16107044948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 115455096930384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 127550328799292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155205) (lf 123154966773776) (lf 1155205) (lf 1155205)) (node (lf 65424633258007) (lf 9298239982621621616704) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 9002893888271801679880) (lf 1810525) (lf 1810525)) (lf 2056383)) (node (node (lf 12282159251) (lf 109959216431128) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 74773166686216) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 909808493555843092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 1237135) (lf 8043708243428550230044) (lf 1237135) (lf 1237135)) (node (lf 127556839309448) (lf 93464864358442) (lf 127556839309448) (lf 127556839309448)) (node (lf 1639378441600868452) (lf 1098976173398392882) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342685))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158069854226) (lf 819754096281436212) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7852433429) (lf 1098999268176199772) (lf 7852433429) (lf 7852433429)) (node (lf 8658034793) (lf 9002956971651933814852) (lf 8658034793) (lf 8658034793))) (node (node (lf 1187857) (lf 810733698323546136) (lf 1187857) (lf 1187857)) (node (lf 31339772813337) (lf 981897974504915022) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305051) (lf 6789167508031340363788) (lf 15101305051) (lf 15101305051)) (lf 8657838145)) (node (node (lf 3959660571) (lf 1135024762163740696) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 945860934504169484) (lf 17248559289) (lf 17248559289)) (node (lf 7449944167) (lf 1098959680724140052) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 15100813469) (lf 11677925422) (lf 15100813469) (lf 15100813469)) (node (lf 14832722117) (lf 882810542673657912) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 1098979471933276216) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245)))) (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 105565599039546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843434569) (lf 107758515437636) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846332147) (lf 990893079265935416) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 109964249989192) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 8855364996966898057270) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839069209) (lf 7231889363602151653384) (lf 5839069209) (lf 5839069209)) (node (lf 68727732084797) (lf 134148204101712) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161191059) (lf 983064) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232299) (lf 117655797940308) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 1044912086343876620) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 51131384569877) (lf 7084360458003596869660) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 945860935041040404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860028488) (lf 882796791798988838) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162443))) (node (node (node (lf 1335443) (lf 864780748316999696) (lf 1335443) (lf 1335443)) (node (lf 1392780) (lf 131954818023496) (lf 1392780) (lf 1392780)) (node (lf 102157552558725185994768402) (lf 6375997510) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676543674628493180980) (lf 107757508788284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1206973497100812292) (lf 864770297587499024) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134152768102578) (lf 7896134310629814681664) (lf 134152768102578) (lf 134152768102578)) (node (lf 50033349713947) (lf 882780298319200264) (lf 50033349713947) (lf 50033349713947)) (lf 140754468896988)) (node (node (lf 99516339626131) (lf 102262634922008) (lf 99516339626131) (lf 99516339626131)) (node (lf 33539064504349) (lf 1080987063925211232) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990885) (lf 828743699323617300) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 990879889489035404) (lf 7379562406379015110684) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729796874309) (lf 105014501179430) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 8560172049193664806954) (lf 16040943819) (lf 16040943819)) (lf 3227987))) (node (node (node (lf 13221601413) (lf 981874339434151964) (lf 13221601413) (lf 13221601413)) (node (lf 16174817455) (lf 14362280022) (lf 16174817455) (lf 16174817455)) (node (lf 5704933397) (lf 7248535632) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 1098993765584617532) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 810727103401459728) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 927851482454802504) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 909801896888844296) (lf 68725718605909) (lf 68725718605909)) (lf 1958079)) (node (node (lf 14429905047) (lf 1008919572671741976) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 1098953083654496264) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 81371108704276) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 1318945) (lf 1080949679992766492) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 105014769844266) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960495) (lf 990889780731052082) (lf 7449960495) (lf 7449960495)) (lf 3473761))) (node (node (node (lf 9739988966106397196292) (lf 1335416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133602945179827) (lf 864790090139303988) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 1099005865245966440) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 127550328799302) (lf 8389615723) (lf 8389615723))) (node (node (lf 10035389081661512728588) (lf 1008892084880637976) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136281) (lf 1135020364117213262) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853149) (lf 7231952416195958210572) (lf 14832853149) (lf 14832853149)) (lf 17248952545)) (node (node (lf 85232590957988797898440714) (lf 138546787581976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 614467) (lf 1044912086343999500) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 9003056024455457079316) (lf 7449927719) (lf 7449927719)) (lf 3473729)) (node (node (lf 1368227) (lf 105565196386356) (lf 1368227) (lf 1368227)) (node (lf 14765605060) (lf 101161445752888) (lf 14765605060) (lf 14765605060)) (node (lf 62129722695761) (lf 8117450199120411656248) (lf 62129722695761) (lf 62129722695761)) (lf 3342701)))) (node (node (node (node (lf 9518817189505810874372) (lf 3539325) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1342104577880973322) (lf 138550948364346) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 62127843434513) (lf 107764957970500) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 8117513249515194957880) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 119857706909780) (lf 5033517067) (lf 5033517067)) (node (lf 3825639445) (lf 864793388674187322) (lf 3825639445) (lf 3825639445)) (node (lf 6510256153) (lf 801715504489578504) (lf 6510256153) (lf 6510256153)) (lf 68727329366109)) (node (node (lf 14161240211) (lf 900818886352863256) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 123153356161108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 9003056020057410568204) (lf 123709958095008) (lf 123709958095008)) (lf 3440913)) (node (node (lf 85837127663781805736280076) (lf 8264952078723155656732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 105013293449236) (lf 1646665) (lf 1646665)) (node (lf 131957033582820) (lf 9002812842170206535722) (lf 131957033582820) (lf 131957033582820)) (lf 3342667))) (node (node (node (lf 73733) (lf 105564055535640) (lf 73733) (lf 73733)) (node (lf 11142328850567594852366) (lf 117661569302606) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 7248535622) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 1098986069003108412) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940491) (lf 85771570872336) (lf 9731940491) (lf 9731940491)) (node (lf 134152768102548) (lf 9298086860234290741312) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003542139091) (lf 945830694041911304) (lf 138003542139091) (lf 138003542139091)) (lf 909407)) (node (node (lf 98966516703378) (lf 1008911876090232856) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311925) (lf 105013293342740) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 828743700665794580) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 9298023790048298139676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 105014501408806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 7231952437086679138354) (lf 15772246187) (lf 15772246187)) (lf 3211609))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660560) (lf 131956428636256) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 1044950575089516626) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 1044942872669372484) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 7896134284241535614992) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 109959216529480) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 74774039101448) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 1677910025) (lf 117653516222488) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 860285394758287372) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 9002893894868871446548) (lf 893029) (lf 893029)) (lf 3227955)) (node (node (lf 6509830173) (lf 8855446047466539712540) (lf 6509830173) (lf 6509830173)) (node (lf 14698537163) (lf 105015306485810) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 882806686598266936) (lf 16175194343) (lf 16175194343)) (lf 3228003))) (node (node (node (lf 110510650499207) (lf 1008906383028650038) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929043885775664726162) (lf 9298086853637220974644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135254830145746) (lf 5460866824533992112136) (lf 135254830145746) (lf 135254830145746)) (node (lf 8255135803) (lf 1044946171204337738) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731940489) (lf 11677319192) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023577) (lf 9298122896727891165262) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 8117396131735627300876) (lf 139103322218653) (lf 139103322218653)) (lf 3162371)) (node (node (lf 14698127515) (lf 105563585773596) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 1098955282677751820) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 828753594928267302) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 19596607540) (lf 117659824472116) (lf 19596607540) (lf 19596607540)) (node (lf 120959836651660) (lf 107764957872188) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132323209296) (lf 909828284765225016) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 117660629778496) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 990899682979577924) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8560280143281303289912) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 1008923975214694486) (lf 11476787339) (lf 11476787339)) (node (lf 7852236853) (lf 1135009369000935482) (lf 7852236853) (lf 7852236853)) (node (lf 8120967241) (lf 828737102924939272) (lf 8120967241) (lf 8120967241)) (lf 114852675792889672658419772)) (node (node (lf 46731190542357) (lf 981883680853491736) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 8265123247394833252438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876645) (lf 6567806583544469602324) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 88521223348365) (lf 7084369465202851627036) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 1098959680724262932) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033566408) (lf 8560118005998136262698) (lf 131957033566408) (lf 131957033566408)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 117660831105048) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 138552290541646) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 111057922941002) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135041812513980596) (lf 111056043720764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940485) (lf 105562780467216) (lf 9731940485) (lf 9731940485)) (node (lf 31339772698647) (lf 1135012667535818816) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191345281055680184474) (lf 1098953083654209544) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 1237015) (lf 109956800512024) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696767540) (lf 860268901815189512) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925315) (lf 828743702544842772) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 1564833) (lf 8265042150715703230492) (lf 1564833) (lf 1564833)) (node (lf 7047028745) (lf 882810541734133802) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594314408036) (lf 828760195219259442) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178845))) (node (node (node (lf 9597689991) (lf 12886237248) (lf 9597689991) (lf 9597689991)) (node (lf 63225878454323) (lf 16912449656) (lf 63225878454323) (lf 63225878454323)) (node (lf 7852499029) (lf 1098993770618060882) (lf 7852499029) (lf 7852499029)) (node (lf 8121147497) (lf 990899676335702084) (lf 8121147497) (lf 8121147497))) (node (node (lf 13892706443) (lf 79172890951696) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 1008916275747618888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 7231790286609372577804) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034785)) (node (node (lf 3825410069) (lf 138546787287064) (lf 3825410069) (lf 3825410069)) (node (lf 96718788228421268288241696) (lf 882782499154460684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 9002920916466635718676) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 6509830161) (lf 98967723868206) (lf 6509830161) (lf 6509830161)) (node (lf 14698504331) (lf 105015306715186) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 945857082320977976) (lf 16040943791) (lf 16040943791)) (lf 3228009))) (node (node (node (lf 900799099506311300) (lf 102265521111098) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3825639475) (lf 8265105214304626065460) (lf 3825639475) (lf 3825639475)) (node (lf 6510272597) (lf 630578719991365640) (lf 6510272597) (lf 6510272597)) (node (lf 16980598971) (lf 1044950569250865232) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 12885426200) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897460) (lf 9298140911126400680014) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 882782497342455820) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 14698111115) (lf 119857237147676) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 860288693830090772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 828753596270444582) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 115461539381308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 101162318086200) (lf 1990771) (lf 1990771)) (lf 3342709))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 12214501430) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130856783569038) (lf 7248535612) (lf 130856783569038) (lf 130856783569038)) (node (lf 8255332403) (lf 909828287046959160) (lf 8255332403) (lf 8255332403))) (node (node (lf 1006739467) (lf 1135012670153392192) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299827) (lf 8265042165009354391606) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120967255) (lf 747672310303211528) (lf 8120967255) (lf 8120967255)) (node (lf 16846119099) (lf 1098999263142838352) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 14630469656) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 981902372551442516) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 909804095912099852) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 33537319477261) (lf 7084333436405832597532) (lf 33537319477261) (lf 33537319477261)) (node (lf 15369543813) (lf 909832138022010900) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 909818389160493094) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260743))) (node (node (node (lf 1597575) (lf 734172510832263184) (lf 1597575) (lf 1597575)) (node (lf 15771984011) (lf 113263120072776) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 1098986074036666436) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 1098979471933669432) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1155085) (lf 1135039058432458864) (lf 1155085) (lf 1155085)) (node (lf 134702322573461) (lf 8265042170506912530496) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691792315561036808216) (lf 8560117987306438590472) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 140754468946164)) (node (node (lf 83418980840614172431630340) (lf 864791188308672536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738222026805) (lf 9298167937122211463254) (lf 35738222026805) (lf 35738222026805)) (node (lf 13060808272824844976194) (lf 6789203541226405904404) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3490077)) (node (node (lf 8117288054694580748428) (lf 8855274910680699322396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899528713) (lf 882810541465698342) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 1044928579018129450) (lf 7315742763) (lf 7315742763)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 837759151358033948) (lf 10000343173) (lf 10000343173)) (node (lf 1581231) (lf 983124) (lf 1581231) (lf 1581231)) (node (lf 6241820755) (lf 120952655151184) (lf 6241820755) (lf 6241820755)) (node (lf 8121147447) (lf 7248412732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286285) (lf 131951059927056) (lf 1286285) (lf 1286285)) (node (lf 93696104730989123407855638) (lf 7896134315027861192776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 74772159971336) (lf 53332555817045) (lf 53332555817045)) (lf 2023663)) (node (node (lf 14429642899) (lf 113255335444504) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 945830694914506760) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 81369229656084) (lf 1876069) (lf 1876069)) (lf 3244331)) (node (node (lf 1564823) (lf 8265069172313467502620) (lf 1564823) (lf 1564823)) (node (lf 15570903176) (lf 945860936517435434) (lf 15570903176) (lf 15570903176)) (node (lf 1957999) (lf 882803388868755506) (lf 1957999) (lf 1957999)) (lf 3318163))) (node (node (node (lf 747680011046158471) (lf 14631067738) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11289920815357093109778) (lf 9297978767246163886132) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 64327672045637) (lf 1098999263142862940) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121032761) (lf 111056043720774) (lf 8121032761) (lf 8121032761))) (node (node (lf 44531361898505) (lf 837755296490422296) (lf 44531361898505) (lf 44531361898505)) (node (lf 66524279136309) (lf 1008919572671791182) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 765688907835981836) (lf 139103322218715) (lf 139103322218715)) (lf 17249050865)) (node (node (lf 6107144219) (lf 1080987063388209176) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 945832893937762316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 8560235087493820203028) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 15100813457) (lf 138550143057966) (lf 15100813457) (lf 15100813457)) (node (lf 13624713357) (lf 105015709057080) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 882806686732550200) (lf 1974385) (lf 1974385)) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 109963645616186) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 909834889686761540) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 1044936275599687736) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 1008919577168183374) (lf 2885804043) (lf 2885804043)) (node (lf 4094107701) (lf 8855446061760190873654) (lf 4094107701) (lf 4094107701)) (node (lf 8120885273) (lf 765686708812726280) (lf 8120885273) (lf 8120885273)) (node (lf 68727732019261) (lf 9003056058540317540434) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013723795) (lf 16912449560) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 1135024762163740756) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321745) (lf 76973062357004) (lf 6510321745) (lf 6510321745)) (lf 3293453)) (node (node (lf 51131384569869) (lf 7379508363183486566428) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 990896931314827284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 91264834388006) (lf 132506789404873) (lf 132506789404873)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 927831143100301328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 13422755912) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 115455096930374) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187076642734132) (lf 945863679390810172) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1206980094371930122) (lf 79170474541072) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1098979476296319124) (lf 8043708263219759530048) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 74771488800776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056863)) (node (node (lf 99516339626117) (lf 1135009369000722456) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860085) (lf 9298240000213807661152) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876163) (lf 7231952420594004721684) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 270351) (lf 7600923335263932383260) (lf 270351) (lf 270351)) (node (lf 44535120437257) (lf 91265841102886) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 909820588586516522) (lf 16040943787) (lf 16040943787)) (lf 3277139))) (node (node (node (lf 13221666949) (lf 1008895937198424092) (lf 13221666949) (lf 13221666949)) (node (lf 1581201) (lf 123159932829786) (lf 1581201) (lf 1581201)) (node (lf 51132995625029) (lf 134153237332048) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 127550597431356) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 7084387473004291375120) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 9298086864632337252424) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 945830694042075144) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286)) (node (node (lf 963870385950048390) (lf 1080977167783411736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 860268902083624972) (lf 1564859) (lf 1564859)) (node (lf 860261) (lf 1098959680723976212) (lf 860261) (lf 860261)) (lf 3506479)) (node (node (lf 2214830105) (lf 85769960718364) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1098983323848310826) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927727) (lf 1044932977064804402) (lf 7449927727) (lf 7449927727)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 16912769148) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 133603213615283) (lf 864790092555223092) (lf 133603213615283) (lf 133603213615283)) (node (lf 1761367) (lf 1099005860212703327) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 7248412742) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728584) (lf 1080949679992307736) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953542169) (lf 8265105228598277226574) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766813) (lf 828739301948194828) (lf 139103053766813) (lf 139103053766813)) (lf 17248952513)) (node (node (lf 10537361555) (lf 95667980976156) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 105012756578316) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1098959680724369428) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 1400995) (lf 109963242962996) (lf 1400995) (lf 1400995)) (node (lf 120959836651660) (lf 945860937456959544) (lf 120959836651660) (lf 120959836651660)) (node (lf 70926084186193) (lf 8560172056890246201400) (lf 70926084186193) (lf 70926084186193)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370923) (lf 109964048269376) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62128917192777) (lf 107758515519556) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 8560235107285029503032) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 123156241842260) (lf 10403029131) (lf 10403029131)) (node (lf 7852204085) (lf 8855301948771138011194) (lf 7852204085) (lf 7852204085)) (node (lf 8120868937) (lf 9002812823478508863496) (lf 8120868937) (lf 8120868937)) (lf 68727329366077)) (node (node (lf 14161436819) (lf 927840484519739416) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1135030259721961556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 6789149498030877360148) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457297)) (node (node (lf 86322065875085) (lf 8855247889082935050268) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453701) (lf 81371108990996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 828755793951522858) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440975))) (node (node (node (lf 4630585349) (lf 109964249595928) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 123159127523406) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 134148203995206) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 5369282620) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246859) (lf 6862891436130552741904) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 963875879145603136) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 990866690986704904) (lf 138003542139083) (lf 138003542139083)) (lf 115457138689183988937637950)) (node (node (lf 98966046916740) (lf 105561169854488) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723839311901) (lf 107764958093380) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 7748461254658811691028) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 1319067) (lf 7600959364060951412764) (lf 1319067) (lf 1319067)) (node (lf 7047094345) (lf 1098983323579875366) (lf 7047094345) (lf 7047094345)) (node (lf 1126030764498567338) (lf 828760192669122610) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277145))) (node (node (node (lf 4764852231) (lf 12080930868) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 15033368672) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1044950569250971730) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1098986069003124804) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 963849490866536464) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 8265105225299742343240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1098953083654373384) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 31338296188949) (lf 123151745450008) (lf 31338296188949) (lf 31338296188949)) (node (lf 70922862567481) (lf 860288693293219852) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852564549) (lf 81369229738004) (lf 7852564549) (lf 7852564549)) (lf 3277107)) (node (node (lf 2214797329) (lf 1008892086491807772) (lf 2214797329) (lf 2214797329)) (node (lf 15772278987) (lf 97862910869554) (lf 15772278987) (lf 15772278987)) (node (lf 16175194319) (lf 101159767867448) (lf 16175194319) (lf 16175194319)) (lf 3342691))) (node (node (node (lf 110510650499205) (lf 864793393975787578) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061900174174208146) (lf 1008905279020630068) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 122060220809366) (lf 6789032397843495747592) (lf 122060220809366) (lf 122060220809366)) (node (lf 16980599027) (lf 111057922818122) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 12080021528) (lf 10805715081) (lf 10805715081)) (node (lf 11511308765289750364184) (lf 8265123242996786741326) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16980353181) (lf 8560117989505461846028) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 12550627475) (lf 109961632350236) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 860278798225293332) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7231952430489609371686) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 19596607492) (lf 123157382692916) (lf 19596607492) (lf 19596607492)) (node (lf 14765555852) (lf 107758515421244) (lf 14765555852) (lf 14765555852)) (node (lf 16175194345) (lf 101160439038008) (lf 16175194345) (lf 16175194345)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 12396716473473078771784) (lf 990899676537126980) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727597867093) (lf 990893080339775544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476885643) (lf 117660831383638) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 8265105217603160948794) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510157849) (lf 7453313342881852227592) (lf 6510157849) (lf 6510157849)) (lf 114852675792889672658288700)) (node (node (lf 46732801155093) (lf 1008905279020367896) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078634) (lf 981902374564741206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942181) (lf 6789167512429386874900) (lf 942181) (lf 942181)) (lf 3424537)) (node (node (lf 121506840682645) (lf 7084387479601361141788) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436416071) (lf 860280998456541222) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 828755797172748330) (lf 1925227) (lf 1925227)) (lf 3211601))) (node (node (node (lf 172037) (lf 123158389325848) (lf 172037) (lf 172037)) (node (lf 11745419407) (lf 14362001492) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1098989372571549770) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908639412) (lf 1044946171204288572) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10537279629) (lf 109960827043856) (lf 10537279629) (lf 10537279629)) (node (lf 65424767508519) (lf 963875881427320896) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675162) (lf 882780298453483528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105535)) (node (node (lf 3691192343) (lf 963880277192015896) (lf 3691192343) (lf 3691192343)) (node (lf 11658900736126696767516) (lf 882810539452432392) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925283) (lf 9002839851673342902292) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 1269911) (lf 8855337961075482624028) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 882798991828877354) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639371844329750628) (lf 9002839868166017318962) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 63225878470707) (lf 837765196256067630) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820693) (lf 1098993765584724050) (lf 6241820693) (lf 6241820693)) (node (lf 8121131113) (lf 1044942872669454404) (lf 8121131113) (lf 8121131113))) (node (node (lf 11745222791) (lf 1134986279256752144) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 9298167929425630068808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105181121531399715726983196) (lf 666609716033650700) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 8658034753)) (node (node (lf 3825410057) (lf 981902372551442456) (lf 3825410057) (lf 3825410057)) (node (lf 11806492703664705601568) (lf 76972189859852) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 990873288056635412) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 6510092321) (lf 105564793733166) (lf 6510092321) (lf 6510092321)) (node (lf 15772246155) (lf 97863783407666) (lf 15772246155) (lf 15772246155)) (node (lf 16040911055) (lf 990893079265771576) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 109960357789828) (lf 1135009371618508858) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579221) (lf 7084387493895012302902) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167561) (lf 6789068426640514777096) (lf 5839167561) (lf 5839167561)) (node (lf 16846315739) (lf 115455969345616) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 13422362648) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897460) (lf 1008919574282502222) (lf 105565532897460) (lf 105565532897460)) (node (lf 778331) (lf 76971183144972) (lf 778331) (lf 778331)) (lf 3293443)) (node (node (lf 14698373275) (lf 123155772080156) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 105013293056020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 7748461264554416341030) (lf 66528037642341) (lf 66528037642341)) (lf 3342661)) (node (node (lf 30239724199943) (lf 102266795671606) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532717199) (lf 120959097602108) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 1098979471933358136) (lf 7852679251) (lf 7852679251)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 123157516910646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 134153237332028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 9002920936257845018680) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812045835) (lf 1008916278633300040) (lf 1812045835) (lf 1812045835)) (node (lf 3557187605) (lf 8855337975369133785142) (lf 3557187605) (lf 3557187605)) (node (lf 6510272537) (lf 6789167505832317108232) (lf 6510272537) (lf 6510272537)) (node (lf 9298289549712696230074) (lf 127550597431376) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 15033171992) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 1008923970718318676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 945832893065330700) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 33537050976269) (lf 6715425576528734748700) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 105013293219860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757368004680) (lf 91264834306086) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293511))) (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 13422461000) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026200147) (lf 1098986069003329604) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582258228) (lf 107756837699644) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 15944059559947) (lf 702640708586242064) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 8855337980866691924032) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 828737105475076104) (lf 1794139) (lf 1794139)) (lf 140754468946140)) (node (node (lf 83418980840616371454885892) (lf 100063611633688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 1135024762164019286) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 801722101559345172) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 990879889489084556) (lf 837755300651417628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259986953) (lf 105014501097510) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266859) (lf 93465736609834) (lf 8255266859) (lf 8255266859)) (lf 3162451))) (node (node (node (lf 13221568645) (lf 864780749122306076) (lf 13221568645) (lf 13221568645)) (node (lf 1433745) (lf 16912449620) (lf 1433745) (lf 1433745)) (node (lf 5704933445) (lf 127550328922192) (lf 5704933445) (lf 5704933445)) (node (lf 7986896951) (lf 134148203872316) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 9664659472) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8265069196502723313736) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1044909887320539144) (lf 68725987057755) (lf 68725987057755)) (lf 2023615)) (node (node (lf 12282159239) (lf 963883575726948376) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1044940126038065160) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 990873288056471572) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 1564815) (lf 8855364982673246896156) (lf 1564815) (lf 1564815)) (node (lf 127556839309448) (lf 990896932791222314) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211023) (lf 97861904154674) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 102816619602099) (lf 837768492375031860) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 127556167499880) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 115454224498758) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 44531361882121) (lf 864776894657298456) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 1080977167783460942) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 801717704855011340) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 3959644179) (lf 123153356161048) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 990868890211549196) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 9002956945263654748180) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 15101075617) (lf 100067638165556) (lf 15101075617) (lf 15101075617)) (node (lf 14832722061) (lf 101160438980664) (lf 14832722061) (lf 14832722061)) (node (lf 62129856946281) (lf 882806687403638840) (lf 62129856946281) (lf 62129856946281)) (lf 3260781)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 32438747488267) (lf 123157785346106) (lf 32438747488267) (lf 32438747488267)) (node (lf 62128917192783) (lf 909834883244310596) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 101162318168120) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033287691) (lf 117658683621460) (lf 5033287691) (lf 5033287691)) (node (lf 33538930286613) (lf 7379562422871689527354) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510256201) (lf 8560054936911655288840) (lf 6510256201) (lf 6510256201)) (lf 70926889558077)) (node (node (lf 14161207443) (lf 819754091852234776) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 1008926169741606996) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 1098955282677628940) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326221)) (node (node (lf 85835946946058649289785356) (lf 7600869292068403839004) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 1044940126843371540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 91266713518118) (lf 132506789388489) (lf 132506789388489)) (lf 3244363))) (node (node (node (lf 872488965) (lf 1080953530431176720) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 138551887888456) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020455122562727954) (lf 120952655151174) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576181) (lf 1044942872669356092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1206980094170578948) (lf 963849490866044944) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1098979476296319124) (lf 8265069192104676802624) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 104576584825607806998102042) (lf 909801896486076424) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007711)) (node (node (lf 810733704834072708) (lf 105558753935384) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860061) (lf 1135030259722158176) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 828743699994705940) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 778273) (lf 864776895999770652) (lf 778273) (lf 778273)) (node (lf 7047028805) (lf 990896932522786854) (lf 7047028805) (lf 7047028805)) (node (lf 16846250187) (lf 1044928579018293290) (lf 16846250187) (lf 16846250187)) (lf 3293523))) (node (node (node (lf 1105927) (lf 1080953531236483100) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 14630715482) (lf 1974465) (lf 1974465)) (node (lf 64327672045651) (lf 134148203995216) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 1099005860212703292) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 8043618164838932889616) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669479) (lf 963880277192114248) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 990866690986868744) (lf 68725718605853) (lf 68725718605853)) (lf 2105473)) (node (node (lf 13745439023113) (lf 113257751363608) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564855) (lf 860278797688422412) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 882786896194338836) (lf 7852630117) (lf 7852630117)) (lf 3522863)) (node (node (lf 2214830097) (lf 1134992876326518812) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 105015306321970) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 97863783284786) (lf 7449731119) (lf 7449731119)) (lf 3514795))) (node (node (node (lf 9740205143286557491204) (lf 98966985932852) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6863008549520194945170) (lf 900818887158333492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151175) (lf 134153237332076) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 134148203872326) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512712200) (lf 85769960259608) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524816023605) (lf 8855401038958056620110) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980386013) (lf 7453313345080875483148) (lf 16980386013) (lf 16980386013)) (lf 17248821441)) (node (node (lf 10537361547) (lf 98966515908636) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 76973062479884) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 6789167522324991524902) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 1466531) (lf 113261777895476) (lf 1466531) (lf 1466531)) (node (lf 13557596300) (lf 1044940129259290680) (lf 13557596300) (lf 13557596300)) (node (lf 13577380161132323242088) (lf 882806689282687032) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1342130966160039946) (lf 113262583201856) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 53331750363153) (lf 945863686705791044) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 945857084065988664) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 10939727956) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 9298059835337991585850) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704851481) (lf 828737102253850632) (lf 5704851481) (lf 5704851481)) (lf 68727329235005)) (node (node (lf 1220629) (lf 98961684070424) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 131949449314388) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 747678906030800916) (lf 140752589668512) (lf 140752589668512)) (lf 3490065)) (node (node (lf 121506572230805) (lf 9297969746852769595420) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528773) (lf 1098959680724000788) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542600) (lf 7231952432688632627242) (lf 128108541542600) (lf 128108541542600)) (lf 3457359))) (node (node (node (lf 1409392645) (lf 13086916632) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 131955220676686) (lf 11745452199) (lf 11745452199)) (node (lf 133605092909203) (lf 111057050402890) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754100) (lf 127550328717372) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10537246859) (lf 7084252365015470014480) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 1008911876090396736) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1044909887320457224) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 810733704834072708) (lf 1135012667535654936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810909) (lf 120959097626716) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 8117396136133673811988) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 1319063) (lf 900805693018800156) (lf 1319063) (lf 1319063)) (node (lf 5436416009) (lf 860285396771553322) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930667) (lf 828760193340211250) (lf 68727060930667) (lf 68727060930667)) (lf 3391835))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (node (lf 32439284441139) (lf 138553498501216) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 115461539594322) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 909834882237677636) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892722831) (lf 1008885487811330064) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 963880279473832008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 6789068428839538032652) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 31337759285257) (lf 131948912214040) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 105012756185100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 958565) (lf 1098959680724058132) (lf 958565) (lf 958565)) (lf 3424567)) (node (node (lf 4362346521) (lf 9298239962830412316700) (lf 4362346521) (lf 4362346521)) (node (lf 13893197963) (lf 945860937054306354) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 909828284765143096) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 79174032212100) (lf 1008908582051905594) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929061901273685835922) (lf 1080962874132299828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 630578718649188360) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 1098989367538090058) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 12214255640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115288719541) (lf 8855419053356566134862) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232520860) (lf 828739304498331660) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3219847)) (node (node (lf 14698111123) (lf 113260167282716) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910847266882) (lf 860280997248581652) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781927) (lf 828753595599355942) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 160535408967684) (lf 131953475846196) (lf 160535408967684) (lf 160535408967684)) (node (lf 1695823) (lf 111063492804668) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 990893079265853496) (lf 17248952553) (lf 17248952553)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 89619861889040) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 12396644407632502259728) (lf 1044942872669577284) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 68727597867061) (lf 9003002001051137835064) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 1008926174237950042) (lf 13624369291) (lf 13624369291)) (node (lf 7852171285) (lf 9298239979323086733370) (lf 7852171285) (lf 7852171285)) (node (lf 8120967193) (lf 828737103596027912) (lf 8120967193) (lf 8120967193)) (lf 114852675792889672121417788)) (node (node (lf 46732801187861) (lf 1080962874132037656) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078618) (lf 9298140915524447191126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 765693304540315668) (lf 876647) (lf 876647)) (lf 3277083)) (node (node (lf 121506840682637) (lf 7379535384781250838556) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874311) (lf 860285396503117862) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 882798990016872490) (lf 7449976939) (lf 7449976939)) (lf 3244369))) (node (node (node (lf 4630683653) (lf 131952334995480) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 14630469716) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1098989367538212938) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 115454224498748) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 113259361976336) (lf 10537279629) (lf 10537279629)) (node (lf 30239992635415) (lf 8855446067257749012544) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 882780299124572168) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056439)) (node (node (lf 3691175955) (lf 1008916274136809496) (lf 3691175955) (lf 3691175955)) (node (lf 11658900734477227950108) (lf 882780300131205128) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990851) (lf 882786895388966932) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 1269903) (lf 9298059818845317169180) (lf 1269903) (lf 1269903)) (node (lf 15570903236) (lf 909832139498405930) (lf 15570903236) (lf 15570903236)) (node (lf 1639378441600868458) (lf 97861904072754) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 13825761358) (lf 11208302727) (lf 11208302727)) (node (lf 11289668611578937106450) (lf 6863008549512073887796) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 7852433477) (lf 1044956066809110620) (lf 7852433477) (lf 7852433477)) (node (lf 66528306077753) (lf 107759387934788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 8265105194513416765456) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 9298239987019668127816) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 9002677717688710758412) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8657969249)) (node (node (lf 84626873552489231146975240) (lf 1008923970718318616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 909832137485139980) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1044916484390387732) (lf 16443547845) (lf 16443547845)) (lf 3244349)) (node (node (lf 10805813393) (lf 113261375242286) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1098983324385181746) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 1044936275599523896) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 109960827576454) (lf 105564055699520) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864371) (lf 9297996782744185028662) (lf 64325255864371) (lf 64325255864371)) (node (lf 8120885333) (lf 666607515668217864) (lf 8120885333) (lf 8120885333)) (node (lf 16846315707) (lf 1098993765584617552) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 13825064984) (lf 3422773267) (lf 3422773267)) (node (lf 12416630964) (lf 9298167932724164952142) (lf 12416630964) (lf 12416630964)) (node (lf 778327) (lf 1044912086343712780) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 131951865233436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 882810540257738772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642313) (lf 8560118003799113007142) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (node (lf 130856783569098) (lf 127556167467068) (lf 130856783569098) (lf 130856783569098)) (node (lf 7852679219) (lf 909828285167910968) (lf 7852679219) (lf 7852679219)) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 12214796342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412361) (lf 134148203995196) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 945857082321141816) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 1008916280780783688) (lf 2885787659) (lf 2885787659)) (node (lf 7852171315) (lf 8265069186607118663734) (lf 7852171315) (lf 7852171315)) (node (lf 8120885321) (lf 765686707470549000) (lf 8120885321) (lf 8120885321)) (node (lf 2072701) (lf 1099005860212703312) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 16107044888) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 1080981565829988436) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827023) (lf 990868890010124300) (lf 1827023) (lf 1827023)) (lf 3178765)) (node (node (lf 51129237020685) (lf 6862999529118679597084) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 81370236452884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196226605860044872) (lf 91266713354278) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342663))) (node (node (node (lf 1335435) (lf 837759150552727568) (lf 1335435) (lf 1335435)) (node (lf 1400973) (lf 123158724870216) (lf 1400973) (lf 1400973)) (node (lf 102158438020456222141603906) (lf 111057050353734) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434528969722038816768052) (lf 909834881834975292) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887580933094851559428) (lf 9663873040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101167217918100) (lf 9298059838636526469184) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398278219) (lf 9002839845076273135624) (lf 51133398278219) (lf 51133398278219)) (lf 139105000128732)) (node (node (lf 83418980840616371656237060) (lf 864793387331960856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311931) (lf 9298167939321234718810) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 9002812830075578630164) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 990878240020267148) (lf 9297996768450533867548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436416069) (lf 909832139229970470) (lf 5436416069) (lf 5436416069)) (node (lf 7181262891) (lf 882798990822244394) (lf 7181262891) (lf 7181262891)) (lf 3195219))) (node (node (node (lf 10000375941) (lf 89620667334684) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 119861129461846) (lf 1974447) (lf 1974447)) (node (lf 7852433491) (lf 7248412735) (lf 7852433491) (lf 7852433491)) (node (lf 7986798647) (lf 115455969345596) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 138548129792016) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 8855365006862502707272) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 1098953083654291464) (lf 53332555816989) (lf 53332555816989)) (lf 1958111)) (node (node (lf 14429642887) (lf 981897974504865816) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 1044909887320743944) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1044916484390223892) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 8191210140627507527822) (lf 1008892084881096732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1044940128319766570) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 909824986633027634) (lf 7584210991) (lf 7584210991)) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 16107462768) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617462112403) (lf 9297996781644673400884) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 127550597431391) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 120952453726278) (lf 2056315) (lf 2056315))) (node (node (lf 10035389073414974177288) (lf 900805692213133336) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023607) (lf 113257751412814) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 828739301277106188) (lf 16980353243) (lf 16980353243)) (lf 17249050817)) (node (node (lf 6107389979) (lf 131949449314328) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 1044940126306500620) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9003001981259928535060) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 1008911880453062800) (lf 102266661453876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14832672909) (lf 105015709139000) (lf 14832672909) (lf 14832672909)) (node (lf 62129856946257) (lf 7748515317645549535288) (lf 62129856946257) (lf 62129856946257)) (lf 3309933)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 58827831894059) (lf 12483231802) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 107757508788287) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 1098979471933440056) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885902347) (lf 117660831105108) (lf 2885902347) (lf 2885902347)) (node (lf 64325524332597) (lf 7600923351756606799930) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967253) (lf 6789203534629336137736) (lf 8120967253) (lf 8120967253)) (lf 70926889492541)) (node (node (lf 12013756563) (lf 864790088797028376) (lf 12013756563) (lf 12013756563)) (node (lf 67623924883483) (lf 1080987063388209236) (lf 67623924883483) (lf 67623924883483)) (node (lf 140752589668572) (lf 1044912086612508684) (lf 140752589668572) (lf 140752589668572)) (lf 3375377)) (node (node (lf 85837127663781805736280084) (lf 810733700471226396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 1044916484390510612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461640) (lf 801734196187250730) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260747))) (node (node (node (lf 1409359877) (lf 1335320) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 13825114190) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 127550328922182) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461493) (lf 107759387836476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1206980094371930116) (lf 79172890460176) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 134152566751380) (lf 8855365002464456196160) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733439179) (lf 74772159889416) (lf 121510733439179) (lf 121510733439179)) (lf 974943)) (node (node (lf 85771907383428) (lf 963875879145439256) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738221977629) (lf 105012756471820) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 7453313349478921994260) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 778267) (lf 8855301932278463594524) (lf 778267) (lf 778267)) (node (lf 4899512329) (lf 1044926379995160614) (lf 4899512329) (lf 4899512329)) (node (lf 16846250155) (lf 828760191998033970) (lf 16846250155) (lf 16846250155)) (lf 3178841))) (node (node (node (lf 2617319431) (lf 1134996726765027356) (lf 2617319431) (lf 2617319431)) (node (lf 1974417) (lf 138553095848026) (lf 1974417) (lf 1974417)) (node (lf 51132995624981) (lf 990907379560972370) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 107757508804676) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 927820693713305616) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 1008916274136907848) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 1044909887320621064) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 31337759301653) (lf 1135020364117164056) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 860280996711710732) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 7748515297854340235284) (lf 7315693637) (lf 7315693637)) (lf 3162419)) (node (node (lf 4362346525) (lf 8265105201110486532124) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 882810542271004722) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 1098976173398556722) (lf 16175194347) (lf 16175194347)) (lf 3162467))) (node (node (node (lf 9740205143287027277828) (lf 1008905283517022260) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061901273753084066) (lf 927840484922605620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7986667591) (lf 134148204101727) (lf 7986667591) (lf 7986667591)) (node (lf 8255332411) (lf 945866977925791818) (lf 8255332411) (lf 8255332411))) (node (node (lf 9731956873) (lf 1134992876326060056) (lf 9731956873) (lf 9731956873)) (node (lf 66524279119897) (lf 963883578008715342) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101304989) (lf 828739302619283468) (lf 15101304989) (lf 15101304989)) (lf 1157563658807279808)) (node (node (lf 12550643867) (lf 102265050841116) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 1098983321835044876) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 801731997163995174) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 19596214276) (lf 12080283700) (lf 19596214276) (lf 19596214276)) (node (lf 14765605004) (lf 1098983324787834936) (lf 14765605004) (lf 14765605004)) (node (lf 13577380161132323242064) (lf 9002893914660080746552) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1342130966965346314) (lf 12885590080) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62127843385361) (lf 945863680263340100) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 9002956965054864048184) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 13087211604) (lf 13624254603) (lf 13624254603)) (node (lf 4094074901) (lf 9298086856935755857978) (lf 4094074901) (lf 4094074901)) (node (lf 8120868889) (lf 7231952413996934955016) (lf 8120868889) (lf 8120868889)) (lf 68726792364093)) (node (node (lf 29139004497941) (lf 963869282075574296) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 138546787582036) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 9002758786880050085908) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 121506572230797) (lf 6863008536317934354460) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 1098983322371915796) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582792) (lf 7453313361573549899818) (lf 131957033582792) (lf 131957033582792)) (lf 3490127))) (node (node (node (lf 106501) (lf 117658683621400) (lf 106501) (lf 106501)) (node (lf 11745452175) (lf 13825409102) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 1044946171204460618) (lf 133605361344659) (lf 133605361344659)) (node (lf 134706416615604) (lf 7248330812) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1155211) (lf 98965710602256) (lf 1155211) (lf 1155211)) (node (lf 65424767508531) (lf 105561170018368) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675210) (lf 74774038937608) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 98966516703364) (lf 927851479636181016) (lf 98966516703364) (lf 98966516703364)) (node (lf 11658630518499585720348) (lf 860264503768612872) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990891) (lf 8560117993903508357140) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 1319055) (lf 8043681221830785957916) (lf 1319055) (lf 1319055)) (node (lf 57729796874249) (lf 105014769451050) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788193594314408036) (lf 8560118010396182773810) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 12483584058) (lf 4765048839) (lf 4765048839)) (node (lf 32439150206995) (lf 16107110512) (lf 32439150206995) (lf 32439150206995)) (node (lf 6241820741) (lf 115455969452114) (lf 6241820741) (lf 6241820741)) (node (lf 66528440393833) (lf 945863679390908484) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11745222795) (lf 1080943082922999824) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 8265123239698251857992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 666609714691473420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034801)) (node (node (lf 1677893641) (lf 8053751832) (lf 1677893641) (lf 1677893641)) (node (lf 11806492703664705601592) (lf 882810539720867852) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827461) (lf 909808493958610964) (lf 827461) (lf 827461)) (lf 3277113)) (node (node (lf 4362346513) (lf 1134992876326813724) (lf 4362346513) (lf 4362346513)) (node (lf 15772377291) (lf 1044940128856637490) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 101160438956088) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 900799099506311300) (lf 1080966176089964602) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 1135006070466052148) (lf 1482805) (lf 1482805)) (node (lf 135254830145686) (lf 630578719320277000) (lf 135254830145686) (lf 135254830145686)) (node (lf 16980599003) (lf 990907372917112912) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 12482723864) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 981897976518230094) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 9002839847275296391180) (lf 1826911) (lf 1826911)) (lf 3227907)) (node (node (lf 12550627467) (lf 10469670940) (lf 12550627467) (lf 12550627467)) (node (lf 11953868501719538221060) (lf 860285395295158292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 7453313359374526644262) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3260741)) (node (node (lf 160535408967684) (lf 12080578612) (lf 160535408967684) (lf 160535408967684)) (node (lf 44535523139655) (lf 6375997500) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541480) (lf 1044936275599605816) (lf 140753663541480) (lf 140753663541480)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 89620667195420) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 12885884992) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226540187664) (lf 107764958199876) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 66528305913909) (lf 1044936275868319800) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624500363) (lf 123158389522528) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 1135009369001230394) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120770585) (lf 7748461248061741924360) (lf 8120770585) (lf 8120770585)) (lf 139105067245789)) (node (node (lf 83417800140907063963435012) (lf 98964099989528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998013082) (lf 8855446079352376918102) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 765693305882492948) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 121506572181645) (lf 837755298235498524) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 860288695038050342) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255283307) (lf 93463186473002) (lf 8255283307) (lf 8255283307)) (lf 3260753))) (node (node (node (lf 565253) (lf 13087211544) (lf 565253) (lf 565253)) (node (lf 131403384971431) (lf 15033172052) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 115461539381328) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 120952453726268) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187981) (lf 9664364560) (lf 1187981) (lf 1187981)) (node (lf 65424633258023) (lf 1008911877701107776) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 8560172030501967134728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056431)) (node (node (lf 5838921751) (lf 1080973869248479256) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 74773166604296) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 81368558567444) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 1564827) (lf 7896134290838605381660) (lf 1564827) (lf 1564827)) (node (lf 13490487432) (lf 105014769614890) (lf 13490487432) (lf 13490487432)) (node (lf 1639378441399517284) (lf 97863783120946) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293533))) (node (node (node (lf 11208351879) (lf 1335380) (lf 11208351879) (lf 11208351879)) (node (lf 11289920815357227335731) (lf 7084369478396991160372) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5704818709) (lf 120953527591004) (lf 5704818709) (lf 5704818709)) (node (lf 8121131065) (lf 1098986069003206724) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892968591) (lf 10469212184) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 963883575726997582) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492374438441811996) (lf 6789149493632830849036) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8657969217)) (node (node (lf 1269787) (lf 117655797940248) (lf 1269787) (lf 1269787)) (node (lf 12953526433) (lf 76972189941772) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 81371108868116) (lf 1892455) (lf 1892455)) (lf 3277117)) (node (node (lf 12953329821) (lf 11677630510) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 105015708975160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 101162318004280) (lf 16040714415) (lf 16040714415)) (lf 3178861))) (node (node (node (lf 109960827576452) (lf 1008911880586788928) (lf 109960827576452) (lf 109960827576452)) (node (lf 4094074931) (lf 864791192066850870) (lf 4094074931) (lf 4094074931)) (node (lf 5839167513) (lf 666607517010395144) (lf 5839167513) (lf 5839167513)) (node (lf 16846250203) (lf 1044956066809086032) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570256915) (lf 688152) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 9298239990318203011150) (lf 12886417590) (lf 12886417590)) (node (lf 778319) (lf 882782498147827724) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 1286173) (lf 10469965852) (lf 1286173) (lf 1286173)) (node (lf 15369576645) (lf 882786897200971796) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205487820872) (lf 828753598149492774) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211591)) (node (node (lf 1324114368627269638) (lf 109963377180726) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 122059683872910) (lf 127550328922172) (lf 122059683872910) (lf 122059683872910)) (node (lf 7986896947) (lf 8117477220718175928376) (lf 7986896947) (lf 7986896947)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p23107 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc40084f378a9a3b52188c34306210c4e1a18312895b13ec25644ab89f612aa1e5c36907950f3e1b483ce87930da41e4442d86d610b2797c34b1e8d0e161b683848a2b140428a436386920d8a794c1e91e5d3c4e0f58f369dff0d2c794402386e2008a77cc1d91e253bde3708efe8ef3169c3bc4ebd86ca3af2491c5511db5059e1a181668a0f0d9c77b44eb89d6248a120c34f048112de28184b687bf0dbc1ef42e383da0b8a1ffc50707fd0ff628383fc8807141c20142d5869a0b5216cc34d05b10b6e1a682da88730dc421c432186960c8218dc34b06350c661a58318841307a4104420583d2081231ac1eb0c6909b60f6826c84e307b4138444186e2110221dc3710875080e0f4820288ef141423b44758a0a11d2169c34d05a50b5e1a682d684eb07b413a426f83da09ba139c1ed04e508960f58224887f0dc421f44718a0a11c2239c50508e512fe28184be8977140c25d44b98a0612e225ec5030979144628085108a1f140428745138a02144a75cc5051d713b0e0f68ef88fff0d34761471b8ffe1c6a7a8c03d06f53d3e2ac85910c6714c431947558ffe1d5206dc16f0341035e06d80d700550dee1b2837a9a9f111c230845d1a9d3d3650988fb05ca27fa21ec37108793d2e0b0818e9e9305e406881c68e4b1dbc3924f478cf20c6a1c2c04507093d162b885949e87125c247847d12b927f62e885cf0a811ff63ff87fc91eb27f447c82e711e927f617882e913f93d062b885909e7f017479ec04300e939866a884491cc110f630b843c9e6b3cd448440b382da02cc0d04f3b8dc61a8a79cc5050c9e11da21ec11308793cde1b785b10a810c761a5831c9e6b287c1728a068047042421f401b8036008c03a4f33808604bc798c01f00e93cbe02e82089e5b15d42b986ca9e570dc4084843c9e5319e418e4efb8dc63bea1b1c6e706c53c9e1b8843c9e4b1594028858500da3c8e3ed87038f861c0a790c1e90ae2081218fc34b063d3c7e1a58679063d3c760b781a48fa31f4478c4f1b8a9216122eec5dd0bb2150278cc087042d1456374851494d7127c5694a61891612142448ad8923f0ec42a4837a8fa33abc38342df85be1f444868a5f05e22982486c2e505d229aa3e8c2df123e2434173890e8f931b4434d47c580721d1a3bcc091042d1d1e2a7837c8e8b1f0c3bc47198f861c623a1c5f50be61b2a39ec3490dda07941b147138dda144a333c6e70d4904f620c81d90dba13e42e38347018e0c0c3e287c9102a1fc4393874710261c4c3f78f17046603a407585ef0be2082c2b3804f010e00b42d18545042e1d143a187c30ff61bec3e8873d0022148c100813d0c8a06c4359815f0cce0c7a78bc5c7068e031c1184f158daa0d62789c4f90dba10642864eab86ca153c1bc47e38a9a1a4c2df47418aa21f7c3f188050ff61d043998eab1da908562a885a3010e3b6c10a8eaf0e5d3c3e3768f0e9e23024410a474f900a1d3a787c50103ca1452786c0d501e90b0e1a282c28e031c043b94eff86823bfa785c03306f13c263b187c7902a1d1a0e2c1b9038a03d238fc7c7101a1c7a339c6750ce61502103c1e9040d3c1e1a483629e0b15642c844058a0e037c2024f0389f2076c77f850d1e031dac3e5c7cd0f953bfe0ed835c82cf19c40b383109dfb0d2c3408efb8b9e1b2a77cc617022609c20d4c6070c6d069e0d381b303513b762918edd0b7d07d62a581f49def15ac02b838c9deb026c29a85330a5e08940b9802a9de707cc778c06b1ddf1cc4380c8070e013bb639787710faa07d41bd861f0b093bae33c86ca9dd3160c28e85ba9dcf16f4772cecb0e653b8e01680e501513b8637987709dbf148c76ec7df100a1f3a76dc03703ed3b662f48ed78b4216ea76ac29903ed3b4e2d185ba9da31a4c2de4ecf86f216fc766c7751d971fec3f14ec985323b1e34986289d8b05fc0974ec19d821d0237ec7790dfa1cdc0f94ec38ca6052416b47898f123b0640287709d7f067c0974ebd8aa600f4234837c9d77155414e81f69d73194c0a484749d6f049475ac7350e2f1fac38b41378f1220143834131830e02ba03fc137002e04c203ec07f002601f22e0c5010a2916f62e085190b7904b6081812c8d5316842df41058a3a160a081c1050206071a202c5df08091a9e35386b50d513a660f682a31d313a9e00380031d4d100628384008f0b1f0c3c24eb38d6617c440988150fd91df640287888de71bcc3be4eb1820e04ca757c8050e813ab63bf878a9d57000c3d5c5a304291be637c87aa9d53001c00087d78aca0e2a37ac6f50fad1d4e37c87528eff1bd43bf4ea78b420f32752c36d07093a8e2df8789100a1f7a750c6d10be104d608381348e77201439d47518ea21fec3a14e9f821204d274ec7c91d371fc43894a7f8286051c0154925828a050401549238cee05c425d463b8a060f44200435b86820d6a31ac099046e0892171c29f020e09c2170c63b0a5218d216fc2df05c20bbc171892285c30b7c53f82e112650b7e17682df05d6249223cc491091e11e44af4e99820e18341384e97836a06ec0d24e95836e06f40d24e939d2a3a5c7494e8f9d1e0a2c13c8dbc9d2f0a4c13c8dc09d2b0a2c74a4e939d263a5614c827f1b753a4e6d782871bc13a466ee85e91bbd3a3e6da827f1bad3a36023813486ef0d9422f837698e300c401d803718e1) (q (ReplayFast.packedGroup 6 0x2240564a99864a0ccc54c50218e8a0df2311c7350fa6188a80fc60b0c6140761a6834905fd406e1a5834d201f044c30b82749737168c8078b9aa0333b2c2dc47518006001410b875104c5405e39b870b01511fb63f685f0a02b18341374a67864a299a809cf9b0159404604380aca01f0d2c1a7859b0b42089404f8ba6a01b1a1c31c500b8b463c62384c7090e6540260cf8e8c930f26244c383271329401e1d2856500a20e3278dc55d07092ece01d81231d6a07da5cec3970aca3c6a5b9c605020210aa4f2c0430d83042409942f7869a0bdc3608b9d16e62792531c7d30e691b061a6834917660bdc5d0834d0692297c1a58a5d0d821aec193832514c62614802c4f30d4924361dd900485ef0d341a482f712193ffe3fc8b9f8e7207da486cfff069224345cf50058ab60e12801c60b0045243648688f2a0030d341a482f69fff2dcc5ce834d06922ece13c82f7173d2dce1a5834d04de3f343068b73053a2eca7fec34d069e3fee02e82029ff30d0c336872a9fef00fc37e8374886b10d423a46118c2a18427facd31053a383a7f9c03b03dd3fc635b84769fdf171c20b85f09f2b033c7ca4fed817a07740d24feb80da3bbc0fb4fe982f61a0c25d4fe781a2034c0154fa58dca3e927f2cf1506b93f8e0b0866d06213f862768fe08e2707943894fe18dca1a927efc1e30b813f7639c87289fb7134c5224fd78aae0dea535c9250056099c16b47218fde1c824e2c413080e27124ddc40d137529862458497160912362468965127a121c4ae448d94c229ac59044819fae255c24689408223120424d81108903120456a849d1275120624184851281044624c848112bd0436088810d038d3f6624d849115a13f5e24c848f1271132633584c90f913f560b883d7097919262ef80df080504fe09f86489fa7012c099475b8eb61d9279ac1db1e693f460b78efe8bdf183431b45998e5617ba2cbc5970a4a166274ece9d01d11c9e39380e89f9f013c1004fcd820e09b27e5c14908ed192632482c29f930f640bc84bc9f8f0f447e34d678c4204746b34fc78d6a1ae425e8fc5837a10020c8c72503213f0e392869a8957058c2554fc1837a12f27dfc0a91f7b1c343bd4fbb8dea1dca7dac1a71d2a06947da80f49f7307847bf4fb781863c727dac04300e205aa7d9c04302653ec63408221063d3ebe0218ecf00553eb676780749ebb19dc7ae4fab820604ca7d4c5270a6e18da7d3c5590c6d3e9627685129f4707842778f7e9f430d6c0c88f9f8e461daa278cf7306f505b637284f082d705ac0b6802a9e5705c40d24e9b8c163caa393ce9b0e4d17be3f685ee9f3b1adc35e86a49f371c343f44f99844a08a27cbc64b0d953e562e683f88c2318443654f938b9a08c27c8c5851f1f1bd43984f8d807202b27c5c5af04493e2633b84e30d493e1e378872f03ed3d861998f609f0b031c0744f838d860902369c4d30da614327c0c4ed0d493dbe1998f6e9eff1ba42894f7d8aba3a9234ec6d506b61a747bdc7eb0ec93de603380ea9e03076c7804f778dea1f827bac3c707f13c9637284ed1e493dce39c877a9ee3249416c4f6f839e134c7b54f6d8d0612fa7b5c4191e011c9639288109ed315c47b3c05d040d3d962ea85f69ec715c41034f618daa0d6a7afc1bd01e93d761e884bc9eb715447acc9231eaf3b942df471f83a21c7a7aac3d102f61a0c25e4f538232063a7a4c4030d8611da7a3c1cf0dbe0d6a78ac7150ed513c62788f149e6b1b841ad471f9df21c7c0c84f018dc20d6c780850c9e531fbc2f84f2583c6144a78ac1e10a253c46125807c9e1717341194f038ae23ca277dc6f90eed3bce33584aa9ddb07842e04ed587e60fb41e884f49d9f016402d81c69d9306c43964ebb8ba6100a730c5d30bed247e089861704e5206e34d854d0d3904f61a5813c86f315141bc48198aa63bb240bc3651d9d20561d28f24902700c4779480d9a9e3982098c0350261202e2aa8ec8900f0d0478148058a063d223fdc033123d19d633a8efa8fef23d479a47138a021c4a3f8c3411e291d1e1b287468faf0d9478547cd8b4e3c423e1c3670fad1ede01d8eba8edf155476a435d86820d72118c3470461143627c850c870f0d9c1c3438d86ce0e32119c34704650f361b483cc86b30d041ac435786820d5a1aac34106a90dde1b28378807b00f41bb437586ca0dd21bec36506f910ae1b5842a87130d9c1c4438b86ce0e2a1c7c367071d109e1b58426885f0dac217442986d610a21fcc4ff07f11db63b7876c8e9b1dbc3a641b18f9a06c2391c7cd0e451e5e3e687968ec31f343db47158f9a1c5239cc7610e711c363b0870c8e0b1d8438240118f8600423dfc7c30f7d1e863e187a08e171f0c38547ad8f861eb23f7c7f10fdd1e563f887948e931fc43a447eb901a202a3dac80d0f691d6e406875a8e57205439546fb902a1bea3acc8150eb105a63f581688fa71fac3fb47bd8fd61ef23d9c7eb0f651d7e3f5875e8eaf1fac3ab47bb8ff61eea3cec7fb0f391e363fd878c8ebb1fec3ae47098ff61c223d8c8070f611e6e403879a8a47201429146f1900a1bc23d2c8050f491ace40b86b28f9f206c359472d90321aca395c8130d65148e3e785228e531f4c29141b18e5a06c2393c72b03611c7639481b08df71c9c0d841698e3a05a2008c6fb00211bde37b80108de3) (ReplayFast.packedGroup 6 0x155c01f8b75187e2e442cd85270a6e07dc3998ecb0fc616fc8068b9694f709fc1a589e690071db440149e7860a279a52fc6db06b9297629385370c61265e1a5834d069229ec53e8333132d26161a5834d0692297452f8325130920661968a9090173b2c3f145818e7607fa03bc0770aae154460f4077a0360d2c1a685811032306401f8b3910162d845a580fb08a62d145b7860d189609d45a98beb002e007c0fb87370e321d14091837b02aa0e4403b8b36968b306440c85811672202c5a5901b16c200fc5c2480b90162fbc5a2829d007e313a5a2d01b18a2114c07d803f06960d34634860d189609d45f68beb002e007c0fb87370e321d14091837b02aa0e4403b8b4497df00fc80d8bef08a611a462c85590c1a312c3188beb0d0e07dc62a87331d9616fc2cd85a3187e2f0a5f7c03f203a2fbc14e8c4f83ee1cdc3a28ebc97df00fc81b8beb86960d3413b829104de18345f74b8d872201f25bcc3331411202e5c6880b203a2de2405d01b171200fc5bd828b03ee1cd43e98beb172e11442fd880b17212fae5bd828b0c1a00fc0fb8b91044e2dd42d185590e663b2c2df86870c612ce68188c19007e206480d8b3916c22d2c5a98b8518962dba59ccb39007e406c1a5834d203a2fac2298b8517de18341378277206d2e1614e8c4e9673406c5c48b7918962e5c22880e1038a03c459c8b85009e0eac82b4c4b86960d3430682a104dd306640c825316ae2df46258c18989f07dc2fd845501f61cbc39b87350f4a1c643e9842b0246122c3134c4b84ee0a7480a4c19983e2fc401d901b182a07dc39787370e663abc38c8ecb1896062460c83e51816313c630c2271771313e2d185bf065a1de2625c0fb08920492608c4550bf63b1a40cc58120360d2c1a68e9920a2041c7e685f904ee20645ab8c1503e21cd43e98bf1008e308c60f880b089a3afc60c4bdf849e164a40cc34d06963f3413b803f1ffe00fc1a6834b1f9a09dc82885290a623a6480d8bdf16ce2d845b7845110312f7e1a6834b1f9a0a7c13b90510a5214c40838e9920363044625834d0692313c3fb8bde989f17e401f876f10161cdc3a2837b072214a4298859518c9312e01f8c69103307dc39b874510320dea61fc34b069e412a608c0471822011c22884631d7e313a608cc5908963afc6304819872216522c0d01b06960d342c0803f10323a648288fcd0bf209dc14f81f50e6e1cd43a287d306ee0ea461f8c4b17ce114432e86269033160401f901b06960d346088b89103211445cb860d04de09dc0fa87370e8a40841bb4819807e0d2c1a68819172e1834137827720d5206680d8b89007e0d940e2856706960d341a785fb20de09dc136826f004a14dc1128b752042206429185a3172141be01f906b83ea1cdc3a2837b20430ea45c24c118b0230448104bbf87522efa810c03f03ea406c81087370e8a0ddc1d48c3ea0431cdc3a2845306f930462c0803f20360d2c1a68277053a09bc3068c5908a62cee0f990210e6d1606129834b069a160413b8fcd202a0a745be4581a03630541b581c50ace0d2c1a6834f0b0209b47e6826f004a2df42fc8537007608940fa8bb90e5e148c388c5a3183d16060f88b57069e0d2439a87310fa61bd43888b3b0b02178c07882508b03307c0e2856706960d342c18581072241ac611860d04ea007c02080f100ed1c4660f81c50ace1cbc39d804f03fe080401882530e220edc608506ba036305432e85fb17c20a7c5f8906b16f941b61a7834904a141ae22a880a8e231cc437a87370e0601ac03685830b0a031c0e9813b05d217a432180e905861d5438850399dca16ea756c0511d5907160e286c90d7640e42fb834f06923aa2834c5650bd20e742c14f2380d63c8c2c150678cc61612832c3c31d493ab61fb838a9d5302fc1284ea787ee3a9c7568ea896bb2d3c8218b5ca0c715942c14f778a8a15941ce85e90b063ddc2dd42f79d5a0f320e2c2f720723ff436486bb069e0d240e285f704a141861a78349038a094282fceef1fe541763058f26a0b71a5c5d65059810e02245dc90431815415e019837b0e0201aa760cec106ed1c763aa871ca0ab0ec43eb50538dea1602819d0330fb941461a5834d209f041c13a504d80a201b27f5c03b02aa3faa17dc34d06920b7c17d8be0a02b0d2c1a68c23202a2f3a825c0950449412604380a8a08f1bcc3b887d68dfb1bf41bb50458e7207ca821c34b069e41062d8809f044940fe3028fdca07b3e3c2c1503b8b46148a81ccb4d05ed40c61a683490fed40b62d383cc97631be43c14ba98a963e440fa4ba79dde07ca5d2c4ff019e06c25d1c72f0de61f0a5d0c7ad0e6d2e6e008873691a311b41fb88d0969b0d341a78f2085ef2ec42a88b9b17423a8c8168ba305ee00dc5a68bb117360f8c5d3800317520f341fb8ba485ef2ec48168ba305ee09dc81c8b4d07c62e9c5d08bad8aa207dc77286a8974340c45d08baca0732e6c2a89031175a0bdc13b89230e663b2c2df8ba18d2e2e8281bc37d173e1dea81ac5bb0fd240ce39c81f0a0632ea417b8277205a2e8c1f083e717622e9c5a68551173600dc4918089205f1cbc39b87330efa1c2c76583cd015210442dd502d97520bdc13b8557007e07dc39b874506ee0e4c5d2502b811240a639b870b015913c61d684f103ed409e2b28386a04b02442d383cea047))) (q (ReplayFast.packedGroup 6 0x396a7e6c3ab1f993ffe07c8b6a9f9b0ec41cc8e689f8f0edc1cf8e50998b33146678397198533161d48393198920e63088272906f20dc41c8540914b073c0eb81d511492c863dd87a894d313e427e8b20931326247e38a69022e24b27e3c11d0232243a4c4c8e51312046c4d6447988f2259423c847f1641175e2eb85409f7b13841e88fc70a2606cc0db84bd0d7e100274ec0c708323a7477c48078dc2201a7ddc60d0c613e860ee80bd1e193e4e0ef8f069ef717f41304f51872e3d427afc44316053ca62368b7296d700ec5b54eeb945e28fc2068a4098db0a440fb4ae5808231b246bcae5161e103c46b4ec780020dea75fc03117b13ade1c88ea49d5b16843f14ea78aba17ba313c4550c4d31b602e8a7897a301145e84c6980964192091c03b024513c601f84f098cb0a7c7584ba7974e01b237fc73b0dfd318614f8c59820e011c0994a7981e201d248bc91714f2246a48bc483093a245a62ac2c504dd1bf601f86fc98a301247524c4f8faa15fa563c3f7158d312e2a2903a987f013c4094c3b814608a260cc5bd1dca248a602c27700fd300614c8bc897fb0fdc5e14bfb9f7a02b25fcc3f70fbe1df45a54bf580863cc40994bef806e07ca5dac17f17692fae2b3804f03fd2f761ce8ea697b3152c0f94bd7890615fa1fcc79707f12f560218bd180ba01ea5e6c10704e50fae05183ea9797028c1f74bc98a963b6a5e3c60d020e0a8c1394bc5942e0b945014bc380ae15ac1c54bbf8f1a2d2a530c49d14c1014e02986f0977b168425383c8976f027c2d883de976b1a1c27a46999ef61a6259dc03f16752e5e0678f928f63128c3d8877297230d745c5cf290ed12e267bd869a970b2e9c0374a79891629e24e2c68302f60c7a493c333065a249a4ddc9c5137626ca5c1c6e31dd52dee7dd858296f306cc7af47ad8e321eb4091848b08552dde04485a1205d2dd636185f696df196c2504b6b9d6e07da5b3c54520d22d867c781f296bb08d41034b5581ca02ba5a8c089015103fe1b580ff010a1bc25a5c08916952d3e2b283a500a20e2a5a5c5a107992d162b283a51d592ce62b38fce966315941d28584965f1af435b8a918c5e1a8a532c09d013e0c7a52dc0890b423a8c1e6475d83ee0cf43ae8732940f087c0bb83189307040413f826306f207da3a8c7510a3607c43a9c72f1d5e1d3c4c1475184be1d443a9873503dd17be15185ee93cf155c01f81f29333182c4c2c4af0045260e12f825d0a42003410b48cd807e155c1be47298dc214322ffc557007e07da1bcc74f0e5d06fe7b086fb0ec505a60e78fa081fb01dc07e8bcd17e22dec5aa803f0aae0a140fb87370e8a30043a38169044e2eda0b4cb7b08d230142298bf90c16300401f8557179a0a140fb87331d961cdc3a2872f1d5e1ce41b281c5069a168c2df86870c6215640b48bfd17ea159c3bc872906f216ec12d857d140d05a623283e517f503f603b81b9037e05a45ab8b511696068401f855704fe07dc39787370e6a1ccc39c87190e8a3b2c46682a7055e17fc5b5874f01f2098c2fc852104ba3abc1b28b2f038a0d2c1a780fd169e2d7435483770b761a1c31885270ab208945b380810afa1bc40fd8a5a8bff03e41b2834d069e0d241828b4f16ba26145b586a9064e260c2ff8998930b0c145ae832d0d522daa2ffc25b038a0d2c1a785fe919b07144c282b520022d4a2ffc1fd03f61ca4378859b010208920b4c07702d217fc03b8bcf04fe0d2c11389e7177117fe5be803b179e09fc59982a7183e15440fb872f0e6e1cd43998eaf0e9e1c647658c6101fb1d7c16e80f9038a0cfc18285a3119a098c12e8213042e1a3c34585ff057a08bc116808f0e5a2d840d881cb01f926860ab806c919b03e40e2833f060a168c109821704c60ce419e825d0b7208bc116808f0bfe180c36f8181057a3b220b4c03f0aae299413b82af03ee1cdc39987451d9605a45bb88cd06fa114c5ea860b13422d1431849a18ab22f5c1bb83a917a1233601f855704ee07dc39b874516720df20b4c03f0aae09dc0fb87331d961cd43af872f0e9e3abc39c8a9108be05a41138b7482d30c140b4821304221484256c00d04c505a618283651722168c0b48217001a09720b4c1c503fa0afc15e822d045e0c14598833f0b46085c394808f0c0605a42dc8339067a1b7c0e78ec882d30c140b483370daa07140fe82bf057a08b411783050ef22e0c598834b067e168c34b868b042e1ca45c5872d011e18143b081b1171212b40eb84af134202ec466416986960d245bc40fd860a1d7c19b81d50daa0d743b5876303621cac07e808f0cd605a25b0c27706960d245bc811e967300fc2ab827703ee1ccc76587370e8a089c23284530aae2f0c5e2860b16c218c43438bc90b7e168459c4b618aae00fc2ac8bc7177e0dda548c27714fb155c53dc03f206d29961a58a7b15222ddc13f8a65060a29f2548c34b06920a5c5328a69064a030c4c74a7b94f62ddc2348bdd08a60a5c2ab803f03ee1ccc7658a9105c22d163438bd9166f168c2df4a9197ba2f543058bb5187e2f642cd85270c721a1c2df4a7b84fe29ec53e845308d211942ab803f168a2cdc0fb87331d962a4259bcc6d18aa2f243058b37187d2a462d08a90968b2d148218c3f1f5230ea5a2cbc516730f945de4b378a4e18da548c5bf0d0e089c1708bca94fb) (q (ReplayFast.packedGroup 6 0x11e447f8a43093a28fa6cbc5a10b46365a871ca23144e10345144a1d94ae28741788906a1c310242098a32927f408449f502d812240b25c5c019171525e626189788dff013c37f5037a06e0bfa867cd2b1a7611446994f738bfe3dcc439509f856243741545037858a0aba7a1c3e70d4938be2b982069b5336a423484531c2d36a66f784551bcd362e2fe8628991b011c55f4c898bf618a25c5c02903da2b5609782ae92cb0c944b24a0d943625ec1928a0c95a328ac7a18a24959f379464e83b11c152af65158a25091e289a55acab5191232341d48c8a956b427c1db8da8912b225465a8ca9075232ba44ac895076e0ec471448959c5a0eac720488d88f222544498483111901be3eb803300dd185e30b90ce955b15440fb4aa5996e392c7178033206e3dcc0fa493b80a2013c6c5447b88f624ea551c6bf0d721a92550c6df17163d1a4b2c16102d1250685183a9073a378a49ec1d505e2437a496cabd156a24b22f8c57d0be124ee49d894115a211fc56a47018e022a8c5508aa48e031c042098aac89031204567893d12a6124c4b250df8dbe0d72498c5570df924b64968930950b11dc0884a81950a10345404a8b95160b944b150dd820e04ba6d4c3ab1b512a862068aa0925b123c49650db82ae34a2802c3d107fd298600c802903da434248dca611e86246c4a94dbb836a070407a4a9f817e0fb24d2ca9f064e0ccc4d24a9f93ae0c9454f46c78d921b1c2d582251b7602640e34f5380ae0802465c6bf0d72401245ac4d51ea522ce45988b5065a232a86ccf390a8126c6194832b136122ce19383331165435e14b8d60a1ab07540e588b4a1a7382c32d8e0e9b5f34a41428daea1a304bc15349a78d7e269c54889fca19f044c21f50cd8526432e72f8e6d0732334a7c2c2651f0a0c72864d0830b813e0635f86b91f01423e02b908e95b31afc35c86a2959f120456c849f092e2b3a40bc5a3102d42fe1cb9062a043408485f893ca043104c20489489b9f09945034dbb81362b021acc6db06b12a5e1928a96961309fc6e74acd9b7a0a1c7224abf821204ba4cec3271339257e306827092af03541ff40d381a6018a4a0c49709162b3249dc939127611f44a0447b88f6122424f8495161111ee55f895708f6257a560c5ab04492a4e2ad90b485030a046dd49af958226bc1968a92891b378469482891b5d0446088848c934f18b479d4951a1624082191c323065e0cc44d348bd9182101c45e491b89062542474c8e9023a246a7c2c1bb05ad2b667c28b11092a2b62863c025025d2ad624e8497156943160da82d6a18725b4860c11913dd42fe2068936a17b041c80442eb85d627da85dc2d705aa0514103472589aa1c9285cc1e903da0b5285bc56d0b2142d62b6858e8baf176c2eb426b84d60c72859c047025d42c61b88470a15f07b41b886170a8142b613482d6a1570c9c336861b0d3512f627384bc8c3f187c30e8a44a12f11dc84b8470a153046c4bb50a78cd6058c392c69b0e4a063a852c1491009428e7058df3072e3792850c0fb16d5427e6d683b11b4d27260a482da83cb07947d24993a13e27244c9509f822e046453a49c98236272284ecc791a120ec467f509b84ca0aba84cc1b30975425e0a1843ea12b099477f81bb05b50b0e09d82c2a12712f425b81751e4d2ea62b28ba8a10b42146684aad88122ab25c2c0311709424634b86931c39423e2b5838ea11b05ec0b9843e9de300c475f83a500a23bc2845c14905b1422601b8cf48b0316043975087a0321cca842ce5d073239aa841c1b508ed42066f28c9d073237ca3f8c1cf06661fc23dac7b50ec941fe01b907b209141f601b80ab20f71c240f95079807607ca548c6bf0d722a4283bc29d08d229f283ac00106ed41ce46188bd20e310344604b2980c2082255fc487092625424b3d07112ce2c542488b28957b24cc55f8491156d2abe0bd83208e032abc2038abc80df1c040375065809e4192838d07112c6123c4aa5071893a125c58744819f0a1202837c015003a01ea835c05d00b60b6a834c61d14b51e1676687468e7f1cfc3c28506815f1bcc1c640ab815e000c0555065806601ac38087d68dff1bfc035505783ba068282ac5fd01f2098a5bdcb7b06ed4146092904b801a02b281dc0f91ef540d62a89034930718144c148178a9e205a817c64b205d3fae01b8b6689e315242784c11853630425aac02d16a93f8e1488fea9acf13546b344799e8611e274ec1d91d3931b601d8c6c9ea315247a84b8386962e0a7f0c03906f93f662a290689fab153c3544ed98a8a3b625d2c34717493e1624e8fd89ed7075c7c24f6183b23daa439c55710e510d632584349ebb0cb47f148838cf23f8243dc4e91fa91fee0e78f608da7074436947c589ce3d721b2c3650f89140e1b287fa89d7140c2754873807e0dda427c5650ace362a421c873108621ec192884e90870c9c199884290e721cc441832d108940de2a4905494f7155c2328a7a8f57021c3d5502f8a7e14f4810ca7f08ed3ed60ee8fb4a0370f5406c83fe9f97194c7e54b5d8ada15bc36546438ae22d72161c643058540560b884baa01b07842884fcd8cf605c421884e909753f1e2d483de998b13a421f4cbfa01a32fc7e683a51f8d32fe8068cc5197a0e7465f500da02a3f348068fc6a02b331465d500d9f9a0edc7274fc79f8e) (ReplayFast.packedGroup 6 0x2d662a18b2716b21cbc5bfc6f316e313c46184b598a862c9c2a18edb04ee0a741438b9316b22f6a593c4ff09f217a420d87a30f361e8439c87e10fb6248c2dd85bd0a3a18742bf49b78dfa00f459389b696b3012c09a49b78ab62da401b8c670a8613fc27d84fd09f20dfc1c189b702fe2b5c62e869109ba1ee43e086f30e1a02b40048c3295af13ec27c84e909de2b5a4dbcb69006e319c4db83e1186e2ddc49187b704ee01fc5c749b796d2319c27f84fb18ba0fbc26b8c5316b226cc1e889b696b3061c55f8b8e964f1bf42ad8c670a8600f41f383e318ba30dc3488c6e96431f7c354480181ee04ba3ddc77d0fbe1f8c5ff46fd8f761bf401e8c2110022c843ef83e5181a16843f18bf296431df41ea83e51819200637e8c210f7600f45ac854310022dfc5f987b70e6a1f4c14e869308c22dc2400c80109f613e459080e101ca2cf479984e909de13cc5f98693164d2c8601b84ff09f210743d1873916412eee00a807494b7296c31089228f771bf401e84fb09f2306c610869117762d643dd87e70fd21efc39c84dd12461edc0bf827700fe2dfa3ddcc2110021a442a185bf0a3a13fc27e8c0908b20e1c62d87bb0f0131be1ea85a11d452eee37e803d1836308426b8c170d22150c27d84f918de2cf402082271776168c2df87e70fd21efc39c84dd0f6e05fc55f8b7e98df1bf401e8c210a8600c460d8691044e2fcc5dd8f370b463d5a635c4ff09f217a420d43cb8f021bcc3c687710796000c1bb4c6389fe13ec63746fd807a200437e4c5b89f613e43d94c33871230ba612cc5f16da0f9461c4c0789f613f42fd8426900320041cd8c0896433cdc5f944d789f613f42fd844d09ae2c842134b81a1da04ba26bc4fb09f21a4422684d696e318a42908f5890030eac1c98c3110022cfa358c4fb09fa1ac2400c4fb09fa00fc4008c2b0d6311442fd86b10e8d200601f85290a8620045ad8b490bfe29f45bb846308d2309c616898517012d2613b829d13ca2e02400c4fb09f21ec43a387710eee1df43de83d5184e0f9461687b38d22135a3d8c46308d230b46468b808d633bec21345ed8de60e22251c7b30f050f5627f84fb0b420f2201ec3d5173200f45a4802f18b6128c3c387051866055c82644a3807a2d2462d84ff09fa449201ec03d184a128c4868c6a8947316c25187990de6318a278c4ff09fa409a251c03d184a316c27f84f9083a03842518c6b077601f2251cc5b09fe0f545cc84fd186615941c387870e72152c83c403d98b60f545cc84ff09fa13e43d8845f007a1dc43bd87770ee61bcc39c87b30f36128c250841b083a055c2f68c6b180e13c22f6cb492242038435886af0d5615e43328075100201043f78b7121e617b2631c4ff09fa318a603c297180d1ec61ea8b9918b613f427c845f007a05643d84eb78f66128a37ec5430df931be04483ca98b7316c88e8c2498b7316c5a4839f1865316e4869098987b13ec27e80fb08512bce3be87b887ab31bc88d8c2515e631ac1ea8c3d09fe13ec27e85a107921e2c3bf8c5b121a449a62dd11b184a2bcc635855b18b5318e8138c3298b7012c75b4af387aa30f427f84fb18de16841e4888b8efa1f7c76c43d5a23630941f08c6322363094025836d09fe13f427c83d507b20f5c1e88af311162b8c5758a7f0886316c2188f5f1d4a2b142ad9099876631aa7afc36d06fe4362586c6f3200d2bce88d8c250096143c80685110d6a2afc84c43d598c6446c612804b09f613f41ea850f201a144435b8abf036a316c23a8f5e87ab318c88d8c2509fe13ec27e84f916322bcc58683d50096110c62d902f004544ae374850ea2531ba4730512796924496619912380a20e2288dd12322362d22891d11d008613fc27c88730ee21dcc379879b083a038403a912189fe13f402683891865447e302842ea23b0e4c619511b876a24c20b2ceaf011e085c0b286f084c31814130511989e61a9a88bc5a1079d4456016806aa2270f844ab45b98d2615342dc4127819e049a3a9c2b50ea607ba888c52f0a4e1652887c61104dd183e309860f0d95443632586cb0c2611d2885c79d0ee9442630486070d953c2e0678f0aa20f11dc882c1c1080504de5a881371695440e02491018ab63a9287ec61f21f943fe29383dea1fb27dc521862114b143ee0f482409f073e0c16d50f989de40322e6c5c70b9917c60eb835a8b9b1b5c2f841278b9a3e5409382329fcb3f940744eb5807607dc75a811ea1ef1afc35a85f68ce7162c2c6867297370d441284ab1972e3e54093c7970e950486093800502412a3e5cd81ee92df0c9c4b749ab93562a3c1968ab0a1eb25c4510832d1411275619389d4847f08fc87450a394962954266897a92f313444bc4941a14625046f583931bed30462a68c10991b067c64650d583a64352856c64d21590b0e17482c2a1e715445f7508b8ca6422a21ac143086921ee33f887a8f5b03ec3d650f18d7e1ae43618fdf0d461a9431684e721df425c23c50ed802e007c03d50eb83d608a26b2c14908f10eb61d68e4f0742396a1d6c3ad072a39a26a7c019004201ea573c395075a0e9c7344943881a2b9c24e89428bc315b42f0480d901a353c22f84451ac9298e0f88a630c5543a602e8e2ea1cf135c3dd8774959f2b3c1d383b5192d3c360f18f0c929b123c4a650e5942628ac17888fa88f3)))) (q (q (ReplayFast.packedGroup 6 0x4032303caf115be186434c44bb807a181c3058609070611d40dd84e1097513de1c184f70f331b947c446af95be2aa45788699886625122a3c4bb0d6a143a0bcc4e71f9105d60bc817487072b4c0c8c38303210d6617883330a8e1a641ac419189fa13ec52384310321151e01e86190d5e06b435585e90f3113de318803c897f078c288438383221ae42a3419189f206441c18a3e896f045c5394383832213ec7de8a3c832306447de8899070613ec27e849712b506461c1803d09f613f427c8b19149612fc0c889cf07d618c42ae83d107d10fae304860b2029064627e84f9164613dc26a8b350322174c88488850c61064627e84f909f62c6435681af035a2c7c591861907a23d5425b8a9b0c160cb431881910aba0faa25fc38309fa13e45258b2309f62c6401e86190d5a06bc0d684bf0aba15647308b1f09820f4427483ed139e028c0c8832d153605ec5c7843d102106460c887c8897f00f4525838309fa13e459184fb1632186435681af035a1aac318860b07a213a45c789cf15360cb425f895c949713ec27c84fd07062c6401e84e709f613e427e8b190cee0f44849860b096d23760bd88118d060c723b6c8110eda0d6a44cc38314d20e0c27d84fd1f7a2c6a219c333097d0e0e2198383149522162ac85f687070e0c3e2c1b70b811e661ae88030cc918ee3ef8ed2886710cc2a3c3d107f910ce3618383038211d4219803d0c160dc41fd80dd01b206f43e284e30c6200ac2ae80c107d9138e296853f0c6112fe26a8fc3116910de2ac8630870700f480284030706182c58e43838d86425a01ec3830f320f7401e83830d6e10dc3cc84e1070510de841851088631ae435b9106807b0e0c3cc84ff09fa00f47de8aee807b0e0c3cc803d09fe13f421884370c3612fc28785c109c606dc31d8af0897f00f421b861b07061e6427f84fd0dca2dfa21bc4ff09fa2b7c3cc8fbd070510c61c187990d720f76270850e87072b4c01e879908620e0c44284fd09f20ff41ff86c3038211dc5ff8bf287070e0c56984fd09f212fa1c1cad30f320e0c27e84f906e20f72218cad30f320e0c21b854706da13f427c83dd960a10c444983dc8a8f13f427c8ad3086e12fe58e8b04886f12fc2a3803d086e23741dd8b3e886f1e6456983d107fa0ffc36181c101b2037423b8ad306da12fc3cc838309fa13e444c85d7086e0e0401548dd807a1e6456983d109fa13e425b83e716c6111c5a1911301ca2c7446e4b63888e2d8a59fc44718a505d60ba802a95a713e427f8a32910b117422c8447183612bc60b44bf870613fc27c84bf158a2da41c2839b076a2cfa25fc799070613e425f837115a610c45ed888507bb175c1fe840307ba070486c4bdb897e1e64569843106e20e0c5b48ea507a200642eb83fc96d30e6c1d38c0895a71e6427e84f915a60f4427e84f917b512fe3cc83d109fa13e458e87990a8e0e0c01e8c03097e06f420085d3160a42d45b44c038d7e0ff258ec47308e20704361840296071adc2e081b508e51e6627d84fd14961e645818b1d18031b94276850e960713f427d8799007a2c6c30d8b028f33292c01e84ff09f61e640da81b708ee1b0c2018ae115ee125c4a347998b821adc35c86e508ee441427f84fb0f322b825b4cc5308a211545b44bff89ce12e25f9cb230c3629a25edc3fd12ae174c46e8417163d12e61fe83ff0d7e3f0225bc4b709721afc7e24b9396ee248a5c7c17b1ed9292e27c84fb14952dfe7de8af08f3313fc27d87988cff138451e467b8cf619fc2a04b718aaa113434a829919112db606a840296d330745c78b5b80963a925accbb1071126de39c90f280530064014812e8f5f0054863479f8ade192c2a0479995ee186c57c4547807a1ebc3cc85e909fe13e41d98b590f3e151c5bf8c0907c2309a3cfc3b30bd213fc27c841b0f3e1ef422c8c5a8a8f151c5ed8c2c8f631a442de47998a8e0ea463587990f361bcc3b98b691d5600e45ad837508a21ec461547af807a151c3d78c2107522db42318c3109e21bcc1e5877118720ddc01c89b696db151c61083a906ea1dc43798b6918610f2e27f84fb07952da61ce84f0964f1ef426c47af807a0ecc3d7845918be0f9c1f08b6d1872318c3c5877f16e11ebe1d9803d0f5e2c9a5a4c79d0f0126de1e38c249117442c1bb46fd806e1dba1c1c03d0dfa156c4db838318ce0e7461847bb8dca143a1c1c55b1116150c27f84fd07061eec1f183e116d2317401b84d70d22314c5a4872f0e6e1ccc379870b1d9616fc2de851d082e02a4004838f185d2d263db8923171e09dc36047bb986e16843dd83d491170e745a48c2711160f52579c3d515e6316a5a4c3b7073a0f8c5c983e10bd22d6c59f8c2d18561a445a48c1897270e7426b83e118592d6627f84f907aa106c56bc79b0f1526de01e86fd136e2d642f48ad709fe13e41f1841b0f321bcc3be84f107aa309a5bfc4f10f021e7420d4b5996b22b5a5b7d0450f0d2d9600f812e96b32d643d7cb7f0f5d2d665938459088e118462f8c57191a2e4a593c4fd09f22dba56bcad70bd22db461884f10f0e1ce46008c0295af2d640bf854309fe13ec27c837f08362b5c3d1879f0e721ef45938b6d18be137426c86211db52c9e27d84f9164e2d9434884dc96b32d645b685e909fe13e420d87990de613c45ad4bdb8aca13c432d86f3189d) (q (ReplayFast.packedGroup 6 0xa60f681eb06320c6c0de86bf01fd006642880191f4a06dc7c080fe80332144776802903da07a40f584e300321c4c28981b5036e3e0c17f82ad1082217c4358d6710a5006634e88510032177c1e083e721d51a7634e8850811b210c428824711022134451808d10ed1a7612381fa8033091c29685350b260062336c4e107bd006629680191d4a177c65f885a8bbf008400c807481bf037c2ef80fe86270a140c6408d8cda058436a81cf0ff6259434e87630eca1d643f58313103602343d547c9822a0a243e449b3899a2bda4c7c0c321d5222654d80288f9307b43e4417b82f622222ecc5d90481232635e86b7153a0c7212fc2010a3e097a2eac46508a6384228cc5d50a31227e2b3854b0b09226e5398419119101e6022807886af1b545c48356912f226c44b83a7072a330a44dc89719760e6c65e489787460ed41d78e4e911f33ec71f81871a8522260f681eb0d060c82443c88706620cbc4e6488794ee0ccc4c74355914a0d5241fc6df172106865bc81a0907706d478341bf8682058c0df483383ba02f478e45398cf23cea299c1d521bd14ae1738ef6893734641438d2086e30994153436f865a3d2a1b6c0c3034d006e00d85390a55006e1b88473036a42c435b836f06da170424d83bf017e006a24dc49b0a6620ca41bc9b308ba111470b40d581aa100241ac3b31ca114f610582288a7320d444b4533910e1274444436f86da0dbc1f6449b8a66126c24f889e8a6720ec24c883e8a57223c29e852b0a7214cc41b889a95f339242228e30906b122c23e8834906f125c41b4897912e11fc41f418f839e058c0c74af78cd61b5434d4af58eb63d72578c2a5026518ee0b78318811b3abc31d4053811a014a217c4fd09f610ba577c03701123e1a570c5510b423f740fb47538aae2cea191c75306452b7e0188551207207ca569c26505aa0b4c35e86f0955700e476087aa86f73b841bd456b8ad63d4a554c6bd0d4508261668208953b06cc7834a9b83be0d8a392ce950481188608e86210e49299e2e983fc8ea70ccc3a943238ea60c8c5334a699c1e0a2c722497992f2428a525c2650601291e2068a2293f7139c1ef409d813a0f7a4eac2ef13d126be2ab8ff6891f27cc24789ee923b123c4d748eb932623ac08e891c939f0a9418049af91fe127452149a3935e273c4d183331539273e19289d4939328d42078a5093832c544aa848b160d26fe305843e9367379c2238dee936300e41bb499b9f760a9a4cbc5490ace2dea3d6c4490f5912b618284ad042d14360e884c70a19261e27983f292bb194c4e4495b895e185a4acc2210d020c824a3c56720cd251675b8782913301441d1846d16b210a231cc55d0c71222e3058811895e10fa3e4c7c9050a0a5c6e047c99a9609fc693471d84ee43f2073cf1501cd0b0e09d871d05851e5e1928f468ea7261c19189b113351d4606181a48e2f1c5c39a8ff28e4f118c7f040c98ed61e5c20885c501923dd406484110ed61c545e580e88e2314147cb423b8476081a0d5cfd1063a19f431c40ed81aa3d246dd83bf07c6255a073c0e7035603b2378c1bb06391abe36a8163099a05a2319c64d05b20b6c134830084d719f413546078a4a18ca15dc551057516966d490ce8b1f14bc29b827321750de630b8eb884c304041bc82608b03152c0f845198d8643a416c43538c2e400c154433f8aae152c6f540a7806e07dc38480a685f700e44458420857700dc5c9426784ce11f424b896084cf2c2c2458958842314bc293859083f714d42968590830714bc293858e81ff07ac87d40fd84ce0b4a03bc16b034100465f882fb04ee07141a5834f00222ee482082271816307c5ab85a10aa2248c82c80371eb21cdc34386930e16308c35680ad16fa05fc19682a50546265c2c08be08023082c0088305179e30ec03b4011a03a0d341a580fd179e403c60a836b00ee00dc82c82fb04ee0714599833f17c207bc39787370e6a3abc385875f0422085c117822d0b4a14640fd82bb0572004407f80f704ea18346118607030606c439683530d1a0ce2303c33d014e0cdc34681d71d9114661a5834d13f503f617d8277038a03f480e8be1056a07c428c875081fb0bec13b81c50e5e1d3c30380fd17c1181e15a8753000a097207ec72f0e221d3c75782fb04ee3c6410b80fd001a0a9430382628d5b00d40c280ac8d57154481c90f28d33159c2c1460986960d3414f826c8c0f17f46114581856a2f3a2a3c0870de113de5ee8b66897700745dd44ab883228ca219cfbf0fad0e0e2a58ebf1f1e2cc21acc58103e506be26584aa8323031c393403d870600f425d819109c206b63cc855d0a2206cc80f8546832300f41c181910d5a13fc27d81af035a1aac1ac8ae11e1e2aac30c84ed09de10cc57c44bb87063c3c0c8803d0c321ab427f84fb035e06b435584bb15560d6427b8af915c213bc219c9c10866251a27bc4ed07050d6627f819109f60e0c7878aab007a186435681ad0d564034287894713821ba43728af715ea0d6457c44bb870612ec30381b50c12143c35b847709ed182627083828c0f0e0c2708510897700f425d8559032213fc1c184e516d20ef44d944f787061e647878191007a186435684ff035e06b435584fd0d5d12ee1c184e50f323c3c0c8803d0d5a13fc0d781ad0d5613f427b84bb1552181c4df44e589ca) (ReplayFast.packedGroup 6 0x41c1518132885703ec229842a8ccf199c0a184728ce71334339467b81ba00aa339c1631de61ed43f8466f882241c2333c4711f96192c1384535848e4102031c5350ae2018c0154647851607c231dc0b101e9188602586c08c131cfc2b545898066401c02887870de61c143ea806d092e2e722c3c5890a2e161a017c02f1341006e00d867a8bff006c3cf4175803605d203bc01b00ed05ae00d816a8bbf006c7b845dd803619ca2ebc01b134d172e00d85d68aa7006c7da454180363f9a29fc01b14d514b600d85dc8a57006c7d7450d803627f2261c01b124912f600d8a7e8057006c01544b180361502242c91713ed0ca630984b108810c8e1d489b081bf037c1f6432192ba0bfa189c1d706b90c3e19989b2861b010c578430b86a20c8a161c67709790b062a98726857b152c63640fd828203f212dc1070c1100f601e8b8684ab00f4609422d807a2d02107c03d1889083601e8c4283fb00f45d541e5807a2fa20edc03d16bd076601e8c4883a300f461a41bd807a31020c6c03d1899035e01e8c288033006c115801901ad04f626690a681ff072c45a40df87e613a41ef4007931e001a066c24d05fd001e066800703ca03fa066c0ff000e14fc29680cd09da1a9c17f8a610c6d033607f80070dca07b40f484ed1f3a144c0da82da811b00f45e04029807a2f4a003c865011a074427c80df049600a40668007027a07b40f580ff1e5e00641a38877105a0c1c18280c711420b0c41e408d81be092c0f580190452028c0468e9d1049023606f80ff0982023433340df81be001c42281ed03d603fc797887f0052220400c8229014602fc0de84c31d39037e0f5822903da07ac07f8f2f000e0c8401480cd10820c9443b80bf037a10642ef852b10f100a600381ed03d603fc79781d900522102066c0df019a001c0f681eb01fe3cbc43a884b10e221fc194886f05ea0c4a06fc85503da07a44ae8484819b21040f580ff000e07b47978029864a215a003c0df10aa07b40f580ff1e5e215c09e80ff0d0e00640f681e9041e00a46b7825b04aa03342e58d870aa216fc76e87e9000e2e7a066c1ed03d200a46b78255027a0c341858019041e21940e884f9068e03340c682330e96076c0d8850d0276093441841db8e961d240d882c10d6506360f48019027a033c07f868703d608a46c385510b7e1f7c3f4877d0e7240b42ff8d8307c63602066c1ed03d200a46b7825b027a0c341858019041a083c43284f9068e1b8479a81db0ed61d8c06380cd0e461cac3238d870aa221940e8813d01fe1a1c76e818d103d076e79a8f09046500a609e8019041e21940e884f901fe1a1c1a381ed045e08b40fe81db005221643708f350ec60af40b0830f103e1cac6df86450aa23b7215ecf350ec61d6400c81fd062219bc0f680ff0d0e36fc2a888211db900a60e884f90496093443388250dba106401441db803208b411784f9068e0c2c15e86e10a1a0766126885883a3076c0ec81d1108a092c411450d8db21b74450418d83d207b46b780ff0d0e07ac1148d87014602fc2d18551031a20742df80f900763b2c37b408d8cee0232242c861090a20ba189c0ff03da2224153413d827a093409e80ff00322104432886704961b7441284191e2e1d2c3e58ef90a1a130443186770ccd04f642c8621027a0c94420413d8c4221940ed8f350ed61c8c09e81eb03da363c07f86870bc608a46d280a30aa216f43f48739108207c40b083128c4307b40f580ff1e5e215a2efc76b0e2a00640f58c3b1ed5138e01e8bf6868b1e34816417b82e213a47f640ff81fe263c4204169818608a207fc86b02f603fa09ec019045607ac754822881ff04f40bf884310ae04f442c81cf02c205fc3fd876b0ec61c8c3ac8f5d02d2135487580a3031a138c07f87c910d905a636a816103d630ec0b4417b82f621aa15fc7791d5e2c820bdc1ed03d60c640b7813d057e05ea195c03920210afe42c8333108105ee09e81ed03d60c640b7817b10b2218c4208c3b0d5d04f6125813c8487077c795413d849a090c432801903d62094433886b027a215c15f884103be0cac61d8e9c86571304262886302e21d4215fc1eb065a134c0b08c3b0e3d04f620c8821003207b40f5863b027a1b4c420424390d6093443386d1104a090c3768eed1082073438984e110be218c33581630c4203fc42942438dda090c4298eed01fd090e0f681eb06560cd442b863b108103fe2718b8a81bf07b40f4895d111900664288019048a2092014c34503da07a40f58dbd1b420afc6c24019803221441218858803300640ec80e110a2037c34e802901fe3cd42ef885c805300a44288325064e21ac42081e903d613cc46580c30e491a761238866805300a442845df89820322014c02910ad006600c8864857f0c2c15ec30d057a0afc76444cb8dc617da261c4d110f90c86425832510e906f64148827064a208a07fcf611e021034415408d81fe2274046884a81ff03fc42484c3108d03fe26384d11121023626588928033214412280ff018607b400c86b503d607a442886b9048206f419086ed0dca023207fc1ed00321ad40f581e910a21ae412081bd06421bb437280ff011b210c04640ff89de3a52046c1ed00321ad40f581e910a21ae412081bd06421bb437286cd1082217c43584d5011a216426a8f470eca1fac43490ab10ad))) (q (ReplayFast.packedGroup 6 0x5c7984b7d94f20bfa412c2991ee510ce1d584328b9b151441240a7852e029a029c36700a506ae0e781aa80ef001c03b4417882e173231dc551166d0346068863a95df00fc7eb482f83f220ba0dfc36915dd06ae27d81be82df05bc0d54553800e154a29fd0b90a7d2dee14b82991a7519b633683ec96eb403c11090ae8b67001c2d94a6194c23fd2557caaf07d92c468358b1096e70b5c85c84c294a329440f482d296d3290c50b82f111fd286e50d8a5305e224122efd0b90bbd2d9e08781c696c737446eb83931ba528b65e288fe8d071a0c6f283951be515060038540942325cc5168333142525be4b790f506660c94508496f930225bc4b84b5f897a11d254ac325152916ce28685b286170c2c87a464f8c9e1b2a5aecf8f13cd2d6637186a496af16342584b498d26334a5a0c8411f4d2cfe33b86ca96771b8c87b86a4966b04a4095802a817b3fb405e8b7896673dcc6544a298d7a28a2410c03710412cc60218b809657421c0fb4683874e0e6c6f1443d9fd210f4341482f838a20ba570c36915c12c8e2fb8e611f8d03d60f180f49643001c0d281a7008605aa58fc9bd14952c6e7ed8976963306ec05084c2962b10f44064b11869a130c01581c7021e0b6a0d1cb79034528164828a1b05ca2812587c103025d052e418814a899f1344267898095cf1b6c4b24835908218c21d6c3ad15ce0e6c41a4b0b8696071a583c6e30bee1afc7a146c98d761b242fb4afb95f60edc1d58dea960b1adc5ba4afb992e0ea46514a4b85b2292c16d4997807e265a165c2cb05fd2bc613b82e095d7130c17f4ad791fa28dc1788a14958f14942988630955f0f7c25a83f2953b155c8324a89854a40224b0cbfd07ee258217bcd7f1bf2380c048c5a701220fdc17b8bfc94ff001c0154a799f9611e2308c34d096226f430890ba883f0fdc5a58ad7083d29de04d802a85db23cc47c82ed121129d618b82a894e715bc32a48ef8e3e23ba535c8410c220aba530c29105263582528c9bd05ad291e1f98a3589c22eda2d9c5b3096120b641e8f048cfb0d2c365882d0cf9070e36281c308ed28a62d985fe875f0ebc64b83a719390ebe1d783b51bc9288e35e8a2288573af477d842a944716cc4de46838d062aba4c9c577096125563078f2691d7264c47589549367018410141a383ba068a46ac9bd0d951c464d98d388ccf3b0c333467d8cfa12c2327c7110c9e12c2467c8cf081a2352257c4af176d27f632d8cf293af275c23284671bdd275e6f484691c39272e2318d3489a72c4458b84d31395274e4eb84cf13a5270e64e8e0b074a37ca4dec6510c9a12c22d6c5ad0d9526ce1428db88d0b184417146158c2a1a1248bc917136632ac1c98ca893670e7c1d58e24923b33f448e8cf893432684331865f1c9926a680c87d8934f269c65a89a9195d269e4d38e35073e39024d3c9a713530e741db8caa934f0e9471949a19bc2196c6ee499d800e265637185dd0d4508262ba8208833b436c64a4197833a065c0e3489b913629d24c7d037060125865a4841e924f15643068f128297052c0e349259bc20a74694491d876231d243cc8791c89245e7198caf073238a2471c63305fd013e02785671e452326083802a918701641ff48c18a96154468747d18fa2412245ec01b10d922ee45087369127104c44948b5844216ca451c1890d2e2652450c0350e321c2c828489da05207ba449c4071511224634b86951d1122360c3855120f91c2638484a28f633b943d848898aa215546b54881806e41ec2514707897a11ca251c03716a1128625184a08a8f41242a3870690ff248c5d08f2890fb0c541144879853a350a43bc61104e121d638f896090e310242038b2a90df10244e1486d8b5a0f7a435c6970b7921a67048dd70d2e3832220c8bb081e288a20ac22707dd05de044881e816315040158441016205d41ec80a082e705dc0b9802a881722f420584151465219e288850f036a3fc2432c54101e9218e4e2861690c3218443188bb144e2db45234863882610244608b6d146521865148a511186101c5b68a3490bb17fc4a846f784ca1bda42dcf1307d9216600c824080c3018402f81c6885717ec2154433806610ca42bc3f708352156845843c90a70a2481d4851804a04ca426c1a908ed04b6021812c9097026c0e348498aa207c2280c5011f591b7628086dc908f140488748458a023eaa421c501221920e628088388c1f140430748418a024422096c501025920f62808b5c8e8714043a1483b8a022e0a308c5010c210436280810c8a57140429548318a023b3a33ac5010ce920be2808f2c905b140477e41038a02040a365c5010d95071e28081c69057010453c4829801a001405448279dfe18c2412c5e91da5208e58f840915d5208680b8bc8814f0614053481f924600dc80b481d97fa0fdc5df878090371cc437a90628fe314a42c847c98bf6312a3dac3bf0b2d0ba6174904c8f3f11b43a88bb116e5164e2b885928ea311b4283443381ca10ca3a4c555050e362a314c6290a421f8a39fc39d158d1c9e2be897e8e4b1c944de4505877e3d12280c5010a0a11e2376c6ed15c51c964ce89a88e3f249c471832711c91bde17a88c91f0a0b5c35a883a8ddb103c2088b0e8dbb01047d646d98d821b4e48e8a430d9b124448446c1920a294c24b8a3e8d5f125c2488afa8d3b) (q (ReplayFast.packedGroup 6 0x1ec62a887b103e523be2d18ade91b7225c87243578b16001c2c68f210c2219f41ab48d19c1a329467a8e151c0637e407288d091b329e43fb48d58aa23b4a469c4b10bfe183c23840c18182089c05b83e51446177a38fc71f11de24d4192892a9167380432d8e04915732740ab8d30910b289444288fa90eb231445f8497114d125643a84950926242243ac87511fd221624b8a2a90eb127c521486d833a245242dcb69120211f448448598dd23d9242ac9af1ba11bae3758e609033157480f44418882289a393c40301ba3d8a2e1c5c31a5611846f74679907a12c2336c55b1e8119a64de82d88c57229c46282f1117118960098b648c1326f416a45c388ba117c69d45a990aa403a2c7c04b220111de5948476896718ac28d8624893727f467b448f8532375a1c2c48f13ed03562e580d480c301847b143579ec6007c2c743559f96080c10281471e710c362e583fc803300641a682fe8413126c142829d1b21036e1f983ed096621b200cc30d00323c6c180830d05420bfc00c807d048a03c483780db04520d542978651158e089483586e5212a19e410443559ece0d5206dc301061a0a844e782ff003201f412280f11a9e08a406d862f21e20fcc54f86a10d3e16c446a40db87e62a7c82089d107a2036c27a430d86020bfc00c830d053e2f541aac95d08f50c3618082ff0032426c03e824501e241bc18683850a4e3e62186c07d2136091407882db8452410454f42cb8cda1c9c40c8ab880ef300421b401980ee093c00c82ff06020a8416582db121a0114582906b00e90b6e11383bd0b1616342fa85f31082216a165c01900ee0c0415082ff049e12ec003822900822b9403a8aeb20d618cc35b86bd0d862c144428a2307ca1a9421b4141948e0fb203bc019061a0bfc18085a901de03c4079807100ee0a8413b82b300e6038430c839105ba0914165895d14f214242e18fdf097e3c9435b86b5098229dc16d831d028219a4486905d125e0d5c1aa852d925e2694336847d092e21d21abc96f0c12151429685e908421e6c3f085bb06ae16f2296c52d1c71182671b8d871c8e11b43044669970e0ef21aac3551c95170e00389d1013e2db43618b10859703cc07782cd059629dc0e345a995aa0c32296c17719f50d5e334835686ab38ec0bb8cfc861b006400384bb16fe094432482ff06020a841868355043a08dc11a852d121a01142ae89a315d618ca296c2ff139229e21aac00709762dfc1288301054208a4186c2ff00822b941138aeb1165006600c830083930a6486b401980323f2c17f40e789620f5c2d9409b80822b9442c401984ee026c25d800707220b7403282ff00320c341dd858b0b1a17d40e480a300822b94261863309622654113852d055e11e484d82c9162a3bb42d4892f0b8619b41aa8b9301cd19b654c87268a5b258c79941c980320c342fa858d0b160eec0e48f6908f217040da82ff0c6614b22e1c8d31156122c46c452d90b608a2186c01905fe026c25d800703920c340208ae5098618cc1de822707c62b9487b8b05000e0dfc28685770b650c3617f83bd160a011403a805d0976001c2618a4b04522b042fb86e908f10726123801985fe026c5bf84bb000e0e4416e82510c9226ac2bc83bb042219b40208ae5044e14b4261801911b63e0c1208265162a170c35c8a9104ee030c23c85c10a1e07241f2830d125e20fc4e0466d84a2192425d83f30cda11e24d5c09b04a20bfc5bf84bb000e26ac1de4ab395663a2c2248d689567111c2308d628a5b2b941288b7f0976001c020822709860064319852d048126ae022837f00ea130c00c805d0c66268e2968241043a26f44c948db96fe12ec00380431e7e0a7c26188b380323e0a2ebc5d70bed0c365c98727134622cc208830d135522ce45988da9267010c0cd81950a0124be497893308fa122c47f4933926611fc55b492f957624bc24b8ab29723125c480409b81360c0253bc1bb05b608d477a8f6681372b54003807300e203cc0778b910056026c0e38a7705fe0524078855309de11e253bc0f301de2b54039807114ed2b56078822894ef001c17f830114ee2e4456a4b939ee638947138d810122367254bcd1d1a2a34fc0488d40861b0ccc54b407780e601dc081830c9723040c08582ae96cf11742238e2a94ef0b1c0858a77038d1bc613286f114952d8629a8228967f3f7c23c4b0b8d86288a536c02b0217042c5b349638082064c0cc850092bf34dc1428db69297152c7c881f29273257c306810f02162c2c137413da1aa04f2373c93914da045c4da45ad8dce2cfa2d4c5a90b5924fe49f90211296101c4b149f58b962db23e8c5a30fa1036e0ee80da93ab152c5b042ed93e627b420689f485d70bb44ea82f105d527564ea8a1e8d8f0ffc1fe8649036e0704363413d822e04f2546c03f15192e3e0e1864e91ab0d3446a423f9c7e341c0c28d5a8413082411f86ca971714bc293853710b52e2625d8950970f1fc421b4a8d806e00ec66c49d193a24102500c6931dcd274646e8bb6895f0fb425783f2939319b41f947f18a621fc24ddc8fd14020b9450a49b991ee0c9c48549ad942e29141998976933f152c83e486f937626e443789d092fb0ccc5464727933e273419389ac8cdf1c9c4be44aba0e62724839866f09552e0e2e5840294a309945284b8184ca0c7435e8a4a96ff) (ReplayFast.packedGroup 6 0x4409680f1048a3da400c890d15a60b6a096c12f01e603bc081814b025e001c021824f0b2e1fc45398071025a05d4877412f800e03c40218a47121a08a425783ed013e1c1a096d0f9025d00463628043121a03cc07780f1000e12f40968349069a400400882df11262f9c5f183931ee51b1648680f301de03c400384bd025a0d3c3628938825b040c096852b032a0fca49cc9ed097a3da40218a47121a03cc07780f1153e177c49c89d10451291e80d89fd01de100c36180730d723f7c12781fb147f254423c49ed849600624e7caf50ff5188e2aa8622912709dc4e74875849e24fc38082e510ea224c5404875849e24fc1728a8b13da2a0a384c70921e5133e2678874947700c45d34289851241522a0c4f3034d0b361668204834b07740d2812902561502515c6af15c506860ee81a0880f101c576404f8bd2013a514c5670401289e3f88fa68a8315044284a238aa23d5c879466f8cde25ca1bcc3790ffd26a62a285e913523f62503c55d16b527f6127859693e337a42ea8d3493df0c0c5e3410f8c1a043a4f6c409150d27862ee90f693bb074c0c846679f96199a43bcd0d053a336a136c26d10ed239645b89ed081e27ca452c8a511c9258e2278de690b7212c4b18b8e8f0b268c42d44cf899e1e1452a49b9937226c24cdc99b0561276e07d844f16d50286050847293af1c0c005806c93a7152c819858491af012c84f40dd81ba0ffa2d6c3490b5923260f688c8919f1b0c51445898742162220cc8d70832233a4e7c48d1d623a4a44ec0c3216502860dd81c101411bb64e5818b0312335220cc4190dd9134e01b889c847f134c11f49cb9a52376c0c38ce6938b13bc0d349c182b2056c63f410f84e209bc0878f1e8c9b14c432690ba924b1144644448d891a2dec492484b8d6e212a4dcc03917f5123e247829314d126ae4d590d291e323c44f082f113b5123e2478a689357197c3318e86934b08645e6448d85220a2c1498d4a84f709ec246430b9d26281c18589a113ed268e4d18a4908fe24224d1c47d1721144e1fe83ff0d72144a41bc837055d26561d983b51969176e2ed83fc90f300641e1407980ba01e2339ce410cb63912202c40510f1108e211867292fb11242308e4892f72c0c238488f807600dc66d44d389a6223a4bcc1090e0d258e309847092bb0364201426d869609b2311c62303e125664bc88748cf70cbc33d4955862e187a289c1b70a251b1e82086c689a706240c58cda899f133c43a44d189a6274c26884d5165924d65b38af8924307842778fb692332144312487987fe0ff406e8e2e8e4b1c9443c897d06060cb4392490f95ba2b6c2068aca8cf70cd451040d981b219ea470cf410781236e125830091a7171c2e289dc91a3218c5664851833606540e344bd802a2142050c0a1097922f62aa88b98c4607da458c56706b121e654a8aa6848309041284875963628fa1a3c6b7068d21b675c84788c9f271430b831b0632184c84643478d7a1b0c3274191868e0642431c2991611212e35e86c30d8a193a421c2f5003120e67888018906f218c80741c9839221e21bbc3770b751e1626a897a852b197c3318d1084fb21ec7e684b084f709ec14a827d1a4909ee6a5827b1b811c7e3c285bc8133026442546959d26121232ac5bd1dca212230fc107107118462768b3a8c1309a430445d7a122388c34a8e1a8b4b0e4c663452d8b461c72282c8b911620ccc463444193ae34ac4e58d3a8817102c22043779d9a0dda21cc0070dc6175a1abc1c116310d561f68a65155e0c7a141c2830536348a0cec5b1013e22f432740c181820f140ce83c5049a1fdc7e5847a833b2b3c442413d937223e2060c6d90dd217cc2e08eed037204f403f80c100963004456909e8123364c6ea8d711bae02446e940c1849a1b640ce87f71f961ba4776813d00fe17040da850f0be6001c060858d08f50306856850501820b641f6856f1e2608a20cec6d90dd217cc2e081b9180222b428784e10c3e10e441b861f10b504f6126813d0fee3f2c2d28b68827b17cc36c86e90b8206dc09e84030a1e156c1f381b91dda091c12780070bc619542b88355040e3c847a2801f0c220f844aa859b0a6e300403b88d110b606741ab884305a23a4a0cec86d049a093c15582650a5a375c0ce8ce701ca1c7a421cc710e3b154481c81f68cab1b6437485f30b8206e409e855b10863004456850f07ce06cc776824f09c211ec21c858b10b61954436887511a61c7453080e519ed234e4fb847d13e121b66538c7b08aa327a32ac24d0caa14b469484611bc1216e51d88ff0916290a421c6d90dd2143c09e855b0b8206e40da81b31dda17cc12680071e7211cc469884300ee300442d86e90b8206d42398c0108463bb4287824d09c2185c1558e9313ee125c4708919124219cc487485b89c2185c155895905963a4c436413d849a04f41df88da8b4b216c24b847f149104f636c8c010db21ba42f985c1037222b4776850f049a093c27089350c3e10e42d2813c8873183c21c461f8c3e16341d788848c3f1b6437485c1036a3ce41df8594827b23fc5218a1712ee27bc51e8a450db6187c443813c926b1b6437485f30b8206e415888ad908210da38fc71f115a374c2368dd892570a4c13c8c928cfb36c41438dee8cab001c135867d15a6195248ac2a9209e0ac223bcfcb08ed))))) (q (q (q (ReplayFast.packedGroup 6 0x40c0a441758ace1f7c3f387e10de61e8437a850717ae10820b5c5e9132d059e2d18edf1da5042e56a813901fa03c407980ef00e201cc00880e10722059c0858cee82cf03bc079816b0022059c7058d7d1bee387c40e8e0082cf03bc079816b12ae03840b38df91c1a35fc7018bfd07ee1e0437988fd0f3a1f5420e849d113d059e07780f302d603840b387091bf905ce01b901721e5059e07780f302ce05ae0f69043013e29b20b3c545006e43cc7f58b771be1042e0f68cf319d62d4c67a8cdf0bd2042c4b0802b013e33b20b0c48d13ed052621b8cd482732b5407982451ece3fec7fe80ef00e201cc77a81c7059e05241538139161d05260b080f30b8205220b0c0f3048a3fec0f4807301de3ff40388f671dea071c26182cf049600440a486e50c0e43e4185414981e609147fd807301de3ff40388f671dea35940e34117822e42a44b64117822e430207ec24b01f904e611a83f11ece2b1c15440fd80e601c407780f302ce001c175824f143a1fdc81882dd027223e407e89010ca61ffc0a4853f04a6071c402815f02d6240c46f8671064a1e5c3ad831081fb091409c89090c8213f41278a1d0dae23e4039807101de03cc07e816703f2001c17587f705ba09a44788f670a4a15d45c1853f11fa15dc785821d0f8e237c3b18796827301cc03880f301fa0bac3fb903105ba04e450f82451ece15d429f864d214a0de209cc07300e203bc07980fd02ce0d0c003824f143a1fdc16e82f10dbe04e40af81bb02ea05ac526897f09f619c419287970ec61d64188825305ae18f4328872b1ece17143248a368273075417880ef01e640c40e38139049e287436f807300e203bc07980fd02ce07e400382eb0fee0b74122826911e23d9c2928b83146e3c2c3a587c7174a1d8c0b0835b12fe0c9c1f88a5882cf059c5078a0905e223da0b3c00705d61fdc8188173038e373c26140fd8fee0bac03982dd01fa01c4003802b1b9e14a43048a59141e091450f824f143a1b4448481d5064e0d6c3b1875905ba1fdc8458a4909fa23c42e38ff90c7a0b5412989cf02ce25fc0bd8a4c8c130b743fb908b0c1223e4326c48b143118261278a1d0dae01cc16e87f705d603f40388007005614a484582f1120213f4320857792160bac1278a1d0fee03c407982451b9e23c409e88f70b8e3fe43b187971e6a237c50d84ef164114a600382eb0fee0b742bb85370a5218222bbcad500e60b743fb82eb01fa01c401590f100220874111864d0aee12c4317909e8c9b2cbc4de426984d21932166c6bd0d6e20bc166426d8d6e0b2413646278bf6189a33cc0a30a790f3e49187370e161cbc3be80370b4202241e78f5b015a12945da4347868e11c21abc35716160b622ffc45b031204822a0c0c10b2d082601b8293041214847ad453b8a963afc1d2881a886f152c40d90788857014451d43ff8e163b8a027c0e5009d0cd687986ab0e621474829433186620cd419989e8866325b41988970835318dc0d4860b16bd0fc60618355130d0a0e0448fd51f363e32140c283050234ea059c4bd01650f6610e8a9b05d50876279836d018613cc35382a304523f44317862d06aa0874122904107e108761148aa31f3a2a6c031800707b2094411a821d13250f6655180630995036606c83fe86ab030c2a091190aba018c02580c309e6232c7ce8e950d3a3f441f78229208208d4120c4030aee2edc1f58f12846f089c120421b8d6e2aa2031c0c300c6156488c412ba0da24ca031c3550a8210dc836806302560f6449986a682570d540318541008610dc1148211000e05b454d8251043604a642e847880c70d5421b906d045215042158a9b04a208dc10d9119216e16441088007144e154c09581291d2e018a215c35520da10aa21bc3550b2e10dc00883be89d71a8434f883d0b2110de2ad80c3086e2d6c2a04437818610dc54d8355045214ec128821d0436192427585408aa71a8434f88410cf113ae2ad80c3000e012c279911907de21745db8e9b09d514ee2798552886f030c1148355121a089c830842ba2320f6651382a5034e1a8434f882c86d71b6c3324355818613cc4658e951f3a20ec1148247208210043538f9d154620ec1b680c3178e08a44e883ee869b156c2c942db806e40ac5f742098aaa0a4c45c41fba0223e6c59b414b86d61f22096c0b1025904be127807c825b10c43e2840281631ae436190c88023243407883ed025e004479284788023291c1ec8bb7025a04bc12787f100e6052c038821107be0094058834d05b6004448680f109ea10dc7878fdf101a00645b486b506aa0b2c6ec8de11a52374c6e8846d0855060e1258b68829714ec01383de825b093c096412f948e0f6412787f104220f7c012843f148e0f641278211013a165c1c881fb1f963c0c5db834d05b6060c008890d01e225ec23886b70d8617fc2ac880d09ea1a1c1258019145a0ac478f8847029604bc1048711151a205a25ac70708f10f660c180f301de0d3448680f107da12d441883d707b2001c127868311ba042c01580730b2d1a0e07882451f310d3648680f107e50b6e12590f9002203c400c82db049e15047a78349891a0e1216dc019002203c42a082b1054e15647dd41c3838611e2008c01103071aec0e18b3e829729f4097cdb11ae6378c6f386830f3d00461258010825b41bc0c183de8023) (q (ReplayFast.packedGroup 6 0x1fc44d2825084b70a7c12d836105f108e61af8300843304ac10c82390c3d096e171825b0be61fc2295c62d0c5e12c222ec45d08be038a294c29700761d72282c27f1db5136e2e986490e4d120e2418d47037234f426d8d430a523504282855b1a7e0fdc20283e71a8a142c519912b1e8114a60dc8d3d07c6136a282c1b91a7a136c1f184db1a8614141c88227152d14162418d47037234f488184db8906351c0dc8d3d19ae136c4868c7c89b7352487987370e1635246a18ee3001215440728813073e34fa241cd43090631f475f8d490e621bd47ec8d3e83f307e47c790f2890706e469e8d491a86136c1f083e71a82335c76c87df0efa120c5a544db9a8635140dc8d3d09b6142c69f83911a9217a47f58fd919ae1f6c1f187a110ae350226dcd49037234f46a284db19ae0f8c6a085a11a8614140718691135234fa282c1b91e3634f226dcd431a923fac69f41b98372350a261c54f155512265a787ec890f04ac5a0448387ee34fa0dcc1b91a7d11fe025804707e50dbe47f88df023a23ca197c555053a0cba1b2c47f16490b5616a90d511490cae2ab803903e61cdc3a2836512621ccc765870b0e5e3abc83f836f06550c8e2a4832286df073476987ab20160cac59b84d50da20dbc3908fee88df0e440f54061969a0182223c05d17aa01c479e43b9877200ba20fccb307c232b220ec3e11c71101e2d080890fc63e6c35643d9849a08421e8ccff030a38a21c7c6930a9a18a21c1c04d00e90de6038807486ef0e442cb434f9d5e1d3c1a7435b860a0afa1a7c5fd09590d2e2e38232815f001c4f08f3a800315941a1894b0faa000405743438aca0e842c2433f800a07da198c38b090e0e3a197c03b0f6e2ecc4eb8736864f111c64443258e6a1f4c39b803b053a17ec3d6862684b7096c342410d8b560432185c54f1dad09b62a490be8043008418540ed80e203b211dc6c304d9017e02f823a863f0b741ec40d180e203420f5c01100f906760f5819c8623153c1bb430b8026257217bc93119d10bc627686a685af012c74f42d5839607340e788a8859f0cc451089f9065e2602153c6ed139633c40c28d3484b3430c47942438486243a12bc0711072092c127825721c6096443a80711a9e41bc008824f01c221844a086c3008a254212cc0711072095c8458071049e038412290e910c1095e038824f127e2b4424488230826101a121c87115fe104c57e4241806200ec63f41df8bd22b7a0e2c3b50766328a0e1c54b0aae396a0cdc3d109710656252911681c7358407181c31aa1038e0cd81c51902077c6aa80511ac2038c444819519b9077e0cd81df0b2d066e120819b190201146b48d6b1ac217a4121807b1ab235840ef88c30e7e3552121c24307c63372120c24319ba35a42a583911aaa35846b582410bd20fdc76c81650fc1090e6b48d611ad63fac6aa419b9ad635a40cd824319b9094e331815b1029090e75f87310dea35840fcc3b70209066e0fc8d69033635820fcc2271ad623bc69041df9ad607e4640824f0bc6077c66e802d111207cc39b87330e163b2c6b08b5501ca05fc2de8687049a14146a541df83be35ac2d181f9190208762f18ade83f307146b4821d00ba345c6aa81f90bc635ac121839d1ac1090e2a586990fba1f6439c8ecb17de3b5c66e824187c6356210ec24f1aaa07e4022807483f3354401f81c51ad2152c2f189d5217d07b6126801882cb15943bf86f50f360e1c2bf84830835038e11380e31a4105460288031147607cc1c1872f09162c32071c889006235ac0f987331d9601442d183670e5e05943798391102628ec0a881d317322e546b080e315be2cdc2f585e708220e246a5846f0d163b220f4c15b147504162a585e9020a1aaa0efc2271a4107164868d511ac2070e6aa81b9872624c20cdc5e91ad5065607283b5102505a670682f71b3505160a282d2825706e435d85c1038502760b48227025602741f9412b813a001c0ca819b038a04ac03890ed20de14ac1149043153d071612784bb12660d3c1a583f104522974112409d80862434503807100ea016c02c809d10a21b24836409d8086281c03884bb121a027487c8007160a28fa04ec043140e01c403a805900b62dfc79f855d121a41b41f7809d04a20fc4114823904821adc41a409d800e3e4c54d81df04861ae431881c712ba14dc04e417b8bae37846ed86911bbd05d622d84da82e71b4436f833882cf129430b41499dae02248094139844e0c7a086c2390bc1042e19f89af192e30fc6b94103994e0a1c647407193da01c207ec27f1ee503be1c8893080e728ac4a44071827203f4078801100e237e46bf8cf51c3e0e442a58bef0e5e1bcc283846b0f0901c6085813901fa03c407980ef00e201cc00883910292040c6da8db71fd636ca081c14901c205cc070810d06ce040c04381751afa17a42a28565104200dc0b382590fa105d6043836700ae00dc40f854704ae1f42086cdf71aea17a42a28567207a43ca081c0e102ea07146be8d6d0bd207ac20f8d77013e00ac081810d1a2635ec142844910fd05d60708feb17da36640f5817504ee21144af417597da207c49180810e5e00ac379810d0ea2384a0b9cd791c1637cc2a2805702e600dc83f88b121e602245588ba2829303846778ceb19e615142f48cdf16a6258467681751da633840f5809f0056) (ReplayFast.packedGroup 6 0x1a4c741437ba1f211e21abc3e106ad0dd62fa82dd1f263bb446c436f8b1e0ac212dc69f0d42096a19fcbf91db1047608c811d12210b5e08c811b13150b065178a3708fa28c215ac04b0c1a08ec15184f30c710a0e02c805b0b09098614c85550bf62dc425387f50ff21e9439c833f0859045e08b836e84ab095463c839b18ed09561da83a31a01094e29b885a845b397c729839f1981083e7218cfb079e38e2106cd9715bd07f613c8261109107ee003850c83cb03ec75a4005800a27720c8c005032107860028ec883b700142cc41d9800a3aca0d8c0050361074600286fa837b0014359418d800a1f3a099c0050e59035e002872a811b23245b9403d9d4a43fc1f740338ab20d7c258402983c22afa002c0d709fa00140998029037a125431386f30ee200cc5a18c530b12140a019c133037a125431386f30ee200a4046818d041e08b40e885490066140c129803d08ae07940848a89041907460de80290266117c16b837d168d06f6099820f00520e540e88005031a152430f86f30faa06f401e81d903ca251c22381fc83b30a944f241d18052117c1be83950266023457787710de619045728bae805300a412a41338052023427f84fd04aa07642a7839503b604cc020801103a20f94106845706ea1dc437983830711076e0ed802904aa08b42a79047056907ae01881f283b700a41ca83a3167904ce27f84fd0a9e0f541e5877d07121dc483a4029805206342ae8c51011900a6046839102660eec107802909e104ce046822d058200a61f1878103b212840e84005800a110c224803d03b610bc0f54005800a095401487a90f1a02341f3820d09fe0f8c09981d883b71ea43c68005011a13fc12a83e703b208341f18133977a0742014c4fb09fa30f4217842901ee02340c6803d008e04cc1518028800b13fc27d84fd088a0e540fd8429084e00140ed41fb89fe13f43d386f90efe1ddc1c383890a2e3b1a0f5c08d031a00a410682a32179076e005851b06f60e22046c3a5031a023401e81db0052041c30682a31f4e083c49883b11f6608b20edc1db03b207ac0c681fb01ee04040de888b0c9907ee0ed81d903d60634046803d09c60e942a785050e5e19343d281fb133206f20fdc4fb09fa447a0f5c4e3041a076c0c583a501ae07ac1d281db09fe13f42ab887313721dc400485ec811b076c1d2803909f613e40ec808d041a11943178746811b0764046820f01ae076c1d28039072e0e62046c18d089e06f40ed83a503b2153c30580390ab2407c343869f0d420c5400384e3096206140fd8283011a16c40e8444f874a114c61e86f909ad0e960c6862907220954227820f1e3608b41d280d6889f0954314839103b619d40c68a0707c200f410681d9030e165c2f1818d0aba13ec27c867109b2137422786828ce306342ae87b90f7a1e943f286710b7a1a0e0de8687203d19d60ec81db0c9b19340e84671889e30f232eca5d068d194614b8bc88c9b318c4db87908c53076c06b82550c9a083c31484f08c9b243411682c10c531e0c3c087bd0f1a318c0ec81d107c2083427184fb09f2062c34b84dc8c4f13c41608b46885f1814080842e89431e341ea437d872e189c7a842d789fa13e40ab83a3128a0b0627f84fd22450636160818d03b60b5c1be84a1037a18a412a8469191a00f2314c2c103b60f9c16b44a188a212821bec2d70582076c1be84a187ce09521bec2d7031a07642a682c103b600fc1be87710efa0f541f281d085af06340ec820d05ae128412a8c5b0f7a135e3bb88cc89430b040ed820d05ae07640c683e315e6074216bc45903190b060c681d905ae0834160803d08ce061c3db829d11750b0606b86910582095427f84fd08b2128462d820f0f72163c48686f30722448c11642d7831a076426b81bd05ae095431481d112b600a414380d71ee607ae1c881ea8c53153427f864d0c510b5e1f081d109fe2d2c3c887390e1a135c0de80370f6e248c81182d70079135e32882550cba074426b83e10419197627f8b4b0f1e1be43268c068ca300e435842d784ee05fc16b464d96961e4439c854d14b5190627f84fd211d082632e8208894313f427c83a10cb6128427845758aea3cca1ccc6271d5507ae1cb8399041e07ac116462f8eee061c59342c189f613e4160846321cd18a663187891fc1189e77084f0864b1554192461f872e13c215ac4ff09fa01441cc838884bf0ad413c825e8c1f088411446099e1e3bb437482508bfb1a4422c87488bd724c464b4487890e0b822f3c97d090517860eb8fe4896f254c25b89c68baf09144ef4487944e1b8c243456f800e17cc88885950aa60fbc2b7883b16c116ae2a88f5703e505b60b6807e8a0306ec280412b82562c3a2a9c12b0aa513ae09584ea868f04ac1a341a5825606922c2c12b123115fe09588508aef04ac45641978256065a0cec12b033915d609589328a8f04ac535453f825626ca280c12b0a010fee09586dc86c304ac307435f8256210218ac12b10790be6095874285c704ac41842c7825619d212dc12b0d9508f611e90e8838b07144e1423b854604d204cc12b013208920e9c1d31ef108e60218134843305ec4fc41c782560a7c083823b0472096c163822705c6086417c87f104222f3418b83150d96071c85b85e10ab60fec1f642f9825617cc4aa874285c70a7c46d85f506c2))) (q (ReplayFast.packedGroup 6 0xe4229c9ef191d113e22983e5089d114e1f483d381820f4a227cca1192e3294227844b08ca327c01c81091139113e64b854f194223343ba8ecb192a1a5c59b8227190911166528c3f1afd0e5e21a83970722440c44b4435872204ba1cbc391072e15642b743978dc60e443518539072e2d841f64397a20200541238396886701fc4758038885f396c6c48beb197910b658f82fe884f15f407f441b912a24c2121c70110de0ccc12140338bea00ca20aca25117e019c47f43ff800e0e2a1fec0f100822e221fdc3e307f90fd607f8907092e29020e7c1cf098e1ca21ebd0f31d7e3a121eac7c70cf208c21e9c55909d62e1a1e6c381205e3d7a1c2c27b07090a060838fd284f70a0413d43cb849e259c209840d08f22af40768a2f092223f21e4c071078503f607e8e44876f00944bc43b5800e162c00d838b01ce0f5c20a43b19d1239d403c8d0c85af375c64a8dd51b26377416b8dd287571a0445a43a9836a1402140c0e305010e2634083888043007c010409196c60242073c00701cd0a0e37b8b80833713a40cd42658ab2154a0d2c1a520ad01d6038804300ea0a0c7dc8f3282c70bac3fb826505a503fe3698a531e1e1b4c5298c010da6294c0b190f901fd058e1d48fa302c50ea652186cd14a5058e4bf86e90752058c1ee8a4c8753290c4bf8909075229342708713143e0e943cc8a5887530ea46008a58875325fc48483ab049a287a07fc3a914b225fc1d883a914b2287c4bf87fb0ed61c8c4848a59143e25fc19980ff097d0ec64848a57143e073c46287fb07620eac52643b189c23ef40648a368757058c1d28a4281ff13845218a4d02c603fa1d4ca5714b2287c4bf833314a613447b788c51e02120423c840d01da28da1d3c907121215f447d43a58ff60ccc7cf80fe85c70b8c14643a39bee196c6fd439f8aaa154474441b985220a2c0dc439d9b1215ac72743999306370a1cbcf8b04510e4e1bf83bc8717162c5ab438984420c6a019c5f300650e1e01f803719fd0de65b68256868b157430681fa866b1b543b68af6861b154419a41018aca252a01ec101007909664cd82e08203040436c4171808a0a320b0c05d051904067878018807b00f40388045097604040b082b1213e15d480686d882c315743c286d9205e30043184101921a00f4038804500ea016c5fa81010aba21343c241019342058203dc3d3061900f601e84831e3601ec41c80d9891a0ac412c407b80fa011478d803d21da03c400381a7138a0f8406c82570392083a01ecb310186011403d801d00b601642bf807d1fda20cc0b8803d020208a2191c28305190c4624182911b5d0bee2df8ee50b010a9e01f874683b715842b181da851b0de403d422d938222aa095c1b503823a5c09541eb80fe00e408ec11d0dcd077e03f89890071038e147828d01c5013e0168545076e013a0c6c9f10baa258a0b5c22d219501b601d905f00d9029601a8717023e0294547416581e20fea09bc8d118ca123a086c03b052e416a082d0f31f1e041205ac0bf0ab60f9c05a84790e2644ac288866d216e06dc11b40b58ab60f8c00380491f9602d40868095119e11c43d78836821b001c024855b044e043205ac0b510ba1c1c29b887b0c2e008c157410d919e2542080c6490d8d03f672180dd8d2238fa03cc55105b501ce32d834280df1d340c640399a6201bc66a80391a5601cc1f18d2e80e700e469580790ab601bc66a8049078e03f469a890d1a7231ec2858d2d07ee03740398c01021a1a440718fbb203e348c6998101094e110c44c410d95d2253c24b8b0081bb037480d83fd0a26001c01585cb086a11e207ec0391a5601bc1f38cd480f334dc69c85450bd201bc66a80391a5604342ae80e307c60f9c0b28d2f1a6a168434885b70fc21bd407e82271a36077c63d80f100f103f669b8d390a8a17a407e8d12821b00e46958d3700de33541f183e702ca314207ec3870d3101be0378d371a723fac696406f80de31ec01c890d1a5501be69c806f1a5e00e469580e501460d1439b870b01560f84153406f9a720394016813707ee34b201ccd390a9e00e463d83ab0fae1dec39c81ea807301bc01c85e908de34da037c0390bd234dc2f188731ee61dc413b86f300de344c07e8d1b091a34b45e183f5021a121a07ec8730eea3b2c13b80390bd234dc2f1848d0c761a1c7a7406f9ee615c4782848c807301bc68d8039044e3352037c03f1a72168c17d8310807300e463d806f1a36021c2ab843280df00e463d80e5075601bc69b8a9d10e6344c3bd8d290ae21c3407e88250946348c07189271a5d00e669c854f00de34dc01c80a306e605ac68982fb13620c443b8851d0b461bcc68d8d2d00ae0e2c3a883f5095e34ca17dc3931a5905ae69c805d1ed2190c1158d1b074e130a037c03906e60ea419187751d9601bc69c85cd02d6346c6948ed106223b642de80e30b3634bc343809f046a3fec7b3822506e2181a037cc7b0752152407282fb06461dcc37a8587093a01ba0b5cd2b02d6344a0b2cd351a7234bc69685e90b420e442a283f707121e043e18009079a05943c543898b421e743c68ecb08360f2426285b6870f34dc698839d1a5905ae1d4816a868b15440f542d7968a0fdc1a2878083bf169c0ef411d85ae0474473422d845a0eac2d2438381ca15445f788130e6e00241ff437d9d02) (q (ReplayFast.packedGroup 6 0xae01880cf20163abc3978ebf1cb6009c72f876f1c51001606785a30aa2353401d802b197a00146f28291073607dc39787370e6a1ccc75787190e061d5c765900b042e084c004800d0196023c7f18069023e07340c880e90e1e1c543e387f30b76105c1a582b905e500166a6805d1cb600ac65e8ebf019e168c3978eaf042e0024109808f201615447148297075a01b4409814d0009017616e80cf0b4615442bc80271cbe0a743db872f0e6a1ccc757875f1d96084c71486930b7214a419c85c7030220fa015cd4d0076033c2d1855100560b74714829703ee1cbc39b87350e663abc38c875f1d96085c109800d045601742bc80271ed2397c04b8d890d2616e40918125045e0ce40e5883e80bb033c01d85511c520a5c0fb872f1d5e402c67f85a30426085c00780090ef21cec37982dd1cb62b946c4822f0ace28a462586451cb600ec6078e4f02020eb43e18507086e1b5c7ca87930f2a1d540de8603027d00ae6a6803b019e168c2a88de5052207dc3978eaf2016085c3bc8cff001200340408e550056009c72d8e291a9a01740c4817880bb353401d829103ee1cd43af872f0e763ad419b814f05ca28a46c4402b800e01046a6803b1bca0a440fb872f0e9e1cec72f81290512395c6e18113005601741ce82b305623b0a094ce5f1a9a0c943db41219c52011c72f8129157e39645b88e56819f033c72f81211bca0a4c42487331d96168c3f18e288253067c023909e82430b0c33c8cff18c235340678e5f05860c0c0a58e57201e03fc15980cf1cbe1edc3998ecb0b460b0c181814b1cae247c71485b90dae0c24397874f201e04a46c48843197a1cec60781211f9e15a431f81d882971edc39a87d3182238a2090c0cf1cbe1edc397874f0e760b0c18181291b12159c59c814b197a395c421891e819f0b0c1818551004e2f1c3068e5b1a9a00ec0678de505423154139826f1b12005c00f82b303e61cbc39d8b39051a32f2067c2c306062f1c6a680271cb60af43998ecb1c52033c196863a819f0b0c1818bc71a9a009c72d82bd0e6e1c6414882dd0cf233fc2a880cf024242840a785a91cad053e572839a819f154433c8cff058638a4183830906062f1c6a680271cb60af43998ecb0e5e1df475782910076168c607871d0c761b442f286971cb20f9472a83690f9a409481684a5019e185c72b81e5084a054c0a78c4b0ac60782161cdc3060a38a2132ce5f004e396c72783ad02a1079e0a7814d1bca006465e41978d5a35320bcc3e51cb104a615982c510a6370a080ce4f1cb60eb408040e38a1e144435b90c481430284559866313ee038c2f340a1807211242308e168137010c312828c812f117472f84611a9902560e38228812716c42ec40638c6e3ea43058346804f092401380331e1e018c2ac83630b2206d479c8478804f001c04a8033004e018c2ac90b70422024c13287bb0ab2018c1088597070204a204ac03300c6156448690b7042209941f9822700c6156485b809300222dfc04d82508127018c3da4033800e00ca013c093004e0bd2049c0a108f2025c0498095004e00942ac8321119e0b0c08dc9bf08e102860138025002a156423c8321023626fc1a383db0446028208dc67702f101de00e80150519018e2fa85f3000e0d7c08d838b00c615642c583bf00ee006c0cb85b10451065e2fa85f306be046c03b8063000e0e2c2ac858b077e006c1f283128037093c5bf84bb000e17cc1f483ed1056016c02c8197044e09341d585b303ce006c0be816480c717d42f9835f0ab218c42fa80630236001c2f9835f06da0e2a031c5f305fa0b4408d8249049e001c2fa85f306be0e2c0198389049a018c16a82c70c7a13041dd86190af20f543fb8089125a0dac5298a43100e1b8424888ed125222bc072896487ab194c23c42d18236091c00385f50be60d7c1c5855907aa3c8416882c70c610f5608d8249000e17d42f9835f07160f541f382290c1e088c2d48077070212d21eac559023617d42f9835f000e0c4e22f86308237001c2fa844f0a1e1202063c0c7062617841ea8762823323a408c811b132111966fe8cef079e383222fc5dd16b10dae1b5880314bd0f662a88b2a8643407c32e424984920c8217ecc010dd215da124c2fd0ab23d04124845e85eb3004019424985ea0924790432185fa0a8423283d914ba3004190847887b30f64232c45f05fa3c3c0038559006611e4295862d109615b42d690ee88bf001c0198c0116f90bf67d382e10c16300443682fc889f15642ca856d2222099456340338ab22b1c52e80330b2106360c6803887a70f94114439b997a05546a6436d9f3a0b1a044c36d07a6281c01c839b0112328422783e318e6061c22d848121f226d2227c39b06da022464d8ca1193a156428585951932176c1fb8ac9158a24dc433848b15850e6e64e839b19310f4e2a0836d994a32741e98c9707020224650850b192a1a5c227803906da116c0c489c718022732227cca1194a154422783e308be326a227cca50aa2328464a8697000e3274285855918e60fbc34e82290316323c2d8809f0a0a217439b8e9b0f7e327c22184de81130f4c64b8c99194a32741f083e7193631cc04483f716961e443868739192a0f9c63986ad00720ad4647827f12450f4e1b9844f06e60f4a227c44f07e5117e1138c95190a043434b835b057e) (ReplayFast.packedGroup 6 0x209a093c27700e209141258dbb208208944b783ef0a5e300410380ff08ca0b4c47a41258aba01fc7d484bd02de0892083c373000e00cc025824b01c604944fc82cf10c607740838864824b0dcc07180330096092c6dd8b79034a25bc86e8dbb16f206944c0824f07ea09144f185c70496288436f890b03aa0aa446e82dd149e0d743b587630f961f1c0e7823114aa031407a41218c36132208cc07f0072046425b411f99f224747b94109891e27e2071c005012e038c0844113a13e01fa084c35501360f0a067c0cf1c8600f4657839101fe00c42a881f30e6e1c0c719904d01d3125c52240cf819e39041c88e33007a32bc08f8e42819f00f46578e3300a2390c1c880e30492154406740e38d4e086c4ce84e70fe2300487740cf995e07a46eb403380661a1c04b8391000a033c06e855d01c61a5c7dd901f05c2372473b8277054a21a42a881f101d207f439b86630e0639fc1dd8ccd1cce00c417440e990d21a5c2a886470e621bd40748ccd077639fc1a18e6681d3154432387370e061a5c1c8815b0062413473340e39c7e033c06e855d0d0e407c17086311c7a0a9422180e310d1037605280dd1c89033e72180a5019e0a9407440cf819e0292074ce43014a3a043438869019e03a48018e9b0c1606b42678007018621ec74b8f5e81d315747408e7b088618c4071c2a301d2133c78780e3145903a602580c307d604ac1bd83ef04523a547a48bb6819f1a1c1704033812e001406780eb0066152c72183e71a1600dc0748e89056a373416d832d1306042473d40e98a962fbc39886f5006e311c1c8868d0d12196c4a581db0b0d033e0028097006615e406780650785033e067806f00e215d2067c0330a8a15e41c8855d07ce0ad41f080cf07860d9c2b2803d00e2048408480e91cde340c6e386050a0a1cbc39885230dea16d483140e98d0e044c0748ce48213012c084860b198a2afa090c27717e9044e2d0856506ce15140898d05207e2122089c68701d3159408940cf87c20ad41f38e331cc634046e2803704fe0b6c1e7832d09c2260c8018e64806700cc73581211c661a4c73640338d0e012c0678e8507760f9c1f08cd11ce603a40198e8881d301446858e430aaa0a6407440cf819e0484037803d121a1a4c743412187c20ad41f38687006639047388d091b96154401b827f05b60f3c19684e11306400c73c40cf8d0e01941e183e707c204840678e390d2600cc73a41218d0e33ec34980331a19033e03283c300960f841f380510d0e00cc09b80cf0d26153410781bf21f22002067c3b10aa2033c0df4113806e044a08fc54502a1044e57085f90c61040615282e081d70f8473940e9837e0b6c067c0f71d89025e04b800481970a6453140a591220df204bc58f140e03fc33984811e1e43e46008a11092626b2047c8670f09022e0bf8078810b184c17c406f99a22d24657405d85920bfa015c0152201003e0228160800b39740158e5b000a369c1138e2919fe43cc39787370e761c2c007822b046a01746c4856703fe0024026819700db010c146400f9cba00146d3822719fe43cc39a875f0e6e1c2c714802b0386303c1f69041060601b4347806f1a9a0f4414b86ad01560cdc004800d001e020c042835103ae02940f381b103a21dac387808b06b901be0028da71c52397403686931cbe1a1c11383ed20820c0c1f983870056070c4cc8e57130601bc6e1406d800a369c11383ed20820c0c1f98097011e05fc1e88d4d180a00146d3822707da410472e8cff21e60fcc181809701c21cd43af8e2900da2e6c19c40979cba00146d3822719fe288c29090f30e663b2c2de87370e161cbc3a783871c5200ac72d899f105202a40bf83d10012353406580971b8609fc13140cb800a369c11383d11a9a05fc1c38e290056070c02180cb1cbe266411d83991cad032e72e80051b4e089c67f90f30e6a1d7c714802b1cb60a6410483391bca0d4400c40979cba00146d3822719fe43cc39b87030056396c65e91150afa01fc13b82a30c46397a047c0e11cba00146d3822719fe43cc39a875f1c5201b45cd833a811703ac0e98fe280df0a8c170405d8056001402e8da680db00ac72d806d197a178c29d8e4e80db00146d38227070e00ac72d8bd90e621bd42f18cff049e39740e186ab0a3a01a65c6858280bb08ac11a842e805739740138e5f000a369c1138e2919fe1bf43998ecb0056178c768402b800a369c71480271cbe089c67f86fd0e663b2c39a87d31cba1a4c14c85550fe20fcc1f6838f064e025c4c28e56800b39740158cbd0a7a0014061809a805738a406780310aa201746f281f30e5e3abc3bc88ef0b46084c2e382170116003c00487350ebe1d3c39d86f3000a00ac67f8c0f051605cc0368dc3020e01bc034851f0402049c11987c70912393a034cde5051600c42a881f30e6a1d7c39785230196396c0138e5f00d2023a065c5651c9d023e349833d02fe3a32037c1071bca0a2c018855103e61cd43af82b31d32397c034869304e20ce42fc82e7117901b61458217011600340048213095a097412f82b70c0601bc11940699bca0a2c018855103e61cd43af87d31cbe1a4c19e817f0241017601880050b461544714805d04ee0a7c15281f71b86397c1a7872e80bb15441328005005633fc71480c3008e00c42d1876f05321cbc1a781351b85)))) (q (q (ReplayFast.packedGroup 6 0x19c08085e300d202ac06e80048157152c01d81f30e663b2c03381010a96178c1f180aa80d3152c01d81f30e621bd412785e301de01a206ec9e70e663b2c49888d5156902ae76b88d51b55019e113804d8202152c2f1800b17de1ccc3988ecb0dea3ba402680f90722025c2bc824d001603e42a5810117de1ccc765800521ee178c1f086ab061a16f45ac823f034e167436780dd20fa25ac4b8855d018e0b7412c404d81f20e4404b85e30a9604040058bef0e663b2c76b87370e1600dc0068d57199238e414b81850156019c02641018bc6041c006810119a1041e083800507ce44ac36c41079cd60dcc2bc83ad0a96178c5ae9062820314ec735402f8bc6003407c8107001600cc0808ccf1cd243cc39b870300a200ba083c00b1dce43ca080c00d0bc631fc6ae853b1aa503e605c810101f2178c00580ff020e41dc6af41078aae2fbc3998ecb0ea6186c2de4101804e0dcc006810081f30dcc00680f90172009c080c16b126103e61b980a71262155c1b9800b006e00342f180f903ee1ccc76589171da2421207cc61901f20a642bc8115001603dc6d0832b1c8503e64988373001a18642f19081210a433453e80ff0c361952006c24f171a003207bc1c9038e2342006c00d121a24c400240ef8abe3d9c427404da0963ad2006c435048e002c49885e3000a003474286ab21e616843998e711d960f8473f886b007900362a5803717b21ccc3988ecb0dea1a642c1851d0abe16ec7b38d8c8017013468680ef001a002c4f387310dea178c1368d00809b003468585e300160dcc1c38cfb14023cda006c00d0b2e342402683a680e7010c191404d801603fc2ab8373070e013467782ef03ee1cdc3a2849f092e2bba026c00b06e601340398249213a24c2039c04d18f203fc00583731a1a01cc1c8909d00ce165c4fe8397118e186c30e8a7c80e73434005882519f5013641c800d872224c4005ccff01d6336c0058d0d0aaa1edc39886f5001a055c63c890d1a1201cc680400d81d6336c0058d0d08c233fc006865b1a12243463c8255065d003668580eb19b6002c68687b70e6e1c6443b8461024603e4672800d0e6a1f4c397877d064a341467f84b30d22341c1f08d03032a185a005c02719fe15740758cdb00161a1c07b8ce501f20a140268449203e341207bc68719fe15747dd400b9a1634242a58cff01d6336c67d829703e2002c399804d1d96116c68383e10d52340a075ccff012e00cc025800719f60e4468580eb0aba3a9c672855104fe07c43998ecb0b7e2cdc28e85a119c6340c04f80271a12274c3318cef054a04040b681a9090903ae6868cfb01d633bc147865f0066342c2a686470c461ccc290880a81d700cc67f8d0b0a9a33ec14c81f10e6a1ccc3e98ecb064e3414310829f19ca17f468383e11d5a340a005c03b001603e40758ce501ee31e407781f51dde0ee207bccff1e3624343338d01072234241508ba90cc633ba026c03b01ee041c63c815919de09246858d091a022ab41d08ba90e5e122c379804c820f055c07bcbb30a9603be0138d08809b342467f80451a0215941d0838d009a0a32075c0f701f6417468240df86220a2c14b803881770ab413d89ea810f2e2c06f406b808a0b8a02bc24f00d6165c02b80a70009015e02b80bf00d6038404380bb06e6025c68480650482049439b870b16a20f8473840bb80ae02ec0708ef11cd502ee02b806b06e6025c07080bb1de2354a05dc057017e038405d8ef11a0102ee043854501c2267c44081850839021e03580bf06e6025c05d805700ca02fc0358086817702ec7424087812e068c127823f0cdd015e05f808700d6025c07080eb18fe31e402b899f030a32ba02bc087049e03ac1fa8c7900d6025c63f8245049600140708ccf069a009c2ad8bdf1526320c6698cc30abe2db402b88d3006a15541ac888120fe41f4558818515422852075c011010e0014035809701c203bc6858e851abe267c2a58187110203ac74040ef8022021c00280e101de0f840838d090e1239c2083c087000a01ac04b8045020e092c41c8cef05d63df41584107810e01ac04b80050a8a03bc1f080e11102267c6ab81851c7103be008808700d6025c07080bb01de041c68340ef80d6021c04b8011017603840778cdb020f08fc4cf40ef80d6021c04b80110176093c1fa806b012e223c5ec87370e160384098824b107233bc21390e4817703846848e7f111a3572043c087002202e61b980a7875a24c2043c087004e333c1278931084e0fd2043ccd3010e0a646574087814e0dcc6688c79048a2de466980e1124605dc40f8a7d0e6e3324043845108c61c2c6458ccb199a02ac82084af12b605fc77f8f0d1da9029e05c80bb19a2334c2ab803f195e01bc14c8f370e6a1f4c4928ccb014e11a455f8c7e814f00fc79b87370e8a0a9a035c0bf00e20e44070810700d6357c63f8551102601446a9406b81de01c40838241048a03840358cd118f243cc39b870b16a204c466483e1199901ae1c880e100d60e7c0f98813170a1cbc005804d00a224ec0aa874f1be639b410182c5053a0acc7bd8dc480d70e440708027024a1cdc381806b001201447348d011cd615140538e32824b07cc1eb88c0820f041c077c0ef0009041e03882451b762de41b980330452033c10581070aba3a9c09281a5054a18943d7812704d6) (q (ReplayFast.packedGroup 6 0x36ec0b18543002236ec5bc81a504ee0144014855d009f235c158402980ae00440148afb1ee6013a028c54300ae004412780e10ab6165c1c882f70bd60e0c222401584520044122824b1b762de40d2904100a2149c04c8635044a078c00e8207002a01a416c86c30802019a00ac011048a08a42938225002a36ec5bc81a5004e427a028c011048a08a48208025049636ec5bc81a5049e001c2c880d500d2014402f80f500cf015c12780ff07963bac24b890480a30acc1278591002236ec5bc81a500ae038484583f500ce01ac4b78043084e17a465b8d8700620142035c24f07ea015c160840d1e4a286a033c24f07ea019c02b406980ae093c3fb83f500cf3a444b78f2500bb0f2c506402580222de413585370a6209141258dbb004a08a4112801d040e238a012c229002209145bc826b0a6e36ec0d28225002a0094868860d213d013e02b801119d2325c6b9804f1bd500a60088acf1bda00440708ca520ca35fa008c01100d20eb403480711e2227b402e8065049e43941fa88fb14261b7c0ea835d0ece1c6c03389ff0276057408a802880cf01a403889ed00ba093c01484472116019a034c07101e6015c03581bb00d20de43618a8480d301a41f084be80d303cc035815f00e227b4022828d17a243b403b8f1101e2017402b824f11860fbc12b8f2509de138404d817d10fa0514155827b05be10cc0ef8039023a10245388a6f12260e944c6405d80ae01c402e8257097e3f7c35b90ed00ce138408d406780e211ea02ec0711e2201744f680671f9601c400887f712822212033c07101e62db435c85c1022101760388f1a80a31bfc59c404d8fa617f2021c04d007a010a026ce4b134e01742a8804d196a00c472083f500ce089c6d181f30e5e1df40288813082240b41f18e3a80cf39041c18cfc80bb106c716404d9c9632d40268cfd044e368c2d1821c80a3014471a404d8146392c67e8e41008600f465a89a70705010e0538e2c807f32e465b8c9118ea32b414382ba805f00bc015824f07e22fd41708348805f093c003812f16fe12ec0178043013a2cd4154805b007e001c7e58f39205e1c1c13a864f04422dd41c58392807f00ac23c402f87e20ac4017855d04b100be1588027077a04ba015c12f1f4600fc12686e9049e3ccc0158041051a016c17582b1004e1fdc28c85f680570934017802b007e093c7d18f3309762dfc4e483ed18020fcc2938537102218c43fb8b6905d60aac75c8b14807f00ac01f912b146a0f4a01fc6e9007e3bb41238f69049e2dfc1c8802f07da42cc113804d007100fe12784bb16fe00ac01786e90bee08f401f807500721ba42fb80b10b9e0e441268fa31392184402683e51646017421e82cb10a90136048803b052e013202ec44120ba0632026c5e302d2365c38e403f805600bc1138140805f0934374824f1f463004097837f0776145489583dd10b217dc0d983e7016207ec4978b7f09763ccc21d8229158200f413582590142221a015c515036e3aea014c597005201f41258481097e138430b880d16d225045124029875a02ea006c00d005e001c01f8081009a091c12685f30bea00a405a82af0a8e08a402e82f9062e16bc7c5838b005500a61268247009a0b7401f8081001a0724017890d0052093c2f188b713b227a440389f305e23e8c4fc82cf00de1b5472180c70b922b7a026c03f010200bc486800d045a072415888f2807f00bc01380050ea61174006c03f001a03e4002400d86e600cc017803f004e038c04b8a4501fe0e44005800d006e01342f1839f03e2195439b8cd11cd61c0c24b904c807f00fc002806712620e547354067807e001403383e50bc601a418587e90e72279a034c931072a398a033c03f000a00a449883951ccd00fe014802f000e0dcc486809700660f9c895839108be3a046668a5501fe399c2a8849d085500a601780070982019c014803f012e117c89580c3099d00fe017803f004e019c0148005005e130403486a7016a042201fc029000a019c260802f0492072403486a7016a27e2014c03f005e009c0148067008e030c08940298ea6130401782490d4e019c061804708c6112c2678e7d00523dfa040c027005d00fe040803f0bc6120c6af869708ae1c7a040c02f022a29ec14b81c9037209246eb4067801600dc02684c1005e009c03485e300ce19547444067809a1304017802700d20204033870b0e6e07ba040c00b0bc6062c3d88e4280cf013411482470016408c056808100ce0c0c026802f004e178c1cf81f70e6a19543af833d1c85019e2f18535044a39cc2cd83d8809b08a4017802701ee123a017c04d005e08a4720806704ee0a5c13f8d5d18b2372a033c04d005e3a146d685a30bc640d2017c04d1d0a089c0338391005d019e123804d1d0a154411380f9001600dc0f987331d96019c738904106061cd43af80051c82025c6ae8297030a0cf434b83e11cfd01a605280fc80cf013474285e31dad0136123804d00ce04042f18069017202ac68f88ef18fd02ae05c80c30af2093403381010bc602ac08085790bc6001404b8033160e041c06740b9818609340778579017204042bc85e3000a00cc583803d020f260433d865481df030c0348579049a019c08085e31a3e120c2d188d5206a1fa413b8739059e279c583800481bb06640c9816481570dcc06e40698af2) (ReplayFast.packedGroup 6 0x1ff406b85e50cc901b649a809b006d018e1248088802f005c05040018742000202fc92b02050106226826080470a5424d401b8b1a3f2c011801b0082407c02f8f0f1f461fdc06c803880bf008c00d858d0082407c158805e808303042c6809508e611c40a381430702018c53f401b8b1a162c0158077121a00bc2fa85f3013a0ffc00d808108e2010435e83f31716039c27a401b8bea16342f9809d07fe0084486802b00fa162c036801b033a0f4a036c58d076a10fa011c58d0b16008c036802f0c49008e060804b00460254040847100c7088c1ed807e804703040258abf0122008c32580848043174c010806300f605c41e1407b80c601ec2e98021018200bc41591290ba6132c76a407b80c61bac43c406380c6093417f8ebb09b60704319807a80c7029c895858d0ba611e458e843106c2018a053c0a707c2299a053c5d30b1a030453385f5005601f423c8b1d013a204203dc58d00c701ec1ff4007800e018a052c00707f9028600383b6813f001c1e6407b800e01ea04ec00704a5004600886088137004420a4099802208da04ac007068d0246003827c811700442054087802218aa040c0070e0d01fe00388ce80fb00445bf40758022226a038c011095501be003895080d300441284067800e12c2030c011117d00564538011817e004412580150601017e33383848023092c05f80110451015e14e8dee802301a4175801100de01fc08b80388023018403482eb00be093c02b80110232019c219405785c2017c02b824f1d260bb2008c01103ba06840598281010d01be0088fa080c3018403482ea80c30184034805f08f20fc4127843300be0464076806680d302fc00a406780ae10344a186af12990186240805f817e078c288805f0022078c1228b7900c20f0c02f8011048a078c5bc80610496005417581c509de07aa02fc05f00ce092c00887f7017e36ec034406b91be248409e40699e4a03fc25f8fdf21f21e1424b84e10d6e23e4485890311be108c23a4067a116268a02fc18300ae004412780e107ea175c1258067000e23fc50b85330ec61f1c05f80f500be03142048b9702162894105837f070212fc2778977180229141ab84e1140628f409d81aa80cf078c008824f017e217c2cb82110f0a3c346dd80d1079a272202fc0111e1a28ba026c26712d20d9458b403f802201f201bc0371952245c4984037996e01a40138cb900d631d46578551006e01a401f84830f6e0a7439b8b7700ce107a01fc06b00d232bc02f8c95012a186463a8c91007e0a1c1f089231966013439a406b996e01a46578027197215441f383e3196632b434886a90fce1fa43df87390c321edc05a84830c421164658850b094e1eca034ccaf00d2089c65b8c75008626540824069996e321c65785a300863ddc655406798ea061c450846700d1017e657805f00ce012c16e806b004e044a035ccaf1966142c2ad8007201a0c7c1ba80bd16261064348819b08f232e4801865c80bf012c02f4067809601ac659805f80ce0f9c1f0805f18ea022c656406b88b201a60138cb880cf0f9c1f08c75057632b202fc27704f204d4648405d8182009c4ce836e8053001c4f04025805209340124029804e00a2012c029072e2674051802509820fc429c805080532c1c01480410dc63984012824f09da003421c84cb11ca089c1268ad9049e15d41d480190a32043c06f402987820094276802880a325cc07f8a1315ce282a014c00d0dc6093c730840a804b1a9c0138b3a803b0f8464d4015802236ec5bc81a504ee09140128015045200a4028805d0a4a149c02f8205040e0b1400e8225063a1afc20180da80bb0044127800713ea2384114824f0496015c2c9805d02820fb45c583f30486027c4fd405d875a015c008804316662a940fc811e80a30054122802904520094125805105fe0044166824f058a3d0402e8c69131d01760088b79104e18c482090f104b60fba028c029002a0044122824b1b762de40d285250aba081c312898e8053005401480510022092c6dd8b79034a015c12782ff0506019c1fa80ff00ba015c00880e1008617a42bd8427196e30fc6c34067848a08a4820824f0b22156c54f405184520044122824b1b762de402881e3049e0bfc1088283013101460088dbb16f2069407082ff05060144792896f008632dc7788e3680a3093c1fa80570bd2010c792896e805300541148025002209141258dbb000e1494297802900a2078c216809880a308a40088245049636ec02b824f07ea014487083c921c501462978525000e03542169040805314bc00a8229002209146dd80290132078c2b68b6d00cd00a60088dbb0a5e14941258007085900560128029004e0054292852f000e00446dd85710cd224542b68b6d01a60aa4158824b049e08a453a821f062a232402589c908fe2a7c1ef84e70ddd00a600a852f002209141258dbb0452014403481e30132220c0088dbb16f20694292852f000e19a40148f0d02820e04563909e80530044786824f07ea015c0148e911e4a2844204897514720ccc50a406987921202028c229002a14bc2928011048a36ec5bc8057049e03842b9805103c60f0c43040518132294429f4029849e0fd402b80111e9a102420989bb1e1a281200ac025002209146dd8b79034a001c00a8fb1096200a410282070c4a0dc2014c24b0022))) (q (ReplayFast.packedGroup 6 0xbaa000c0050001002600186d90a1200341c885e3005a039421087a30e0a1c3405480092229001e00c800307860016126800505fe3f2c3c24005800a000c003800f004e02ba003c02b0181001600180051802006c3c24005800624342c6800f0dc600a423c86a300ba001a001c4951109000600085e319d614ec6794001800600fc0018005005600841c8824d001a005c001806512620002002c1ed0007093400883bf000a000c12480b5060100460088023112d0046123824d000a004426d800d011600140088003059a0be411385f50ae211dc79082c51ec6007c0098249004a44ac2e08eed22020ca40d983190039004612680108047440c00240118902000c0028249004a1ba489585c11dda0f9c0d981b522220bfc180828300220abc6468897003b1c94036401185920be42708614800b09340018023044e00741628005092a43dc1e280a306360042011c003049a0c0400e8005092a43dc58283c501461bc4008c247004644ac00884c100a1008e00283c50901001606183e700463dfc0d98005049a089c00180250bc60c0413b896f006e010c29d80311c6e14b46cf40238046174c1fd4023801a0f0c045401d819a000a002d0f70271000e00e8049000a000c1268b05018602dc01186e90bee1fdc1758b73068a013a011c01d07c602dc0028b05001a0124001824d0046439404584050bbe03fc24c8a048047008400b401d800a000c126801d0782439200ec3ad000b03040138003049a02d41754003804a03040248005000617d401383e7220202d4287801b1d621a52001c005048e000c58280c30c4a0072001c0c1044e000c0e283e30bc608340b44005818200141268227004a0f9c0e280c307c60b5c508837f04b2266c2468218800b012401283e7220244ac002401d808e080c05b808c802f021c50d840f15ad003e2408005803611e2000c0030002002c00e8027000a37bc2408479072211ac6f18fcb1e0635cc28387870e721edc01c801701ba42ca002c027000a178c017800e800b00141f980730072170c02b82b100e9003e6748ded004e37bc00789230e663b2c7688dd0803b002c00080030056009c6f7801d044e37b46ca8dd10e7a168c3f1806904561d0200ec027005633a46f68f0f21f201a411586490282365410a800f84ee19f402b82390071002e0018001007e37ac6f68391000a041467482271b2a168c7bb8de28003000c00e800101fe002c1f183e70066008c01a8f0f0a22143c00781b70d72026201ac3e707c600d448d80c30075008e48680231bfd00ee1f380a50d6e1af43528958806b12e403840239c3213dc6fa400b801600fc007817100ee016c02c803300463c3c034864901260f7c1f08c01013e06b40bd804c804711e47a4807080172434011800b02e2230c03883ef02e2016402d855d0b0a300412c4023921a15441d1802311660fdc15d9069006900ce486800b960a00ac022807700de11e2000c90d1c1615140208dfd0b42002c04b8033072237cc2b2803b0002274c235846d091e3a6c703403b9c1615144d5855d0bde3a3c17d400b9bfa16841b4890d1c1615145f280390076002c5ec872f007a196c32c86611356014c70384491e360e446f98565086e148c2f2804a80a7206434385aa80971e94379803b0b4203ec236860100a610a41c685ab026612a402a807b030206c201ec90d1c1600e401d8bd90e621bd42a2805e801701e4005803907ce3824086803c80832434705854507c23824020803920f2018c434804a80c71cc437a890d1c16017e1a18df2809700e402582970079012e01d890d1c1607d439b803d0f7e1c6422d8189052e17fc4ed8fff093a381c6da816702e90106022890d0082383c1f08e09078e2f947058a070066375c1c88df307c61a742b280eb1d1e16044e98f5b03161cbc32c86610b3a167c26986f30266002404183f90661010670585450cb60f84704869108b2032c6eb4035921a388419f8dfa803b007470183e1011e1b6200ec0031c1a37e44868e1f07660f1c0078d7f02d200741139088803b152c5b78bfc800732740258ca700fa325c65280351936168400e8ca1006e1a5c08682990fc600e40208bad0fbe327c001877d0c4206541a9404b994a00d464d801d194200dc025810d0071012e00e803507de32940318ca30a8a326c65080370d2e089c642835b08a60afa01ac037003a328403e8c97194a00d401c804b07c631cc03f8ca30a8a17a443587e90e72017c653869d0a0a323a02fcca5003a32842f4886b00be1fa203fc01d194231cc0c58ca50d2e018c65384590a16137c3e0805f8e721bf201ac07d192e00d4651806307c600dc653829b194a00743538ca1022a069c15888a2806b00dc00e8ca100fa325c65285e907c631cc43587e90e72194200ec07d192e329402f83e700c631cc65185450bd201fc01c8035006e06140a4801c80ff00dc03e8c9700be0f8464d82b5191e0f9c6398ca504fe0aea02fc07d192e0f9c03f807d192e012c04082771d62017a040cc7300fa325c65282bb003901fe01c8ca700fa325c03f801d18e63294203803680ff01f41f38c9680fb32941b98c9700fa178c03f8027194e00dc1bb882480ff328c2f48c9c80fb325c01b807d0b7a3b443438ca700c62b3c5788f7280fb325c3f38745075e21ca03dc6cf0cd6133434d880f1012) (q (ReplayFast.packedGroup 3 0x1da43f780010dbe10442e280090192000c33f400d81fe002c00680e880071d943f58763068219ac001830e801b300436c400b8db200340008c0112161b4400a800703ae00442f8800f11be004c481800b11fd004e000801509c23ef406488fc801f001c00a80011802242c36880110be21d943f584e501fe003c47f4011800e3004485833300d5003e0908902801b3c3c36c400b8ff61dac3b08723066613543358335031e11540d740098b8a3a82003c0ff142e125c47c4005892e0182001c65701ad00061fa824d0006001436c86e910b217dc2e885cf000e00ac1e0837306fe019c006800b00120002006c7f704d2) (ReplayFast.packedGroup 1 0x6d30d823c3c000800b000a03fa000c6d921f203fc0058001092e25da000c0ff0016001c000893d0db207540068497000628bc09687848007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23107 : (runProg 6 (evenMask 217) (s23107,get4 s23107 0) p23107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5239 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z6526 u94 94) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2929 49),Z7664,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z194,Z4542,Z194,Z194⟩,⟨Z1294,Z5609,Z1294,Z1294⟩,⟨(R u44 Z2247 44),Z6747,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3165 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5837 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7002 u99 99) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3352⟩,⟨⟨Z683,(R (R Z5072 u20 20) u84 84),Z683,Z683⟩,⟨(R u102 Z1751 102),(R Z6135 u99 99),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2669 u20 20),(R Z7343 u94 94),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3907 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1058 86),(R (R Z5267 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2056 u38 38),(R Z6563 u118 118),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2984,Z7686,Z2984,Z2984⟩⟩,⟨⟨Z244,(R Z4722 u124 124),Z244,Z244⟩,⟨Z1318,Z5709,Z1318,Z1318⟩,⟨(R u44 Z2263 44),Z6825,(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3215⟩,⟨⟨Z482,(R Z4978 u76 76),Z482,Z482⟩,⟨Z1499,(R Z5858 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z7081,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3455⟩,⟨⟨(R Z718 u94 94),Z5133,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u44 Z1826 44),(R Z6250 u94 94),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2706 49),(R (R Z7437 u94 94) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4122 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1181,Z1181⟩,⟨Z2135,(R Z6631 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3024 63),(R (R Z7715 u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4780 u20 20) u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1357,Z5751,Z1357,Z1357⟩,⟨Z2348,Z6847,Z2348,Z2348⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5019 u76 76) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6003 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7120 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),Z5167,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6323 u104 104),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7587 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4230 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u17 17),(R Z5519 u124 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u44 Z2152 44),Z6698,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3088 44),Z7758,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z353,(R Z4907 u76 76),Z353,Z353⟩,⟨Z1397,(R Z5818 u106 106),Z1397,Z1397⟩,⟨(R u102 Z2376 102),Z6934,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z621 15),(R Z5046 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),Z6078,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2595 49),(R Z7157 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3613⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5220 u20 20) u84 84) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1955 102),Z6454,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,(R Z7642 u94 94),Z2855,Z2855⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R (R Z5247 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2036,(R Z6535 u99 99),Z2036,Z2036⟩,⟨(R u113 Z2943 113),(R Z7669 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4584 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,Z5629,Z1298,Z1298⟩,⟨(R u44 Z2251 44),Z6783,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3184,(R (R Z7832 u104 104) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1456,(R (R Z5841 u106 106) u124 124),Z1456,Z1456⟩,⟨Z2454,(R Z7019 u104 104),Z2454,Z2454⟩,Z3375⟩,⟨⟨Z690,Z5104,Z690,Z690⟩,⟨Z1787,Z6146,Z1787,Z1787⟩,⟨(R Z2673 u20 20),(R Z7355 u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z5274 u20 20) u84 84),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2105,(R (R Z6575 u99 99) u104 104),Z2105,Z2105⟩,⟨Z2990,(R (R Z7690 u94 94) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4740 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5726,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2313,(R Z6829 u94 94),Z2313,Z2313⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨Z491,(R (R Z5000 u76 76) u124 124),Z491,Z491⟩,⟨Z1506,(R Z5869 u124 124),Z1506,Z1506⟩,⟨(R u113 Z2527 113),(R Z7107 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨(R Z723 u94 94),Z5138,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1830,(R Z6266 u104 104),Z1830,Z1830⟩,⟨(R u113 Z2738 113),Z7450,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1217 88),(R (R (R Z5301 u20 20) u84 84) u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u44 Z2140 44),(R (R Z6647 u104 104) u118 118),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3037 63),(R Z7722 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4819 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z5766 u124 124),Z1371,Z1371⟩,⟨Z2354,(R Z6856 u104 104),Z2354,Z2354⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R Z5032 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6027,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z7126 u94 94) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3540⟩,⟨⟨Z758,(R Z5175 u106 106),Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z6342 u118 118),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2821 63),(R Z7614 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3761⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4246 u20 20) u84 84) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1265,(R Z5535 u106 106),Z1265,Z1265⟩,⟨Z2156,Z6706,Z2156,Z2156⟩,⟨(R u63 Z3126 63),(R (R Z7779 u99 99) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4917 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1404,(R Z5822 u106 106),Z1404,Z1404⟩,⟨(R u102 Z2383 102),Z6972,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3298 127)⟩,⟨⟨Z643,(R (R Z5056 u76 76) u124 124),Z643,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6091,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),Z7171,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5224 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6467 u104 104),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2871,Z7648,Z2871,Z2871⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3879,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5257 u20 20) u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2040,(R Z6542 u104 104),Z2040,Z2040⟩,⟨(R u113 Z2953 113),Z7674,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4654 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1302 18),(R Z5656 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2255 44),(R Z6807 u94 94),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3194⟩,⟨⟨(R u65 Z450 65),(R Z4969 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,(R (R Z5848 u106 106) u124 124),Z1470,Z1470⟩,⟨(R (R Z2502 u104 104) u108 108),Z7035,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3394⟩,⟨⟨Z695,Z5111,Z695,Z695⟩,⟨Z1818,(R Z6162 u118 118),Z1818,Z1818⟩,⟨(R (R Z2695 u84 84) u124 124),Z7422,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4078 u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1153 u24 24),(R (R Z5286 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R (R Z6595 u99 99) u118 118),Z2121,Z2121⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7696 u94 94),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4751 u20 20) u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5731,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2327,(R Z6833 u94 94),Z2327,Z2327⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5008 u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1513,Z5883,Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R Z7111 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R u15 Z741 15),Z5147,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1834,(R Z6286 u118 118),Z1834,Z1834⟩,⟨(R u113 Z2745 113),Z7568,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4194 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5307 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2144,Z6662,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7738 u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4877,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,(R (R Z5772 u106 106) u124 124),Z1382,Z1382⟩,⟨Z2361,(R (R Z6867 u104 104) u118 118),Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨(R u44 Z574 44),(R (R Z5036 u76 76) u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1606,Z6050,Z1606,Z1606⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7136,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3557⟩,⟨⟨(R u15 Z762 15),Z5187,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1899 102),(R Z6422 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2837 127),(R Z7633 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3769⟩⟩,⟨⟨⟨Z174,Z4454,Z174,Z174⟩,⟨Z1285,Z5565,Z1285,Z1285⟩,⟨(R (R Z2236 u99 99) u108 108),Z6713,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 Z3140 63),(R Z7800 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1413,Z5827,Z1413,Z1413⟩,⟨Z2390,Z6978,Z2390,Z2390⟩,Z3317⟩,⟨⟨(R u79 Z648 79),(R (R Z5062 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6099,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),(R Z7332 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R Z5229 u20 20) u84 84),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6494 u94 94),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2884 u24 24),(R Z7652 u99 99),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1051 86),(R (R Z5262 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,Z6554,Z2050,Z2050⟩,⟨Z2965,Z7682,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4678,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u18 Z1306 18),(R Z5692 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 Z2259 44),(R Z6820 u99 99),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3199⟩,⟨⟨Z472,(R Z4974 u76 76),Z472,Z472⟩,⟨(R Z1494 u94 94),Z5853,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2510 49),Z7069,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨Z708,Z5116,Z708,Z708⟩,⟨Z1822,Z6167,Z1822,Z1822⟩,⟨(R (R Z2699 u84 84) u124 124),Z7431,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R (R Z5291 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z6623 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3016 u106 106),(R (R Z7705 u94 94) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4773 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1349,(R Z5737 u106 106),Z1349,Z1349⟩,⟨Z2343,(R Z6838 u94 94),Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨Z512,(R (R Z5014 u76 76) u106 106),Z512,Z512⟩,⟨(R Z1522 u22 22),Z5958,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2535 113),(R Z7116 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨(R u79 Z745 79),Z5153,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u44 Z1838 44),Z6310,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2775 u22 22),(R Z7576 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4210 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1242,Z1242⟩,⟨(R u44 Z2148 44),Z6670,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3079 44),(R Z7750 u104 104),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4887 u106 106) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z5784 u124 124),Z1392,Z1392⟩,⟨(R Z2370 u38 38),Z6891,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u44 Z581 44),(R (R Z5041 u76 76) u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1629,Z6063,Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z7151,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3589⟩,⟨⟨(R u15 Z767 15),(R (R Z5208 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1906 102),(R Z6442 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z7637 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3795⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4506 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u18 Z1290 18),Z5573,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2243 44),(R Z6724 u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3154 127),(R Z7820 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5831,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6982 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3324⟩,⟨⟨(R u79 Z659 79),(R (R Z5068 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1735 u38 38),Z6122,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2647,(R Z7336 u104 104),Z2647,Z2647⟩,Z3639⟩,⟨⟨Z917,(R (R Z5234 u20 20) u84 84),Z917,Z917⟩,⟨Z2001,(R Z6510 u94 94),Z2001,Z2001⟩,⟨Z2912,(R (R Z7658 u99 99) u118 118),Z2912,Z2912⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5240 u20 20) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2028 u99 99) u104 104),(R (R Z6527 u94 94) u118 118),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u49 Z2930 49),(R Z7665 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1295,Z5613,Z1295,Z1295⟩,⟨(R u44 Z2248 44),(R Z6772 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3166 127),(R Z7829 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z5838 u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7009 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨Z685,Z5091,Z685,Z685⟩,⟨(R u102 Z1757 102),Z6138,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2670 u20 20),(R Z7345 u94 94),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3978,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1059 86),(R (R Z5269 u20 20) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,Z6566,Z2083,Z2083⟩,⟨Z2987,(R Z7687 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z247,Z4726,Z247,Z247⟩,⟨Z1324,Z5713,Z1324,Z1324⟩,⟨(R u44 Z2264 44),Z6826,(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨Z483,(R Z4980 u76 76),Z483,Z483⟩,⟨Z1501,Z5859,Z1501,Z1501⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7095,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3456⟩,⟨⟨Z719,Z5135,Z719,Z719⟩,⟨(R u44 Z1827 44),Z6254,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2707 49),(R Z7441 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u44 Z2137 44),(R Z6639 u104 104),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3025 63),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4781 u20 20) u84 84),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1364,Z5762,Z1364,Z1364⟩,⟨Z2349,(R (R Z6849 u99 99) u104 104),Z2349,Z2349⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5029 u76 76) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6007,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,(R (R Z7121 u94 94) u104 104),Z2541,Z2541⟩,Z3521⟩,⟨⟨(R u79 Z752 79),Z5168,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6326,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2806,(R Z7590 u104 104),Z2806,Z2806⟩,Z3756⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4234 u20 20) u84 84),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1260 u17 17),Z5520,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2153,Z6699,Z2153,Z2153⟩,⟨(R u44 Z3091 44),(R (R Z7769 u99 99) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z360,(R Z4909 u76 76),Z360,Z360⟩,⟨Z1398,(R Z5819 u106 106),Z1398,Z1398⟩,⟨Z2377,(R Z6939 u104 104),Z2377,Z2377⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z622 15),(R Z5051 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u94 94),Z6079,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2596 49),Z7160,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3614⟩,⟨⟨(R u79 Z793 79),(R (R Z5221 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1957 102),(R Z6458 u99 99),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2859,(R Z7643 u99 99),Z2859,Z2859⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5248 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2037,Z6538,Z2037,Z2037⟩,⟨(R u113 Z2946 113),(R Z7670 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4634,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z1299 18),Z5647,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u44 Z2252 44),(R Z6786 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3186,Z7841,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,(R Z5842 u106 106),Z1464,Z1464⟩,⟨(R u44 Z2465 44),(R (R Z7020 u104 104) u118 118),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3378⟩,⟨⟨Z691,Z5105,Z691,Z691⟩,⟨Z1788,Z6154,Z1788,Z1788⟩,⟨Z2679,(R (R Z7363 u99 99) u104 104),Z2679,Z2679⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4018,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1129,Z1129⟩,⟨Z2107,(R Z6579 u99 99),Z2107,Z2107⟩,⟨Z2991,(R Z7691 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4744 u76 76) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1337 u94 94),Z5727,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2318,(R (R Z6830 u94 94) u99 99),Z2318,Z2318⟩,(R u63 Z3235 63)⟩,⟨⟨Z502,(R Z5001 u76 76),Z502,Z502⟩,⟨Z1507,Z5870,Z1507,Z1507⟩,⟨(R u113 Z2528 113),Z7108,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3464⟩,⟨⟨(R u15 Z728 15),Z5140,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1831,(R Z6267 u104 104),Z1831,Z1831⟩,⟨(R u113 Z2739 113),(R Z7461 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4174,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5303 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2141,(R Z6650 u104 104),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4838,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1375,Z5767,Z1375,Z1375⟩,⟨Z2355,(R Z6863 u104 104),Z2355,Z2355⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z562 u76 76),(R Z5033 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6030,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7127 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3542⟩,⟨⟨(R u15 Z759 15),(R (R Z5176 u106 106) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z6346,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2824 63),(R Z7615 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4250 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1268,(R Z5540 u124 124),Z1268,Z1268⟩,⟨Z2189,Z6707,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R (R Z7780 u99 99) u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4918 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1406,Z5824,Z1406,Z1406⟩,⟨Z2384,(R Z6973 u99 99),Z2384,Z2384⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5058 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6094 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7172 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5225 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6470,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2873,Z7649,Z2873,Z2873⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5258 u20 20) u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2047,(R Z6543 u104 104),Z2047,Z2047⟩,⟨(R u113 Z2955 113),Z7675,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4658 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1303 18),Z5660,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2256 44),Z6817,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3195⟩,⟨⟨(R u65 Z452 65),(R Z4971 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,(R Z5849 u106 106),Z1471,Z1471⟩,⟨(R Z2504 u104 104),Z7056,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3395⟩,⟨⟨Z702,Z5112,Z702,Z702⟩,⟨Z1819,(R Z6163 u118 118),Z1819,Z1819⟩,⟨(R Z2696 u84 84),(R Z7423 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4084 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),(R (R Z5288 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R Z6599 u99 99),Z2122,Z2122⟩,⟨(R Z3013 u124 124),(R (R (R Z7698 u94 94) u99 99) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u86 Z281 86),Z4756,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1341,(R Z5732 u106 106),Z1341,Z1341⟩,⟨Z2329,(R Z6835 u94 94),Z2329,Z2329⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5010 u76 76) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1516,Z5915,Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z7112,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨(R u79 Z742 79),Z5149,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 Z1835 44),Z6290,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2750 u118 118),(R Z7569 u99 99),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4198 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1235,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1235,Z1235⟩,⟨Z2145,Z6663,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7740 u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4883 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z5775,Z1388,Z1388⟩,⟨Z2364,(R Z6868 u104 104),Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨Z577,(R (R Z5038 u76 76) u106 106),Z577,Z577⟩,⟨Z1619,Z6054,Z1619,Z1619⟩,⟨(R u49 Z2549 49),(R (R Z7138 u99 99) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3559⟩,⟨⟨(R u15 Z763 15),(R Z5188 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1900 102),(R Z6423 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2840 127),(R (R Z7634 u94 94) u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩,⟨⟨⟨Z180,Z4470,Z180,Z180⟩,⟨Z1286,(R Z5568 u106 106),Z1286,Z1286⟩,⟨(R (R Z2237 u99 99) u108 108),Z6719,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z7801 u104 104) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1418 u20 20),Z5828,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u102 Z2394 102),Z6979,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3318⟩,⟨⟨(R u79 Z656 79),(R (R Z5063 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,Z6106,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z7333,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5231 u20 20) u84 84),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6495 u94 94),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u88 Z2892 88),(R (R Z7653 u99 99) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1052 86),(R (R Z5264 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2051 u38 38),Z6555,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2977,(R Z7683 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z237 65),(R Z4688 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨(R u44 Z2260 44),Z6821,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3200⟩,⟨⟨Z475,(R Z4975 u76 76),Z475,Z475⟩,⟨(R Z1495 u94 94),(R Z5855 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2511 49),Z7070,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3434⟩,⟨⟨Z710,Z5127,Z710,Z710⟩,⟨(R u44 Z1823 44),Z6234,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2700,(R Z7432 u118 118),Z2700,Z2700⟩,Z3690⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4108 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1161 88),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z6626,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7709 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4774 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1350,(R Z5741 u124 124),Z1350,Z1350⟩,⟨Z2344,(R Z6839 u99 99),Z2344,Z2344⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),(R Z5015 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1524 u22 22),Z5990,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2536 113),Z7117,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),Z5154,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,Z6311,Z1860,Z1860⟩,⟨(R (R Z2776 u22 22) u38 38),Z7577,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4214 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1248,(R Z5452 u124 124),Z1248,Z1248⟩,⟨(R u44 Z2149 44),Z6671,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3085 44),(R Z7751 u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4888 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,Z5785,Z1393,Z1393⟩,⟨Z2371,(R Z6894 u104 104),Z2371,Z2371⟩,(R u63 Z3271 63)⟩,⟨⟨(R u44 Z585 44),(R Z5042 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1630 u24 24),(R Z6067 u99 99),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R Z7154 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3591⟩,⟨⟨(R u15 Z768 15),(R (R Z5211 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1907 102),(R Z6443 u118 118),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2849 127),(R Z7639 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4510,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1291,Z5587,Z1291,Z1291⟩,⟨(R u44 Z2244 44),Z6736,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 Z3162 127),(R (R Z7821 u104 104) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5833 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6985 u94 94) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z660 79),(R (R Z5069 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1736,(R Z6126 u94 94),Z1736,Z1736⟩,⟨Z2658,Z7337,Z2658,Z2658⟩,Z3641⟩,⟨⟨Z934,(R (R Z5235 u20 20) u84 84),Z934,Z934⟩,⟨Z2019,(R Z6518 u94 94),Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R Z7659 u99 99),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R (R Z5243 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2029 u99 99),(R Z6530 u94 94),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u49 Z2932 49),Z7666,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4574,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u18 Z1296 18),Z5614,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2249 44),Z6781,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3175,(R (R Z7830 u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R Z5839 u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7016 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨Z688,Z5102,Z688,Z688⟩,⟨(R Z1762 u106 106),(R Z6142 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2671 u20 20),(R (R Z7346 u94 94) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3982 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1075,Z1075⟩,⟨Z2089,Z6567,Z2089,Z2089⟩,⟨Z2988,(R (R Z7688 u94 94) u99 99),Z2988,Z2988⟩⟩,⟨⟨Z249,(R Z4733 u76 76),Z249,Z249⟩,⟨Z1330,Z5714,Z1330,Z1330⟩,⟨Z2295,(R Z6827 u118 118),Z2295,Z2295⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨Z484,(R (R Z4989 u76 76) u124 124),Z484,Z484⟩,⟨Z1503,(R Z5862 u124 124),Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z7096 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩,⟨⟨(R Z721 u94 94),(R Z5136 u124 124),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1828,(R Z6258 u99 99),Z1828,Z1828⟩,⟨(R u49 Z2718 49),(R (R Z7442 u94 94) u118 118),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u44 Z2138 44),(R Z6643 u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3031 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R (R (R Z4782 u20 20) u84 84) u124 124),Z300,Z300⟩,⟨Z1369,Z5764,Z1369,Z1369⟩,⟨Z2351,(R Z6853 u99 99),Z2351,Z2351⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R Z5030 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6018,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7124 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3524⟩,⟨⟨(R u79 Z754 79),Z5169,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6334,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z7598 u99 99) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R (R Z4238 u20 20) u84 84),Z141,Z141⟩,⟨Z1262,(R Z5525 u106 106),Z1262,Z1262⟩,⟨Z2154,(R Z6702 u118 118),Z2154,Z2154⟩,⟨Z3093,(R (R Z7776 u99 99) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z366,(R Z4910 u76 76),Z366,Z366⟩,⟨Z1400,(R Z5820 u106 106),Z1400,Z1400⟩,⟨Z2378,(R Z6964 u104 104),Z2378,Z2378⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5052 u76 76) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6087,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z7162,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u79 Z794 79),(R (R Z5222 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1959 102),(R Z6465 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2860,(R Z7645 u104 104),Z2860,Z2860⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1037,(R (R Z5254 u20 20) u84 84),Z1037,Z1037⟩,⟨Z2038,Z6539,Z2038,Z2038⟩,⟨(R u113 Z2947 113),(R (R Z7671 u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4650 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1300,Z5653,Z1300,Z1300⟩,⟨(R u44 Z2253 44),Z6790,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3190⟩,⟨⟨(R u65 Z447 65),(R Z4966 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,(R Z5843 u106 106),Z1465,Z1465⟩,⟨Z2478,(R Z7021 u104 104),Z2478,Z2478⟩,Z3380⟩,⟨⟨Z692,Z5107,Z692,Z692⟩,⟨Z1789,Z6158,Z1789,Z1789⟩,⟨Z2685,(R (R Z7381 u104 104) u118 118),Z2685,Z2685⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4038,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R (R Z5276 u20 20) u84 84),Z1141,Z1141⟩,⟨Z2108,(R Z6587 u99 99),Z2108,Z2108⟩,⟨Z2998,(R Z7694 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4745 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1338 u82 82),Z5728,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2321,(R Z6831 u94 94),Z2321,Z2321⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z506 u76 76),(R (R Z5005 u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1510,(R Z5871 u124 124),Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R Z7109 u99 99),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R u15 Z730 15),(R Z5141 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1832 44),Z6278,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2743 113),(R Z7471 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3704⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5305 u20 20) u84 84) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2142,(R Z6651 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z7731 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4844,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1376,(R Z5768 u106 106),Z1376,Z1376⟩,⟨Z2358,(R Z6865 u104 104),Z2358,Z2358⟩,Z3264⟩,⟨⟨Z567,(R (R Z5034 u76 76) u124 124),Z567,Z567⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6038,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z7130 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3543⟩,⟨⟨(R u15 Z760 15),(R Z5177 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z6406 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z7616 u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4394 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1282,(R Z5544 u106 106),Z1282,Z1282⟩,⟨(R u44 Z2191 44),(R Z6710 u118 118),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),(R (R Z7781 u99 99) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4919 u76 76) u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1407,Z5825,Z1407,Z1407⟩,⟨(R u102 Z2388 102),Z6974,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5059 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6095 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z7295,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5227 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6482,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2881 u24 24),(R Z7650 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5260 u20 20) u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2048,Z6546,Z2048,Z2048⟩,⟨(R u113 Z2956 113),(R Z7676 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4666 u106 106) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5671,Z1304,Z1304⟩,⟨(R u44 Z2257 44),(R Z6818 u94 94),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3196⟩,⟨⟨Z459,(R (R Z4972 u76 76) u106 106),Z459,Z459⟩,⟨Z1490,(R (R Z5850 u106 106) u124 124),Z1490,Z1490⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7057 u94 94),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3397⟩,⟨⟨Z704,Z5114,Z704,Z704⟩,⟨(R u44 Z1820 44),Z6165,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2697 u84 84) u124 124),Z7424,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4096 u76 76) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1156 88),(R (R Z5289 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2125,(R Z6603 u104 104),Z2125,Z2125⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7702 u94 94) u99 99),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4757,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1343,(R Z5734 u106 106),Z1343,Z1343⟩,⟨Z2330,(R Z6836 u94 94),Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z510 u106 106),(R Z5011 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1519,Z5939,Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z7114,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R u79 Z743 79),(R Z5150 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u44 Z1836 44),Z6298,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2755,(R Z7571 u104 104),Z2755,Z2755⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4202 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1236,(R (R Z5309 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2146,(R Z6666 u118 118),Z2146,Z2146⟩,⟨(R Z3068 u124 124),(R Z7741 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4885 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1389,(R Z5777 u124 124),Z1389,Z1389⟩,⟨Z2367,Z6889,Z2367,Z2367⟩,(R u63 Z3268 63)⟩,⟨⟨Z579,(R (R Z5039 u76 76) u106 106),Z579,Z579⟩,⟨(R Z1627 u24 24),(R Z6058 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7144 u99 99),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3575⟩,⟨⟨(R u15 Z764 15),Z5191,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1901 102),Z6426,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2841 127),(R Z7635 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4498,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1287,(R Z5569 u106 106),Z1287,Z1287⟩,⟨(R Z2238 u108 108),(R Z6720 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7802 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1421,Z5829,Z1421,Z1421⟩,⟨(R Z2397 u106 106),(R Z6980 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3320⟩,⟨⟨(R u79 Z657 79),(R (R Z5065 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1733 u38 38),Z6110,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2635 113),(R Z7334 u99 99),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3635⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z5232 u20 20) u84 84),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1977,(R Z6502 u94 94),Z1977,Z1977⟩,⟨(R u88 Z2903 88),(R Z7656 u99 99),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),(R (R Z5265 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2052 u38 38),Z6559,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2978,Z7684,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),Z4694,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1308 18),Z5706,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 Z2261 44),(R Z6822 u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3201⟩,⟨⟨Z478,(R Z4976 u76 76),Z478,Z478⟩,⟨(R Z1496 u94 94),Z5856,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2514 49),(R Z7071 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3446⟩,⟨⟨Z712,Z5128,Z712,Z712⟩,⟨Z1824,Z6242,Z1824,Z1824⟩,⟨(R u49 Z2701 49),(R Z7434 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4110 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z6627,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R (R Z7712 u94 94) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4776 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1355,Z5747,Z1355,Z1355⟩,⟨Z2345,(R Z6841 u104 104),Z2345,Z2345⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z524 15),(R Z5017 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1525 u22 22),Z5991,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2537 113),(R Z7118 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3501⟩,⟨⟨(R u79 Z748 79),Z5156,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6318,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7581 u94 94) u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4222 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1256 u17 17),Z5509,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u44 Z2150 44),Z6691,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3086,(R (R Z7752 u104 104) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4890,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,Z5787,Z1394,Z1394⟩,⟨(R Z2372 u38 38),Z6900,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3272 63)⟩,⟨⟨Z586,(R Z5043 u76 76),Z586,Z586⟩,⟨(R Z1631 u24 24),Z6070,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z7155 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3601⟩,⟨⟨(R u79 Z786 79),(R (R Z5214 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z6446,Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z7640 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4526 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1292,Z5597,Z1292,Z1292⟩,⟨(R u44 Z2245 44),(R Z6737 u94 94),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3163 127),(R Z7822 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5834,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6989 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3326⟩,⟨⟨Z669,(R (R Z5070 u20 20) u84 84),Z669,Z669⟩,⟨(R Z1737 u38 38),Z6130,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2664,Z7340,Z2664,Z2664⟩,Z3642⟩,⟨⟨Z935,(R (R Z5236 u20 20) u84 84),Z935,Z935⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6522 u94 94),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7660 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5245 u20 20) u84 84) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2035,(R Z6531 u94 94),Z2035,Z2035⟩,⟨(R u113 Z2940 113),(R Z7667 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4576,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1297 18),Z5628,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2250 44),(R Z6782 u94 94),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3177,(R Z7831 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1455,(R Z5840 u106 106),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7018 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3372⟩,⟨⟨Z689,Z5103,Z689,Z689⟩,⟨Z1786,(R Z6143 u104 104),Z1786,Z1786⟩,⟨(R Z2672 u20 20),(R (R Z7351 u94 94) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4002,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5273 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2104,(R Z6571 u99 99),Z2104,Z2104⟩,⟨Z2989,(R Z7689 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5716,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2300,Z6828,Z2300,Z2300⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨Z485,(R Z4991 u76 76),Z485,Z485⟩,⟨Z1504,Z5865,Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z7106,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460⟩,⟨⟨(R Z722 u94 94),Z5137,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u44 Z1829 44),Z6262,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2719 49),(R Z7446 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5298 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u44 Z2139 44),(R (R Z6645 u104 104) u118 118),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3036 63),(R (R Z7721 u94 94) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4783 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,Z5765,Z1370,Z1370⟩,⟨Z2352,(R Z6855 u99 99),Z2352,Z2352⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R Z5031 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6019,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z7125 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3536⟩,⟨⟨(R u79 Z757 79),(R Z5174 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z7605 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3759⟩⟩,⟨⟨⟨Z159,(R (R Z4242 u20 20) u84 84),Z159,Z159⟩,⟨Z1264,Z5531,Z1264,Z1264⟩,⟨Z2155,(R Z6703 u118 118),Z2155,Z2155⟩,⟨Z3124,(R (R Z7778 u99 99) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R Z376 u24 24),(R Z4911 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1401,(R (R Z5821 u106 106) u124 124),Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R Z6971 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5054 u76 76) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z7169,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨(R Z810 u76 76),(R (R Z5223 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1968 102),(R Z6466 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2862,Z7646,Z2862,Z2862⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1038,(R (R (R Z5256 u20 20) u84 84) u124 124),Z1038,Z1038⟩,⟨Z2039,(R Z6541 u104 104),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z7672 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4652 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1301,Z5655,Z1301,Z1301⟩,⟨(R u44 Z2254 44),Z6806,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3192⟩,⟨⟨(R u65 Z449 65),(R Z4968 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1467,(R Z5847 u106 106),Z1467,Z1467⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7034 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3392⟩,⟨⟨Z694,(R Z5108 u106 106),Z694,Z694⟩,⟨Z1791,Z6159,Z1791,Z1791⟩,⟨(R Z2694 u124 124),(R Z7412 u94 94),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1142,Z1142⟩,⟨Z2109,(R Z6591 u99 99),Z2109,Z2109⟩,⟨Z3009,(R (R Z7695 u94 94) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4749 u76 76) u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5729,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2326,(R (R Z6832 u94 94) u104 104),Z2326,Z2326⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5006 u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1512,Z5879,Z1512,Z1512⟩,⟨(R u113 Z2530 113),Z7110,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R u15 Z734 15),Z5145,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z1833 44),Z6283,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2744 113),(R Z7567 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4186,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5306 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2143,Z6658,Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R (R Z7734 u99 99) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4876 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,(R Z5770 u106 106),Z1381,Z1381⟩,⟨Z2360,(R Z6866 u104 104),Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨Z568,(R Z5035 u76 76),Z568,Z568⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6042,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z7131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3553⟩,⟨⟨(R u15 Z761 15),Z5179,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z6410,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7617 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4406,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1283,(R Z5559 u106 106),Z1283,Z1283⟩,⟨(R u44 Z2197 44),(R Z6711 u118 118),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3137 63),(R Z7797 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4920 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1410,(R Z5826 u124 124),Z1410,Z1410⟩,⟨(R u102 Z2389 102),(R Z6975 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u79 Z647 79),(R (R Z5061 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6098,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),(R Z7321 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3620⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R Z5228 u20 20) u84 84) u106 106),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6490,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R Z2883 u24 24),Z7651,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5261 u20 20) u84 84) u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2049,Z6547,Z2049,Z2049⟩,⟨(R u113 Z2958 113),Z7677,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4668 u106 106) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1305 18),Z5686,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2258 44),Z6819,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3197⟩,⟨⟨Z471,(R Z4973 u76 76),Z471,Z471⟩,⟨Z1491,(R (R Z5852 u106 106) u124 124),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z7067,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨Z706,Z5115,Z706,Z706⟩,⟨Z1821,Z6166,Z1821,Z1821⟩,⟨(R (R Z2698 u84 84) u124 124),Z7426,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4098 u76 76),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1158 88),(R (R (R Z5290 u20 20) u84 84) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,Z6619,Z2128,Z2128⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R (R Z7703 u94 94) u99 99) u118 118),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z4770 u20 20) u84 84),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1345,(R (R Z5736 u106 106) u124 124),Z1345,Z1345⟩,⟨Z2342,(R (R Z6837 u94 94) u118 118),Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5013 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1521 u22 22),Z5954,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2534 113),Z7115,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u79 Z744 79),Z5152,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1837,(R Z6306 u94 94),Z1837,Z1837⟩,⟨(R Z2774 u38 38),Z7575,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4206 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1241,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1241,Z1241⟩,⟨(R u44 Z2147 44),(R Z6667 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3073,(R Z7748 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z340 79),(R Z4886 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,Z5779,Z1390,Z1390⟩,⟨(R Z2369 u38 38),(R Z6890 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1628 u24 24),Z6062,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7145 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3585⟩,⟨⟨(R u15 Z766 15),(R Z5192 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1905 102),Z6438,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R (R Z7636 u94 94) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4502,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1288,(R Z5571 u106 106),Z1288,Z1288⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6722 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u127 Z3153 127),(R Z7819 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R (R (R Z4925 u20 20) u76 76) u84 84),Z406,Z406⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5830 u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,Z3321⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u38 38),Z6118,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2645 u99 99),Z7335,(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3637⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R (R Z5233 u20 20) u84 84) u124 124),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1978,(R (R Z6507 u94 94) u104 104),Z1978,Z1978⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7657 u99 99),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2053 u38 38),(R Z6562 u118 118),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2981,(R Z7685 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z239 65),(R Z4716 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1317,(R Z5707 u124 124),Z1317,Z1317⟩,⟨(R u44 Z2262 44),Z6823,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3209⟩,⟨⟨Z480,(R (R Z4977 u76 76) u124 124),Z480,Z480⟩,⟨(R Z1497 u94 94),Z5857,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2515 49),(R Z7075 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨Z715,(R Z5131 u106 106),Z715,Z715⟩,⟨Z1825,Z6246,Z1825,Z1825⟩,⟨(R u49 Z2705 49),(R (R Z7435 u94 94) u99 99),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4116 u76 76) u124 124),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1168,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1168,Z1168⟩,⟨(R Z2134 u106 106),(R Z6630 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1356,(R Z5748 u124 124),Z1356,Z1356⟩,⟨Z2347,Z6845,Z2347,Z2347⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z531 15),(R Z5018 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,(R Z5995 u99 99),Z1553,Z1553⟩,⟨(R u113 Z2538 113),(R (R Z7119 u94 94) u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3505⟩,⟨⟨(R u79 Z749 79),Z5166,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6322 u104 104),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7586 u94 94) u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1257 u17 17),Z5510,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u44 Z2151 44),(R Z6695 u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3087 44),(R Z7753 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,(R Z5817 u106 106),Z1395,Z1395⟩,⟨(R Z2374 u38 38),Z6920,(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R u63 Z3273 63)⟩,⟨⟨Z618,(R (R Z5045 u76 76) u124 124),Z618,Z618⟩,⟨(R u88 Z1649 88),(R Z6075 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2594,(R (R Z7156 u104 104) u118 118),Z2594,Z2594⟩,Z3602⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,(R Z6450 u94 94),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R (R Z7641 u94 94) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4538,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u18 Z1293 18),(R Z5606 u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2246 44),(R Z6741 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3164 127),(R Z7827 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5836,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6994 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨Z671,(R (R (R Z5071 u20 20) u84 84) u124 124),Z671,Z671⟩,⟨(R u102 Z1750 102),Z6131,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2668,(R Z7341 u118 118),Z2668,Z2668⟩,Z3644⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5237 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z6523 u94 94),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u49 Z2927 49),Z7663,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23107 ok23107)
