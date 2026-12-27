import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 945864780378947654) (lf 57349)) (node (lf 1351843) (lf 1117024657037197336) (lf 1351843) (lf 1351843)) (node (lf 120410282221707) (lf 981902372551442516) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 112161125400620) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 16643981356) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 860280997248581652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 97866467393556) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 837748699420786704) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 112163071557696) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 14966784056) (lf 5973286937) (lf 5973286937)) (node (lf 2056415) (lf 8117477209723059650596) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 1116978477548142616) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342661) (lf 7600959383852160712768) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 1098955282677071880) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 8117414170323392626744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3449251) (lf 134154512400466) (lf 1335435)) (node (lf 12282355879) (lf 109961632350236) (lf 12282355879) (lf 12282355879)) (node (lf 6241755205) (lf 122606552645640) (lf 6241755205) (lf 6241755205)) (node (lf 7852679251) (lf 7969741114352389636108) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000834017446539126980612) (lf 16644595832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920815357025861650) (lf 1116998268757737516) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133264076821) (lf 1099000914557960212) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315055288) (lf 8117450179329202356244) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10000416900) (lf 109960827043856) (lf 10000416900) (lf 10000416900)) (node (lf 68723839311917) (lf 13690896460) (lf 68723839311917) (lf 68723839311917)) (node (lf 50033349713947) (lf 945864786217418822) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 6936804525309719674918) (lf 1056881) (lf 1056881))) (node (node (lf 6936696433977169445004) (lf 13422362648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118210990497927) (lf 9298140903429819285568) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 11006148616) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 8117513249515194957880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 102265520676922) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 9150449837458353291292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 122610042732552) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389332) (lf 8117450174931155845132) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 918820095555379332) (lf 1116998271643877440) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107957911) (lf 1080977167783411756) (lf 101717107957911) (lf 101717107957911)) (node (lf 12617969311018801217558) (lf 1004421475300212774) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846250171) (lf 990873288862040084) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 7527172381168909221904) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 131955757547606) (lf 516143) (lf 516143)) (node (lf 1810525) (lf 1004423677276291154) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 972868785957175334) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 918839882200645656) (lf 1319055) (lf 1319055)) (node (lf 57730333745223) (lf 981894675970031688) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 891816085010481160) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 8117477222917199183932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 131952334995480) (lf 13355901063) (lf 13355901063)) (node (lf 1351112876580225036) (lf 1116978477548601372) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 630857) (lf 860288693293219852) (lf 630857) (lf 630857)) (node (lf 16712130803) (lf 1098955282677825548) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 1135039058432458864) (lf 1187857) (lf 1187857)) (node (lf 1405189058732695576) (lf 102266795671606) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1777753) (lf 990896933328093234) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 801730900605157412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 7896134284241535614992) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 7600977392753112088630) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8389369885) (lf 852031) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 8117540263416377835562) (lf 3424537) (lf 3424537))) (node (node (lf 270365) (lf 1117004865827602456) (lf 270365) (lf 270365)) (node (lf 13490503876) (lf 1080976068271833164) (lf 13490503876) (lf 13490503876)) (node (lf 13282196222757368004680) (lf 13288128520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424597) (lf 7969939303522319876164) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 8117513259410799607882) (lf 90119)) (node (lf 1351717) (lf 900805692213264412) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456770) (lf 1135026961187029076) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 7969660049559096819724) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 119857706909740) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 1080963973643681836) (lf 1433745) (lf 1433745)) (node (lf 51133264076883) (lf 1004411578487455764) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955257345633878072) (lf 7969822183543728963604) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 927820693310373904) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 119859653066816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354006221000) (lf 12819333180) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023615) (lf 9002956954059747770404) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 102258474057752) (lf 121506572230797) (lf 121506572230797)) (node (lf 918844288368394372) (lf 9150485886046581620800) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 843877) (lf 882786895388639240) (lf 843877) (lf 843877)) (node (lf 3309867) (lf 7748515317645549535288) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3219847) (lf 134154915053656) (lf 1089541)) (node (lf 15503646887) (lf 119857237147676) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849541) (lf 105015306240008) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 93467883945996) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 900822190994817082) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213598867) (lf 109956800512044) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045637) (lf 909832139095752740) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 7969885233938512265236) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 117657408552976) (lf 3691192343) (lf 3691192343)) (node (lf 139101174472891) (lf 136353133035596) (lf 139101174472891) (lf 139101174472891)) (node (lf 12765696388745191309338) (lf 14966898758) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 17249050865) (lf 7969840207837843128358) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414155484147122316) (lf 14362001432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7896134315035445444742) (lf 7896125307828606435400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990851) (lf 11140382728) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 9003002001051137835064) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 864780748316999696) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715851) (lf 8043681221830785957916) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 1564680) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 891789699013197836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239495) (lf 1080973872671359048) (lf 3154239495) (lf 3154239495)) (node (lf 100617327796375) (lf 119852807913516) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 1099000915765919782) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227619420) (lf 1098959680724336660) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 84628054252200188107210772) (lf 8043681215233716191248) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 138553095848026) (lf 1564847) (lf 1564847)) (node (lf 6241869853) (lf 1098993770618060882) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 134151559610406) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 918844280247222296) (lf 1269903) (lf 1269903)) (node (lf 7047028805) (lf 8855401035659521736776) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 12616957960) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 972880880585080892) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852209159) (lf 837759151358033948) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026049810471) (lf 9298140883638609985564) (lf 61026049810471) (lf 61026049810471)) (node (lf 925769) (lf 1004413776973873164) (lf 925769) (lf 925769)) (node (lf 16577880279) (lf 7231862348601457147924) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 819734300642705424) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 12214501430) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 14966734898) (lf 5973401673) (lf 5973401673)) (node (lf 1056891) (lf 101166076067876) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 981863889644453904) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 9298086854736732602422) (lf 680003) (lf 680003)) (node (lf 105181121517887267174711324) (lf 16376127604) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3391773) (lf 134151828045866) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 981897974504865816) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 115455700910088) (lf 7449960523) (lf 7449960523)) (node (lf 3490135) (lf 9002956971651933814852) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 8117540285406610391122) (lf 1106053)) (node (lf 15369281669) (lf 963856087935975452) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 9298276025712291807322) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 1974465) (lf 927843783054671916) (lf 1974465) (lf 1974465)) (node (lf 51132995625029) (lf 1004418175557320724) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 7231970434992514236436) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46731190542357) (lf 1134986279256424464) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 112163608428616) (lf 1548349) (lf 1548349)) (node (lf 136354006221000) (lf 1004418178778546244) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105473) (lf 9003001990056021557284) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 113254932512792) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 9150503900445091135552) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1098959680723648520) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 107764488110136) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 16375513192) (lf 4630585349)) (node (lf 12416508069) (lf 9150404801462079504412) (lf 12416508069) (lf 12416508069)) (node (lf 120960038027460) (lf 105015977410568) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880275) (lf 8117396131735627300876) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 1080966176089964602) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089973376418857106) (lf 1117002666804314156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632900) (lf 105014367158308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255135803) (lf 8117513229723985657876) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 138548129792016) (lf 12282159251) (lf 12282159251)) (node (lf 138551351550138) (lf 119860592590926) (lf 138551351550138) (lf 138551351550138)) (node (lf 121510733373595) (lf 1004421477716131914) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952513) (lf 7748515307749944885286) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 16912449560) (lf 270351) (lf 270351)) (node (lf 1646665) (lf 9298077857433082495048) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 11408850952) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 7748515319844572790844) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 89620666875928) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981793255562) (lf 918820091528314908) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 860268902083624972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105330) (lf 115458116829196) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745239183) (lf 1080977171206242382) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 1117010363385823276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 990896932791222314) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 7748380198661611896868) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 7600977371862391160848) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 7379562420672666271798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718605901) (lf 122610042863704) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 7748479281151949111338) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 981894675969933336) (lf 1564823) (lf 1564823)) (node (lf 57729259970569) (lf 9298239987019668127816) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 990899676335603720) (lf 16040911015) (lf 16040911015)) (node (lf 3293515) (lf 9003002003250161090620) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205143287027277828) (lf 981874339434151964) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11142328850567594819598) (lf 12885426220) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 990896930777956364) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 9002749779680795328532) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 79170474541072) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 136351656640566) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882073) (lf 945860937456959544) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093889000144529899582) (lf 103365099356196) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 51129237020685) (lf 9298140877041540218896) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 7527136375461634375738) (lf 1728707) (lf 1728707)) (node (lf 139103053652125) (lf 747674506507681800) (lf 139103053652125) (lf 139103053652125)) (node (lf 3408159) (lf 107764085456946) (lf 3408159) (lf 3408159))) (node (node (lf 12953329821) (lf 117653516222488) (lf 12953329821) (lf 12953329821)) (node (lf 58829174300683) (lf 981897974504915022) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 118754235842568) (lf 16040943787) (lf 16040943787)) (node (lf 3244381) (lf 9002983993249698086980) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 120960372670546) (lf 1138823)) (node (lf 56628540203047) (lf 1134992876326191132) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167996941) (lf 105012755791880) (lf 5167996941) (lf 5167996941)) (node (lf 7584211049) (lf 738667311682322444) (lf 7584211049) (lf 7584211049))) (node (node (lf 24740957888517) (lf 13691543628) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466419) (lf 918839882200645676) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1004423673115541524) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284696) (lf 9002857866071852417044) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10182981046450943836164) (lf 8043564121643404345360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064438813) (lf 131954818023496) (lf 33539064438813) (lf 33539064438813)) (node (lf 67626206978131) (lf 14966882372) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658067521) (lf 6936741474914936373286) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 136347495268376) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393167559) (lf 9150512907644345892928) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 882795691481792520) (lf 1925349) (lf 1925349)) (node (lf 3326259) (lf 8117477220718175928376) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7379562406379015110684) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 111063492804616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309182643) (lf 8117414146134136815628) (lf 16309182643) (lf 16309182643))) (node (node (lf 7526974222789667537028) (lf 105564055699520) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 30239992635415) (lf 1080976068271767596) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 1099000915631702052) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 8117540251321749930004) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 7527136352371890192400) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 14630469716) (lf 1564735) (lf 1564735)) (node (lf 8191345281055680184474) (lf 1098989372571549770) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 7969885243834116915238) (lf 3195139) (lf 3195139))) (node (node (lf 516111) (lf 1080963973643681816) (lf 516111) (lf 516111)) (node (lf 40136939708425) (lf 8855365006862502707272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 990893079265738760) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 107764756545596) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 105564055535640) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 7896134290838605381660) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583948873) (lf 1004393985764278284) (lf 7583948873) (lf 7583948873)) (node (lf 2023543) (lf 118756651761676) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 1080981569252753494) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 131953073193006) (lf 35737953558553) (lf 35737953558553)) (node (lf 8191327264458147414166) (lf 1098983323848310826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224522429) (lf 6936741473815424745508) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 8855355968876922372112) (lf 12550643867) (lf 12550643867)) (node (lf 141300197728441) (lf 7527172402059630149686) (lf 141300197728441) (lf 141300197728441)) (node (lf 8389369941) (lf 120959097700444) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 882798992432857130) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 112155823800344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745161) (lf 8855365009061525962828) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 945864778902454280) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277139) (lf 7969885260326791331908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033287691) (lf 100066497314860) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 688172) (lf 11745419407) (lf 11745419407)) (node (lf 102158438020456222074355730) (lf 14966423564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621122665) (lf 91269397528596) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10134659219) (lf 85771570872336) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 131953878499386) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 990896933730746424) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105567) (lf 107763145932836) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280084) (lf 864776894657298456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 97926681079912863791333380) (lf 918836584202731578) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135028616763637916) (lf 972854491231649800) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227941) (lf 7305757431078695960632) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 138546787287064) (lf 303139) (lf 303139)) (node (lf 120410416455883) (lf 8855419053356566134862) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 1098999263142838280) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440993) (lf 13154189380) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 972886378143219782) (lf 90117)) (node (lf 1368227) (lf 10469343260) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1080981565829988436) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 113260637044780) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 16912449580) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 860285395295158292) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950812216) (lf 7231952420594004721684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 864770297587662864) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 113262583201856) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 1098983324787834936) (lf 8120901657) (lf 8120901657)) (node (lf 2056383) (lf 111061680865316) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186389) (lf 1134992876326060056) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571875973) (lf 900825484228100160) (lf 125907571875973) (lf 125907571875973)) (node (lf 761945) (lf 738671705165299720) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 846777891995222072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3506553) (lf 120960775323736) (lf 1335443)) (node (lf 11745419399) (lf 112160655638556) (lf 11745419399) (lf 11745419399)) (node (lf 5167947789) (lf 122606686879752) (lf 5167947789) (lf 5167947789)) (node (lf 7852679219) (lf 747674510937079820) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017453136398098442) (lf 16912769148) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816619585683) (lf 1135012667535654956) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610181) (lf 1004400584444756004) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410180837560) (lf 882786897804951572) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85771907383428) (lf 112159850332176) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311901) (lf 117661435084876) (lf 68723839311901) (lf 68723839311901)) (node (lf 12765696388745191374922) (lf 1004418178912763974) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8657969217) (lf 101166210285606) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 13690830872) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 9150666030031676768320) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 1098968476816801800) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 9002956965054864048184) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 89619861700624) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 7527172387765978988572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920480632667160590) (lf 120959097602056) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13724936103172250681444) (lf 107761535320076) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 1135012670153392192) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 1117005965339246636) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419557713788950) (lf 1004423674323501094) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846119099) (lf 120956211920916) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 7600959357463881646096) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 136353804124246) (lf 1581247) (lf 1581247)) (node (lf 6241869909) (lf 115461539561554) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 118758396592166) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 927847081589604376) (lf 1564833) (lf 1564833)) (node (lf 48933166964745) (lf 1080973869248577608) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788124324) (lf 972880879511109640) (lf 134155788124324) (lf 134155788124324)) (node (lf 3211591) (lf 111063291478076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 136350381572120) (lf 13356032135) (lf 13356032135)) (node (lf 1351112876580175884) (lf 1134992876326518812) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7583932489) (lf 1004403881369075724) (lf 7583932489) (lf 7583932489)) (node (lf 16712130791) (lf 134149814779916) (lf 16712130791) (lf 16712130791))) (node (node (lf 9346855575561) (lf 702640708586242064) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 5973401685) (lf 1004423675128807474) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606779068) (lf 6936804524210208047140) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111115) (lf 8043708236831480463376) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 9150503894947532996662) (lf 565315) (lf 565315)) (node (lf 68725718556749) (lf 1564776) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490073) (lf 118758665027626) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 1135019264605519896) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303684) (lf 1135019264605585484) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044872) (lf 13556596744) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359063) (lf 8117513256112264724548) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 118760812511306) (lf 155655)) (node (lf 1315075282931302404) (lf 918820090991181852) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 8043708269824413548682) (lf 1117024657037197396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 666609717644263436) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 131952334995500) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 1116992771199516716) (lf 1974447) (lf 1974447)) (node (lf 48933972369477) (lf 909832138022010900) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554777) (lf 8117396136133673811988) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7748434236364146507923) (lf 79170474704912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 131954281152576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564376776) (lf 14966816828) (lf 14564376776) (lf 14564376776)) (node (lf 1958111) (lf 8117540260117842952228) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730843) (lf 105557411594264) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412634141899923931268) (lf 7600977398250670227520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 945837291111350280) (lf 942181) (lf 942181)) (node (lf 3375405) (lf 7969876246530466807864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 872488965) (lf 3375485) (lf 14764802140) (lf 872488965)) (node (lf 15503515783) (lf 131951865233436) (lf 15503515783) (lf 15503515783)) (node (lf 112713566560397) (lf 122607492284424) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846332147) (lf 6936777489418304241676) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 918836589504331834) (lf 112709673787531) (lf 112709673787531)) (node (lf 837769598262853778) (lf 963880277192015916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995510293) (lf 1004413778584485924) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332411) (lf 108861583835156) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 119856431841296) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 138552156323916) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733439179) (lf 1099000917913403462) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050817) (lf 8117414160427787976742) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 14630469656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486430125394151096454) (lf 8043699260418551283784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 846770192460890120) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 12348883000) (lf 3408193) (lf 3408193)))) (node (node (node (lf 882795696851353733) (lf 927820693310300176) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 129205167022219) (lf 8855337961075482624028) (lf 129205167022219) (lf 129205167022219)) (node (lf 999912930287337614) (lf 1826824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 108861046964236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 1135017068199903304) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 131948912214060) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 882810541734133802) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 134150351650836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 8855337954478412857360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 136355548954736) (lf 1581121) (lf 1581121)) (node (lf 51133398294605) (lf 1099000918718709842) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293449) (lf 6936777505910978658346) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 927851479636181016) (lf 1564827) (lf 1564827)) (node (lf 4899512329) (lf 9150548940839411433544) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 891820483057057800) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 118759872987196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 864780749122306076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 9298275991627431346204) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 598033) (lf 1004418175020449804) (lf 598033) (lf 598033)) (node (lf 16577880247) (lf 7748371182666264117268) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 864770297587499024) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 117659958689846) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901719) (lf 1098983324385181746) (lf 8120901719) (lf 8120901719)) (node (lf 1056887) (lf 7231970443788607258660) (lf 1056887) (lf 1056887))) (node (node (lf 51129237069837) (lf 1080943082922999824) (lf 51129237069837) (lf 51129237069837)) (node (lf 1614019) (lf 9150666024534118629430) (lf 1614019) (lf 1614019)) (node (lf 139103053766861) (lf 16376389748) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490077) (lf 6936804531906789441586) (lf 3490077) (lf 3490077))) (node (node (lf 270353) (lf 1080977167783411736) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 9298140910026889052236) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 14093533192) (lf 8255266891) (lf 8255266891)) (node (lf 3359067) (lf 8117540277710028996676) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 118761349382226) (lf 1138821)) (node (lf 125355399856260) (lf 981870486713892892) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 122605479125012) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 12483584058) (lf 42333143932939) (lf 42333143932939)) (node (lf 1974417) (lf 1080966172666970156) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 972882532805312532) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283577) (lf 7969840197942238478356) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182728842672787832836) (lf 95667175669776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222026797) (lf 113263120072776) (lf 35738222026797) (lf 35738222026797)) (node (lf 16644776136) (lf 1004421477313478724) (lf 16644776136) (lf 16644776136)) (node (lf 8658067577) (lf 11006705700) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914654638221) (lf 5637505048) (lf 103914654638221) (lf 103914654638221)) (node (lf 47833655336967) (lf 9298077853035035983936) (lf 47833655336967) (lf 47833655336967)) (node (lf 876579) (lf 747687700647411720) (lf 876579) (lf 876579)) (node (lf 3408175) (lf 9002893914660080746552) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 7379535384781250838556) (lf 1515687) (lf 1515687)) (node (lf 990904631520952460) (lf 122608163454984) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880243) (lf 828739304229896204) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479126669) (lf 900825489529700416) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 1135017065582231596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 12819136548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599027) (lf 945837292588253204) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 7084369458605781860368) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730652) (lf 131955220676686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138003407855771) (lf 1004423676739420234) (lf 138003407855771) (lf 138003407855771)) (node (lf 1157563659344281792) (lf 7969876236634862157862) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221207) (lf 900819985864507416) (lf 221207) (lf 221207)) (node (lf 4899528773) (lf 927851480038883400) (lf 4899528773) (lf 4899528773)) (node (lf 7047258181) (lf 11945787400) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 7969876248729490063420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 10939105304) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 8043699236229295472668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 647245) (lf 1004384090159480844) (lf 647245) (lf 647245)) (node (lf 136355885498596) (lf 9002956940865608237068) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892722831) (lf 119857706909780) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 1135026961187029036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 105014769811498) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067049149) (lf 91270471270436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 918813494458548240) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 7527136373262611120182) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 51133398229021) (lf 14497079384) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293453) (lf 8117414162626811232298) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 1080973869248479256) (lf 1826967) (lf 1826967)) (node (lf 7047159881) (lf 927853679062138956) (lf 7047159881) (lf 7047159881)) (node (lf 16577781959) (lf 107759119400968) (lf 16577781959) (lf 16577781959)) (node (lf 3490127) (lf 12617318460) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 13422362668) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222141603906) (lf 1004423672578670604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 7231871355800711905300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 963849490866044944) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 105565599039546) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385289) (lf 1004418177973239864) (lf 5973385289) (lf 5973385289)) (node (lf 2105595) (lf 7748515306650433257508) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 85764859985944) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 7600923351756606799930) (lf 1613893) (lf 1613893)) (node (lf 138553297944780) (lf 828739301008310280) (lf 138553297944780) (lf 138553297944780)) (node (lf 3490079) (lf 11946229810) (lf 3490079) (lf 3490079))) (node (node (lf 12953329809) (lf 119852807913496) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 1080977167783460942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 14496235528) (lf 16846250187) (lf 16846250187)) (node (lf 3318163) (lf 990899677141106756) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 9003002015344788996178) (lf 1204359)) (node (lf 56628540137479) (lf 100066027552796) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132458688581) (lf 105013292728328) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200723048) (lf 90169349013516) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42334217805837) (lf 14631067738) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284424723) (lf 927847081589604396) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158293) (lf 105013293416468) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 7305793440084505690132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85771907383428) (lf 100065222246416) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860077) (lf 136352864600136) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398278171) (lf 1099000917779185732) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658034801) (lf 93469628776486) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 138546786959384) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 9298086860234290741312) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 891802890870751240) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 111063023042616) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 7600923335263932383260) (lf 32438747504683) (lf 32438747504683)) (node (lf 120960037978252) (lf 122609103093768) (lf 120960037978252) (lf 120960037978252)) (node (lf 9224480056519836713138) (lf 103363488743436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918813498284261508) (lf 963875884313002048) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 1117004865827602476) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 1004410480183771174) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846315739) (lf 972858890352525332) (lf 16846315739) (lf 16846315739))) (node (node (lf 963870385950048390) (lf 7600923328666862616592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 16107044948) (lf 532543) (lf 532543)) (node (lf 9224371956933029675162) (lf 1099000918181838922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847))) (node (node (lf 10551816850932691550222) (lf 864793387331960856) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5973286983) (lf 9150512912042392404040) (lf 5973286983) (lf 5973286983)) (node (lf 6778560549) (lf 101162049536008) (lf 6778560549) (lf 6778560549)) (node (lf 3260741) (lf 9002893916859104002108) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 10939432984) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898317) (lf 8043708243428550230044) (lf 33538124898317) (lf 33538124898317)) (node (lf 925775) (lf 860280996711710732) (lf 925775) (lf 925775)) (node (lf 8121147479) (lf 990868890815528972) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 1117010366271782998) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 136351119769646) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571222) (lf 882810542271004722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 8117333094534983532580) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 9150503874056812068880) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 7600959378354602573878) (lf 17248559293) (lf 17248559293)) (node (lf 6241820701) (lf 14967079004) (lf 6241820701) (lf 6241820701)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 963882476215304216) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125765) (lf 9150512914241415659596) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 972886377069330440) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293523) (lf 891820485338775620) (lf 3293523) (lf 3293523)))) (node (node (node (lf 5033517067) (lf 102265520603180) (lf 5033517067) (lf 5033517067)) (node (lf 16040452263) (lf 14362001452) (lf 16040452263) (lf 16040452263)) (node (lf 133605361377491) (lf 1098983321835044876) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 9002758786880050085908) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 702640712344371216) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393267) (lf 136351925076026) (lf 138001394393267) (lf 138001394393267)) (node (lf 48933972287513) (lf 1004423675531460664) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105535) (lf 9002893903664964468772) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 900805692213133336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115941660810297348) (lf 9298077849736501100602) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 138553297830044) (lf 990868890009567240) (lf 138553297830044) (lf 138553297830044)) (node (lf 3260709) (lf 7453331383668640809016) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 1080981565829988376) (lf 319523) (lf 319523)) (node (lf 129206509478091) (lf 9298140911126400680014) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 851976) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 1098986069003403332) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 120959567364166) (lf 155653)) (node (lf 1400995) (lf 819740897712635932) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 1117010363385823316) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 7231790286609372577804) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 10939433004) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 864791188308672556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1004400583371014164) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643491687329514818043960) (lf 7453313349478921994260) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 900799095143497744) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 12885590080) (lf 138001260044443) (lf 138001260044443)) (node (lf 66526426767385) (lf 1099000916973879352) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023663) (lf 8117513238520078680100) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 360472) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840311429) (lf 8043681241621995257920) (lf 125907840311429) (lf 125907840311429)) (node (lf 761889) (lf 828743699054886920) (lf 761889) (lf 761889)) (node (lf 3309863) (lf 103366441533496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3539321) (lf 9003002018643323879512) (lf 1597587)) (node (lf 15503581351) (lf 113260167282716) (lf 15503581351) (lf 15503581351)) (node (lf 6241755149) (lf 105014769303560) (lf 6241755149) (lf 6241755149)) (node (lf 8255332435) (lf 91268860657676) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000834017453136196747268) (lf 864791194952532022) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133603213631667) (lf 918844280247222316) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972254741) (lf 882810541331480612) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 107762072190996) (lf 2056315) (lf 2056315))) (node (node (lf 10470203524) (lf 113259361976336) (lf 10470203524) (lf 10470203524)) (node (lf 68723570745373) (lf 119860458373196) (lf 68723570745373) (lf 68723570745373)) (node (lf 12765561280206010400794) (lf 1004421477447696454) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056833) (lf 7231970444888118886438) (lf 1056833) (lf 1056833))) (node (node (lf 8117414157133615939732) (lf 13825064984) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 7600977402648716738632) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 828753594659684360) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 118759604551736) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 10939924496) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649227) (lf 7600959364060951412764) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 122610311200776) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316500) (lf 9002893890470824935436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239499) (lf 918844286085726280) (lf 3154239499) (lf 3154239499)) (node (lf 101717107859607) (lf 1135020364117164076) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713690646) (lf 12819152934) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2072701) (lf 9003001981259928535060) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846101) (lf 900799095949033488) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 131956025983066) (lf 1564859) (lf 1564859)) (node (lf 6241869901) (lf 14094426194) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 120957419880486) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 1080969471201902616) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 1117002666804412488) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 990895278289027080) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 115461338054716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 891803995751956615) (lf 89620667007004) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1433647) (lf 8855419025868775440412) (lf 1433647) (lf 1433647)) (node (lf 925773) (lf 891817738975625228) (lf 925773) (lf 925773)) (node (lf 16712130775) (lf 6272631656766815633428) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143082815497) (lf 79167790186512) (lf 18143082815497) (lf 18143082815497)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 105015306682418) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548161054572732) (lf 7231952429390097743908) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698373275) (lf 8855364976076177129488) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 8855364996966898057270) (lf 581699) (lf 581699)) (node (lf 51132995575837) (lf 1826920) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522841) (lf 120957688315946) (lf 3522841) (lf 3522841))) (node (node (lf 4362346521) (lf 113255335444504) (lf 4362346521) (lf 4362346521)) (node (lf 14497161414) (lf 8855401037858544992332) (lf 14497161414) (lf 14497161414)) (node (lf 13282196226605860028488) (lf 972892974139195400) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408215) (lf 945863680867319876) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3309929) (lf 120959835799626) (lf 155659)) (node (lf 10773348923200854310916) (lf 927827290380140572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 1135043453861691476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 81373255860236) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 136350381572140) (lf 13624500363) (lf 13624500363)) (node (lf 12953444497) (lf 900822184887795756) (lf 12953444497) (lf 12953444497)) (node (lf 64327403610195) (lf 1004413777510744084) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554745) (lf 101165002326036) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 1080943082922672144) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 136352327729216) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16644776150) (lf 1098983325056270396) (lf 16644776150) (lf 16644776150)) (node (lf 1958079) (lf 118758262374436) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 109955994976280) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026930679425286276) (lf 918839882737614912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876647) (lf 990873288056143880) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 8117450199120411656248) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1098999263142936668) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 105015708942344) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443662547) (lf 6936804511016068513804) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479093899) (lf 927843788759089210) (lf 112710479093899) (lf 112710479093899)) (node (lf 1089973376620322978) (lf 981894675969933356) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045589) (lf 1004418176631062564) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266907) (lf 111060607123476) (lf 8255266907) (lf 8255266907))) (node (node (lf 3691175955) (lf 131951059927056) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472861) (lf 13825114190) (lf 139101174472861) (lf 139101174472861)) (node (lf 138003542139091) (lf 945866985240674378) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018097) (lf 103365233573926) (lf 17249018097) (lf 17249018097))) (node (node (lf 270363) (lf 16107044888) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 8855355999663247949896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 882798990016725000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 134152767569976) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 927831143100301328) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 9298059818845317169180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 134153237331976) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 909804097522712588) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956875) (lf 927853684363739212) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 136347495596076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 909832139498405930) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020102025499227422780) (lf 6936723459416915230756) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1269787) (lf 9150485859658302554128) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 138554572243056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725718605909) (lf 990910678095855704) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326217) (lf 101166478721066) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 109956800512024) (lf 1826971) (lf 1826971)) (node (lf 57730333745221) (lf 8855419050058031251528) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 945863679390810120) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 9002983988851651575868) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 927831143905607708) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594852390) (lf 12214255660) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 925713) (lf 972882532268441612) (lf 925713) (lf 925713)) (node (lf 16577781975) (lf 8117306064141126238228) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 900799095143333904) (lf 87970662170764) (lf 87970662170764)) (node (lf 1531963) (lf 119858981978166) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 891817741928415288) (lf 5973401625) (lf 5973401625)) (node (lf 1007735) (lf 7969840206738331500580) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521677) (lf 1134986279256752144) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630403) (lf 9298276005921082507318) (lf 1630403) (lf 1630403)) (node (lf 121510733389981) (lf 666609712007053320) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522845) (lf 103366038880306) (lf 3522845) (lf 3522845))) (node (node (lf 532513) (lf 1117005965339246616) (lf 532513) (lf 532513)) (node (lf 58829174317131) (lf 9150666036628746534988) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 1098993765584617480) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 972885278631592004) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 9002984000946279481426) (lf 1204357)) (node (lf 1368103) (lf 1080949679992438812) (lf 1368103) (lf 1368103)) (node (lf 5167996997) (lf 122609103093823) (lf 5167996997) (lf 5167996997)) (node (lf 8855513644349823500462) (lf 7305649320498383061004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 13423108168) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817425) (lf 1116994970222805036) (lf 16174817425) (lf 16174817425)) (node (lf 51132995624981) (lf 1004421474092253204) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641107641) (lf 8117414150532183326740) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 83418980732527781374738436) (lf 7527055287578597376016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 13422461000) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 107764958167108) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 1098968476817358884) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 117653515894808) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 927847081992372288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 828752495148040200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 8117459206319666413624) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1515685) (lf 8855274910680699322396) (lf 1515685) (lf 1515685)) (node (lf 112713499443340) (lf 122608700391432) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846315731) (lf 101164465455116) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093893) (lf 918839888039215168) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 927853678659469356) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 14966620196) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980599019) (lf 115458653700116) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 9150404794865009737744) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 136353267253326) (lf 138551150198940) (lf 138551150198940)) (node (lf 138003407790235) (lf 13557555274) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 918834384642424856) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 7896134315027861192776) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 846777889042399240) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 13086588952) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 8855355975473992138780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583948877) (lf 860277698176778252) (lf 7583948877) (lf 7583948877)) (node (lf 138554908754148) (lf 8117540246923703418892) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 131952334995540) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 109962840309806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 12819185706) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 9002758795676143108132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 7896125277042280857616) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 7600923349557583544374) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718605853) (lf 14967046232) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326221) (lf 846770195413827626) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 1117002666804314136) (lf 1564815) (lf 1564815)) (node (lf 5973286921) (lf 7896134317226884448332) (lf 5973286921) (lf 5973286921)) (node (lf 16577781927) (lf 13153894408) (lf 16577781927) (lf 16577781927)) (node (lf 3162451) (lf 1098981670956892220) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2885787659) (lf 1116982328255512604) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 13690830892) (lf 11745452175) (lf 11745452175)) (node (lf 102158438002440724053245970) (lf 105012756545548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2039929) (lf 7748380189865518874644) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 1116971880478343184) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 109963645616186) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 972882535221231672) (lf 8120901717) (lf 8120901717)) (node (lf 2105591) (lf 8117450188125295378468) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 10469212184) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115943860034904130) (lf 8855301948771138011194) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 121510666272924) (lf 846753699786227720) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178789) (lf 134152364916786) (lf 3178789) (lf 3178789))) (node (node (lf 105563922071696) (lf 131948912214040) (lf 105563922071696) (lf 105563922071696)) (node (lf 99740291179273090748661770) (lf 1117005965339295822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 120953259130888) (lf 16846250155) (lf 16846250155)) (node (lf 3375457) (lf 120959433146436) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 14093713490) (lf 1335431)) (node (lf 10847144907794593103878) (lf 102265050841116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 122605478772744) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181843694) (lf 6789149493632830849036) (lf 17181843694) (lf 17181843694))) (node (node (lf 80999653353768227677749252) (lf 16107462768) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 63225878470707) (lf 105558753935404) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133264076869) (lf 14966489108) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445854497302812229816) (lf 7748515297854340235284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85771907383428) (lf 102264245534736) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 138551887888456) (lf 68723570860061) (lf 68723570860061)) (node (lf 67626206978123) (lf 909835989198389318) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056889) (lf 6936777503711955402790) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730837) (lf 12214255640) (lf 121508719730837) (lf 121508719730837)) (node (lf 113812943986823) (lf 1080969471202066496) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876131) (lf 990882084149297160) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 9002920936257845018680) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 89620667195420) (lf 4630814725) (lf 4630814725)) (node (lf 32438747488267) (lf 864776895999770652) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 115461539381256) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 7748515293456293724172) (lf 2007157) (lf 2007157))) (node (node (lf 918820095555379338) (lf 981890282822516800) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 1135019264605519916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 1004413778718703654) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315707) (lf 118757188632596) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 8855301925681393827856) (lf 31337759301641) (lf 31337759301641)) (node (lf 516155) (lf 16643981396) (lf 516155) (lf 516155)) (node (lf 9224371956933029609626) (lf 1004421478253002834) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 115459861659686) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1135009369000722456) (lf 1319067) (lf 1319067)) (node (lf 7047028807) (lf 9298086864632337252424) (lf 7047028807) (lf 7047028807)) (node (lf 16443547845) (lf 12348489736) (lf 16443547845) (lf 16443547845)) (node (lf 3293509) (lf 891816087292264508) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 117658683621400) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 8855364982673246896156) (lf 33538124849165) (lf 33538124849165)) (node (lf 647185) (lf 860285394758287372) (lf 647185) (lf 647185)) (node (lf 8121147447) (lf 120955675049996) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 1080983768276009050) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 7600977388355065577518) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061472918) (lf 909832140035276850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975708) (lf 93469494558756) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 9298077826646756917264) (lf 12550627475) (lf 12550627475)) (node (lf 12953526433) (lf 8855337975369133785142) (lf 12953526433) (lf 12953526433)) (node (lf 8389369933) (lf 1098999268176199772) (lf 8389369933) (lf 8389369933)) (node (lf 3326229) (lf 108863060230186) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 981896874993221656) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 963882476215369804) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642313) (lf 990900775847247880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342675) (lf 8117477227315245695044) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597722763) (lf 105564055535660) (lf 9597722763) (lf 9597722763)) (node (lf 16040452239) (lf 14630469676) (lf 16040452239) (lf 16040452239)) (node (lf 133605092909203) (lf 1099000914021089292) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 6789167512429386874900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 8043483056850111528976) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 138550948364346) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 105015709335608) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056439) (lf 108862657576996) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 981870486713761816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115943859833552900) (lf 9298086856935755857978) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827035) (lf 76972793364488) (lf 1827035) (lf 1827035)) (node (lf 3309861) (lf 7748479288848530505784) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 1117010363385823256) (lf 352291) (lf 352291)) (node (lf 113813212455051) (lf 9150666037728258162766) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 134148204068872) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 134153572876356) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 13288407110) (lf 286725)) (node (lf 1466531) (lf 864776894657429532) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1117012562409111636) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 7748299120674179547148) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 117658683621420) (lf 13624270987) (lf 13624270987)) (node (lf 1581231) (lf 900819985864507436) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 7748461254658811691028) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 918813493921415184) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 117660629778496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136903762043081) (lf 945860937725395004) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023647) (lf 115459727441956) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 100059182366744) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878649893058) (lf 8855337980866691924032) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1585337443753328672) (lf 846758097832804360) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3162411) (lf 9002857885863061717048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 14496366680) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 10469670940) (lf 12282290311) (lf 12282290311)) (node (lf 51132458639373) (lf 122606955347976) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 8117333081340843999244) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000834017453136398098436) (lf 864793393975787578) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 133602945163411) (lf 927851479636181036) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327403610133) (lf 1004410480049553444) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615707) (lf 9002893894868871446548) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 9664364560) (lf 1237015) (lf 1237015)) (node (lf 106115557187741) (lf 131955086458956) (lf 106115557187741) (lf 106115557187741)) (node (lf 12765696388745191374874) (lf 13289119814) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249050873) (lf 7305757421183091310630) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 688152) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489772093634) (lf 918844280784126024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925283) (lf 846767993437601800) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 120958627840056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 837759150552727568) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 900805693018800156) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 12818645000) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798484) (lf 8117459182130410602508) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301723147) (lf 109962102210632) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669463) (lf 117653516222508) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 14966636582) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329235005) (lf 9932963860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 7896107262643771342864) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 136354072559706) (lf 1564855) (lf 1564855)) (node (lf 8389369947) (lf 14966997074) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 11140923430) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 1135012667535654936) (lf 1269911) (lf 1269911)) (node (lf 5973286981) (lf 1135017065582329928) (lf 5973286981) (lf 5973286981)) (node (lf 7449944167) (lf 103361072824328) (lf 7449944167) (lf 7449944167)) (node (lf 3260743) (lf 8117540273311982485564) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 10940022812) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841409253391) (lf 9150566931048665137180) (lf 25841409253391) (lf 25841409253391)) (node (lf 630801) (lf 909832137485139980) (lf 630801) (lf 630801)) (node (lf 16712130743) (lf 6789140490831622602772) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 9663873040) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 112162400469046) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603545) (lf 12819251250) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609204125884) (lf 7748461263454904713252) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8043618171440365453450) (lf 9150512881256066826256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 9150512902146787754038) (lf 614467) (lf 614467)) (node (lf 68725718556701) (lf 134153237332072) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375389) (lf 11409358890) (lf 3375389) (lf 3375389))) (node (node (lf 270361) (lf 963883575726948376) (lf 270361) (lf 270361)) (node (lf 14497161412) (lf 9150548943038434689100) (lf 14497161412) (lf 14497161412)) (node (lf 1925227) (lf 990907372917112840) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 115461874925636) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 13556842570) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 85767544471580) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8634058123378647646346) (lf 9150666042126304673878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 9002677717688710758412) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1581201) (lf 918836583665713196) (lf 1581201) (lf 1581201)) (node (lf 48933972369429) (lf 945860935041040404) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775325369) (lf 9002839851673342902292) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46730922074131) (lf 1116971880478507024) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227823600260169882) (lf 138551351017536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221000) (lf 1004413780731969604) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445859000902036996286) (lf 120957285662756) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638229) (lf 112155286667288) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026932878448541828) (lf 8855355995265201438784) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942183) (lf 9932275720) (lf 942183) (lf 942183)) (node (lf 3457325) (lf 882806689014251576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 134155183489116) (lf 2483101701)) (node (lf 1368229) (lf 138548935098396) (lf 1368229) (lf 1368229)) (node (lf 121509793800333) (lf 122607894986760) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 7231952416195958210572) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720901) (lf 981886984287633466) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 1080973869248479276) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 1004423674189283364) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266875) (lf 7969939277134040809492) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838921751) (lf 136349106503696) (lf 5838921751) (lf 5838921751)) (node (lf 105565801365660) (lf 117661569302606) (lf 105565801365660) (lf 105565801365660)) (node (lf 138003542139083) (lf 1004418179181199434) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018049) (lf 9002857875967457067046) (lf 17249018049) (lf 17249018049))) (node (node (lf 270359) (lf 16643981336) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 9150503904843137646664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 93465468026888) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 7453367414664683094076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 1080953530431176720) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064422562) (lf 7600977378459460927516) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 134155384815624) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 111060070252556) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 1080976071694614604) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 138546787287084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 945860936517435434) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245789) (lf 7453232293481722200100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 9298059812248247402512) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 138555109113976) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 51133398294557) (lf 1004423677678944344) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178765) (lf 7305757423382114566186) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 963880277192015896) (lf 1237135) (lf 1237135)) (node (lf 48933166948361) (lf 9150666034429723279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 972885277557686280) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 120958896275516) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205143287027277830) (lf 89620667334684) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 12482723884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1004421473555382284) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 90169885884436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 918813493921251344) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 131953610063926) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106505241) (lf 1004413779926663224) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007727) (lf 8117414159328276348964) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 9150548910053085855760) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 7379562422871689527354) (lf 1663171) (lf 1663171)) (node (lf 139103053766813) (lf 738667307118723080) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359007) (lf 7969876243231931924530) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 1135020364117164056) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 963883575726997582) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 990910671452045320) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 118760409858116) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 990907373722501202) (lf 1335429)) (node (lf 30239724199943) (lf 1116978477548273692) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241755211) (lf 122609640030271) (lf 6241755211) (lf 6241755211)) (node (lf 1974385) (lf 8117306059743079727116) (lf 1974385) (lf 1974385))) (node (node (lf 42334217707533) (lf 13423370312) (lf 42334217707533) (lf 42334217707533)) (node (lf 131954281660560) (lf 900825483422728236) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 990896931314827284) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956054201) (lf 103364025614356) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10182981044251920580612) (lf 7600842263873569800208) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 119860189937736) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398278219) (lf 13154902084) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056893) (lf 134151425392676) (lf 1056893) (lf 1056893))) (node (node (lf 121508719763613) (lf 131948911886360) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217821732469624815622) (lf 8855365002464456196160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 846766893925957640) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 108863999754296) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 12349391012) (lf 9150422815860589019164) (lf 12349391012) (lf 12349391012)) (node (lf 120960038027404) (lf 108864469516296) (lf 120960038027404) (lf 120960038027404)) (node (lf 16846315699) (lf 7969840193544191967244) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 927847087293972544) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772796967) (lf 112155823800364) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1098983323445657636) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 9002956945263654748180) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 7379562399781945344016) (lf 14429642887) (lf 14429642887)) (node (lf 138551351550108) (lf 138552290541646) (lf 138551351550108) (lf 138551351550108)) (node (lf 9224371956933029675210) (lf 14966931530) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 9002893904764476096550) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 927841584031383576) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 8043708267617806041160) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 882806686598234120) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 882808888037507132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 1335320) (lf 4764917767) (lf 4764917767)) (node (lf 33538124898341) (lf 9298077833243826683932) (lf 33538124898341) (lf 33538124898341)) (node (lf 647241) (lf 1004392886252634124) (lf 647241) (lf 647241)) (node (lf 138555110105316) (lf 972854492306014220) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13892706443) (lf 136350381572180) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 11677630510) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 14966669354) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 6789167521225479897124) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 8043699229632225706000) (lf 10537361547) (lf 10537361547)) (node (lf 12953559225) (lf 8855301946572114755638) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 1099000919121363032) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 103365502009386) (lf 3178773) (lf 3178773))) (node (node (lf 1826959) (lf 927853678659469336) (lf 1826959) (lf 1826959)) (node (lf 7047028745) (lf 8043708269816829296716) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 1098986069003108360) (lf 15503777959) (lf 15503777959)) (node (lf 3227987) (lf 134153036005436) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5033271307) (lf 1335340) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 13825065004) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020455122562727954) (lf 12818939916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528440393833) (lf 8117315071340380995604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 702640709660016656) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 12482936890) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 1004421476508172344) (lf 5973385241) (lf 5973385241)) (node (lf 2105583) (lf 882795693897973796) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 819740897712504856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926090784102505085681668) (lf 9150449853951027707962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 138553297944732) (lf 882782497342062600) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195173) (lf 7231970454783723536440) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 136347495596056) (lf 1335331) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 1135020364117213262) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 14764703752) (lf 15772246187) (lf 15772246187)) (node (lf 3408225) (lf 9003002007648207601732) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1098993765584797778) (lf 1204363)) (node (lf 10847144912192639614982) (lf 105563585773596) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458688525) (lf 105014366601224) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 6936723446222775697420) (lf 1990771) (lf 1990771))) (node (node (lf 81000833945388945089052676) (lf 16644333688) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11289920813158002606098) (lf 1080969471201902636) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672078421) (lf 1098983322371915796) (lf 64327672078421) (lf 64327672078421)) (node (lf 1121531563521802424) (lf 7969876226739257507860) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10470203538) (lf 105562780467216) (lf 10470203538) (lf 10470203538)) (node (lf 35738221912093) (lf 113263388508236) (lf 35738221912093) (lf 35738221912093)) (node (lf 51133398212635) (lf 1004413780866187334) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034753) (lf 97867675353126) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730829) (lf 12885426200) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023060679) (lf 1135012667535818816) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 90166933094408) (lf 1925351) (lf 1925351)) (node (lf 3211577) (lf 7969939296925250109496) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000375941) (lf 10939293740) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 8855301932278463594524) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 122609640030216) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 7969876222341210996748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918820095354028164) (lf 1080969474624847936) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107957927) (lf 113255335444524) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788998) (lf 1004418176765280294) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16846250203) (lf 9002983966861419020308) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143619751945) (lf 9150449830861283524624) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 16912449620) (lf 516151) (lf 516151)) (node (lf 9224371956382669815962) (lf 990907379560972370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 9002956955159259398182) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 900825483422728216) (lf 1319063) (lf 1319063)) (node (lf 4899528713) (lf 963880277192114248) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 882808885621522440) (lf 16443547813) (lf 16443547813)) (node (lf 3342661) (lf 108864268189756) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 117660831105048) (lf 11208417415) (lf 11208417415)) (node (lf 1351112876580225060) (lf 981870486714220572) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 7583948817) (lf 1004400582834143244) (lf 7583948817) (lf 7583948817)) (node (lf 7986667575) (lf 9396092940) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 1117012565295038554) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023577) (lf 918829987132964910) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798001593970114710) (lf 1004418177570586674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 6936777502612443775012) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 927820693713305616) (lf 14698111123) (lf 14698111123)) (node (lf 17248559289) (lf 9150485880549023481910) (lf 17248559289) (lf 17248559289)) (node (lf 6241755165) (lf 1099000919389798492) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 115460130095146) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 1080976068271767576) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 981896874993287244) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282160193960349040712) (lf 108858631045128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391829) (lf 111063828348996) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10403029131) (lf 109962102112300) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 16107044908) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 1004393986301149204) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 93468420816916) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 9664036880) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 109964048269376) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 12819300408) (lf 8120901705) (lf 8120901705)) (node (lf 2056431) (lf 9002902910864219226148) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 1080949679992307736) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827031) (lf 9395339272) (lf 1827031) (lf 1827031)) (node (lf 3326245) (lf 7969840217733447778360) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 1135026961187029016) (lf 417827) (lf 417827)) (node (lf 129207314784459) (lf 9298239990318203011150) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 16375513096) (lf 7449960527) (lf 7449960527)) (node (lf 3539297) (lf 111063962566726) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p31541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137226dc57f09b50b361a382cc85a30d1c16842b3840e0aca156c20705590ac610382b084ab081412a43af86da0eba1d5c36d07550e9e1b683a687530db41d4440d86de1032207c36f081d12161b8848489af15fc26b44d98afe13621b0c34306c144a630390528a7f15f429f453b8afa14ea29cc57d0a7114f62be853ca0970dbc825511b86da446a87cc37121f12bc61028af0a0eb15fc83a5097840e425a83fc34720fd449e02387d8a24b067408f512382921fe43b0c8210ec11dc63b881baa24313b45a1511f8b42193a3f4c7fd0fd11e6e410879a9cf7016c0ec4a4181e22902739ce731cf5447613a808504a1446e03185d7075d446606c80d5004d0dee1b1837aa22f1c942c350ad88ca42b288ad1090c393cc6798848d094e128c74e4f319e62126c24b8e9e9e633abc2578fe09ceb1adc2b786e089070dc42414e739ce639d42578f309ce7126c24b8e72a2270c7c888c55b2209443e24d8fe28fff12bc24d8fe4835f1c7488684710fd61fb441b882f0fea1f9486481af09851db638e84f50ab6361c0f087ff02f21ed43b6510583da4412886c1530d62442e2388526a1ef1ae41844ef5a1ee3bcc73484951de9442630286030b5937163fc881f9042207a6c3c1e10ab6161a6b6cd871b8a05cc0ba8d6c9b8b36340b78d7a9b0f361c6ba81711b89441e7538ff1091e3fa279fcec51fee126480d4a958dea1bf436e4a4186c600ec08b90cf06f5120e31c8482946f2a545208a370626285a79bc57f0cda0e7c26e4e7b9cf63cfc24c8f368907042424151058e4a161c8508352a2070544238852496ef0dbc2fb85ac952b2ddc55083151529440601f906ea0f7010c83d430b868a0c2a1c7c429071d43fe024838ea1fb03fc24250fb8afe143287cc57d0afe11fa2eac5d50ba21c3a14fc1ff053d2dde18c831f16ed37be1b880ff0905379e35c830a9bcb37946f3848f1bdd379625084951bc943de87b8e6b092239b287bc4ab09323c1284cc729213143d63958360a1e70dc424150f18b9201542f090ef80da43b6406874b8fe61d2a875c0c304e143a60f7832b0ae24392186c3450619439e1a286b9061943960ac81a695e317dc0468252842708042df821284872bc41214fd98b661782306c6110c1a16b21bbc36306ed090e0fe807504850ee61dc8fed078a3f621dcc3d10772400a871ce5d1c9e106c72150e187a216cc1bd4fdd884610647ee4af18f0e1d3a4cec99d21c22b8c16f8af0a1c30b6416e8b0c933b26bc4ce82db133d437e37e86f30d4143761a2862b0c5e0c3a86dc41f083a3fd286cc3450c5618bc18450d783fa01ec12150d38402434a3dec7f30f7943562df864e8eb71fcc3ad50d38082084a868c6db0ca1433e3df875d8f4e1d72866c4271afd432e86584ad092a37b2865cde7093637e2864c4f50b0d431e39586e2902720b44178812a18b1c641a850c3a14e1c9c38750c186da16042bf83ae848301ec1204797904e1e5a85fc0d301d942f62dc8ffc867f042424342bd867e0af285dc7470f7142e627184ed13b1427e19d909ea16f00c41bc50b586da017406e83ae854f009c82b82a705a142ce041840aa163056c0ab840aa15f15fc82c802702aa0762856c46d08b62542855c7a90f2320dc3c841c38386075407650a98fee1da64178768a14f1ad435985ac818317bc30a40bd817a004c06050a58d6e15bc371444d8b02037422650a38106103a850c7b10ff71ff43fd509f83da0d5284ec03f0f02009a84dc3450d824266301870ea12f18e408482ae835718a42d686630ca506a60d481bd0355083e2da820ea12b173402c8396a1270834848c06b211f1ddc3a3c8290e8d42360fc8775041d1a8e35c870e8d3f1a8c37a869ea1171ca436e508983f2083a843c0450245421605b8181031a0762841c2fd03b11d063de874121031df4106507f8ce204e416847cd8f9a209c3db507d8b52166c83dc42f071d41e631b86c3056141de24d80f3023141d6338813909b51d663bd88110eb141ce3e688270e9d41c6095865b02961a1c3b187fd1045049635b853a823f049400a811ea0df020405b506b86de41aa836c781023541ae2fb808d0819202e040827304a11e0607d80f903b1001e2e580070bc21b9e4058780889b184c226438986d60e22372c6e50de61b9a834c061004d413e103904ea0cf160422647c98fe61f22832c8270f991f061b5838e8e6f1cdc3e04007800e00042e5821ca0c71f04405c82710111f661b590628f0f209c3c3473d8e7a1f623e8c5c907291cee39d880a8f871cec3e1438d86d60e323c4c7d10f111e0e4148782a0c716f41c7506181fa048a3e8c7410fa1417e4138780a0bb0804109505b81fe048a82cc133026e009a82bc1350262009a82ac6b702b614ea829c57d07f211320dcc1b9036a1aa417a86cd0f4220dc415435386760d4a32bc0fd055d194632b859b0ca1414627b84f509c627f2827c0fd0c5e0aba826c1bf038e069a5f3c9e109da2f9a825c15702b6103a824cf9b083a3e42823c1c10392069a822c2bf05d508360fc820ca087080c2d082a50459410637d86f302b20c2a81fc46d128140f6233894aa077016c02f81d8a067010c8195039807e048a81bc48b093a3ac2019c033206e00ac0178e00a06f00cc6c180351ad900ce0168033007235ba81ace59084e408a819c42b071d) (ReplayFast.packedGroup 6 0x2c348788b290a82114c59a80d30c0e113c230910521322c6a8e3d0f1165211945a5519da1e2119c594517595020c848ce50f1945a15c45a790f122ea471c5a591c5852a47128e3ca2d016607bc22d90bf166945d68788a2d22ea15c45a791c5961a0c8454050f1945a15c45a7856d168e1a9c59e854121e1454e7e68e93095e3eca878c71722a626bc0f390f0a3870c7c8d751c18ec21eb41aa4a2d967a28b48bb8b0d22a6444c54051bf8bee419a8dec5d30759448689089aea2ab1adc8aa51bb8e5220ea8dcc39d089546de2cc85a50ca545ae128824d0bee45aa8dac39d089d46ce37f861ca36304440bb51af86a605ec8d6c76b0f6146ae2df8652a35345f41bd519b82b2439435c81d90616069405480af23361b828d3c0af215d46960aa8157004d468e3168deea3430b24157519f82b2439a8cec2911619466e82b904ea33310e48cbc5bd0ca5465637a86fd0dc5464e334870e8c6718cc38746018c0209ba8c8c04520b9463e2f091858e761dda8b2c5f504a942de56d85410a8e42dc0d3515d864645728b0c5bd07192b6e8c2829315b5431638c918895b724bc8c290c5062207ac235845d08ce2c6c59a8b2905222c3489d87b10f521eac3d387a1102245845a7857115b545868c28291218a1b141988159231e45848c2860705222c3439283110a8e45928c7d1850c0e0a445868725062215048b2d105167a4594271844907322d0a8c4c3530d9a20443d54adba18a2a041958afb230a0c448c48b4705161ac40a98adb231b08ec17a518b808a08da8c2d1851695462635b918782b645528c2d0c508da119422d892f16522cd48c1c1ef22f302cc85f50c5a2f243145a582930e5224bc8c0c45d10762cd2862c46d125e0a3c862517f80860e228bec77f0f7d45ee82b82d2a2f30cdc8bbc28f22eb0a44497846d169545ce361853ea2e3197c09784c4a2df166c15742a98d7a0574154830ea2db1fac3b3516b82ca14f28b4c7690ee1459e0a986b105e944fe3c887a1227e09ba8b2c3e907f22d1c35385230d96123459e516385460b3284cc399213145865a386c322a9457e304861ca2bb1c641a9515b82b614f28acc5d70759455e0e480eca26f1a9c29450c5945a44dc5868311218a44128aac3f90a79454e27b89aea2a30ff4047514f87f211320dcc6a90d9a06e4415879104dd45361fc914b82ca1b0c29e51498732112a8a3c11102f145161cc844f0e0a1372862d0c5135d450e0ef91418e460d4a89fc6ef05e944f62fd826e84c70d4c131878f0f5d44ee3928352a27342a40bd51378ab62cf289ac083017d44862298465166a2d2c0698607052a113c586839922424412899c6b70a791d8e3b187b0902f1fec40b51318c0209c2897c73d0f75441e3538526a1e3161c36690eb90221fda870c0b30345432621d843507f215da84cd0991685431627b8b3ca16f056c5a3509989c62cf2842c1bb100941c6303844e9077181c30e48398732137241bc7170ac2161a41ac1090c720ac2417c0110036048a416c03f21090a9e1a382a6835f196c0d74829878a43c2413c02f212520862789070903b3cc4883481b8e3a432240ac03121c1202e35a9098871f0dbc1c747fd868243aa3f9c33b21891fbe1b190b6848317b412047d186ca1f42107c1f9041d1ed6102880a841707e4105435586760d52137c34104dd0e5e1b28396843f07ec10f421d83f60872138c34104e109ae1a0826a87eb0d9c1fa426d868209b2150c1ff05410d4619d8350869f0cec1a7434d86760d321bcc36306f10dd61b1837486fb0d8c1be447586d211d21cac365072911ce1b4847288f30da423c47b38f6a1eca3b2c7b50ec906ee3fe81ba8ed71ff43b547d38ffa1f4a3d3c7fd0fdd1d8e3fe8762801f1e9c007477f8f4e1dfa3aac7a70ea91d363d3874c8f331e9c3cc473f8fe61cfa3a9c7f30ea51f6e3f987da8f1f20543c747e190421f823f3c8210fcd2046417882c8fdb20bc3f647df905e1f7a3d1c82f0f451e36417878c900720dc4014743906e1d0a3f5c8370fd51f8e41b87e28f4320dc3d048079022206a3f8c81d0fe11f3e40e87ce8ea320743a8479f90521e7a400c82710011cd641387348fab209c3ea46f190761bc2402c8390de1200e41a86f08b2b200c2ca4801900216523b9c8070b291dbe402859483771dcc0dd47438ede06ea007c743001d1cfe39f800e8e731ce400747358e6a003a896c43b081d44ae02387c085eb0cf417a43f386ce0fca1fbc36707ed11de1b48476a06f129481b511d840a447288bc1ed222d43de1a290f6824b15f409250f5868643d283dc36b20f543fe1b590fe96ef08145bb4de7868a379a874c0b321d143f61b890fca13f1c9484f50d78bda435a858c36f216142ce1b790b2867f18e419f50a386de428a83cc20720f142561b29094a0fb010c83e50558ade4152142c349050911462c08450849b08141264251840a0942127c205049d40ce1b7903287170dac1c545378afa14da1c3c36b070d10461b7841088170dbc205440986de102232bc2070cad112e2c0844a88931604224444f8b02113a167c347059d0b4e1a382d285ab0d1c16a447f86e211fa187c345061d0c261a28308860f0d14183422d840608b2129c20504a50aae10382aa855f081c157448786e2121a240c37109010eb61b683ac89bf15fc26f44dd8afe)) (q (ReplayFast.packedGroup 6 0x16642cd85c10b7a08b402680190036312461c8d69068a0d1c1598c2519cd1f6e3ed8474984b349c6b1862303fe0ec41a2834904aa34846128cd49a431dd46598ced805e083a612c5c906ca309261cccc50f8e0d241a38597045a00441c44c258e6e20043e885ed087a103469a4be7a30a177a4aacbe723ba276a3e3c955198a1f1c6239237186e0754386844f068a0d1c1a490ff0f82307c00880130052010c116820f1832167c3ba840d04aa419461c8c25087e01dc633c5ed07e931964f08b9197222d8a62ac73521192f9e25b84eb17cd255666292370e1a07541a38349089e25543e08011002608b42cf840c92ab331491b81d50e1a113c4aa84b70f8e1c0c1a281cb068e0d2487f87c10022004c00a8029008e010c11681c30b3e168412a82b321e6315429f8c65231e3484073895308e2255a4aacc670f8e331491b83450e1a07541a38349068643fc3e083870022004c00a8029008e010c116844f0386167c2d0840d04aa0acc62a8c6512aa141c119899d19d92e4616c82dd172133b60ea870d089e33b48c7c0e7087e25424aac0e712a9319e3e38709198a48dc0e884dd16451f1e6338cc48e7b1cf43e34d1d8b6a463c1074cdd8b7242224b7c96f09da23d2666d08f041923a647482db11d532a60a189d481271dd43be87350eb6024c08c47db8fb61df2633d237068a1c340ea83470692113c87f87c10022004c00a8029008e010c116859f0b42095420682b318aa1064632cc8b1a3a333461c8ca919ba0d940fe825900ea0154078923923ed315663a8c5118ca31746338c1918aa316c1b281ff01e2015403d820f24731cfc3be5237868e0d2491ac5d700c608b2904c03902824822919c59f003208b2918c77f211148be362857aa45b1df43a980a4a45714ac851522981ce01aa913c19f068a0d0c912c6db0665488e2de907aa44318b4326521f868a0d1c08486390565487602187c09747082c3bc80a096af2e8c16e8b56a4370d141a4920a95172a8416c8a8aa433170486952178c5e0ab290ac34506860cba909c04504251de63a88778a4230d1c1a1920f8d2a0baa906c19b2071482e040824ca413045c3ac820ea40f0f142e48055072d48163ac9088a4070edc2e48fd8a40318748ffc34906860a5a8fec62701ee11d24d8c0ff024126ae4d5854713612b9657289a105b22bfa8fdc6fb0e121a6a87ec6230c89427631690fc929713c484e4943929611b422d89429297252c22e8bb8a3f311f426f46338c6e18ca8fbc039041547d6043807d086947ce05981ef034d47c60369069a11e42221bbc053006201b485d83768fc707648ed90688ebf196c09581e702921d7c3f184c507220f828f7c1650d8614ea365c7170d9547b606680cf004d47ae33782d4a3d315840bd509d8256196c261499188b626425e7c081040a42725ddcbcf08d2116c5dd51e783c205442a49139a272161a57dc1e115f547968f28fab0cfe40c28f2c67b0d023eb28e9d1d313ee13cc4ea4bcb93fa2f2a704c17302ea38224fec50113f9478e09c84dea3c3151c4c1414b83ce052a5e5d1e11796140c4e751e189d613b44ea49fd89fe13a44fe51df8cb61a0a7eecfdd21c547762818be6a3b7041c08181d8a3b3402c72c841d1fdd475e2ae855f0a8a29a281ad0351fd5475628084f71789474e27f84f5139947462ae855f0aae298a4b3c46708a6259a2a8c7190d4e15448c451cf868a05640ec51b581b6181c8da51cd82b20c328e5c1ef0166033c07651c982b60ffc29e51c78ab213dc88251a1a08646825e7cbcf08ae2ff28e2c221050946fe128860b237d467e30980dd089d454606b9150967b04bc59e51678476459a8cec18f0f01466e02381208f5f0bd43d78352a3030bd43d7c7a30f551e3e49783788f1717f4189823b04c21e2c3c787910f5e09bc0d89140a2f30cac8cf513b83da44ea4a6d17912ce115c4a6517988d611745dd517788a6119c2308942a2eb05646f351378c5e465a894c62f0ca52bee0a786b10a920bd457d817a8f3b04bc32f81bb0f3a0af285bd0b702be0aaa890c053043d42de84b90b7055943c62fa8252a1d71bf433586711bde14ea85bc6370a752d3e09882cc968715640f38b42969703f41554b47827213725a1c4f70d97161c87586ca837308ec0dc4b3d8cbe0af259ac1630a792c6e1fc86f30dee2c3629e81c920cd2bee3b587a495b700fc05b4a8182a2149a516c1c90a7926be3aa87be925f1784450c73b0f71227e56d88a1113e28b45a18b4b135e2c6c49781ef052a43c45868b350b02034c540832106262d3c57d8729068a466a58dcb3d16362d3a59ecb3d16952c6e5a59175135f2d2c4d790f1166a2c6c8dd8b4e965307bc85f4b1b935e2d1c594855d08c2448458d4b47935e43c459a80d31696181c83383e9145a2d0c56d8295161a07b489d87b10f4e07bc0599129034e42dc5a3814d226d43c651681ef16862b6c2298b290166411c07649af969624bc4d78b4f167b1ca48c049af925e07ac8bb8b0d22761ec43fd89af167a156484cc4f7222d2d2e5a5846d125e116c59a8a2d03de11948bc8b28968728b42a090f11652467449791c7052a2c3484c91c5169e15bc5a38b3d08c2114c0f6872516362cd4069860720ce113c1f4839107322d0c23884e30b0e1fe43fa87e70fd612fc3768522a133471c8ce892f052a) (ReplayFast.packedGroup 6 0x18841d684b70fb63a043ad81170eea3ab43ea8069081d1f6e31080f70fb633b208bc419022d1d6e106825d04b23a5c73f839385ee0ac2034c51508e5003e2cc85af0b2e00a4009801100d21d6c6d08d7f001e47743ee400f8c4203cc23a8477096e14541d6840f1bc2378c25c80771be6003c1c98419174d31462e483c500aa0e5261bc5c9078a30da39ec4770e7a1f4260cc5cb224101a6034875b1b0120662e483c50bc11d6e1eb8b1480d303cc2d7802906d23c5c0fc8dff00d2422208bc3d7174d024e15f82ae80d31df43ad8117162a2c8403480928a1f165c01480111d8e306481890270b3216bc2cb80291e2637ec72f850f0c4203cc0148013002211d423b84b70a2a0eb42079007201e015403b800e8a1f48c43ee400f83f2188407983690e6a003c40c87dd08ea191425b86750a1d306660c83ad096e37ec818814301e6188423a87dd0eba045a60cd00718320f0c6fd4c19939a050c6fd4af78ce2478a56bc3e7074d209601a802f1aed208e01f882302450bbe10c9088853b16ec01e9088847f1c7c1a887b30d05085e10b8d1684331e5c3ba421785de32cc03c87c7007a16ec11f8c5d18a203c410b882518c1085e10b84ab094a12bc6388c6d18aa31ea10bc07918ba085c62d80f10b7600f41b18345068e0d245748af715ae0a7484487750efe086210bc0f118321f1c1a2834706922ba457b821715ad306607885bb007a12ac25284af18e231b463d8c1918c2315634a90d098331f1c412c2b721121dd482f8797053e163c10f8053183108fe1a28343047e315464184ab095e33844128cea98ab08fc62a8c8b191e12ac64d4c8f847e31546458c9b1ab212bc9138d6699171f1c2e58cd11926325c6459227193d322e2dd803d06c61f1c0fd8623092e422464787751002179c2f6922b1915324e254849d193e324c908925a99a30d1c1a184ab094a12bc90a819f1aba3534907925a9903077c8d74c55a4360d141a18c81095612bc668882519b108fe2dd803d047e424c90d8cd2847b31546724217847a085a62ac5bb246d085e2dd803d06c607ec10b8c54847f339c2dd803d21120d8c11f4ccb856e33fa08cd20502311dce07b8772847f08fc3ba4825833e48923b9c62708ed0bbe1778d08847f1f1c0fd8345068e0d245748af715ae0a7411f42ef85de31da10cc7c703f60d141a48219042e1dcc39a85e700e60952177ccb300f2209417782571a910bbe03c8cdb068a486c1778cca9a93486c6654cd5828601b2412c825068a0d0c570caf7160a0c4c53c482599ce1f1c1a28347068620949318499095e129466a82b715c1351618b8a7099ab35a467f8d451aa6335431686951a92166432952658d2a1942931d21b190120961a2825705df0bbc53747b38f662092922c2eb0cea1782915c42d245548f638f8683104a1ecc1aa521f8e3e0d52570cae115c60c4c536520d833e0cba6a1c5992489306e07f920c946f145c23b407980f232cc1a2834705560ab400a85298b36417219cc67d146d01e61048ca5067248f460d921f1936350c294849901e600f4844926300f114a62948d66a4c71df43ad81170282311a930c015003e02ea92ec019017544be1bd9077a25e11d268ac0151047007c05f482180a60f2c9284529868a0d1c90b43399836345203cd0890c42126c07983690f8e07ec19c87750efa1dec3ea875b100e11d423b9077022e191432384f10cb604ac353855502a2076c38986871042208c02987a703761cd403c8528847f086411f8800a47b0d1c1a28b4a9a930d141a4923c98370d141a38b4b1a2e487c1a283471a92323c60d8497242e327a92dc7c724af085411b4c1b807a0d8c60d9239102948de01e9093841e1df43de90929a93345c01e820f0efa1ef46a484af2125352601e820f243e0d141a39237242e352291bc77d0f7a1264849c3c906f534d628b83f69a4f0f441bc4cc58eea1df43bb87370e961cec22fc3d708bd30de02a925a8f8f30dc3e38cc5085634d46244cc5a4c2497492b8d630b6a331491b8c771a4e424c62452298efa1d2c9145093878a01540739092a4c3495c662923324c231dc12c8cd4a4c330dc62487c7085634d2846c06b21da177a69acd6324ae331491b8d27211a34d42e483c500aa10fc39b8394a4bf1a042f04c37a4ba345c66292571ac616d43e38413246e30dc1bc87bf0efe497492b820f1ac5497692b802f1891496e21f8394a4b3051408b52018e1a1bec9005257998a08bc65952558b92177a22fc0550b92117a929c62d21e52e26844917d06f12d465a882dd17114946018837b217601aa3e3ccc5045e1f1a927c0310f7e1ee43a6873b00da0b747ec4a8585ba0b7c5425233868a0d1c1a4918f849e48cc12647c78f8e463c652d24f0b6a16cc652524f9a2a16ec658518fa31e3312926c3d11fb1492e295847e948312bc5205241807a4904844524980aa01b2923c67d113d47c601c814123e149162d2864ea487004400d8120a4831ddc39d9202a35346a4844523f803608b261bc3b707a230da8c7d18f1ac548f60408254a47701d4050518f989248dc8c78d26a4731efc8eec77f041d463e65985c9078a0154017820f0eea1df43bb87370e961cec22fc7d100d6117c2ef508d805e1dd41074d21868a0d2461cc5f7011a0952612c7e910091f1e6629237068e0d243e385970b5e))) (q (q (ReplayFast.packedGroup 6 0x34646b28dc50b1a031c6978d4b00ee17a42f58c3f1b8a039c02840f5872e178403686770cf230944a54051884e12a407180370b660df43df875501ca0f443dc873b182e027c0b5924d24a219dc33c80512109038e1e885b3009e038a063c5910b1a356c1c28d19084e00dc6b285b3012215fc2c0849106fa1edc3ea8621182a34ec61d83d1018e1dcc2398477001a002c07a844308ea32f488d84bc81c7038c92840e5884e00dc0b680e5013d12f604881d7038a039c21980ed07c2250223ac3d10f6e417c2138037183208746a8924f01961e72221c57d0b021d7a063c3d1182a109c01b85b309220df43dc873b0f6e417c39b858d0afe1604356851b018e314468f911b197a014c60c821d06ee178492885df0cba17f4094867901c6039484240c787a230542ff851b0d5a109c01b85b309220df43dd88070f7e1d543db87d50e6e16442a386410cee19e440287d3018e110c2c284bd08e9031e06389dc8b0b16140dd46f18eca1bc223ac5910b1a11d24eec427006e1524740475f88662f5a310c3851ad616446ad86211a32124421380371aca16cc1be87b70faa145c23b847301de419403b83f3250617b43dc873b0f76201c3df87550bce1634048875f0c821b1c9268c2b1866309c7ba82f70026094a3afc67d0cea13842bf8511086615f43af89dc9eeb046c0b48e8188ba027a6a8c16d01ca33067ba809e8c43356c1c28d650df21c1c34c86211a1e346c689867b093e1b8428b8dc51a211b862be8c068a3f147c28e90848c431c1c1c286f90d32356c6b285b3006e3a048ac87b70e6e1b84310867b198231040298d5101ce4942660cd65198234c461b8c40998315fc2c08cc122363492370cd651aae0f3401b85b31d02456469d87bf0e9a1c1c37c86990c4249fc37085a1250e140c9248c4ea50f15fc2c08ad71a5549fe6ab857f0afa352c600c51709d63002740c4a9093a355a310c6211a76355c24e8dc50afa352c66fc517180d1b862bf857d1d01188601b85b30e021be42be84a922b21eec4039287180e151c2a48641181a298430f86230c421b84195927f19bd4a1e25485b30afe15f407f84870c3e19121c2d287251a356c69b8d690e024a3c68c8d4709220e12947c09108654a368938091086d4a2e28b928983ae07142be858117e211740768968a50f35a404881d7038a07342be8c99191a068c6488517250e307407680e711f94a1e6468c991ad2324404887010ab610dc1c25285806a0832941c5170ee54a06317927f81fa0ac21c9c62f072549f62bf845b17913dd67ba806aa4f712e421f927a9a9b488c0e281cd0afa449c6a6527b8afe16045f7c4f717dd49e602c85cd072949de2cd87c0a4eb15fc2be848121f2006c2d090c092c315fc2be858112c211c44b1527394461524592527181ce10fc4b1526f8afa298c2a48c08a4db15f42c0926b811a17dc20852698c5e0ac2933c429246d23ee07388faa4c71b6c2bb525f803202da913c70b0df2187491352378afa16042058409002648c62cc87c093bf114c22d89dea457275c23289eaa44f16044f2845b13e948962df90d2a42b0bdc19852058e021be436e51e38afe15f42c083a70752167c8f0c0190821477617b832ea35f0b541755189a4261b728acc42706f9455e38086f90dc5433e07e8120a127004c208497d92fa15242b089fea10f18bc32a460181961802840c57f0b02279c22d89fa822b433c08a4f758ea21d22666cccd00e1354627f8d5107ae3102756c48b1b8a31aa740c0ff090d37162bf857d1a9135de07e90869ad318b487c4d4d834215d26a4c0ff090134d633a850c99d70dc419f4cdb8cea43ea669ca6319a3151c52f4c9f8d8605941864c978e321a9c8c44c9380c6456240dc5590c7e206c6e2868292fb47844be4c8f8e5a1a82351c7290d45322e1ba8c839142177a63dc3cd0b66497a638c1bd22ad25be281896e98db01dc20f8d3498c309646d84c5d8b4a094a62dc75321011f7639686990fb71c1430e447588ea002c1cb475b86ae0cc21c2c46f0a820e1228ac6b70a6d0e1629b8517083e2f7a034c5b50419019e2fb840e801f010c02480470052005400980110b7a0e141c1800f00d2126c6ff80110026005401480690936019c73142ef84320a82033c01100260054014806909363c5c0088013002a00a4034849b206216642d782ef041a1df43a5875307ae039c038806b0012019a177c0f30052004c12e82591fae3da412982ed05ee3dd431382ef0541019e0888067013901a60348ec68127144c1b4872d0e1d01a66c7859b0b3216bc2cb8e0d00d2024a287c57302b615ea23cc5730af60fb60ad853e86d3144c332850a81273b2c7378ead0c4233b4207840d0eea1df428a843d0e6e1f543a58c511d560eb425b847907ae039c005806a80d30da403b8ecb1cde18840fc8ced0eea1e5c034858d0bda39fc0498e8101ee0a8439a82ed00a609541398e78812739bc67687770e761dd482f809318320ad415740939d96024c1eb85e0812739e433e80931d1901a6676877520ca07e4310807706d220042e48eab075610f420c83f4801f00a400a80130022143c0078d8f00d2383208bc5cb00a60872034c59b0b3216bc2cb83691d9639bc31081f900d23aac1e28055174e045c3a2877500d6025c10641178b921cdc4008c5107da10f42068eac80d3) (ReplayFast.packedGroup 6 0x1dc63746e18dc220146ad46e18afe15f42c08d69090243e400f85a50822212c2568cb9189e1b8469d484b995e311469986e1887e33b462887c90ef90dde25084951a7903d61cb83770dc235ac24d84a701ea330c6a782310de103d6024838d072e0e4483d926707ca1bc411881d7038a03b46118c59197a00b403b839701ce01541b2857f0afa16046a38481087e03bc42580f48dc31be42bf8707095a12846648d5704621b821bbc1d7038a35a44508d5b2446499c63c8c4b1a8e34dc0768376914335a4402c4951a8d0e5e2c0857f072d1fa61ed85108fa716d4904800b23e11f365f390888f87066456d479d807242223b9c0f3091e49623b2c199023d1d7e38586f90c391d560cd811e8e03066c2ba46f18df215fc38386e18d361432356d05f0e8919e607e8677807e0482320c03d2351188604082508bff1a5487d45eb8e9a1f2a2f4cbf10ab22fea2c9c4eb0a0626a22c8c2bf05591616021838c88ef15f42c0842b216504b664e8057825a11dc0cd857d0aea3594096847700ae08d46e286f90e0e104c21785850792484c34d85911a02351c6b5867d092e07fc1ba45919aca15fc2c085c50b9243ec56b8d288b0b10bc68c40578b6616c468c8d6b085e015a294c70b0df215fc2c08bb50c3a49f228fc3c1076e344a23bc05118a608d46b281d30df21c1c631822f05a6316423b869b248e31f223bcdc518d615fc2be904f18be0adc5768aeb08e22ba2096c7010df232748c48c9d00a204b411a8c7903a61c1c11782d3008a1be40e282132322166c28f804508ed147e1b08d6b1ab61b1c63c8d0b0a3b066419b412d993a01140288d650df21c1c10982350d3604b46af8cfb0cfa08bc67d81d30e0e0b4c6618b6d056e338c28dc0fd22de4642096c707008a08d40e9812d2322166c11782d318f211de38081cd03320cdc19a828f15b641bc00f82af061d04b637c8707008a084c11a869b1aca11dc6e28d010a3604b42a18c0c8a3735946b5867d0926303223bc1c5046a1be41b08045042615f46088ba11b8a04b423b8d050926302223bc57d05be27fa23acd370a2e351a19fc45d158907fe4508fd880a311dc6b28c9d196a01442d8851a80a3014464e8477196a15f42c081ff081216648c841ff83fe104c6b28051193a11dc65a84750a3a0de419f8d188a3b327465a84750f721cec25e85e1046a340433e851ba42635aa23bc05108ee359225ec57f0b02172c2e4839688ef11d4936841f006a312c1f7922900d111d61d891e3077a34a2239c053104d110e14b82330509107e12c8cd68247007c009812287e703dc150416d87a21fba028cc9d00a205b40ffc02b189505b662583ef1a6e01dc1b38d6502da1edc3df877f00d232d4022812101de03f439a81ff19d105b66258d371aca0fbc03b836703a61c1c0b6905f07e632d40228235045e34041698cc703f6306439a82b701de33a41fbc529055d0fce1f7807706ce07e42da873501de04840238d19083a349a0b6c77507e60fbc0228235045e340466381fb024203bc07e873f19d21e140b643f380d232d21f7c57f0b02015402983979a52446c663405180a232746b286f90e0e4494685825d196a011410982351ad6340434d9246870b0f44927433f808e08762e0905c82db0adc60c416b8b96177a096cd4b0cfa33ca072c1ed0e4a0d54850911680af15f46a686db0ae501460488d650afe07140e68581070a014464c8c8d1826068c650836700ee107c2d8816b190e00dc25491590f6e1efc3dc905f20ca1d343aa873b02da138410e805707ee164c2f485eb067e322488d8c7f183a014c1e880e50e6a3f64036821f025a19dc33e86790de2052219fcca11932321c25485b1006e45643db9065083e01dc04881c5039a068c2708057087e0fca02bc21d095216c401b91590f76201c3db873706ce304c2bf857d0a2e14746488371067e32140ff862321fa19dc33c88010bd20fbc40287e9072e12fc26183b700ae0e521cbc57f0b02152452c421d8afe16042e585c918fe446c644416d9942326464384a91aca1be4383857d192a1a6433d816d180d05ae6508d650df21c1c0b58c950d3219ec24f86e102db1524530416b82da324428b809103ae07142be821d183a03b41eb816a843b02440eb81c50afa16041ed8c89183a03b4938416d86d601dc1b3857f0afa0cfc64290f9090207fc2d080ef0036430460e8c89005610fc02a80f58e721f0c6284051870a02440eb81c50afa16046ad80511b8a34dc07a816d08820f6c076821d1a4630fc21f80e712be150c4b1421d870a356c0288d3701ea05b4220821d09260e5a220c57f0a150e5e04881d7038a0f6c69580ed189e0dde21f80e712c108766ad8d370a2e0244944416d9b8a1be438386990b0615f46ab8d3d0926337a07acd5b070a34dc6e28cdb01e905ae073894881eb15fc2be80f51aae352c2448c0081eb02446b2867b1a7a124c94540e381c619f433d8cf681c7355c3408d04818f10fc5f840519ab60e1468c80511a6e109c01b8d650b660d8c6e2857f0b0201dc0b58c171a96031c25483d1102a038c3db87bf0f721cdc82f90650e9a1d5439d83f707ea039428e80f51a46446c65f85cb00a6306410e83770bc2177c32e85fd025219e428f40f58b92015422080f482d7109c01b849118da1f341be40c79b8a30fa028cd5b070a)) (q (ReplayFast.packedGroup 6 0x337e28184f513e9336e17c82b0989f313c8e94cd78e8a01aa664cea312c63b22663c65d02524212661c01124bd32fe275899495a326642768ad08f93061c05b47858f0a1f2484a4cbd80fe061c05f498785b6261a65dc02d1b3132e617e8252995f067c05e434fa22e42841a74caba1da01aa653c67d2051046e08d8ca3803e02da243d1db090d029e11082d281471a542894003814e000c0514ca180623282560c45d1581328603590bb0fdd0a061408614883b107471d4c99810202ea646c3171531322608082ae990f0c348e68161017d1ab6356806a990b07bc0d04c8381e20a8263fc105055d31ee641837898e702241284c698502093a631c5ef22590a9e2d482a6980f19a460347fd83d21ff22b4c4910ad1206e389881a98bf017c8d04c5983c247a25a1c717168506be27581ae878315241e04365892a0d92351c3450d45314e2e58c7a989f140c8ea4c458a9e440a611c5bb184528de09a8a36987700bc0344825807a2092619c66923f130ae2b691c8984f077c8ae48158ad645521b1c56d230d09061b1881483fb07f4120434f8e4a0d3a02bc10d00ad30962be9054984700f41bc4c21840e081460ec331182f0cdc0ac830e82db16cc0b64c15808610ac89a4c13879e12941bd4c0d8a56103a603c5ab0b52416401383a109b930062a1909896db0ff406b844a968f19c45a3481b89ea206a15ec65d0579250e5b6894297f7056c29d4bf98e0a1bfc31d910897e32fc41eb83bd1bb12fc680083bf1bd12ed635d8bb4877301841d443b38772376c1d98dce9777071c0df81a2976b056c23d856d0a752e862f7841096db11ac234845712c92bb62e783aa95d71c34382857f026e137456bc05d03b12986230846b08ae254252cc46b08d211844ac4a37844e0b4a4ffc4f30a0227923fec34d21561ff24eec121034525ae0f780cf03b1258e25484af1d8125864b1896b12c20ef46e9496b92d6258e1e5896292d725846e5496387ae0efc7ed496187920ecc6ef48fb8c660ac242fc58101a6076242ec1e502911fc6101836d0bae429a3ebc85d10be16b21cbc4eb072d15a620d8517250615a43f887d691b713b446d48a189ee156c75c47d3943e2c14088899e8f9711c42a78eb08e0317dc04685710ade103a327c60b0b59189e0f08725238514a60458531081d147e040825289731bdc37f86dc88ef1c9c34c43f183e20d821e0c15107810f760f08178878307840bd43978e3a477a118c5c121fd03d6311829e818f031c6aa8d691a8e160c1cb83dd046212e407a810d00a231cc3af926718d249ec84040f5872e031c1e084b9072215fc64e80f507ca2efa1eec23107ba488c1f8445f8b7a48721f8c5831ab50f760638d5486cb03cc51b4231818e35541f883dd193a37140968051046216cc06383970a3e0d9462f8c6b18ae3ab431380f7097200f4897436587e20f7464e8dc5018e0e5c118839107c604b432783970a3e0d9422f8ca3195a11dc25c862701ee122c83b445f993a16cc01e845f0f6e1efc3dc87d50e9a1cec9018529249230fc61584b923f914a6272852888bf15f41bc837b08261c0422f464f8b660e5c28f83650a06480c40687bd08ee00f427b837a88ef3084656848b1029117e245849d1a810fc61cb8391018e0f7464e8cc7209e0afc1f187070df21a846aa870b0df2160430e8d010d022eea1eec23101ea031c1cb851f0b6600ec1bd87b90e761efc3a687b7072215fc1f183dd07e213b45df43f18e6e00ec2d980c7072e117c62043dd818e0e5c1c883e301ea147c4e64231846235a4688423184620e5c0638d13097203d428f857f177e0e5c1c883dc8463031c6898397025a32746538dc51a2212e42da8d13072e147c1c8857f186a0f8c0178bbf09ee13d441440c78462031c68c41198c5e193a087c0390231031e3e58c4b0b7a0fc46b480f5021a0e5c1e28cc703ae07140e680c701da11dc21f87d324ce068c63c810f1ab51f4e65587d3046633ba23bc3c5097a1604628895f0e6e039c236880918ae16d42ef40c78afa160483d84771ab634dc23a80c68f970e5c6258055078a16f41f88d690afa1604028875f196a31e4017907b08ee356c69b8475087e31445fc87cb08da1d34035484b805e42221f8c22f198d08c61cb82310b6615fc1f88cb484630e5c1db812d007616cc07a837b0f721cec25e8230900b1c748f346f197e611744b5423199b61782087c17111f503d61188d69021e16d41cb857f01ea129424c83f11a7903d61188d69021e00e42da80f5072e34442478d132112336c3bb873b0b6a12f41de85e08463043c01c80f5072e12f42bf857d0b021bc468d849b1a22120487c80ef003e187c2d284111a1e08c461a46f1821e16d41cb857f095e12946ab83f19a6a4902118c5b503f20d9402a90890eea1cdc39a880107e23142087c0f5021e08c465384af197108c63788805095e08c46644805846232ea378c8051a36129c3788d12900b12bc25286f11aad043e40280f5072e35a46888cad197e16cc01d84a51a7a08c4679810f187d201607a83970932123c68983910afe1b861f0850a821f43ec0a08675105103d607a859b21f216f46a3849b1ad503d6086839701ea1b8483d92670066312c65a8055078a0d942da810f20d24922087c5b503f212f40a1810f21121dd43bb87350e76178433a90fb1a62) (q (ReplayFast.packedGroup 6 0x262a519ca33063e0c545464a3394120c4c5194b55829e320252ec46508a629724ccc2dd16a9261e54289871331260671a84191f3525de4bb8980a5b32f842ad8a54a5af38ec7ab82591de1216e281885aa5ab0c5418f8a8e8d0b1c7c34283548e171c343858a93a3b6120251aca93142a0c4c51a497785be25da969c017004202fa968c1ef01d9308e386870b18454b3e75884971d410f760a8854907b94b362dd8ceea5671c8c1aa47418b761d027acc45b174926d616d82df13692d6e5ae845b16b52e5e1018201046d2e1e1e58f5897032e1c234845b17012e1e5c38457172d2e3e5c7846925654b2e2b88c7123e5228608888a0971f2e3c2308b86a363076c8d852c988ca2722963c7e70981301660284ed13ed026604c92c58b963472961c3f908952a4e18f831515254b0605580b120ad0bbe12c82ee9e17096478552bf837e073c07650e38a0627227e0d2a907cd2fb65f68421082e3eba5f6cfc1082a3ed2518c6a702a21554293498194620b644c04b6b96d62fb26f4c5cf1bd131fe1868c7f0611436e31f84f50ab21b2a7eed0e31fba436c2138fdea577249422b892093fb27f41d947b388ba2e02342c7b30d09451e41a8af680b3016410f45678ace451a79bcf370b594ac61cc84de8ebb1d74407481190221b2249ed2bb127949f695880269cf71c34385927d1cf608b295ec19303e94aee232893892830424242493f913e247c16f88e6926b45dc5308940926711b42338b8e91d324d447482df05ba24ca49ac93f11ea0b6449a52b992620c8c47c52b7874a019295ac39d00c90fce31183f292ef25e416d8976a48f11a492352b388ca2dfa958c70d0e1604046ef52af8a263e92607cc0f0a0613ac4fd52ad898e0f82955c5cf075d4aa61cc850ca54f18bc15752a581a6112a5b5c46508b62f6a4e2c0cf00c926e64dc82db13892d5e5b58b56a54700bc848820aa4fb017c93e4ddba5460f5c1de8ddaa54737c41df9002a54307b40f081e712f14a7e58e8547162d4a764ce8fa4a53715242ad8bc095631c8455852998b9e0e9a94bc0cf026a0192949c5972525474e00e80190022089c82b806486e30dc48e94f398b963ce294ac2df134116a607e85a89a17342c22d846517154a4e2cc86148b5347b42d482aea4fb1c3437f870b0dee49f2948c5ef0819435631790d4a51f01fc03e81d8a51b010c05b50838e1a1c2c926918921054a2e008801301bd4a1e02e83aaa50717c4128527f8112076293ec5d5045949ee24c8240a4e3060405f49f189d627c2933c011003202fa012c02500460aa4884525f8272478c16a435189fa1c7c16f835096871aa418d8b428fe70b7c27e87f2a4b300641d5524f824e0b52854c55d0a8e2c9262cc56121523162926c5f1049d0d4618f81110aca0d42923c45b13950af609482bca0df010483752418dfe1bdc36f476d82221db2914c20705a9482627b84f31319480e23591a8951716842d2861486a3076c54583508fe704440f283230ace1fcc545c7ad0f621d843b58a8aa3fb29dc2298a74a3f3280c18a8a6e98e70c24639830aa3d33aec5074e81a3d20b5242ac8551d0226628f8c129224547a60e3830e9037079c40d4d358406081c1674acd8be21882558c1db0b0e1fe43fb87610ed22a2e69a81488c9f00bc8488c3a8a0b183c327441d9f8610747dc44fb9d6a122c75244f989f22ac44cc84fb159913e627c850509fa2aa227cc98d09f2264a543ca9705b22a1a1b8c37106da135a542ca851515478e10383710c7216b242ac4f51d02264a429c85310aa16b28eac189017d448e27b81e70222448c6c350bba17626128e9d05909b91a2631686528d0b1a243758684a393037c0ec51c38ad614f28d4c90908ae24128d0c32b0dbd3aa626e8ea909ad462604282508ee31e8c3b8518794e20b7c4c2516f81e6043a8aec1e7103618fc3768b42a2b315c4371417d822205f28aac15b0ada14f2897c56f22b5245e2298916a2070bdc1274add88ba119c56e50ff803e006c06f50f982720b52097c12f098543065158111167542ee501811114f142ae236845b121142a68548586a143015490390998bd601aa840c329056141de38b85590b0d41a623884c296d70b7c16c8b6aa0ab07bc42f4ebb8ac20c8c1a74ea9826612121dbce9f1d520edc75d49dd803e055c4ee5049838e0b5239cc7470e710af614c82bc97fb14f429b815f21e52fb65fe845317d9131632d84c4a003446c1f04c0389da300a1bec03d06f93f6e02a8cab24a93dd63c0813a9d5b18847b34e8189ee140c5664ccd805e33326f4c3990c29377e08281d89bb30b645364d6ba09238d26afc16502ba12126a8c02f18760f1402a90909a9f04e41694d4d879637ea6a5c02f006a35fa6a3c32b0dc51d0601e87409a83140c5684cdb820a336a611d1db09091d063a08c2285df00d462d923a800700d462d800282ff188c177417d82fa06b40bf4d3b8072083269ac1b302f112ce23784b2981f28042768c0e9a672ccc22e892c9a6327245bf82df175d34ae5c38b5d05b2274a694c19f066d349e44f88e705ba246a68fc89f15de0b744d64d1b9f5636f41e88f909a1f10bc1c447c980fe1f2266fc56b0db9302e66f8a0109ee302a685cb8f08a62e5a682c165061d33ee85d807099df014c65046e78dce177a4b2c96508a62562671c34f1615) (ReplayFast.packedGroup 6 0x3e7e2d985b720611de62d992e6841b00d4106877901393a267c58f9f09323a229b1c419201d4d8672c841920154d7e2cb83ac9d930814764531f8e5a0b9c3504ddf868e04c46ef93198cce0b428c2d1a503413d6e7ad8ef904b2390a2e0c0490b820e2a809c2d9132d261e1a5898694a3108c2108e5c89f70e5c75e8fef0932404a1cbc4fb094a123c7f3414b8a0611ac3d6881f0fce1d8416f846d0e3a13140959319072e052c2d88055263d0a7e528856117c5087e2e582b70bc2202482f8797043e002c14f5175809245d2177c0e705dd02e602180b8950316d461d918510311fb62b081e10d9519e66a0815921ca19e40d246eb8a9e2a02374c6eb0dd211c426185270fcb1fb43f2534186921844387513983c244e20b1c16326814d769ad861ca3671bcc8d9535b8e5a1ca43265359898e143299bc5130a1a0e6499b5357a0fe4d564a09074a6a70f6c9a1533f88924cfc8335337a66e113a9a8c39907c14d3e17283f0a69b1aec2d684030a794cf61cc933ca69718ac3168bfaa68f05948b98483268d4d260b293478d860c2a9a2c04307360e3241cc6650a0e20e29a1c5bd070d4cee30783a3089d0dbe1b785bd071a0e1c00b933aa62b1bdc37a9314a683057c013533f8392111c29f533d89b2135c0e78705089d4c3698685aca6770fec2d653398892112c3829337839e137a516c44908961bfc516517382ca45ca35dc6bb0d7e16b299ac60720cd4cce069844ea663011c1c6532f802e008c08e532d808202da995c60726531cb430e53278e5a199434c5287888e4a1a992c08301754c8e263847ea2ef01f404190669e6f0dac1bf8f36974b00ac03543858b96014c3db838520be448210ec049043924d649a917708ba2e9261cd24d1872419a990c6490c961412898c3470cce1c3a033c08d00cd418e0319062a1e3199434d503ba07608b2831c5d7075533de17f90f099eb18cc156494b8c7e227a318c6350c621c3a3b1d06324a91cf631586290e1d05ee0ee8325012a05ea343c5bf0ca9189635c830e8c331a9c2a686c88bbb032c898451999ee33d40ec40f38e4a07b41aa87ad103e196c343868302561d8c2ee82df0cb61c940f6833b08b6186407283550f5a1ea43b087e710062174262894b0c4a146407980550e791d8e16f8762a63f1eb43f384c508ba495483187d0a63b198c33085aca6371c9c1b4869aa633196c2788686a62f199498ac3991072073c227476382961d8c84f46838256196c38f83550f5a1d843f3881f10ba252c24d8682898b04ac27884c486a70a5c06e861306a53aa635b86b30dfa141c23b864b1d520e7c85353138e4e1b72988c399233d4c3e16f909ea61b0084207530b8c9211da038c4d300c20eb2037c66509b90006038800100dd4c262cf85a5090a006c1d552dd874e4a648d1c5d30e1d45d62e0838ca283309435b91a30db9407e24884a9203d3b26101828486a71134578828483d307a41a94759807242243ac81128d0b07a43424d459fe612547f247af8c5a11fa3d1cec91ff51e4e35481ac85eb29bc6a28a82836b011c1c441b184660b520d6c31304761c8c2fe81ad04de06c40da87ae835b1e4c3c887a30f520bd40d69140a25f031c6b24c0586da3012532c55b0a862992609c02d1825317e0808c5e835f150c0d742818be20a026e6c5bb1b9931a62f88c68a0a31adc8974d4f8ce2353a619c133186530ae35f8c2a9a830cac8ba47e386da1f8a65fc54101c92b465688d41197d30162e785ac96df3e442118e3493e31c742c348db806a2dba431d05113e230123ebc7d711b6218a3ebc50309d61f5a4f8c50313e1264e4c9850115512b1e4c984ed158d265627184f7132944d62169134a5ab2a6496a8a0a9fbf3c4c96e8e5e9c9f393c20c84231fbd393e72184151c9d497e92f9074a60f11a4230845717b12fd622d8bf50a062792982c399168d4c0e40e8f31094a122c75b530188aa2eca5c4c5bb007a2e2271ec49b1c793b2680f84991d914bfe20285749df74bfc77d8e70a5ff125c2578e6aa5fb13d44f64c03980627d427189fa980713dc60142818ba20a0297dcaaf08b62a9a277caa9132613bc56352f984ba38a297bc5b5078a015484852f59dd238d412c8f4ca5e73d8c72c82591e194bc6214929093a7491c4e94f599eb22eb2633c07b18cd4bbe2dc92daa5db123c250901a9d63129c24f848d1d614bae51a8a9e9e2304e42864f0580a61ab2736cf051cda126c7884acb9596116c55f52e997c2116c5e952e78b6e3c52972c42f0db94b8e36f92230dc54b8637f86f720f61b726f6c5b52061378e20a8de29b9b16cc7894d918b6a16ec7fc4d899b9a36246c584971b2137366e684af093237b26e6cdd70936373277dc4991e11191e31186469de73bcc734849b1df54b7e5e1845b1765438e4df84f717052d5618a8b549b5f118423488ce9b5b182c85192a49773114c5dc4bafa1c62eba5c3cb871b5a0f246d74b8787ae2e1a7dbcfb71b8e0f246df4fb787ae0f2c7db485ba0a2216a4dbc2db136d4b7612c8f6698c335fc6308da0a5b7014c848c02f2122422293ec4450181235e77c8f5b04ae3ee242dc85b11ad33ee3f7803119f548e612b8fca9747081c93e49418c7225025b7c07504b22e8a54bc0391b112a366e48fd31de23ee4018923902d928ce5198a39152e0c645b74a85950a))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac7a9855b117244ec3d5878d04c11656102831904024b5a0d6c82b040e08140ee90f710ce0814427829310e6080c78c85fd107a0a3c4358dab227606b402987a90d5e1aac14d8791018a09ba14dc20504023b641038f4b04063c640fb8f551b56172c2da802f0ede165439f878305364482415c021002e02dca0f8201040a4be476e46cd802e008405b8207040a077487b8201062a4b5a352c84908ba22da0eec1dd1126230c43b884f040a0aee11d8f5685730a4c46741dd840e0814183815927f2228c0ee8561057107761038205060e0564a10809103ba228c38c814d06121a944618c81218a079442842b98a8e21c20eec207040a0c1c0a6815920924fe446188a310ee506442783410042080c00b88bd114a21ac2aa82bb109202dc0ee809522d2387c15c8e2a857750641038205060e056443588a327f222f42aa9049114a0c2435288c304063cb446182051eae506442788c311460d041038269052622fc38a86cd1eda0aec4155421918621dca0fc201040a4b5a461c8a310ee5064103820506420c9446193e110d5238614988e085770aec401541d840e080c17393e28f9f1f3c633485983da079c42c524f8cb2493aa0dc65b100541261038203040a0c2418386fd20915066147829128272274236884491b3081c10182e3111f0b3c16686f5037e0d82433c87711260c6443347d7840e080c87c85ab0b3a169c2d193e30fad213e447828911b2504c22e828b109d505e2a188b8a82b008c00b8120a827331c14588d0a10b0bcc15c82bb210950462ad8884a81f1894197540b8e52187245dc85909da22ea46cc88f198e2136236845b1099235646988710a8621ba469c5490ab6234a18ac8d510ca0c5443d48d586260c7c4344861a65e16ac01190f310e6235443088d928162372a06c5ab0b3a195434c48c390fa230c18d88a69d93222c45f83131161331e06e86131d91078e0f1871b198d1f963f2910ca81704443e553f982ca4fe2a04c3f91619501e1b58c71015e4692a02c6132521500e19690c6a80316ec1e592daa7ff0c2c18393fd8bea188288ac36b0e5a4452981c68b0d221c3a7d0c4ab09323e8208ac03b02293cc623689269d7f1c1437b86989b9711b42328906822b04541bd481d9e6220749818ebe87770ecc1e383d50776372a7f1c4a3091a3f8a9fdc49f093a12247f453f9840e0814361830e83bb077c0ee8848a7d314fc29c86b70af5225e98a883a8cbf31c40d0436ba7d20dac44b412f8cbe04ba9fbc72d0d354fd68328c668f3f1e7c3bb46cb8c7a1b2a9f9c66705a54fc638b8586a2d3030c8b4817aa7df0c9c1f847398cce1a6a261c471098606cc883465d8cba1ce29bac41520193f0e0a88553063e4dd240dcfb9082a3f0a39cc2dd10350db639c806c825f11c4097436b86d60db41f0481190221fda9f6c48f1fc54fae2448e9ca7d30dac1b68960a7cf025464053e5839a1c3a9f1c667059d4f860ac830698b31c5c62c53df870a05b298fc667263d01662e680589d7f3afc24c9014a7bb1a6c9edc6fd0dbd4c0e270930283730c6c0dc53d983e20cb487a53d7838e06fc0d253d5a02e126476053d3a0223fac24b9024a7a33f3c9e7cf0f04ae3d929e6c60708914f2e1458250a79349a441a810502494f1e31a847ea64f141c99353c5a2fe06d40d153c38d6e12129e0c4ff0a06268252fc5450abe155c52f53bf8e4e142c35053bd811610428e4d28f2391497e1cf867124bd4eee23688fca77343044d653b78e4e1a82560cac112194ed677c84151e054ece0849074a7632bbc4d682d916154ebe0999398a75b18b424253ab8e0a1bdc350440781ae101a6c8cd911b9a3be29d4c6490c9616b29d3c4671259329e653902685cb1cbc1725153a2a64e9c74884a31d314e9e25284a71f754e96281834ea7473a9c24f8ea0a05340a475e84a31d9540a625284af20514e86128824d273f17d4185539d8ba619941d7539b884600dc1bc4f759eea397a9ccc66509b54e5e37a82d4814301dc050539581a60334206447d86da0e7c099847c922f2b7448b53938c460a8223ec4db08fa16b29c8c037271f16cc2e58c7a880f101c83346418b7619029c6c83520fd4e2e30392aa801f0e240078386a713116c58153878ae210ea409c6c91026186a10fc623043d43e633890f883ff0f440ff816ca70b0e6499946c18d820c3a9c1c5d7046641fc1165381a1da17829bfc5f30a5e103a2fbc08d0bee0942924c631090917ae2f59248a6fb16f432a537b8a5612127e8cfd1095e3ed28a1c3152285451e8a3907ea2b31cac19691589873093406b8c38a6f316642d2865495fb16f41d883869003069491181a084372bf45878313150507ee316865481eb1e5c0fd862301e2200439a821b01e94dde2d28484a32715fc8c942b38c660aca9bac09b19014dce3c08120a45707bc0d24a0196ae28024efc9df245512d62c384b50fbf1f7c3fb5181862a450c0a79180a6e30ffc5fe536f8d72431a9b6c39925494dae02985b307a249429b4c5970b4219529a7c72f269d49fe126808524fd0b9617286670d4114b6296847ea6cf2c844a58b2aa6cb250457b52e7913e0b7c4d151c183ca4702721c4251c853dd62118ff89c533dd40ec4b7b9c36095c71449af884600dc1bc89af013d2a165428abd062e2a3a542c32106262dea4c3c9871509) (ReplayFast.packedGroup 6 0x24d673182591ed12366276845b17dd234627088d108b627d460584e3273227ea468c4e113ca138c27a89e7273227b226bc4d702661362466c42d195d1bbe0b286c3193e0c2c2fb909722e509be13786ef231922b61d689608253504c09487310de61ca43664129907604a2441c6b719bd1a76332869c90db417c39d8c19056a4912426d0f905d5211675c90371d411a961ab829682532114094884d10da0a443524129908a2134094886d88ba2342094c129108a213c06180c5062221b419588cd110622b489d823b0f521e4489e940a919b1174422486d869646cc3664129908a008400b80b7025211744364129840a081c1a580c5066e0cbc312814d0042169c9fc8411025210dc2a080c50622117439293e7110504a6233845d11990166094812b00b122fe2b6815b117d234e4ca8ac6919f018456b48c39116068a45fc1ef21c122de20785f30dc522d606d8026916307ac86d44d789ae2d1c33482ae915f1adc36f48ab80fe49c2453d14720c6353a3c2c7050dee1a6a2f2c0ab01d9178e02389b080b31e1402c45898bca16242f148a5805a3352451c5cf23451f963f2812e86d70dac9d4489b86d64c3244cc36b26991aee1b586ba82c70dac0b1489386d64612448c36b234d222e1b591a491130dac754488786d64c72442c36b22f522061b5932090fb0dac5d1487b86d64b0243cc36b23a514161b5850490ef0dac5fc487386d647b2438c36b179d18361b5860c90d30dac884486786d6430a42bc36b215d06ae1b581aa90a70dac853484986d6415a423c36b20b1009e1b580268b5b0dac2d6484387924e6a420c5490c4d20fe78d82591c4905e60bc8434907b19942838c8e9057072c9f2481d875e200e28683e48f07078462c449f893e3f8a3bcc06327051dbe53089348e7f141c98b42bb84ee0aea366cc21018909c62d582708a5b18d429646af8d6e470a355c5bb0ef117462da879c8b53198498544078c16101a2cac36b04ca213c88c45679b5a4cca18ac34b12ed0bce0ed8566857717c484142a7840e16a214dc3b124050a561e290a084e319ac15341e3894e4bb20eec5d11cf506b606d92b4804716ac01190f3103a231a0bcc43b0ada1042062c877018a081442782bb035903de8f980b318e103160628207040a077487b80f704e20a54059817906260a4c0f14179853603dc062829501660a4c0bc4295852a081406281dd01ee081c87b829b1652099c1498ec885370a3c07b4295818a077496580f684e303dc0628271110202cc07b80c503ba09c4965888084e303dc2328293111509a620981a9034e412c7ee91270dc9099e232845b119907de069906683c722c423288aa836f2274232889882f322fc23288b481ef06b407b831310ed03de0bc81dd01ee1ca406281b7214a22f20dbc17910fa03140ee8201040a06dc2b89417279d06de0db817908ce22d20dbc179035a21241898842835b081c10281dd21ee224a0bcc29101ef081c10281dd21ee03dc423846d116103de06281dd035a1cac85293d9109e0d04422889d1136030c2fe81530d620ba4171889f10ae078c44840c5818a081c10281dd21ee219a062c0f710ca0784103820503ba43dc43d814f018a213c1a08201040605e47668edf04d2099c0db888b0e42421443c88d9062906de103820503ba43dc43d82011dbe0bcc42782031d9a099c13481b710f21aac4278341040e080c392913b0f621ea40dd924f100506de427826704d20d04357417981ee21940f08207040a077487b887b029e0314427820303ee0a6c78e82f30b2a0a540f9888b21ea17f439082d7282205e43ca8271036e16ac2ce85a70b462214891885282f31e9c3b587fb0e420784103820503ba43dc43d814f0406119479581790b0e22042b588851112123c375459590fa213c89d87a90f2203841018293111617f413880c908d24a8c6d3429b909e0d042d5859d0b4e168c133859510f20a3c43e913b0f620a6c0dd4595909e099c1478315840e080c87c8887109e0d042d5859d0b4e168c43e913b0f6206ec095885283ef03dc43281e1040e08140ee90f710f6053c06281f7062a3db442782691086030c1a082f30b2a21e4357d0850e4a1aae148887c8b2b213c1a08207040643e4443829110fa1c9489d941d0f52506c446431584063cb214dc12910a503de06280f7040e08140ee90f7109e08ec4348021002e507c04880b725a60a6c89d828f114d0a6e103820503ba43dc3d8876b078222bc35b856b0dc61ca458d88b108b622b207bc207040a077487b884f047621a41008021002e0c7c12b825b114e0a3c05b8e1a818b03dc062828f052207de421846d111503de07b80c5040e08140ee90f7109e07dc149887d107e21944458315230217f414d914283ef081c10281dd21ee213c43e886510860c540a780c3227644fc3d441ad909e099414b40f7818a081c10281dd21ee21ea062c207040a077487b884f0b56008c10081f7040606b44208595114e0c54366913b1e323d2c76c80e10f521e4430088ad052622c42fe826f0192031423488a91b5600bc03587450e6e1cd493c80f71e9e3d441cc90f28b2b081c10281dd21ee0a3c423846d052222c20d6c82b051e06b42ca882a85371ea435786ab0f2209bc06480c50535165618c82930b2a02449698afb0e7e237445e872111a62d5239fc20503ba)) (q (ReplayFast.packedGroup 6 0x145c7d84b9f842a1f1c0ec88490eb9298e39386de947b07240e081a4914b1bf4379869a8f7f1efc6cc83d71ded1efe1e483cb1b3d1d360ca818903b1045608a8321063e298a08acb9f064a28f2005c4a50286304c08a87bf00161d34452405f8102017c56d457f9e622cea25ec3c51fb5017e04084bd031a017c2bf4c418276076261fc4af0c8130d64438474985f1cf42d64c21845a1d740ac92668753133c1d44c178b6631ea5fcc0530b9642325fbc03100d61d1420a93f497df1e0405d4beb8e5a437c98f8be9890e08b2293c0fd004d130607580e903b112fe3fc87f50fce1fac25f84c10dda06cc29341fb8b7a07ea5efc92711ce044447c4b999c3616d472f4243848648ea51dc8530db90c5618a8a3a85370a6c8d44b67908e137a553c469154d2d5e080813a940348b410549b996ae26e45004b6597320b645b34aa788ae2d9214dc29b08ba2a9a5eec2f902cd1e762dc879c97b700d462d80a097af211c26c40a1806a0282319c633055d2d8e5b1845716c611a45994bcf9dfa392c12c8f5c977f17cc20845338a6620aa3d9c7b3126d2e8e35d853c84ab0c1412a4b7784ba3962200c1630802023a5b1cb1908b62c4a0b0c16102ba009a5aac73b0b11135626a91bc96630b6416f8b62963f04c40854ad790e603b2569cc1706112b261478a70958f07bc2c04a9396ee10d22cac5950509298613985f68fa316c4848445580be016c0ec416d9d2e37247df8055078a296c3a2874d0e8e1cdc3df880f0eee1f442e88ef102da08747dc416d9b920f140b685b308aa495252dc055078a0504016806c94a70c040ec4a4189b604cc09049fb93f6290475b84a91d39290624884931d4d27ee9678ec493ef48d4173907e939f090407247ed8112076218ec6a9063a1fb24b6c40d081617cc29d496b83b2222c38348cf8cca141c350405180a2233a451c051114524be028930291fb014467a48fb80a2472247ac051249123ce0288e2890e301449b9486780a249fa159c051056520b60289340905301446ef480b80a22a4a3f1c05111f51e06028928e8c630144318473d80a21cf23b9c05125b91d76028903a8e1f0144898470780a241b237cc05112d51a8e02886a281270144049463380a218ca2eac0510fc51636028919c8b0301448e7457f80a221c228cc05123b512f6028882c89130144405448780a2175223ac05110cd1106028909a87df01443c0437d80a21c3a0ecc05103b10dee0288631090d0dde22691be856f014446783aa8483475c4fd420d8bee452a0ebc58d07e903ce16f80f283a7259c5ed845d12b5015e0b7825d0419014602b8cb5189600bc0288d65097a43ec22083b10cea3472028c0511aa907363bb873b24a90146625837d0cea0f5402b86f90e0e359434c84bd1ad2073465680510286123c91341cd805e34720e2c4e309ee273a071cbbf09da2732063c5b71481015e06382350afe071402b850d10c632541bb8d57188200b46b285b101c620a44fb8d25093649d469e41c5818e1c1c11a86f90d3504b627189a8818f359411a8d01046a015c09681c5039a312c063812d02820fbc016806d0e8a417c60c82b7042a122467441cd8afe0ec48ba850b08e9071606384bd1ad215fc01d85b3038a30fc3ae84990a1614341d8837a838b16cc01d84bd0afe0fbc1e88581038a143433a8fd9101a1d2c3de806d0482050424c8cf2838b075c0e981c5039a146469e838524f51d7601d8c2f187e3104629875d0ee5191e31085ff8b32434a2c9c5a10ca50dee33a892f06f516066b283d907de12f42bf8c9d114a164c9c0410d803e094a028c10d1ab604b464e80510eaa315a275c8f309d623d22bec385048112262df870703a60b4c31782af002a41721bbc1d703a607140e6837688eb344c1ec8c34882f16e4323437d8afe218a1bbc5191882050464a429d853a16ec8be837c821b11d44b6810d0912125409685ff1aa904364b68d69021a0ddc68884ab082d0dde4b68d69021a0ddc20bc11f19210dde4b685bd021a16046b4841706ee30fc2be8c6b0856010c697838d087e0f6c691457d83ae07142be809102e2039c076854311f925b6529810d14b625b49374a5b8a8615f42ad855914d11606530854f0afa16042ad8a5a94c315f42c0854314b525b6086857d0ac2334223ac10d0afa2ce42a48a26821b11d420b8541039a071408681a3016615f42a1892b0a8615f42c0845d166111d620b8541039a071408681a30166160420fcb2d08ba249a086c47512da015c6e28199021a107c944410d9b8a04340288c6b0912124c6378c7d0bff44bc2ff925692e3004c00f812092db29e42be854314f925a65678547159117a62ac854315a511d623a8541039a105c8f985810bd2150c2a38bf708ba25b22f4c57d0b0225a422e85e892d325a42ac897088eb15048ab441f98f211d4936841f19691dc63b8918c8ebf4b9c58044178ebe105a3b7c2930edd295685c89db09ee2f72529c5412409105e20b857d0b02294c22d8bd70a862f4a529c4170afa293e5f4854317c127ee4fd8a570a8e294a4fdc5490ac22faa4fad0a91655145e28b849517bd279e593845b163d2656527845b14a9105e4ca841693cb004492e4417882e34da4cac57d0b0242cc91b8d19084e31e24bbc4f51b0d20c61c483870022165c1d544c390661e9c41887e70985) (ReplayFast.packedGroup 6 0x3fbc2118e589fd710547cd4ec5893a3b125e9cbd308ba254a689cfeb1a264e8a7f5cfeb1fe212b474f51a3a3463a0c2478f88a327464c7d34ba9852604a45d44ec589463b128d1c48b094a3a1a7decfbd086946761688d3510913e2e7c5820305993fa624a8e291fd1464e2108f90a30b18e46af8834910b34d44425083a10646142128e2ea31b04140ec44f389e627628c3c0c510e546168418f8ca21f1b9445785749e7f211c26d4ba990d230ca52bc1e7138127fe79f8e0f221e27ea14fd1d1053d23d628c88f4853f0a7c2ac855b14ad228627089ff13962ecc4508a4493b72ea4274850113b52ea65d489c8a30319949db517da30e227a6efcddf06f9450e541914314e126264c4898a9337262c4cd8ebb12e545ee39486e2980f301c103830ea2eb022c2055169815202bc013515d869e2a82898d1311315455e54c8abd1d76282a563c337158e0cc28a3c1371121264e9048992a2870c8c501513f8d7226ca89ec6ff0dc526264cd8317131144c64cd832312e544be0f780b301d944866e183d71f91447e5388a831d76280a88cd40f066d442684282d2a1f747bc24186c2890f1f1c24350f58fba192c88a50e1830e130286dc98f157a2a648e38ab6a18b187441d8ba0954731c45518436a187010c7aa4aa38bee0c3a550caa113162a8c8ae8a9ca17316c45fc50b39b7e3ddc0a08e90a15f058c29c4edb9c2e096c76d4e2784ba095c7134a2f943e0c845174f79818a501c0d24f538632287a5c3cfb70f7e095c5c34ee39ef236d477192f71f052876189831f143938e67a98e3904b23bba853c3471092009c0ec810505a942862b08a46a13702cc4fccc711db127ce4f9854713f13cce63881c3217e3cca52fca5f24e5421643d92be9ec331e42864e018a1a0f9a6d6c03b1c0119b63368dac9e173d847858e54a10710842118e30a0db0d140ec5059818a0dac36f505780a2394c15b50498e52187437f92e29f633ec46d04f1b8df61c3430e4a698a8629a2769cf1b1da51b9e2e586e718313ec67d88db0a077211c0218c78907f20fc76947db8dea1f6a805c59f075d3f8e01e938e8e9f1d3c04f4fd98b6a3f627edc18705f20cca7ecc02f1fb52dee96b8b7b04b6097476e4fd58b2e447a7dec4110a6210ea1dec3bd200e0f5c6f043bd877a0efc6fd4fb587964b327d8c2571b913ebe91c8f629e9b3d3412b8f849e373c6c12b8f2c975313b45d44f518bea093a7a7c0e51601319670d84191e052dde7e58b771e19275612e8e348ee7227c28189a2875327541a283a9060a1dcc4978c7b21e10ea602883a903b12e4e7c2825b1e992dc62ba88af0af50bf65b8834705fe0bf47a84b91a1f2418c5a34b71868e093c43385f51e9d294e1a3813914a641fa5a8d07f13392a165428b7106362e4a4eac24f049a167c92c49b38e521b7a16dcb5113aa26cc16d89be96bf199409d4b5196a20b6416f8b5e936b319416e89b513810b7616e8b909f27073c8334f8b92de0b4265cc08919713e1e0a084af095a37427bfc1411bf212ac6eb4c338bf216b2603c5ad055221ca23ecc0708fa30ca7b8c73d0ca53b166898ec4915700fc4554f6f8836402a703d3b320fd0fce2208e0684333dc47fe8fe719ba08641f94f6d8d7a0c3a682c6fd1a0932b66568866912302a44484f698bee07da17fc5f505fd34162fc896e8d871b0c6824f578e5e233a7aac781017d310600c8c409ea307647a7c2c706f93d2e0c3878111f6004405d4f3380a20eba17fc2ff049d0ff61fe90669e63114c5814f2ba71a41d278ec4cd0a19135626a844703b131f61748c7c9e3302545154ef7888e23ea76fc05107593b660f781a29d931bf417d82d48ebb121c3ae4ebd92da3f72598d23f055d1b4e3698b309d5348cc0e08ea89d6f2ff423f4ea9a312167c3ae4ea792de0df274ecc7903b1394e72983e09cf716848794e5387ce141c9554e2b8e4e1c3a26bd09709ad32d665a902e9c5312ac4fd4e0f93f612bc79f410b8216009a703c6bd0b59377e8c9866d0b5937167f88f8b1ede3fb410f8f329b83247c47382d9123536b61cf85d89b57119c5c5c45d1715369e0208c9891d7079c4754d9f86d61e126b4c2a9061e1b0c23f4d658692228c85a4c5788b6257a0a2cc571b1e05146f94ca7a3ca329a6adcec71d4a0f446c74d57893212bc7294d558c6234f628c90f296a7381470784971c0d2cc636c837c85bb2cc416e8b529a6f065c0fa4d2fa33e49aa692cd25095612b47c94d259f1a12bc7d44d2389523a2a68cc4af095a3faa689c4a5094e12847fb4d1191460eaa4b7c66f0cd616b2275c96f09d534060b1853c99eb133488d4965a15a2592679c5f306f933a6324833692cb119c4b24cdf8fb21a7a66ac36b25c13346346869306f932d625784ad1fe9310600f813a8b1b16340c78183188132be17e832e995b0bf40ec4c9d85d631ee347869706f92dd619289c689ab018426a4a3f810a037a340ca3f06322dd233fcc7b0d023f5433f8fc88d0319f43408fcc992b18b49914c91992a32446e34c9599220efc7de416d82da3e12648c3bd07ae370263ec8870d3531ee7c38f830cf63dfa10fc67d0b62087a63cc3e1099e0f9a637c3e126b20f9a635d06b1c9d316e04093ff0499316603f80b698af051c0a08ebc98a701fc8ea416d82da3f4a625d3e90ae9304e7d78fb51d22))) (q (q (ReplayFast.packedGroup 6 0x150486c817b00a246f4547417ba54205340e382d3130e23a42c387f70ed2117418a91c902f62e6a86cc293172603947cdca9b08ba240a74ec29303ea08dc3ed8f1b137a18743018f9b1fda1d7c5288e4f0a52482498180871d393fb630e8603086a3fb40458fbc9fdb0f8478d82932606014463c91bd03b13e6e30e8603052607d48d98f1b07ce2dbc5c98f85223e26cc2df86530a1a417486c8c7900264a2c96a8fbd03b10fde11b828b05220f841f389c70bee393c21a8f9b07ee1d7c95487290bee10d472783b10c2e4c3454290411fda4af602290ce9fdb26f414981a90a82039449d43f7851646cc30e9283249a004c00c801f011238141858d4f07ed3e6e1f083e72552271c14585f7086a393c14883b1137a1d7c14585f7046e0a4c30b930d1f361ca4542857b139f452c4e7893a9f3746cc30e92830026084c4d98ace951f3d840ec49c7852608dc0208a8f0f920a4495e828b1e360f844e38f9b00a21e040ec88fb0176111c2184f9b9ec20f9a4e3c293257a01043e483e100a2067c4e38c792716502c19b4da788ce23a2547c3e7151e369c2864b7386360c845b94da78522353c4ce4a8f951e38026c2cfab1f223c8c6c2938e951f08dc148828b151d106e7c88fa708363e6a547c04107620a4c094861707ce3c6c8d983e118f20e842638399138e222c98588fb1b4e3fb40ca91cd261a45ec542ca85151d4c367c18db51eee3c84018938ea6170a4c09480411e36271c8d991bd015a215c0ca843117f617fc20849c783ea271a981c61d07c201449c550efa6ce3eb25c5cf07093239ba4dec4e105222e2c4de8c4f191e4c7c33284e915c93fb65b7879f00824c925c5c9bd171613847f68c8f0cca038a7f6c9bd189d271e3c0932c937b13841f349bb937a271c18d89ba9f1f43bc2ef4b8b97163e3c1ec8db697170f341e78dba8c6318c423f493b92762e2a7f5c011075907164a2845d1765038e0e280e29caf13d444f479f9fd63e42170c2e10f3e42221d3d063074d38fe08082ae9c4316f4910499787420192124c249050926464c8899695872b0c48745338a6607621dcc19901790e9e6a783a70772174c1694d799af2395c71f8e210b660e143f74df18c264c0a6e7cfed1be20f246e74fed87ae0f2c7f64f639cb23d8c12d8fca9f5f3ebc786530381ba0a1297cc541220925560418bbe89d713ac4aa49cb88ba272a976d331086926f6190831313794bae1be88a30ce54b9e1f18bcaa5c716cc7d54d85806200ec6c252e1a29625025c9cb931c692b6e81c812301f603e42608ada9e9b3d3477449d59f0a275477452dd810202fa96bc3810162012a967c08308612b0e22e8ac2a59b066441152cb81024a0e13b9282a58314140fb49a985262482274c4e90a0226a295ac09507814a3e082830ca5130404158527f8e5e0fc286dc505089140de70d816f1cdd29a62ad855914d13fd62118fb8908b40dc42284a127d5211681b93ed10893a7e74f8eaf09223ae2762cec51a253bee12e8e5e8a5f10ec21a852f177d390e0728b7e94a32944721493b88ce114c49d44eb88ce13aa721ce431fe93bce30e883b25213a8677d8ef28f9b16d42e587cc891b12342538e6a97ab18341424add95ba245246cc45b17a9234660188d911a1323622d89a4951f2a3c55e8c8d21b539062dc90309c0b4e2c30e4acf9602288c1918b2a953b0b0417c81d8822b04545678a9d0646283a0b9cea11c8205cc7024ea182ea05bc750527ba18a10d293cc39b07f616b28e9c1c723a549d60cb818b03b149ce0b1853ea4e303140cc932ea4df1aec29d526d8326061c0ec525f868e04045a74d058e0a34128c6d3650a193fa61588a8b0fc528d6013810182024632340ca350d024baa4ffc6050bb127ee4ff89fb095a3fa292ec8e709da24a292cccf3081123d660685a526f514ce29988f4a4af4a9c317906d820a040483682ac999333cc2074abf8e4e1a6a4b1ccc912c62afa927c36b0aed492632a924795161cf2679c5ef19e542b62348ba693d72efc5d0870e93a7274c923845713d53d660728b048be717bc2f98c7a97b314ac2404959a15a256422e8bd89a674c1c7ac49259a6611b422d89249667114c5995245965a116c59d523f85be227a91cc6d123e92c3e192831f161d48de3258474a46717d42f88cd0a45b2c9c2368922a407480c2fb51f9807a47e24b1ccc912c612ac8164ea7868e3a9a913d291081a102c35f8cd09cab39540b78eb8a4134a449bf837c9527167c2cc85a5152513ce28084f2a40b0fec1d75203a33e41aa526c55b0ab229326d6c0371b5947e601a80391c0947d637e86f30d3147a68f48ace9b97372c55c51f38e0a1bfc31d8504a3db124480a51db8b6a000a8ebc505089d475637f844e957f3fec2568ff29217242c22e8abea3a706fc0d0400b879e002a02fd23300bd130e2a684c2a3a31acc9e14893818a224a272c1e509c9287650e91f89fb30f147ec4d19894e3462754c27f1d51179606685e49a1f010c687483783c220da8b1c13122c525de38e8976a39f0a4c09448138a5610a42cc840f003e166c2424487842a121a341c715102519e6195867889cb139434151c9863e4f9a278d25f168d03ce27880f2a28315bc8a051c388ba275a5c5cb8b127146f68fa80dea353037c0ec4c6b882631aa8d3d20b0bee16040ca8430a34b) (ReplayFast.packedGroup 6 0x44841e983d51b8d3f361cd860f0891023e0ab808e9f474b8441a4e959fee3a5458c4f9d8a0a419a776ccdb03452b8e7768fcd1e524bbc6e1455394b2154a3f2caf316122b8c3f28b069c7b3ae4812849b202135266a4815b1f451aae2568f9c8a6738f43558ef88993132c2648532a02f0b0c17d837c9ff722d42274ff788d211ac4964ff1868a0aaa4f0c163176913fe27f850113c137f6091905b1e7d0ff601388b507f90d661ac873297a32f441e483cb1bf93a4674881431b7d3fb643c90a69fcb02147f0c05d01bd3f46175918d1f1d3eee47c846d145523660f888928acb140c44f455391b2119481e454b8a96290c5d3854f1755152e2a58bc10aa6291a2a5c54b0aca29226c1c11f22a534ce018803b1b052ee6699846517713eb65888fa988ca2c6275dd2470ca52c7658e8aff1d7628827d1cdef1a9216845d142c588aa0b148d44965898e446a4acc96512b13e762548e909d333a642558fba9f1f21342864f83839207040d04e9d838e0be416a4dd792e2048442480fd05a9373e1e38dce97a3375c1eb8ffa977b2f4422d8bbc97cb11141f048b581ae22d25d6c05b089d236652c903f17590f3e46c8be4879b345c6a983cf079a311a74ac46d1241374e27b89a2825b13dc09643c787aa0f1c1e98dd29d1f06440c281d8983f039c60f4b4b9696195c31b91cc9d07212416a4631898e18c2722c6b7278d38f635590bc9c67152c3f24555978e291c2aa8bc09973407c719449f9972127a719cfe509263fea70ed02d1fe6125c80b4ddfa0f22fea6ddcb3f0a8e2ce26d3cb390a8a2c8265cd3fb1b4e12a465c4da7a7f647b47f84da58a8615645a44b258aae150c5924d85a0ea218a24fd3d3093e3fdc245901a9af33f4474a4d73820218ca64fc941193e20d26b5c47f151618c26abc6fd0e0a1c246ef4d23a0da0aba65cc4931fc1328e9168ac588ca4e9a548cac515360c5c5484c17842a1f1c0ca818908aa1e8a4d2c89f134a0b7c58147ff831a2fba3d1c195031223ea181d0cd1ba90ace3d187ff1d66125c751410d8bea0c0c08682b2976b1aec29f4b758e5246cc36f4b5396a6355c71e8e44961f014c2e58f8e945f2c3c5174acf98562ed42d64abb90a61b7a4e3c55b01c91fb604287ec937b40e44c1c015194525e64de898312f126f618f8b74921f0be4166451795320b7c55d441b88d6247a0bdc17b0a2e08dc20d817b05221cb430e883b1e361e142df905d0022394c4878ae4883705ec20d85178cce4f8c396869b27e604c493484410c5e1a1c11b44419a4a1a8a20dc41b046e0a2c148817b08823494994444182f626f47d28517066e0cc40ac872d0b7e1a2c10984410026094486e8654929b1b4449745178f0a4ca220dc17b137a145c11b841b1a4a1cb4691864b21a63e94841868b0d9e33fc1be441b846e145c209817b0e5a0a4c7c282910516106c6b590830bee2e4c17a86ef0ae5106e20980bd24c2010491280bb21e247ec00c80830276271c20d451782f6185c11b85171a46484c65c45178c2e305c148828b02f6145c5678a8502b235cc37f86030f0a47341858251003e4a9a28bc617182e0a4411b817b052635cc3038785244a16fc28b843b086a41744a6856d00262e826b9d32902f5349614981290c0618146cf4d23914a26ca543d2750af50e8e1cd83a30a15204619091c68d8f3eb43638fa68e2f1c5c40893f093070c844c1498d950e263265ccd1b1b09305e7c18f771b6a0f449864ab591ee117450649cb826e272a547c1eb27e1273e57f9295113d272e06d92b6929b4ae448f47b39a4a3a0c6918e8e82f705ec28989cb0f6625340bd89bd05220b6c6a78511139e469469849cf82f625343d9829105b6353c28889bd082635e41498df301ce24fa3d9c17b0a261ecc4e5c9bd1b9d1ece11b894d02f60a4416d804105261f6c44287b30c0e45da4e3c1950f0125360bd89bd255d243e8d9896110763442476cfef0842408a3d9c7b3129a0b7c4e588ec8a2f346c28b48e59206243c16f88e48a2f271c28b80e71b6e4e446d245179ae638bc01885171c39271e6dd80e71c65145e2e58e33182e38ba0bdc517052205ec1f382931b4d145e0bd89c716dd05ee148817b138e0f9c1f085170ebe0a2c95483e70526273a28bc51707c20f9c148817b138e2a3c9548293062a4bd430b83b123662ad465c87291b0a1874909819d097132e697a833115a643548774ab58762185c08f8d84951f0f841f392a905160f9c148817b0526271c4e7c43b1a6e0f8478d8fed0e520cdc2868c79074246f493a45178522271c28b875f086a14c614585f68a2f0f841f392a923663c6c148817b138e26f4149853120d60a2c11b85170e52273c49d80e50a82456c4fa49cf8af6273c199451787c246cc78d83e70526187455a9283249a34dc0fa801300320cac8ad818f0426381426393671f3a3a3c7d485171f4514c61f3843b086a34dc2fb926b0a6209d45474ab58c3a180c65c82bb18f24c0a1fbd0e7193e45d20bdc9c705260f9c1f0829105160fdc0bd92a9156a1d7c6d3c8e91b4d2ad65b78b93062b2ad422e890682f705ec1f3843b0a1a15c46a7899d236647345c982f51f0905ee1f083e725520f9c4de8e9d0e221ca40bd831521b215ec52850d9936a23a66a7850c862b2dbc5c9915682f70a4c0fa83e10fb63c6c1f389bd0876)) (q (ReplayFast.packedGroup 6 0x2de21bbc235237a138416b80e1182a4c2c055828f051203a407582eb145e1a5c86e837707b64a521bbca2f09c22c74648927d06ee4a0c1d4530b8086499c68a80bf00fe0a3c17584c10276141c8bf530787ce2ee2981c31f1a1547a62328aaea24302cc32f4ae3a2422b8a8aec0b10156081c7e58c4f10c60f9442383a1004e04142604aa1a2ba2a8495491e8938b0e844e24dbf9e4a4b6c6df527da4123ec232fc1ef0cbd2b7e6e78ade9573118455c5029886e17dc8144f1f841e1dd43cb8f1f1e924b6c6ff4f1f8cf64e4c9628f1e81eb3c4c720900f1ee640c47a38ec70eea0d9c03b85b901e942f670584a71cc10aee17f82bb06f940a663083d71fbd32a62e7927c95bf14cc0708adf260640a43208f0d1b423c4c85e8ca89e8b30e48dc4be3884a389470d8d7f17324b6a55cc46915712f865b593a51a152e36030813a96f337dc78792db1e892b7e79a8ef925b637523c9cbe3156e2e345f08adf0f262de210cc2191df14c0e81486411cdd4c068e9886723a61602956c2c125594bbe87c8139255b31740ec504ba1fa2f3c7ef8c610b9201540358b332701083610686c2938b211c4e2500b819e034c805939497db48ac8258bec9f5314349568512965f116c58180f3165d264614989908997132c69e4f4185263ea22e6c5c90b9a3d02356c6ad183132ae4418bbf0db9178665585e0a34717dc9794af594e62b5458c8af50f162bfa8c3c19d230e3a3a5f9c45317e53a268d18e88a52b4a5477847d180a61f4265bd189273e219a239c7c7189a11cc65b52e18d3e4edc32a52d591460eb25e1cbc326022e9a8f5d0f923d60eba415cb0b222228aa29ac6d906b109562ba8a508117022c29a882a8113022441585f504a94ae69b2907ea56f252c54152a98ab6156450c52959b923f4c97b8fbea51f188462d85a51a4549a69ef8f2c8aab2e0c5238555190143de87b8a2ea48f080c0318026a45b0a2480d50f7a1ee2872525c9c5149548a660a8edaa4130f5c7e951ed8b7a4cc2648c9611922343c3728a2e973b28845398aff22262c525cacb9508b62e72501ca1d14f2280c8888a709f1b3e347d08e8a8a6b14d420751c998c23d6c1e88fde8b27165c2c950dd945e43748828a7098bb02241808c5d2511450e8828b0a9aaf355c26f4a8b82022a2a525d229214d290e5258465148516c67cf8ff90b623ff258bcaff162e29cc4208a209c7f3fe41eb8dd4945f28bc8a14a8b9c7e2a2c31943b5979e4bcc1da8f5aa37b0a3c19b51a9852646a28dcc24d049e006480551a9a17e2ee2297c4350a5e17dc18650fd9fbe31841e28bce966716d42d88f1693cf279c2328b328d7f47bc57882530d7e14da720ce41211142f6786867b1e2d42ae568901ea15338fc8c490bc91d707b447550798bee2dea77bc9e503263bdc93650599f120f827fad2611f053c5607289389dc3030c4a849119fea38ea336c6050cd90cfe19f891089af2d1c26b4ed596563d3a322c0bd032a2fba1bac37517121eec3dc88070e76191478a90fd1dc119162f0858f0b96191476a4ff18732436a5e9c95f17a523ae0f588ea8c673fc431949f3828627ca3ffc0bd007e1ffa82bc96d0a71407e0728a709f131c1487c82d5026a4e2a0aac15503493e1e512845d11f13dfe03e80de905b19bc41649c38022006c71c49b7936e270a7bcc4951f1117ae2f592069e53121c1164edb87b6112a364c7130d91042e445810a969327d485485451691257e229846712bd3b167e485cb1e51387680f889e9b7704844d89078965736ec5908559165536ee2ab855d167d28fe13f8a3e997332e470e4da58736475a669cda51b752d962a2855d181126664cc8b64994f13847624bb9a60e2ee21fbd06b07ed211627088449097334c2a08ca6820f120c08344e58b72212a124c2df09c9036e06d91b881ab03541244ea983923aa2141c5f10505149e1038526913b04a4149889c91c3238409448dd82520a4c46e42b9857204a2464c1290526232275ec70d20ad33562d08cd4980f07246034e2988263af223ec59b08f930861a28c2097ef0f2c5fb4e0f83de3de26f7cf871efd31f63978c7c973f080c5cf48b7810622da6b4c72720b1334e1b98e0e89ab1c2426a4ca786e638a262bc2d7194d041e0838d6894d329a4669410da5060432378c6f108da315a6a4d23507c9304671c83fc94d735242cd8dee94cf3044535854714cd3a867398ea125b636224ccc2df133138e61ce8ffa958342ac5604a6f94de3b6c71c4a6594ca156c2a193ba940300d45005175852e455e1128284a23f073c8e250dd9506158450150d9846637c414b50d5a5060df2866d3510a1930462b08549182142f6157928f0559420e53f846d11fd41e607c84dea0db41fc2864dcb88da23da086c10d06f924f66e5846708ca2432499c933127940fe15782ad020a439a7a9c221052d287650e8af31ea629c27e1c23321f11c8e5138a7916762c845828b390e463f0a141c283231138ce13e82969b4f2c946d34e27807e49840904a6f9c4e38e2536ca6f14f629d453c8a7d1c6629b281ece5b07cd395e1108d4e8acb395c2b289a69cb74c442864d578dea355a723c93f08ce1d7a70bc227026a06b26bdc22d046d2a067238e5b1c2e2a046bd422984520b4a816c229046d407e50f82df12e9406e1f09235046d404608082aa9b8f) (q (ReplayFast.packedGroup 6 0xf945b141b785264afc19b89f90a822b1c069831105ae2f844ef41ad85264afc563815d81a6279a011c23505ae008c0ae828f04660a240d681b705d61c9c73a830904ce062437242678a6607bc07481b70572350406280a9015e024407084c12456211c133854107620f9c405887a86131c9c73a80af01660a4c3e0859924822a320dbc0c501d202a405788490e9a1b920d6c0e9051208cc147802302ba02a405780b3012208d416b832b21c206b417381b70a6607bc070826707620f9c63c83e109c22e3428c8c251b4e1892133c29315ea373c4b084cf0a1506de0cf80b3036e099c1ed82fda3ea4c4a133c29309724ccc4f341b7833e061c05981ef278906b614982eb036e21220aec023016607bc048823505ae0a4c070828f04660a24074815d04ce0b9c15c81ad0a660c240ac815b24160bf457a83e70a0e13845a4880b0c490c260f780e9057206b429980c5015202bc04882d705260384915928f27fe150417e8af507ce0f8427085d50c490bf67db8b8705e90ae68088d2302b21af4947830c835b06b462d8159241506b606280e9016602a405782b9038e0624445815b00ca2d241c483b107b627140d68309279e47f215cd3e103de031414980b3015202bc260922b108e0ae402882fd07620f6c18482f5150a3ebc1bac46518050c260708ae311a63ec47968ef11fa61f447eb42fda6be0e2a15cc54105ae0a4c68783e509c23b5407283088557038494a4267818a03a414980b3015202bc0f782d705d62124260874d0b02222c0ad920b252e099c1558835251227ec2d28ae117da1e4a155c1ef21f20b5437a870506f62d2443189fb1eb1099e13392772511099e87c8b4910c642ac3f48fae82bb03a4144828f004602a405780b303de0a4c563819f02ba0b9c1558267040e425c0808ddf108e27ec5c6856707c225845e14267855603a405480b30526099c17f8acd237e327498342ab81d202bc05981ef0556099c93b8d22855748c431042678662061c05986c115a61b0c85186ff03ee086614989e682bb0cc40748ac7062202a405780b305260bac42485a30b4e16742d586cd27f2226c37f81f710b2342c13382b911c2154446e4023846a0384155802305fa19d414782e70e4e08cc14480e901d61b7c2099241015602c437082191ae614cc062815d21ee009c02687be84334ff4531415d8a32086487b8a1d02ba316a10cc5331f6e0864750837490f7138431246df8e4e443a17ec023018a0aac0488235051e08cc14480e901d60bac17e810105820b0c26087810dbe02c40138a4b0dc214cc0268413029a03843df8a1d02ca21ec6e783e7162d21ee28683a10a251efe7db821919422e246cb46e1885e1b9236fc2fd05d64ab4160878101220b5c05f80430dbe373c1f38a7315fe288418f8ade8dbf0534270850d0dbe059452f8f4f203e2e1c58b80e507c20e6479846df8a66038450e8fb716e2280a184c46516150bf617580e121f23e3c4318ae321ee316c9fe81c7272e1b7a10ccdbf1dd5008e155823505ae008c14782e70e4e0cbc35c8233051203a40758219040e0be40808d23098218cc2d482fd015602c4972887d108e014437042fd8b5213842cd85a5040e1c9c9338b570dba335428384cf0a8225847a08e42843303ac074832f0d721c9c10c84770cca0bf49728dcf07ce038c5ce42fd865e02449338d15061204ec02184c11b9e0f9c0a68165162d086619786b905da1c9c16b8c7b159a1b0c17e92e50a66138439380e10dba150410c83b10a0e1c2c312cea11eb1086628584e11eb22e744b08bd10f7e356c2638039095e086217ec32f0d7231ec56686c30e4e15d436e4023855608d41478233051203a4075832f05d62a7417590f9065e1ae47c7862510f61bd43828a9505fa10bc2168dcf07ce170c0118d0490f70b54740820510f5189619783090086373c1f38bcb17390c2665e83088aab02048df4309817e020431242ab851e46f41848091046a28bc1558233051203a407581011516324417391f51d7e348c80886330b4a1bbc3888621061a053496d8dcf07ce360c2aa4c91861246f41558a8b145e457256fc0e1189e2b8a545c235061246f4155823301d603a4144829315160b9c75f8d23202216943778a8da14607dc4f34a8b85d62a2c16090c295170f9c56f42aba37a0c241038293055602ac0588a8d05ce1a5c3478233051203a4075810d1a4604048088a8b0d7a009c4e5830d038e06b42854a8d855602c405591bd0612081c11a82eb208a0b0416184c101d203ac62e8fed0826138451782d721ba2a3427083db24fa2c72155c4e1237a0c2411a8d151d220b9c34b82af055618cc35e823305122b346488c869d2313848de8309046a0bac82282c1098203a40758c5d1eaa32460218533145e3edc0708b7121b90dde2cb859b16610c261478235237a0ddc0708a2f04660a240748ae306123a4464882ea9d2303845718dc7082619d4985853307ce454c1ba8e9113414c2e75f92db81c22b8c1498c15085e07dc9228e970942129c817430981c228bc571830905ce324687c8862861328bc048829305d647d475f8dc713ce45dc0fb91bf182a0c241f38af486ef0ddc17182e716f308cc7c74b719f620ea679692db1de10dde11a91bd06ee0ea4209828f145e2a321d4c53301c20a3c11982eb145e1a5c7db829f16e2) (ReplayFast.packedGroup 6 0x19fa3f4d09723de42da374c12b0dd113b60a8910a898b08543e38203246d10ce3878b5e85770aec50a87e91b950aee14982bb10ca13b44058823156a282c1c084c5236a0ff44c184328fd313b45078293142a0aec405845b1416283426280d30a86414c50942bb92e61fa415d8a148fd30a4c3038ab4857711b447b8293142a0aec22d880b141a282c069828f140e1fa450b850305be03cc0728a1107324b0c40c47e98526285422d8a0d051e281c305860f0e1a219450784f70fd20b5c01180e511024aa23f4ca0710ca367c50c8a2f238d13b650482bb08d61fa2262c80b141613141fc8a131056208c50a872108da23dc999938512e60e4450881e709da161c25f8471141d20ae4058a0b07f2284c2148a0f10560f6c99988f708da2854994940b1076285c50c87310d4e28bc458482b941e25cc27b9022898b07dc22488f7072207ac235846d141228541cc882314220f6c507940b09c628649f887f90fce45c45028973098a4c7c50b4823852623dc235897314120a4c55a83e1073228441498ab50c0e0a4450388f72652285c0a5c14b261d10ce2a0860710ca20641fc8433161a3f341bf86ba9033284c2a18a0e901711942338a150fd30a4c47b430584a24462044c867060a02242f88c7289e713cc5d347d199ee43523dfc5f725e91e4e892843a8ee347e46d646ef83da295a370ca9f0526404c54446df8526274c5c082d9154e2d6a366c66516cd109e21390348d830b6457346bd8dee44f2347d2931d75109e2138fee867b0cf40618770884f109c72c463186fa0b0c47e4625845e05ea2e6c4cf1719168e2b881a889e348d45d6822c89d32abc23689048717173479c9002854f2a6c22d8a9e81eb17dc361402389e2168c27485f50a6a0a2407a82e7051e008c638912f046a0334153838b1696195c2d2911c87174e845bd830705e90a9e27484f10b4614d489780cd046a17d4144918301ea0b9c147802305260a9c21a8fb702f217dc2f98b7b07ce4bea153c0cd18e2011c15393a116f60e2a2fac5710dc9168e27880f5004613a40ce85350b461c9c8c1912f086e033465545a3804613a40ce84f10a6a0a3c1988289230644bc8e5843b086e03342f180470a4e47bc5df8aa28aa304349d044f189d213c429ac02309d207bc07483ef0ced14be03590ed1031099e0598ada81eb0a3c29a80f500460a4c1198289046a047c4b8924323064afc6388551224a15b42b8873304ce03f42938fe9008e14ba133c2eb23d6099a2a8c2eb257e047c8c19243052610ec21b80470bee433c87c8f8f23d6218c1f28ddb25e64bea29ac0f501662b6c01140f581ea13a4278cb29043113a608f802288b317d412842a9a09a439443340f585520314011803f104622ac054828f01ea13021bacab923d22a92154d2cd004506b60d68e091ca906b67498e3702e23f1a07ac84905d5008e07a81ad004613842b291f514c5008e01181ad051e03d4144823505ae0a4c372854101ca407c585938924823da45bd41ad81ea008c1ba81ad0ae227e20d6c45909c2008c147832f06ea08cc14480f5257e0a4c27483e7035a1b642b5842905523afc23b81f70cca35ac46842a989c20bac1548862835b0dfc27086b9086e4c4c0d682eb10c60a94151907509e20ffc24244e988b203d42708c4f08ee1994246c4e901c5118e4bd8a491802291a15dc2bb1411116607a8023051e0dd4638831105ae0a4c22c8a2b143e289c22d834f144a150c40a8a2888b30a4c22c8463102a12344cf8b0b0fa62c142ad8ab0891b0d3c88885491671118e922882b22264e2222cd01f0ab629e21bac23500460a3c119837506f50ea68d1936086eb0c4414989e71652034c1d892bf07521164270914506e911660708be3052611948a143a981a6288c53a89a307521384276914516450ea6580911316410dee14982ab9f5a11842348b26835b2a5498991ae81eb008c11a80f5055606b215dc46914290aae147865f145e08cc15583b101c23f4c59983a91b910aae147865f145e0a24119829305562b7c75f8b631b8e07dc83c8a7285570a3c14482d70526138486e8b1d16f640a45b18c390aee144c17386ee85534d5487c41b794fe29dc22c8a72835b008c14780f50cbe0a241198235052628bc16b829f13ce06b415484e1036e24447a742a981a64afc0708ae305523afc8a281f720f2234a154c2eb260a218a0dbc3db055506b61498a2f035a13846e38fac835b0a7c6718f4f08c62c7207ac023051208cc14792bf046a2b1c19b80cf01a606dc17381ad01ea14cc45f829301c22d8c92283b107ce0f847298ea10d2e18c207ac1ad066e27e421481b70cea150419882ed257e2b1c06980cd038200cc16b829301c20dec1d8838105760f6c8fa8ebf0d9a2b5c07782a904a20bdc2f39245091a03d45998f1f1e2e129c73740f5806603d485e448da04e3c349628f42871729e45388a83238e2612154c6cd07020dfc1d88ac701a60cc41498c1d0bf20aa484b8c071e6e1714922838b1fbe4bcc68e848d1e2d0e2e469901e857719d416b83e509c21a3c34b901f0576412a1bdcac701a60c261498b628573003c5f841b7866e27e495f8ac701a6033c0e0833118e20a4c1758ec90d9a06dc45f853506122b5c15c804a86130a8c58f90f91ad50ae617592bf04ce47ac68882a307022b5a133c2931fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8406a41cb8392072a276c54f09d91ffe11e87fe803b00744c44a9b8aae2d9222cc45922d5079e2ac81e694970ca49b7477186e61dc251fc05b147d173e2e78ebc858b0d1c16249bba82a375a4d4c5bd1ee122460f7889088030064200447d8b5611f24c4c0111c7125e60628aba921308f456d48c1908a3a7a447c9792261148e35385470a4521e670887411c5d21b61fc81f687ff16b41ff8ba88f7321b43dc889e90db1cb441d882196262d8c22e89a883cf079c27b93f08f730a4c49093c10cea0a444e78aff01ca119c22e8b111626181c30e85410e522c6c94f47b78fda09423bdc46517e5108621093748eab124c6c547159cda1c5473884951e111c5624984ad1cd51c3674182ea8e1308ec18c8afa8d8f0a3c2a941b98e2a06e234cd0790869115e5de845708d22ffa32bc541086e090205bc029016e00ca320c72d1c0916ee21d8aa48b6f056c1fc8431174610dc9a28a2c8b2b078c71e457da1be4eac2fc456998ce41cc54d44dd80ee00ac07381d719ad1366525880e893b039c677449781ce42e2245c46b25750e560e481c10345075e832873700aa10fc0eb839488e7211c6ab44178dfe2fec5d044159ece095c789438ba2360b3a09ac1350599046e4dd898881b346442cc80d920de063411e8677223a0fba06cc11b137a066406c8287031a08d493f83f10dea08f401f897110e2490c286851301be0e646dd40d9846a484c10e91910b3626f4117817b052e0e2c6f8819b03321b940c6818102d2166411e803f1362105c00d805101b2165443c86ff0f0a195c4608bfb133a086c208831b0829105e01f89b1242608748c889bd045e05ec14b838b017637c40cd81990dca166409480270a4e2d3c9f0821b1f0a26744528416882b3e047be8f771ed615a47bd438b831a08f401f807d10e1046e7139213137a066c0cc811b2322165c10e803f082608d434f8fa5219e26c4921849f14160fc411786f5071629041f383ac87170e2c1f183b30b5e3e946e289cf204e223c645846d1a4d046e01f811b09c2484c7138415015a0874094803f08e61384424884701f22e349734473815a066c27091910b32087401f89b110c6313c26c8a4107321bf420bcbfb082210c220ac2350d3d0f363db886d0f710ce68ca86bd08e908f624e9125093a122c68b8f1b079a08f419c8417092e306c683849d0336105220bcd17196616ec686921b23fe33640708bd104ae11ca20ac3450686287219cc49d0336122c68b83cd0f8e00fc19c82351a06359c626913527be105469c4339a43608f424e819b0916345c78d83cd0f8e0d1c1a1803f092e08d48fd91ff226a038460d8cf1187a34b466789b900a6116c5fb423d893a08f465984170916345c2db819b1e360f341a28343046a47ec8ff80e10d32311c61883391859105e2458d17079a1f1c11a8d031ace15f4626423d8916345c1e6823d0c820f2c626423d891601e468b823d0916345c14e84130916345c01e849d033633743bd8807245e105a24ec48b00f2345c78d83cd0f8e127411a91ff01c213746218d5d19c233e46ac83cb043d13763e384dd0d8e31346b3842127bd1b1e3e385b709521a646148c470792087a34cc8210f8d13763e38d03185a33f4254936a893b3c6c8ff80e1091632cc68b87c728023122245c48b093a49c478d87c7042a07440ea8709007e144c28683db00ca137c07f869920b5127624e8d5309163c6c0e88709007e49c443184db1bfa137407f83a10d3345a48ff449d9aa6313c245c3cd0df61c2434c8f1b0e1a075401f811f09160f6c22792010166279a245c389016647fa1e6d213068e496c90883cd06860bac38681d5023e4ca48ff912f08ff449c1f343cd8f8e08541e68d53242208da1e6d1ed196613841e691ed1a2e190424e848b007e1d544d88d3e86371b1c7c242f589ae120a10dc21b0d8a0bd418d832115e5114e0ac847e862b0c542338453121123060ac8b4b060d0a0e2248283089522f6139823688ff495c187410788fe041c2d2918890d73f9c7fe849b1d49072e0e381cb195920160628311118222f4402886a954f0a4c4ef8d0b05be2daa551c16309092a7e796825d1c492a6e01a8259247529ee0ed81df131528d61038d21011a28d2079c89f01e629ea546c16121cd06e62fe81b881ab16b430680d495171b6c55f44338e0a1bf437a8011002a10ca544cc410fd912fe27184710a8612fc88b4a8593ca1e8c05e4a8381fa081c56b818f20c1295e2de858494971dfc6764a298ba205045144a4982de0aea514d08f0001289e14b8357046d289621180e71f69286605087530efa47da50bc5b518760f140e64a158cce2afa312c2350c49284e118817a8dc30a4c3704a1186fa24bc8db81aa941f13849ab8862941b373c5724a0b934e227c16f8b049413399c77284991dcd281e37a93da940b313c95749fb90c625ce2868fa4918704a400a801b24c2230a482c6b91a8d23f677681a891ef0e1c1c485971fd523862c985bf185d23762cf8599236e28ea455d2610275088e111829691370a5c43ec279046d21ee1008297045e2f52432c60d052d216626581d8905706c4175482384a609342cf85f1069211d240cc8a50db9202e062914720990e9e1d38af682970a5c17493d881e726140a58a7f08da23fc0798ac882970a444c2829311fe052c538467f945e) (ReplayFast.packedGroup 6 0xdf263dc52723391e3e393881889d31e3c23584e8879b172c1e64c778d72468263acf4f1ba62c82636c0e901b130be4b8811f0d221a2c05191ed242630bc33b8199007e03f41f88f4d233a2e1c5724c2fa426047c5bd818f24262dec892869123da10ec3b791a9185d2d4608f93d916a21432355c337145e31b43558e9898db0cdc5178d788a5f329c689852f09523ae2633c93b03a60b7c8e188ee98bb1bcc3948c1c949b29348508bc698a31cb414981290c92192c626c8690c39310e621902298930f6c8b04c4781a622445944c439ede3fba61eca55107a1dca61acdb70e823652618c0770832075a617c83b0aa530b68d9908a9853467c14b42b985722582385c70b21fe120260fc6ff26fe419a183c30704351cfe303873e8b5316a487a45858b0a0f8a574d18503b1269e57489a6967f29e41908b3e9637367c58d4ae985b22ba2604cc5100aa4262603cabb16f517668ca85d910a52ffe09482970c1a110a5fcc27b052d2fce26e8e3083c72fcc0f18eb11d952fde1078e408c23184414b4ad39b1e2b4c6bf47899cfa3a2c7438e030f123a12308c61122ad1d568658ecb0eaa36325f9c1e31c7a3b2c2498eae97e3181ca0443698846389203cc07906d1191603c8644951b01e45464bef80f24152544c07915110ce603c8338950b01e4542408980f202223f6c0790fd92fb603c8f4a91c301e44704a1180f22842133c07904cd1f4603c87d0901701e440542a980f20aa255ac079156914d603c85348aa301e42a8463180f218c25f5c07925a92a7603c8a9c97d301e4977468f80f21a3a5f1c079196d2f8603c918697ab01e462e44cb80f2132a5e8c0791ded2f0e03c9016977f01e4854410d80f20432264c07909912a1e03c8a86977b01e4747494d80f225323d1c0790f451d3603c874c977301e45f749a980f226a25d7c07925d52eb603c9288973b01e4664410180f204025c6c07924e9224603c88908be701e42f94b7d80f248ca5b9c0791a792dc603c926c96cf01e46794b6580f249625afc079244d2d6e03c90e08da701e43694b5780f23b7a5a5c0791ea9163603c858c964701e4688475d80f21d7258fc07919a12c7603c8c7a963701e461a4b1780f22faa22ac07908a9130603c84c092d701e44b542b780f20ada028c07900a1228e03c88a2925f01e449748fb80f223ea479c07911e521c603c887090cf01e443347e380f21f8a3c0c0790f011cf603c873c90bf01e442f470780f21c1a37cc0790df1024e03c80928bab01e42ea451980f21462244c079091111d603c847490af01e442b43ef80f20fba1bec07906f9076603c81d8962709d49454b0196f62b02556c0791aa921060a8884090b301e442c4aaba44a22f49bc86208b0b0f942c2431396e62df41898b9a94d33f246e18fb31d8a07fa460c8c11d1205046f24a2787b610c22b0ca690a92156c2b08c08895312ac25447cb95522aac3e58aac944b0d8434a86e493db01e415692a70d72006c1be860d17d126de03c924301be21c21f9c6fd07e51dbe3b78bb8933301e40e48275196d077e0ef89c08d831b04580490f93460444590490d802a0a8c8ce48ad80f2492227fc4ff175d21763df8980908749e47ce44a389461294765480191162002409d23520ea446a3e3c3b111590a0e8cf85f705051ede2159324895312a4765478f89d211a4486402380f2008a381ca7315fe0c7c51046fb9cc63f5c12e8f168d5b01e43db4595869628ba1e8c047007e10ea1a4c1c7121d0d1e3bd92e8868b381c9234343a32e0f820e8d1c110b901e603c823503a107564cc89b713d9070e2328293137101e60e187c7042a08dc90c807883a31f1c10a81d1068a07541a19201046e0d1c563821b1a110d1e1a3920106860bac0e18703068a0d24531920d26250d260e1807900861c0c1a281d50df60d0c2de92230f821b8c897832e8387070c900423d8852204a03cc0791891085e2d9878e818f4ec404bc46915c901e604b862500f247fc04881c280f3025c31291ff046a345c03c821718ea339467e823d244a326c6b38141018d085e07082350f8e0d1c1a185e10cea267467f4097842e1f1c68b8215068e0d0c421809701c2178433a82eb046d025e68b8ca50d5a210c04b87c7042a0d2451340978f8e0f442e580310c2e16545fc85df012e203c3bf8c3b183d210e51287c68bc3014c01885b30b960f442f046ad9ac6210c11a862523fe038468b87c700f2312458b803100a60f4435648439086085c5898cb29087085c68b80371ac632cc034877d0f7a16cc4214a25944a32c258bc7c71996339a10bcc77047a085a589c25d1a112c3636786d5090d2bee263925295eb39bc12b8e7e95cf141c1f24ae38e5a457a56fcba7139213dc72148b5916a112a56dc62f26f91e262f690d70f1231b2569c1711bed031e1e580c69593010496e459587a24e3a0d0c1f10341078e2ca81e3095a125480a452f9a26346465384ab2049125e1eb8496878b0f1402a852e8c8b314c260864495772bc42fb93491a5d2ae6033934915e12ad67c1930091eb05448d844dd80aa1372429c8530dc5204e40987c10026005447a4ab194c23f7a557c8bd04a12a962b7894086d32a942bd85750a260da439386d3115d2a962bd86d50d9e0da41be4a8d832a132c3a644018042100223ec5a508f926260628a8c81ab)) (q (ReplayFast.packedGroup 6 0x168a0eec00b0c5e07742cc85bd0b7e0914940883505620ab400f813106ee091c129851f0ae249845bd917d140a27ec2d1c671256247f228fc599184a007c098851f035210c4930451f881e15c48ca86bd05a6502c7a9441d89c23612123c245250210743678a3d0de6091c37f81dd06ee1664a05851e8b1b369c63a441d83ba09141bb92810b32107435e917b035228f428fc51f088510760ee85bf048a18bc15682c3056204c400f92810b3215c436a837d1fea1d341298b7b127a181c8fe43778c5e0ab40f8872b05c60d8213fc60701bd09160ee85990c5e1ae413f824503e20a1c1718bbe848b09fc16b917903ba16f400582eb06ee10741228971010216340d485a320ea2bdc2a084e10a260e646358f4e86ef09fc00581dd05d60b0c2df85bd0b32143443183770bde1d721bbc6b922f245ec14586a30ae2188430383768ebb1434585846908da0f9c49b45ef8016218c28682d70c7a427c3d6881f0e4a227c6e783e723be2f242368946883b002c0ee86b90b7a1074552917b18de3a522c6c6b9154a45ec14b441d84fe002c0ee82eb05820a8c8bc86b90b7a081c83a8af70a260e641d080271626107433b8bbd087645ec4ac441da2f207742df85bd0b32012c31080b50516256213fc6b922f207742df85bd001609fa1bbcb7723f909fe2cc827f27b222f411b82970c4217dc1bb87290b460b2c1be86071c9e1d7c4ea91fc84ff25c45574247920a4a040d441dd801644a20a5c0e91121002e324864b00161b6c09d81dd04fe163412385ef0882052c0f7841d0456183c5af8417174222fc2f1817888830a4c0948868848f002c19581dd030a1b44324864b048e18145d442478016192c32481dd04fe04ec12386db029607bc3ae83e708811d76325864903ba09fc005814b02761b6c4fc8437224d1636325864903ba1c1412392e0888310e48d4441d965203021e2c7d9002a494a0eec00b0da207740c7818324861c9c64d870f0656192c1e28665282a23cc44381cf0bf209d443343c580160cb436886db048e04ec64d81dd031e060c393866522821f6c38783c5083a25c4205843b07ca47b220ec05127390f160c1818f0cca0dd422380510b190dd69998c2883bb002c3688c9b0fb62c7c09d82470db60cb4324864b06ea07744fc8b9711360f94492884319450dd64fc8e9483bb08741f3413b80161c9c368864b0c92077413f8c51048e2c7c144870f19361994132884f110e061c0c98199244a1b6c11b88bd10fa11542fc8b71027640cc1f388c307f6250a0eec00b030e064c91286d10e4e077458f870f0eba08da0eec00b065a19243258375025207721bac00b0122091c195832d015e02cc32587c11b9e0f9c1ba884f10fe2324454878b1165091e00586d10656192432587270d2a1a2c4978d2504fe052c12381ef015e02a40749225030e2eb41cbc237233a1d7213fc265109e1832123c00b06561b4449781850d2a349436d864b029607bc115824723225054440827f0f26178c20b843684ff490c0708675224e36448fe8fdf1eb630bc2838c61255600c41e28bce848f1a5400586d1125e34940a586db13f108ae00989dc830b09dc926400b8c92192c39380c500161ae48bc81850d2a1a2c50884410c1a4a0c566814b12e207bc55a41858e4e002c482857122f2350435c8185244a02040ca9283163e0df438782370cc6495c13f8c20830b002c6a091790d7206148278971250638aa0c2c00b0c92056435c80c50c9606846428185163e088e30681dd90d20a5a0c2c00b02b232143939179018a192c9db93ab110e091c30e814a80171c9c85286490c9619d400593d903ba06147c185a3044608ac8c093b710461ebc333821d045e189443d8af1072e47645348ae103223a221cbca55083a0e5c5704823a3024edc11b866710462dec45e918e9047234c536422b83ba061432f422380161c9c325864927b207740c281a90d9e0314508860d10d2197c14b41918d82268a0c2d213030a077400593d90e4e4294062864b12e2208c5bd81910d7a0ce48238223225e4ca48ba422392e21c9c5ce906723f906460ee864b018a06144b8882316f61c9c2b886cf06fa22048fe4185a502077439390a5018a192c37e87050cca221c8ca86670ae206140c8924312e223cc0e7899916f617e420587db01a624f20eec00b018a192c91281dd0336088c19c422581d221c2111c18d007e48946288237044a21c4074814a83bb322c00581dd27b203143258c5111360a5c7a98bf90446089419c84c50ae21d3433288aa83bb002c32481ef01d22eb41448ca7051202a405781ef0d1608ac8ce86bd03120772653c727276e437c8ca866703121d72115c0c50c961c9c3458a1108ea1b3c1158e0e9917002c11b437591021dba005c23505d2329c655800b16fa147a005cc510d2a192c0b48c8b016648746c883e706ea3ebc7d888d7001632b657a8e9699171a3406286490c961c9c14b8bff0c1a322c51e4cab994e314417482350d2a1a3439390a5018a192c4b8909d0cee060441193af01f2130486c8ac11f5e300c236925c994f1c9c06286490c963134174868d018a192c65386bd0352411c4b8882325a2110a653c235018a192432585710d9e2c7c440860d249a2dec8fe4ca583923e0c36d81a2993b3ea499b4c9b8dae1b441be4c919326233c4694c8b8d9e) (ReplayFast.packedGroup 6 0x393c3b9810d16ee3ea429f858c821b0aec55b89c7153104260718235016e2dec42a81090c5e4a041588105190a280a084c6b918e20c32071c0b70c5e1a3439382e701c5030605b862f226e1c9c34680c101c70abc81f801f0219035607580e917aa1302060c2e7226d02de06080b707ce02dc060862f19b61b6c10385bd01aa194c0718c89055e425c3f49399002a007c00d87d9098210dc13f8c9b110e198c90283e481c718bc0718652816f18bc06081090c9602dc071c66705ce4b8205bc1090c96002c36d86d1018218bc66d86d7209e322490b82af212e1fa49cc82f7002a006c5f58213071a038c0ee80b725e6088a0eec1dd04470aec85d83b70f95077626092f281c7042432586db0da218bc1578015071a485c10986d70036030484b8c8927322fac17b904f19b6211427781dd01c613041da41dd8db61b4408480c1212e18bc6449399242e192c1578015071a413c42284ef04261b5c00d8beb05ee002c05b83b518c2251452389cd012a050c70641098182042490b8329189e0bac94e41098212326c16182cb225216fc11b410983ba035405b8109018218bc66d86db044644a42cc8483024a09ec158801f04fe10e47ee825314ea13fc979427b85ee0ca413d82970c262f2c97981b684f7181c5e5843b25e60c52111c62f2355077631791ab0dae077408480c10db60a241478bcb052618bc66d86530d1e16f44fe89cf140a0b045f784c123ba109c97985ba83bb042406086d70db62f2c382862f19b61b4410388a316ae4a6464981bf03de07cc282844505a616f46e784312266310c16b854b15bd042606086db0dae1b4431782070ce241d45a38c9b021220d445188dd090a452c22281dd05260a2430a41dd8ce2326c0608b4720ea20d436d862f021212148a584450da21b5c59180192522194c2de80b70875030606085130c5e088c36b86db018209f410382ad0da2142c3388c9b0c1a141409c82930d2a4fcc1d388a7090e042415f84848183088c156862f19b6030491284c105920b0411b40c184461b6c14982ad0c5e336c10380c125020ac49e48ed9002a007c00d81dd068609ec36d86d70a1a23743388de9193509ee146832e83bb1b6c36b86d10e1e22040ee8e53086e1f62060c2ad0c5e0a8c0608afb21e62b9c1a140c184464afc36b86db05260ab4368820705ea1c3c34a888127e609ec24380c1086e279a17ac62f19b61b6c09283290db618bc1a183db087629443af858c857f03048a5427d8c96144a111c0d5016e0ab436d86d70da218bc21d82230b7e417400a90810b7e417400a8393002618bc66d8207045e08d43128d4f052e21ec9298d65105a467c13e896d1865088e11186db01be0cbc06a80b708760a44651422381aa02dc06f82230097047c0254223857e0ca406a86db016e294421d82ad0dae1b4431782070ebe192c111870e857f035436d80b701be0ab421d8a5106520bdc8308a7525ea3d6c15f87711b9a3f7c8e48c6106f20f3441f42ad86ee485c194920f0c5e0abc00a8213055a0bdc17a92f50dae1b6c00f832b05da1fa484b904f040e194c46e90bb0b7a44b43c44377a42e0ca4907862f055e005410982ad05ee0bd497a801f06560bb436d87e9212e413c368892f217609fc3c442f5a42e0ca490786d70c5e0abc00a8213040e2674325868b13da08da156c62f1912336c26080b6850b13345d740d5816e1b6c31782070b7a035415882ad2792005400f86530fb2077421b40d58b7a18bc10380d510d216f49ae41d1846e0a2c79440d581aa005417b85bd0da2081c0e88c9b0fb206ac2fc83fb1249074631783290b7a081c43240d58c5e16f436b8207189a18bc19485bd040e219436d862f055e16f436b86d1040e1c3c46e8ea6816f1b5c36880df0c5e0a141948983055e01647a98297105a02dc2de80d5251902de06f828513060ca431782af00b23d4c17b82971be202f491286db0862020c4a183e70c5e0abc66d86db0dae08dc1f08bc315f604945d040598c5e037c1428983198602f4194922519b61b6c36b86d10622081c31e861718a21f6c64d85fb0c1221a430385bd207210c404190c5016e049402c83e115f60f9a02cc4131646258417a84e1139e227c58a89a115aa248457f8a210d0a1c7c08881d10ffa4e3c02c8e9a850b18bc06f89830561077636b86d10e1e22044f540df8c5e081c00581dd065a1b5c36d832b27920ac4156801f003604c406f828516e2091464d82cb0fb60d4c1bb428583ba0cac06f862f0562007c36d93c90dae002c103828506ef2374208428583ba0cb419592810c5e1b6c47e81c127920ac400f80df04fe2bc41568c9b05960a1414b86d7107509fe317820718c62e842de850481bf0774317832b0562005410982ad0262006c00f92810db61b5c368832d01be164416186310fa209145b8803304fe2ffc86c85bd0872256213fc62f040e185c43486070b7a10ec7ee91fd1fbe3d6c8e4938f107d091613e827f1c65037e31781dd06560ab415881310036007c36b832d048a2dc41bb8c9b05a609ec719883b01bd0dde0ee832b0c5e0ac400f82ad026209145b8824724c21b6c1038d050b7a10c2123c275049909160ee862f0db6002c8cc81dd065618bc36d82b1002a084c36b832d001618bc15682b10262007c00a8835040e23743ec82531fba1d7c50289fb25ea))) (q (q (ReplayFast.packedGroup 6 0x5c40da810f147a3b6c37293d70b3a010c00783eb034a222c03287b503110fae37280eb1932062666993d123f9043e0da807f243a1664851859b02e245fc021800f030e064c08781cf10b23b6c0c4427b84f6113a0c4d21d0b32428c2d783eb0e2a1d545928188889f40842568eb4831300bc5fb87750e6e06221f5c16921462c8459c8b2d1b4e3b0c1f58f0122de40220dac07f001e02f42b38218831340348028c37205505c603f857500fe41ec2cc90a300861f64007819f0ae64124920844913cd01fe021800f00fe1f6483d85990b3a05c40c481b501d202a426088470a1a13bc054840d089e14d43c244ef85264a944f341b580fe010c0da81cf0c8906d61f1807f02e241f4546917f1db606d41f64171817a010c03f8c5300fe010c83d8d1501d603a42ce907d10b205c422a802701064fa20b8c0430fb208c4277407f80fe003c90e859b02e20f8c516915b036b46cc4ac417182b603a407580a910b22fec8ea905680ff010c96980bd017e499c60a80e901d601fc68090af0c6a216208bd1d720ad043e5ad81931771003e1ed917f07b620c400780798c0e46cc049400f8a76043c1ed800f203a37ac2e08f0719da1df43a98e5110620e2401481171ebe096403a855301c202740b4807918e2312c3098ca8822f0f6c2e0853b0712004c00783870b3240746f58f0719da1dd482f825104ca09cc08b8f3c821f0f6c0da853b26a6152c2a790211bd6170478385b91ca200d475a84ad02e21e74087877d001a1d4c04fc0e7084a027a2a7c3db001d152e29d83db001e406229dc3db098e23da28fc08d0d7e019a277c023046d137611b8289093d134633f889e893f446c2688812887f26ec175440b8bd225a21f9d26b0cad0f8e02187b6879b10d47278a228717478c7c542cf850e3ca2158cc37087e1f3c3e2426f823e3b2a134cb8d208100de01b8031007a35ba113c3e307e625ea0c5c42b0086020c03185d70406305405d814b111603ac8058289173d04d683f83af0ba60e2a098c2d70262002c09a87db157d04ae0959068826b0b5c9ec8131001628549d88183026a11b42328922830704c416b800b030615bc3c7418382621c9c00582d7142a0a240c18b970d3e1e14452813527b2062c0fb89c316520f342ff90a28317062c9d841afa20a342a0c5c46513be342c22d82d916c1060e098800b05ae1a7c005931a826b15c4098800b0e4e0b5c40c413185ae4f6413781310ae204d405a80ad016604a442481830dea1c148ca8a95016e0b3430e8f5283074f6405a80ad016615c4442919d1ea6037c6164135826204d42b88a950e0a1bd44d4843a82af0874312413585ae09bc098818b0ae204d40ab81bf0455055e0ab801f00264f6451b8d35065615c416880a7016e0ac431b908b052e07bc066896b1db104d616b826f146e04c42b8813503060b444fc857107a2149a0c1d2bf026b0b5c137813103064f648be81af03160cac2b882971ea6395c0538135110a0b3c5dd8ceb008e02dc505850d093d06be0c585710e521f440d782d3110a462c5dd41af8ae208bc9798f1105a202dc616418b8ae24f648ca904d208e06a416882d301fa25c48cd912f1ea61ca4852927a830709bc16b84e10262062c8748182831709bc16b87d7026215c49ec818b0d720cac8ca8a3707264134169917b1ea5062e16b826f09c2060e7958862826b3094828883515e20b3c1668705223d04c616b93d91c8e09bc16b93d903de282c3af917d0aae0a240c191b70262031409a856f09ba283c0c5825112e22ad20c5cb7b1ec608bc47441358cf209a4127922527a104c68db82d727b20a24505855722fa09bc19586db016e093c83f8135044e218c2868203045e04c4785418385ae4f64505875f0aae45f40f7829304de102c188832b030615bc0cf818b141e44140d786d3030a13bc286813910be342a277d2f3043a46920d7ca0b0ce2227c5798b07035e2c220c1ca9506560a240f78d35146e04c4115824d13f2060c63d8045008e13bc09c88630a1a3c2a277c2d110be20d4714440b8dca031416b93d922fa1d7c137856f09ba283c5038a370cbe25c463d8045008e2ddc2898b510a1a2a9409c92b10816393a26ec189015e02a442484c089271b3c36a837c844f0b5c137813503de0b345a781c7044e45a4232889c844f068c8cd8a50826b089c09a413196b604c48b4426f85ae4f644ce423b8ab227620a7c14f047609ba245c695004510e620185f887e704444d043e382222882092c53b024a4da435d4393816a02b41c943cd8e1e2c741dbcf29046d0ed65098236874f0f8c2de858480b7016c7bf4393921a009a1c6c5c91bb90dde3af89d514e90bd6149812907f90b0e1be86bb17390afe0178a96855b181c1fc933f098e4f3213fc0e71c6109f6149812906620fcc60e427b892612547654223877e13720eeca2f239a086a086c88b11f5042635d853b08f62262071c48b1041035652e899481830a3c16b80b70c5e030407182eb208a0b0411a8109012203ac07484c101aa04045d68581029a059481c9129193e16bc08682bb14f629e444f8a7d14e2261438f854f06aa46b48d8410d81c2235c5c38fb1021a49440298ed2821b2e2c0868e9709323f12086caf504ae12647af410981c60a2408485f7046a0bac16080c105ae02dc8db824f0d5a1ae418081ef086a) (ReplayFast.packedGroup 6 0x4de09b899681172d9c04543138b2e0c4a200c013080111f6334847c84770cac11d449f99ea127a123c085048d060e1498182857f00f415f41df83b6077a265c01f1219072e2de8688837b06f40e5401d80360072264c2930c11125e42a8aa08923061c5e843ffa39e0ffa044c1bd011112060c98bec84ab104c12a4107820e12021efc56d0b6d0ed610088e0876700444e243ab97c60762191c02b092d075e1df81d6862716846d242cb89922ab213bc3131521062631982cb031104ee09d8ec11d461244759413b9a8a12ac9ea410997ce1742038c323052609dc3b785830a820ed40ad81ef07be01c49998109027636bc46588c70ac6231209dc1ef00a215049e28bef01a6311c2858b7311da04ec07c8dcf0c6a2e9a09dd169165104262d0859b0b5604245ab40718a82160c13b8323076a0f7c0ad81ef278a1dbc5f786ff0c1e2fec8ad8071027611ec28588ed07660eaa09dc1ef0ede034c5f7854109962dcc40581390ede04ec59443df82b61dbc5f781ef01a6309428c83df20a24ccc37b860f0d7a14dc2658b73027204ec8d445378b3616ac9a58a3a87bf134c73d8070876b0c8c14983b50abe118452143b586460a4c51192d90ab642b2191c76f0aa6181ca05832308d6119c1d5cbb10ab22e9a191c3230aba11844a7432392ba15644a9427786460a4c13b846108d2293a191c27708c211ac4ab854312a509de13b8bab0a862e9a13bc46708ca15144a482931799094e13b82530d6a0df20a4c7f90fee1d843b48149036605da179cc27064646b4179438981a60e648a4914507be305495f437786ee288a1c3ca23023e0e1a1bbc11f075508ee6a0829301be44fa0c5c29104760b5c1bb89c113b230f41c489e30ab2062c882438984760b5c1bb8c3d13b227040988a232226263a11dc29311de11744eb8607281627041c4823b01c90e263b98a5506ee0a4c477845d0e7e275a11dc23b13c50dde14988ef08d6272218ac31f012a09820fdc1250ee60c547d2829103f604941f28ddb1a610c5611882910dde0a2c0fd8293024a01fc03c850d076a12dc10a831506220ddc29b838904720a0c63383eb12760d343d487910bba3b841354537956e47f44c78a991076471c3948abc871300cc0e28fdf179e17ac6304377824a07ec28687db008e36ea18ac12500fe08c4148837685731f442a8427d808e1c1a0fdc00f0526328c14881251c8e1dcc7d241c598c24bd40a084ac83170c844c7412584620ae40c5807f001e141c0e28c7104324ccc9528b290e0a1bdc3c285bd0fb20f140098017173a22042bd8124838b328c15c818b0a0e1f6c396932b265246cc9fb86050c06349422185bd0fb20f140e280131de614dc4fa829127960c5413e93d08317062c9d593291945062e15c83e50d3e07ec9d590df046e0a24409923503ee38ac0c592bf15b64c621c3c90f1d1907ee0fd918107890ae634793430f0a003c1c383890b36005458882b90e5a1a8e351876e857343c487982b88d474ccc2a9468fa6861a7a167c2cf046d1a16040928c8cff35fc6d0825d1b9113162628abe8cc72c2c91f89ac8caf198c5868abe84b3397412c8f648a6b018c3224037806e20946cc802b1c2514be2cb85a10cc64b8226ac11f03de21c2221c5bd0c5e11021ddc45d14ed0eae4878e9683d3004c00c8971112507163ec81fb00264a4423c414f8f221e840a7413b833e064c0c381c50d8e4f140cf8193030e06640e2813b250e01445ab83ab09aa2dc422284d30a3e0eec6e781e887770eec2218535188e002c349940c8777373c29784fb23262e9a09dc19f0332071490183bb03d204ec2978fa50b063e9a297cd2b028a4b2209dc19f0a5e48e409d93128a5f064c19885530ede14d407493330dfe114a0f4c2db05d6464c27f8fa4838b071414988cd07c6373c3ed91b301060a440f4828b0bee14bc3498c5105ce43143f48c1c8a5f0a2c2fb829307c6373c3ed8083052207a411981290ca21b5c05b8657218a1b0c19780b50e1907a61488c8f189e273c7d241c5852623341f180830f860c4429781c50e221cc4394872d1b9e2f1c4a28bc5170607ac0f484670f622e9c3fd845d17660fe45e08547189e27c20e2c29307c6020c3e188cd0a5e373c41d81c48caf020c77946458756141c1d746378cce22121a2cd4f068a0dc2304c6090c0e43fa0eac1d508b626e2137d0bb04dd18d628584fa8c634adc53c4449889222d407e91f287df480c5bd4275818a44040408181031a149c0138c5b04ea0fba312cfaf16ee10bc64c461b87f6436a30acfd30c1b3bec78945ff8c5e02dc32a45ef9a4e11b468f45e9835235b4511431d91f224c448e894b0639174e1ab8c1c8b83258457245bb8d0211a451945a38e42161c40b861a8b3b047c7468227844e2c522c8cc4f1f49163608f87d31d19161685d811f1d19155e08f85568b032d642328b5c8acf02fc6208b4a8aaf42ec8be8e8c8a9f19444a58eca8a973e347d08f78807700f46994039807600e465d453ba18213be08f8e96895b383473782591cfd113e07e919a80f30ec4227807914b1113e1d8876e87d7245c56e4241835209045374359815221245b842fb8d2e0d620dacb330dcd01fe11880430fb201fa0c4c37d05f61f8a03fc043036a01fc0c6867710e203e407487fe821f4474438407f80fe48742cc90a322fe)) (q (ReplayFast.packedGroup 6 0x17dc925852b17b20c3c2d2801f181a10448c1832e85670dcc5a98e731b120acc1c2939a843f0dcc9718368806308d41b98289045e0c1c1d8835f043e16cc018836996de096e0708dbd19de3c8a10fc37301c23dd46fd8f471cbe33bc12d8f9f1ece484c2fb865f1d8e05bc1e64031846a08bc18383b106be00c46d48235051208bc18383b106be00c41b492131032146c10f8dfe86d30dcc32f8d8f1afe096c0b78db10bee0f32018c0e100620da42f087d70cea0ad413243698b6603841b487ef19f632843dd81410012201c73c92131e9219f40ff858f0c86389419289ae86bf0dcc1af4307845e08d41b9830706bf3edc7e985b306be24449348dc886bf36d4716835f1e410c1e11a83ab17260c1c38183c987960f246fd430798e24afc0f78c85034e04c4376830687570a241b98c71257e17dc7278435103e288c0f78c85034e1bb41d5481f886a0a4c18f8b8e9033011495f90cf0599205e05b82cc901707bc059918318e20ada131c31f0136098a3f4cff307ae37423f1d2250f091efe3df84368faf3c1460c47cf80c6175c32246d38da628ba3e5c0af06b11f160388a4d0dca1f1421d91ed044d1f1648482268f87452c22c8f511669145e59b845d1261062e14988e508ce145c0c547b79f4a4bd456843338666093a3d0cec709324072199c48906651e4e0ab92f48f1720ec3b743018602219a1dcc2930f864b3c1dc4789825234048ad8cc28ee34404003823687b30f640a18b0e876b46dc1da476192e226da3aec28b24691cfe4be82df14cd1c7e5cd8b6905b227ba388cdb91f2a2fcc7cc470d8ef2446a378c92d1e3229fa24fc3e5093e08da377ca9302f116e62dc8dec8ddb01146bb80fd17c11b860389104844f089c74b422985ce08a226ac04509a91b4e188849d14c51b36517815904351b1e01182eb01823f0a362ca890fa11afe83a8b9102722ba235ac48503c50a3614986510d2e0a340688ac68d2f1a4c456468fa1fa2f3c6308c091fbd1a26147857e8cf316f42ff4677a652110c3ee46699a862df45554661812e1b8231dce35084a3e9a002c005041d18d634f8551113d178e02385e3148118ce50f897505b2286a1b6c0f106d9186e2d2862b0c5e31ca307d405195102ee02180ba8c13220423a45f3818a465c315862f0c52194474190c705d517ae7d7920b16ed17462d283fb1fe1172e6ab850c8a97152c7464039807239a22dbc84110e916ae910850d1a8611ca2b1cb710e9a1b922a7cde31ba914e64408c9a8a17142c7d2453387320fe4516451985d23d5a26ec3cb06bd1326003890886bb0d740fa449d943a1ae451744518d8a153a224c72727b910fe8dd876e8267047c5ef8e8c811b04cc1f24085810a0234228441d8e6220ea137c63104dd088639782208803151c54743fd822205221d3c6610c750e2e232866284471064111435f88461272181c1d90a322a8a162c5070d3d09e68fe930301a909d61498b0a84cb0a3c4ce42478ada4532122c84323ad0896193934e8443221c35041098b6a042210bc46d277104ae27686ed0255080e1ed837f13fe16b20c0c0430d0a3164187413581021f42099c07f07c104864bc819f14750436094810c821f2ccc58740d984060f9c1f2837f0702018c2eb80d9015610ac923828901d203ac28c822d102609c496040d987ca175c03183e707020dfc10192bf051208b406c813509ba446c40983451e5625041c580cd0496100206ccc71257e018c10180d3108616941388f8b003e45441528c6907f901461818df6800f036417480d9031a00fc438810f00164da40748007136204849d780510266037485a83a7128504ce0c6803f10e203a40288296821f008c01f8199031a21c402890cf0302249406e8c5b21b1036606c803f13610366028803f219e001c0cc80c5033606040c680d912e20bac20e8133042e043c29c90eb1d06088416283f91945085e062919504663a0a099c18d007e089206cc199031a00fc4388c6d248625c402890cf000e03140cd80d910c6085c857934915e204ca10bc007007e01444b880d910c606640c6887118da066c0878679048e218c099cfaf01e5043e669902281b306640c6803f10e203145eb80e9050e26dc1cc8e9480a30a440c6803f10e2048426487db265208cc21f4007831a00fc02880070526143434b932b22be389c05689b6800f0144286800701d2001c01f84d4800f01440038e270332066c2d285f30b3203142858a270c362492003c0511c4e1a5401f8199018a066c099800707c60f6c1bf8a6b08922492003c1330d2a03642e185330762389c2098675007e0664062819b031a31f41198297136221c4087826501ba2b043788cb91da6235c2e58007042d04ce285805180a204cc33b4051807e26c40c084c1007e06343c08199018a01443668513219e2de414389b707c20f8c99c4051830213043ff818d0f0208d40cc80c503361334028835f048a144c1ed8a2707320e7c5b38411159e429493285c2848b0ba4028c03f030213048678199031a014413a878103b22de4122850704f2158c99482968ac737c4145894284f309e44fb455d80a2191212cc2591e1d154e11a8b7a843f087c6d94551a3ca315c7d24545823e2f7c74b891f11fe0c7c47c4171885e05c2273c2e7142904ae273812a8a6f070465242f58c0e0bd21dfc3bf1861) (q (ReplayFast.packedGroup 6 0x45e0ad934b022d0b6e2de92211a86172a169c63b1d8605046fb42cd859a0a4c23388e2856f0b4c11882b685a7157c09242b795fa15ec092863b224e0ada166c46512fd0ade5698ec31e1e397481580e71451051e3968ef2813b1ee458c4001876200d404885b51b92039c04e8dc900021d1c3bb8cec813b0adc666864f1aa21df40048fbf0ea602741ed81691f96050c27740018122372407383b1006a0004035805300aa2a7c7df823307b63e140a38fca856f16d461d92851ae90ace7e785831f95087e6768ef080a301442f44167926a3c5a02cc21f00b21ca414980bd198610bc0b3883b23662c8c4b087b882cf0164149821f017a10bc66187291076502c729821f00b20a4c05e856b02ce10bca05872922be20ec1f3829319863dfc9318157017a10bc2e1898302521434159835706ba3ea463c887704222f740ec42b3852602f42178cc302ae0a442e18441052604a47d4817b10ee410c1974167a36626cc6288167043e0a4c02c80bd085e0f9a0b3c21f05260164a0592cb0e52457c66180bd10763dfc286842f02ae15040488c7902ce0a440fa85570a8a07647a6814d1c3a11743138b0282cf087c1498059017a14348d989b3085e31e4a0592cb0e52457c661883b1efe13844c1856b275a0ec416b835d046607643c081670c3631fc15a821f05260164a0592cb017a1ca441d89bd085e055c1488d910a820a4c30b841f203e235c7d88ed30dce1e8210fc0590e520a4c2b8819f0516087c159883b150a0adc03f8f60856f01640cf82b320920f9a159c0590ae210fa10fcc5116e9016602c86bd2815016661686d10e52016414980bd043e0acc14989e50516228c3c5883b07ce120426783ae85671ca4046878a843f016422f8c2c8427185c2da85df101e1dfc69d8c3b1b1d060601683d880b3084c10f940b0e5220ec14984b90d7a016430286ff0f720a4c14882b319860cbc576818112c10ace05a8193030e458415b8960843f1ca414582930fb646cca058c2d02ae0a4437192cb00b2087c05680b50326061c1cb421fa2320cbc0e3818105a2406a109c21f0e520a4c10991b3281630b414882330dc6016414dc2eb04b743e4113cf891005084e3dc821f0e5220ec62785130426502c94c8dda84271ca441d821305260a6a109c291043e144c627828b0426055c14981f5032608ec2f54213843e144c394883b05160a4c10981c91efe2baca05421f98a246cc98942138e5220ec28986bf05d5084605681f50f0108062188955087507ce2da8ef0819309ac13680c30192171c84641d5823e089a0dad0311e9208d40da8dfe826f055c11b40cd8bee446204bcd410656037c3724065852626440888aca8063075406682010062489402080e901d60a3c144822f21a6191c2cd8d2300ca025c197911902c2272c09b8308812f158c054884680cb0a24018864721a60874117823501d2010491281d5019a08040328131033e1e3c4fd406581d6166c691828f01220c4419791190ace1ae40a681c702c2104c03281f30e4e1e3c3c28541012d07ce13289fa812f0a4c5d7869f09c2025c31993b10e4244e204bc5b1035d00c611a821103e607040ea80cd05260874144821f006209949d88727012e1194467819109aa0b1421d84350db60c1c435421181da0a3c11a80cf217e07540668201043a087c0c18265065e1c9c35c821104b60f9c1f08e531422084a12dcb230b8108462cb85bf21e2084c3e383e115c907561478235045e03340ea9225142a03a4100804106b20a4c90c832f0692130484288490106084433184650ebd08463cf838683ab4afc0ea80cd045e205a0eac0cd0526087450a822f1a9e087c331846903a903361668c71257e096c11a828f05262b1c10e8337066208bc0e080cf019a034c16d801504220b4c4ce82b305ba30747b6865511490b7663586ef03210ace15982dc85a74afc6a782d327e619bc79987c707c2273a16ec99d055e1a7c3c285a10b4a19140bc83e10d450b6e06980cd043a080482e88730b32458c0bc840d1c9e0642166c28f0402010407482cd01d20104912825b046a0a3c100833705120d64323899d114a307212dc235043a096c10fcd1b045e087c7c842cda0ba0cdc563859b06b2322212dc28f01c21d94117825b1f223eac791936b1b79096e9128d290f6506be68d825b1f2100c6149828f035e00c453f8289045e0dcc16b92bf040245f49f982cd131a0f8415380d306260b6c232819085b72ca41498435087632a41fd886d2192493c22442a785260a9c6ec8990859b08bc95f82d7051e06bc018917d27e60ec433041af851e08bc1e481ae856744a49f992a684274e7434d41af846a0dcc95f82b3035e4fcc0eace01139d06be5728373046a0acc1f381d50a1a4afc1b983e7042606bc162c9a71609084e06982010d1614e456341d585120dcc1f384e1062231c414981d5058a06bc2df82130d161a442ff80130fa222b40c19118858b0a4c1a38b9525f210ea159c2931a9e2b941f383e10732141c0ea41af86e616c411a82cd224a06bc1598d4f058a31bc16d42c5858a1e1434f86df098e4cca166c23506e610ec52889a31bde0b3440c86c0859b0dcc25489631cee4f7c6c641af86e616c41448311046a4afc1498541224a128c1598483059a0c1c727843513460b743c281f7035d0c1e241852d18e2) (ReplayFast.packedGroup 6 0x141c8058a8680cb00b40328a83008e449452840658062029c95f8b97005a104c14782d1263219ac06c80651f162a9c0a292c1080644ac12a40d9a57e00c4053931920fe0a242cc8251005a0a4c431850d25e6031e2328a7e814f0a2463892bf005a104c11b901b008e1f042cb822d0df220ba032c02d082644ac5b7402d851e031c01682930cc6116c4d28065014e460c197802d018e267401881af172e08dc06c80f706fe433207bd0851c2e0a2408c85a520863e2a063c0a700ca00c4016828f01ee031c5cb828920360dfc0829183023233a41af4105805a0a3c07b80c7014e0194018823701b2138416282932762116c18882a71606441488985590c66060c38f40f7814e5074085802d030607bc07b8667146e0a3c032803106120cc408284cb0919042e053941d210a4c641478065066e02dc27340f7814e0a3c0329183283a199c19b85391429029e0328031014e0a3c07b8667024a5074085902d07ce08dc1f08535028a0cdc29c84e6828b034c3e58b2882170a3c4d1806506220e5c27b84f281ef00b4147875e814f0a3c4d1806500620c4401689b5024a48b41498b8f0dc20b64280858080cb029c016806503060a3c1498191276203dc8c1856d08b615041538b03058a1c7c0f683211022325c4f440a780ca0a3c062802d0526029c890918306120414331845b13490416842866704524c649f992bd089e0f8429a80d8814f01940f7828f018a00b43af82190cce034c5948a37105245a2032c26502da042c147802d00ca1d7c0538a070cd619c48cb8e00814f0a3c03282930cc6116c062908522fa387416880a724821b942b58a0b023e283c4a091131606267c99b8144814f031484282d1014e442451b822f0c5e465c34c80b10156009c08284c080cb0a3c062866709ce28dc325811f04ce2c6c23a86090672394c2f88219043a0e04217898916f628740328e9684cf199c816822921a64afa132c16d02160a3c062802d061206bc06986670e4e1a6c9df864b267618220dbd2091b9105b6147802d018e042c14780c5005a0a4c319899d03224ec422487270c92116c162864b119e156c08c82a716060c7c09691048233034c12240c78526031a085c1b70232042c1448237246a047c0b641b784ca042c33a81b684cb0464132802c8233042c6e481191fa60f5c0ea41af8526198c23489ce8233042c0168fd3023206bc33e86511fad06be0d78ef1036f087411782da835f3f4c1d88dc901c206ba08cc10b1fa60ec46e4802d01c204641178ef1035f28a427741198cce37247e980c5005a44249f1823724d204944d18d772165042e1478a2e805b06bc10e802c80df0e840a5402d835e00b40858119024a0a24147829300de13840db854104ce03945c042678a8213841478b29070906de14987bf036d01be1448fa513260c3c95f939900de31c43df8dbd25ea0f542ce81ef17de15b498486ac823300b4502410b805a28140d7802d06360a3c09280e9225e343c0219161020d00b60d7802d024a133c1ed8118820f1e3c19b402d820e03ac0d78043051200b47d2886307ca0e7c1d08399172e08dc116849f0ef20b243c08344805b038403f83db0756099c25b8e8d1b7a3e5c01682951f55041e1d8831b051206bc147829318e2041c1ae92f50bee0bfc11b810b07b60a0c286828106b23aa407681ef08b21efc29e8a5f0e211166270854107090d6633892b906fa14f436c873282170a241ae92f50bee041c7d2886326da0a4c1ac8c0a820f08dc5cb81af024a0e0463892bf06360a2414780d909c2141c1ae87bf25ea1504214912505fe0e148aa81ef0df244bc2b885e510ce041c90a810a86bb038426f431b835e03841ae8125063611644ea84df8b0a3ba471a8fab02d2476a22cc37f018a0a2414780e9016602ac21782671d1a133c270922900ca3d3431084590b3e0ce42b08384899f036411b431b835e0d7414484cf01d2343c1498a570f1e0c6c22b85551e9a29fc2348ab2899f275414981b7836e2ca42c2435d86ba144c2c8835d851206bc11b84cf01d603a41ae8fa507ca215443192351e9a04e426aca5310cd0d7626780c5051e038403f817107b602ac1d5903b09823b8c1ae86cc899f03844ea88551dd236f47d58fa51aa20f6c7cb41af835e346c7c88b891dd106be1178f9125c606ba032c065057512a61498c8d1359128e06992c2891b179496b8026879f0a4c1e7443f864e41049f743ab900614421cbc2930dc22e3a1c5c29307150e16072858c86d3011c293435f8d3e1e141ed933286bb1b948ca81cb09bd0d6622d8bf509ee4bf21a4c07115bd0c3e246850a860f0f2471f42db806203847e98dc91e5a17847dc41479a96422208cc0e11f5636f477492f71f2d045e08b857b002f4d0c08c8507078a1a4408b850f0ae61f6400b801300fe16f432a93690e7a2ed497881471652328a08cc1170b7a19343158fd50232350c91087d9002e004c008823100fe003c8938479081a467c16d8c5520da35ea16dd1d305b5045e08b82dd8ca2056e34a8124822f056c932811682b701fc328869502b60adc16641178b7a449c03f81a90bfe2eec1ca89f90fb2005c0098011001e4d0c16d868b0d22141c98c83c5022e08c45ce844b12b22b8c8d983b682b71f6400b801300fe16f40079343224e0b4c14f839517760b6c28383c51536))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc25440ab8512005c01180bf014e0a3c19b86d7018202ac058911909820c141028135015e211c2cf85a516fa19ca05fc28f018e029c07480eb002e008c11980bf01661a5406280ab0162143405184cd0766429c90740bf802e008c34a80be818f029c00b802301a610bc0638693056628bc24e86e2818f005c11980170046034c05fc0a7085e02ac05885f2815f02bc00b40a986ae005a053c017014e0d5c0638336814f005c0538235018e0a3c0548021145e02fc7e940a7814e031c0699265002d034e1f380d281ef13841e383e70041036624b85610aee0962054c1b708d202a2069cdcf0041031e63892bf002e008c144828f046a08cc06080c701a6379c50e82eb036e0b5487c80210c520d0c06c8f4516f5036642a850d1f95034e063828f2542005c01180c10c7a08cc1448c71257e0b5c14983110db60334175843705aa196438281f71a16277c5b58503047d031e00b802301820a3c1448c710e4e192c3468649018e1b6c64d80cd22321f442f88437040a004c60287d90165031e00b80230d2a030411a828f18e2379c50e81b71fa600841f380bf9c76000477840b392c20f84010c29300422c62057c0810fa20b1c26040a98526165458540a78046005a010c017051e0b5c149802113a62e040f292b30f621fec22d876f0526029c22b8065051e2e044e980a9176e30045d940a9948a005c16b856b1766047c45089c6814f0a4c4e981e725bd019600b80b30ae24e1c84d91ed004500b61f48522804311940168b29051e1c0c0ea8b29002e0a3c19b870318e20084011828901821b6c066843703ee2dfc370888109fd008614785a70042081c0628cc7060900b644a8017051e0b5c2328065016602bc05480711c86138427f802d13b50196390828f052601945c78a39017e15240538b84817f02fc00b828f137e28e4950809105ae161c0a48111170502fe14790e280cb119400b828f05ae0d2400b82d700ca0aec4c989c71551019600b80ab0162024406982d700ca128c1fc886d0dfe029c07280bf0c4e053429f80eb0ba902fe4bd84f7148d029e14782930a8245342dd832f0f89019600b82d7213e1ec43fd8463002e0b5c84f87b10ed6024418f884113a24a6c0be8bc0805b052c33283a506e1005e063802d002e006e230809c802f00b4209828f0526005c03280310082029c00d8ac9017e020c8bb86ff190e031c340821d1035031e232802c803703640538399073a2e5c0698313002e0194020801b005a0a4c0f780a922d2222c1448b9f24be03dc0638465181d03de016828f0385031e05380d90732006c4b940a780ca006c00b8b97005a104c147829316d62a9c07b822f018e029c4b940c78152031a07bc293005a104c147801b16d61c744ef8d0b03ca47f4032820904c6035206cc017005a104c0464065805a104c00b808d005a006c147806507321434431838b1f490196016841300ca006c14782931a1647f44ef80d516d60d443bd4065802e00b420980650119031e1d9814a814f00b420982930a06277a032c1ef0512005c05480af172e08dc07485d700c6222c5cf401b802e00b4209808d003607bc05780a90512019411b80e9246a20a49234065803607bc1448017015202bc0168413011a19d45cb828f052600c411883e70a0e0194805860f045e18dc053839d22d2222c4798101034a4ffc60f892f0892086c16d40a7881a42c42cf855c80cb00b4209821900ca005a00dc017172e00b4209828f05263454933801b0062010401380830462206c13c80658fc607da00dc02d0826005c00d804300fe337a00dc017005a104c68a9039011a0a2411b92350cce175c9338b9707ce191400d806506d62852032c017005a104c68a903907620a3c070857b066e0a7c51791931b923f4c74b8a291ddd006e11b802d08260a3c14985990b4a101c30592c1058613142bd84030d221aac3914017972e0194009801f15ae07bc053801b0246005a00dc02d051e01945cb8013003e2b5c0f780a70062006c1c5802d0826260497f863a814f0a24016829301b2029c4c085f7018d03660328013005a104c06c80f70fb20d7a07bcb9700ca004c00f8ad703de036401684131c9e4bfc528406580ca0366016841304310196032828918e24afc5cb802d0826034c59491bf0626036441c80f714a20d7c89385bd078a49bc19c8231056e090415d40f7972e034c189802d082615d460f80f70c1610e207bcd690af5036614480d3237e00b414980a7018f2e4c06340a7805a0a3c1c54065805a0a3c0328017014e0e2c5b740a780ca005c018801b16520a2406991bf005a0a3c053838907161eda053c2890062019400b801b01a646fc594843d006600b4209828f01c2003c347855680370a240168413051e2a9c42e91fc802f00c41448c71257e2e5c0168413051e08dc0538017263248d41f280f71db2006c06c81070a72086207bc0a7005a104c14980f70db60d7c4f340f7a57e00b4209829302ba2a1a00bc0a7002e19e434f4017814e141c241801701b202dc3c740d998e23b64016841305260a7c08b82d306be277a00dcc711db20a3c3458a95066d005e01882370512005c393865715161b6c39c822d0e0a006c0c44017805a104c149857b002e15cc59488a507da47f44ef906b0389029e01892bf005a104c9168e4f14a20f9c1f086671516) (ReplayFast.packedGroup 6 0x181460e808d1ca6191433b4071a36602f40cf819300b20d5c00380af00e201fc02180bb073e070c03e9335060e114c198430780860e7c0c1c41f03064874184859b0d6901c6038808d015e02f40cf828b00b2060c00383e70ca20c1c1c584210b9a0c821c5cb211f52212a183c2351df201c41d88617046602f400382bf1e6a1f347fc4071817a067c3dc876f0c0e45dc05d83c900e21fa2057c3c300fa02ec05783070f7102be11f828b07860e2c03e80bb015d0f0e1ab8059066246cc05e819305162dc454e8139183a02042aa80bb1c021dba108cdfb200e0f0c8134017802e084204bc017012d118600b851688b7005c6334021804214e222cc0170c21115e00b8ac28873005c378441f802e1e2219fc017067d106e00b8770880f005c3b043fd804218221fdc0210ba10fae00b8a648173005c05c40bb802e02ea1f1c0170bdd0f7e00b8fe08443008411043cf804216aa099c017026504860108120878f005c2a2430380420c0a1e2c0170d49043600b810c8407008410143b3802e2c021a2c02106890eae00b8684874b005c312439f802e0f8a1cec0171f3501e600b8078863b005c18e4397802e420a1c9c02107250e2e00b8f7e80b7005c02d40df802e037a071c01701c50e2600b870a86f700842d44371804217621b5c0171fc90da6010880086bf005c2744245804209121aec02110a50d6600b8f1486a7005c946435180420f7a1a7c02108e50d2600b8480868f005c44d434380423a0a19cc01721b10c8600b84908637005c4754313802e1ffa184c01717a50c1600b8f8685b7005c20f42d9802e242a169c0211a010b260108c10858f005c49e42c3804249ca15bc01712bd0a9e00b8a3e852f005c4994295802e13aa149c0171c8d0a3e00b8fba851b005c74a4289802e3fda140c0211ff509e601089e084eb005c60b4267802e328a132c0171589098e00b898284ab00845674251802e106a124c02124f1090600b87a2847f005c4f24229802e0faa0e9c01703a5087600b8cc2843300848eb4209802e2492103c0211e7d081600b893a83ef005c2bf41f5802e34da0f7c0211745079600b8dc080bf005c02f41db802e31620e2c01717bd070e00b8c98836f008488a41af802e23ea0d5c0211e6d064601086ba82c700840b141898042222a0c1c01724c105f6010888882db00844434161804222020aec01706a5052e00b893e8293005c945414580421412094c0170f91049600b89668247008423a41198042215a085c0210355041e0108848820b008442340bd802e02f2080c017052d03de00b81f481db005c47840eb802e249a074c0171239038600b893081ab005c48f40d3802e246a068c0171251033e00b88e6804f008401340c7802e23fa062c0171205030600b8900817f00842d640b3802e2462058c017122502ae00b89148153005c4a840a7802e256a051c017125901be00b892280cb005c49c4031802e241a011c017125500860948017802e0084209837a802f008c0108413014607bc00b8031257e31c459480ed190a07a437c91fd01a208d45bd93a106d231aa018c0310042104c05840238062008420980b10146005c95f8b2900461a5400580c7051900c603280a90156019405480310042104c05181ef002e0a4c59480ed13be0d1c5b591fd01a2008c27e80a70a1a0ea2032c28f018a005c03280230042104c051845f011a034c037850c8157008420980170046117c053850d01a5019601084130146005c6388c850046029c286847e8043005c0558021091602ac0108017014602cc8c1912f01a2034c0328023002e0a4c34985bd115902ce055837a8043028c0f78513004246a48bf80d28043313c2898021002e028c6ed880b00ca3f5401140ab8156005c01180bf0d2a02cc2de83e6817f028c1478017004644bc0679183014e164c40e40b3802e008c051912f01a2460c149800b0d2d02ae0518017052602ac05980230512002c34a8693018e22b2059c0ab014607bc85f80b1802e008c22f869501a502ae14780ab014607bc00b90bf0046117c057cfc1011902ae00b82931a16268c5908b6b04920f3c01180a7802e1b1c32840a38156005c01180a701220b5c149845f0166034c34a850d01ee028c1cc80d513be2dac1a381db12ee156c1fe40ab802e008c0538293016208d405f828f066e0cbc06086db01d603a41448233041a02ac0e380af1d3a326c90782eb01a619248b08c2307624e640808161110201344688f0d204e03842da90911be5040600b8023017e029c14783370db603041978289041a02ac11980af1d3a0bac90781c701d619240748c9b18464e64149886111aa034c1b992a10c7a1c8408088b911761f4c25a4101802e008c05f80a7051e0cdc36d80c1065e0a2410680ab046602bc74e82eb241e071c075864901d2326c61193990526218439088d5029a0c4404882d719020d3c43784f710a102be00b8023014e02fc147833701820cbc36d8289041a4a8431e809105ae196434682eb0ce202bc42d8805247a22342db88de815f005c14780230d1a0bac33880af12de1434063c5bd01a502be00b80a7017e0a3c011868d066e02ac3828659051206f436892a10c7a0b5c2fc8c1501ee02bc063923d113d031e1478274815f005c38280bf051202ac0de8023051e0cdc36885f907f61a341758671113e)) (q (ReplayFast.packedGroup 6 0x96485d8c911d7101468b0836f002217e445e83b6808b058462887270dfa1ae486f8045009203cc19c40498026007c3ec82c922c1011686f86b90da206f400582e7039202ba010c64b20ba04b409980150092011402080210cca1a2c3469253108a2304213843b134500863938021046a1a82010c041009204b421d80510042326c368801318a204b4324929102e63adc2838b6282e7002c096804100a20124010801319364a447ee8a23008a14544878a5f1d850146393812d0c96192400980150092011402081ad0d160d742e28133001619d437186b7090a04ec0fb8051173a3f740ff8a2302e6304a0fbc12d0092010421d41ad825a04cc00587270dc647444228427035a10ec51141c9826605f472284fa825b1924325812d088205160a28208825b04b42b581c90522099a096c6cf03921c9c005829106fa199449781330f5e04b40fb821308e203442368b408427008c2368b4483ef047c75782170389072600586db078e1b3c393837d0cca24bc58f870f026607240968fa4839311b4a0593b0837b002c08f413383921c9c0fb81bd163e1c3c00582c5026611b4a058b3a83ef192c3248145088249120eac66526e205b20e4c0eb0dfe11b49948b3a837b0a443444089838e02220dac28b162d06c632583fc8323001c81c418b865a1cac852415b8d3e13420a7c28506f905363938a24828f06441ff4089837a022209cc319029d027e015809e826b0d2405e41178ce20d1208acb8d086d043e25684af02cd03fe16d803f03ed03f637a883a81f708dc1438d4881f3052c09940f384a6093206bc5f70f85017e0e2845080070f8400183e70eba04e483f8291107a00fc27080f700be01e409c828b02ae4bd41b584d480f30cfc22b82d9073a266c3f982ba80bf0a4407b806302ae0a2c0d7814d06023f6c7a6833f05b20e744cd82f30575000e01f83b102f60f9c1f08c7909c225940bd829123660a2c00181c907be016c043853f00f1000e0ab8d91051605ec8d9800314c20fb403c827500be469c2a5830880f31e7c21a89f50ae60d6413f8db8800705a403c8b6f25ea21e48fe82d9186a039c001843b177a282203cc27516e22fec7a6839d08160392037c61718c23f7c087883e807f01bc1f3803f00de225c20e932b10c63e948be8607003a4cac037889707ca0e6c01f828b02ae08dc43184f123661f6c03c80d703f60dfc17a801f099609c461c82491751035e20983a922ee02ea03cc38100860ea40fd403f80de225c9958863046601bc20e83e7265608d444b87db0c0e502c01f801d05d601e406b8b7701e5035e303801d007e502c3ed806f083a0f9c11983b1265608d41758079056a0a2c30e861701ae485497986510c6206d206bc60718ba0b542fb8f9280f345dc02180bb073e0d4c0138343085e419c151875b147901be03c806f0fb64cac30383db279a08f499b4079a6564332037d32b00de433401f83db20e24f341cf839480df46cc303940b265601bc2b0850d055a0a7a037c157007e185c1d8806f082602f452883db0506096403c80d71e1e40ac50b900481af0e346fa406f9bee055c3ed932b0c0e01bc286933707323ea49e68283073e0962037d32b09c2181ca0591b3083a01bc15d803f1d8604440a08115092d01be4d1888f1336262c5f8806e80f33c3c109902a80df1cfc882403f90764cac06b931510c601e401f87310de61bd4303801d01fe011c17a801f01f203ec07e830b0516055c2f58117130e01ba08bc1b118f503fe1f380d780f220ec37a932b0c0e4cdc07f82c9008e3ea203cc97110761cc437a932b0c0e0a4c0378047193a01bc02383e680df181c00e883b0e621bd49958527004e26c407c92b1266e218c7d282eb04660d0a01fc03f0c0e007441d873100de1bd4995828b02ae08dc03c889707ce0f9491a8c7b003e035c8bb82c9266a07ec2fb87b70316218c1d44079807e20ec37a932b0c0e43341ed828101fe4cda01fc06f10764cac3988729008e00fc19b819d07a22944328829321dd01be41d87310dea4cac30382eb046626ec0238c9d07cd015e6ea84231afd0026893807f001e08c40048b990066051c70d400980de08c49a1807f224e002433f8dc91b1e07545244009822e01bc11880792686003c89380e7026a00042da825d104e354400480571d55045e037823100f2003c03f8dfb0c2a3c4c80380e700aa4a8a037c2cb04620afc08b86db001e056c07382fb00de40aa0adc2cb022e1b6c8938df71b1e1094590815b092a37aa17dc0e725ee4014037c42500dd0b2e11882bf224e01fc019800f1732051e7258e5f1afe33140a3415b82b6072a15fc07f1c36368409ac117026a1b6c1658f0f084a2c8209ad34307b63bf407387d90052117c8938ef1057e40dc09a8f0300ee0efc3a742cba24e39bc08b86db1e1e109424a815b03963c1a15fc3db224e3bc41f790370576075608b83db224e14dc163907123f903b609a84251e1e08f47838da101ce449c7378f0d0286123c0764135a76a117c632403b8d7a0dc201cc03b057e00e2057d20f1b9e28cc0ea407d80e208cc05e819f00fa025c1ab815d13cd01f603e807105f601c41e28357017a067c0c989e70c260ce406e844d0596147a03ec07d07ce01c41ab804303860ce44f3407d855601c602c823f06ae46cc3ed80710e5a4ca43c5883b026a) (q (ReplayFast.packedGroup 6 0x85404a831b00ee3f4c03d8f670f6a482c6158159006206540c6902b1d8e05044d5407b805e01ec12b820b0eea1e1c83290d703fa0fd417682f10196177408d8795027a06ea03bc01b1bf600bc006800f0516025409b80b5015a05a47d58413033e06640c3819320563b1c22a80310282009c7b380ef00f61d64089858b0eae41943ea83f506ca10f480e8103021900c622a80b5015a1ed4905859f045a2e7c1c980fd00b5003e0188fd3201e003420980771cbe10ac00740778a623d9c12b800d082601d45008175205610a4007c00f1ff100c60068413201e14c47b380310856397c05488da8063403c00684131ff200c4763829d171212ac2528499095e40ac813901d206214ac64a896080633fe48078531001a104c01881331a9a1d02018c42d0771006e00d800d00ee46cc21580310086107c02c8cd32055028625089f2812b179c2f68eac80ef00c400684371cbe01ac0068413051617dc6fd80e711b63d9a035c1571e2500c600d800d02ae10a421784131cbe3c4c8078dfb01ce00c4035861517b628642d792ed1d8d01ae00d800d1bf6185c018809d07aa409c1198f4700a610bc72f8429201e01dc1b381571e2607e40738d4b05221f6c1458413224a3154763903114321e74099877502761cd40788f728063006c0068429201e37ec2178e5f0446401c1198f4700a601dc1b381571e2607e40738d4b05221f6c145841307620e041ed812500d6409c0b487450e921cd43a880ef0142047409986151d8e04ec0578f728037003420981571ff23c4c007cdfb07962e22006c0a70036003403e8fd302ae003c02181c30829003e7fc800d02ae02f400d8007001e0f9c763805907623c4c61f926520610036007800d01560ec400d82351b223fe40188b891c3100c600d82331e8e13746fd400d801e025400d8235006204cc30a828b05fe035470c8d7d025a0034039928327960934176832b05ee3dcc0a68e61163e350a0a6c17f09c904b600d823501aa35f470c800f007e04cc8358e4d05160a4430a80ab00621f6c09d8f73028a04b416e83db1cc2392427281d70ee904b600d8d7d0466388c029800f007e04cc8358e4d06ce38640969026828b3504244824e8277440c2449214825b003c01781f9076202bc70591270fba1dca092c02b1981035600d82350466003c01f813320d602ac018816907623c4c8078f471bf600bc03b805301ce3302057c14306d902ae007803f014e04cc83580d4814f02540074031801e00fc0188e5f0832403c8358133015d00c605380311cbe02a60738dfa814f0a4451181df00ca006c11a828b001e00fc16b8fdf0c1a08e41a687a90f561e443c6831501561804054400f9bf6185c04e800f07aa409a007c617013a0ef46fd8617013a003c1e58ff8803704940538617003504960538125007e051409b4125827600fc09b80a700b208fc096807f051606d44098fab1c42315c09241459cbe055c8fe84191562403a09dc0a71eea05140bd803f014e0f9c09689650516446c02d8c79056e0c4c3a6813a828b029c05e8f748267055c7ef40d5a6c6397a053c29101aa0ec40fd876f0c0e346c99489a300ca0b7c23580a681ab1ee401f80d503f60f9c1f082910f9e116c7d5412d8c2e023404e82110c2e023404e807f12c1048e30b81231e761f3477f8d9b06463852091d2551012203c39b877f240e42548448d928223185c41f8fdf179e483c84a8b330ec5043e08f80fb831e101a043c08707bd03ce389865b0986186206ac1fb02f5019603280d500ca11ac5bf40d59b5600fc14b40b984a22bfc06a845d08da2c0c01f8b0a815f104c1638095807e47f2042c00b0d3d01463938021051a20ec0714049821e3d6a022c27b1d86406424d902e8043141c27080110622002c3938021065a0a44194868904ce0a3c441839700a201240224051838a0344074802307ba1ac4238916d0dd501161478311012a11b410989ad1682054437491e68043008407f80450093002c39385410dba30b435b83ea808b0084008832f01fe002c2738021023e141c270801106221ae4022940b163a450c1c2846d03c9011600584e701ee004439387050f0a1b1416b8233046a407c0228339041101161d8800b00b24cac01984ad00de044418240218a0e1384005872718ee04c4273802109721e3c11993290077057410440218a8215bc01d401180161c9c00882d705d20b9c4578a630dca281c35c854108ee1384010817d00773d6407287e48043002c920940b05190046224800b8042002c01d82e50022012407d401180160ba4005803b025a004435b8c510c92192c39391810d4208845fe81d50806279a008c00b00760b940108727008a4584008804921be0b3a024c2e90015011600582e9037a008401c803b1b22002c096834b026619d48c0830f0f5e3bd446082e08077002c09686490c961a2c022894d024605340e0803b07460862022cc510c9619240a2403b98a20822005cc5104120084096864b0e4e05840058695129a24bc35c8045009200ec042827322c901263f88236808b002c0108c510d2a1a2c0d8834708b1002e0b081bd004204b4324864b00161c9c02286e3163e1c3c8c0804907ce2834187404986fa05b458f852f0e1e014402484f1046d012602480f706fa05b458f80dd048a02e43ec843303b232bc2be840314be) (ReplayFast.packedGroup 6 0x203c3bf8049043e0012024c15705ae138400d91b30fb60a2c188804926521cb434a82e70da602e436681dd05722b344b88cbf035101260ab805900ae143425b801b0172086c0248311000a08cc1d891b30516003430b82eb0d9a077415a830b0dce2cfc02e83db089e463406b81710066048a02ec1570466003c7d484c91ce5015e0ab801b0ca101260ab801b001a4994599404587623b347938c3f07b63c9201cd1b3007e0cc417c8d2900e20cdc05a80ad0326011417580391006021c54e4045820a0bac0d783a107c246341cf841e807b055c00d9215066e0cc41198059007e0ec43ed800d05d60ad41528651001e2ccc1ed8077231a47f46158202807301c46948a27100500de02c803f05161c344268136806b055c02c803f061247f400d91b30fb60a2c0108013003e25c43e087d90b361f7499393f721e60f6c1738045055e15cc23c80f506620fba010d329007e0c248fe91b325064a445bd8c1d0886113c993848308f20112007c059007e0f9c1f0800f2002143432081372652006492186950c064a0c01091fd00920c22010cfbd02f203dc2e7400f80b20f9c27083e11b22001401f83b100360a2c0068c79098e141c0078233004210ec21a85f7010e0b5c30b865105d60ad403b86e705b201e45de8e728043003c11982d700b20f9c28380371b220c6c05c8005007e0ec4145800d0c2e47f411481d3243e1ea43c882eb056a01dc37382390191003e02c83e70a0e00fc00d81370007003c00140058072016401f80050cfe015a002c039006a008402c803f00360cc4176803d23fa081463082f7051600fc8fe8c61076203fc6d98311001a2cac0328b3300ba00146c7819d1b3901969bc87d900264f2a02ec00d166600146d184a7220900f601c8059007e00f463080578776031a01ec05901fe00d401c828b0bee006c19882f7001a01641d88437033a065c8d9915500420dfc1768617007a19449be86750c3e162440487971b66320c6c7403d807e0ec48d9828b001a2ccc2308db3000a368c4a59329036e4c9c1c483a6807300d40108059007e006c145804300722b3431081c3265218742cc85a5185610bc9ad846101fe227c669863f1bf100e601a8059007e006c8d980391b923ec48e6833f073a09dc18b845d018100e6010839f006a46cc0cf801b0a3a016401f828b183a0cc401c837f210e3e8c3aa80fe807304d403e8c5f026d00d600d8038800b003430b8005006a083c3e687771b521cec38692551bc100166c08623000a203c2c4816b0cfa35c41198dbc800b1e643bf8005054100e619b8a2f1b91008601e805907c2364401f83b1003646cc00686170cea4ca472985890032018402e9243101a203c94180390f7a1dfc010805718c20de40348d98804308745b88020807b016401f83b1001a185c6ea8da1007a0194035807b026e36a49c7841323fa01c47d8407b80b200fc119800f1b7901ae6d083b1051617dc2a78b8880cb368402c83e1007e0ec400d828b001a185c02b87411fc6318433f8da9242a1c3202cc0e30c0e003430b809d07ae0f4c8d980931be500860ee8dc880371ca441d80e30e5220ec00d91fd0042006c394883b0fb61224a05805923660a2c032908b22f602dc03d832f00d6083404a93cb00261f647ee875f070e08cc82c82ea812b297c12c407ba36601948bd908b016e502c02c87db051604c40a292f504660a6a032c3b1281601640068065026208ec0c28b7b25ea1b6c11982eb16660ad403b406580361ca441d87db0912502c02c91b3051601ec1888a1d16ea2dec1fb8c73088631ac1e6831f00c901ee00d872910761f6c244940b00b246cc145807b16ea2dec1bb906b249a393c2218c7280f701ec00d940b0bf61ca441d828b026e085407c829304521ff4102407b801a1b6c59983b12816016411982eb056a01dc8ee825a80ef185c03b401b80360086010837a80371f6ca0591b30e5220ec24480590516006c21b843b211645ec1c0810f0886072c0358bbb082e0064415823705a23ca2035c0cd065e05949de401b80361f6ca0591b307621ca4244828b0a8215ac2b880f700d6447435693cb003201ec11982eb05822fa4113407b870a283c0e8406b8ae2016403587930b0901ae2a0872910760164006823305d60ad40358b7b10aa407a035c5410c2e0c44868806b166601de41f86e718c101ae1ce88552209006e394883b001f052c22e89a4801b01ac00780771cbe006c0068617012a3d9c09b8dfb00f6027405390630779029e209843d01ce15a203dc07b00ee397c04a8dfb00360a2c09b800f1ece17b40998035001a104c01f838105de039c11185b90486401c62482ed0e1a20d4409409580ee397c00783e90036003409b828b1bf601ec05480a7236602541119155007e401c38683db1282204a054c00d0e5220ec03d8dfb00360a2c09b80771cbe003c3ed91b3281602541118489090e4a0c926837f200e02fc00c90430e19029e03d8dfb00360a44145813700ee397c007800d0fb6088c80385d7246a025401f838106fe0f6c386911b1026045c8f18a2f04960ccc7e94095803604dc6fd80771cbe003c111900701ce0a447d590630c0e4ca40a5407b80ee003c1f48435001901de148807700f6016419b407b9fa60a4403b8059145d01de02c8d6100363eac007800d08260a4409b828b1bf6)))) (q (q (ReplayFast.packedGroup 6 0x39200fc28b02ae016400183e5007e009400083e70086002405683df16e20184083864105d5005e18680158bd632b405093d0801346cc11f91fd00e219040c4830d052a17aa000c0250466055c02c800307ca0f9c002803f00361f6c00686170742002483a84db038e06fc00091fd002a005c00f80710086001c0d283a51da60da46568b330301007e0ab801b002e08cc001805907ce00141d8800d0c2e20fc9798553003e067401984ad02860f6403789a30b6a03b45cc401f8346449c3ee82ea802f0cdc05e8552802b055c02c803f000247f400187db0012136c0e781bf038e0f9c002801b23660a2c2fb853f001e00541f985792046005c0a1827d1d85005e4d182cd0136397200ac28b0bee000400187db0012136c0e781bf038e055c02c83e507420f9c00d91b3002a046402384790345005602c803f000247f400187db0012136c0df8025063602e40f487db051608e416b831102760d343d5878d002a097a000c0030fb6002426d81bf024e055c02c83e50742009411982d7063602e419d83e7000a0ec400d91b30516104c1c0820700e6000411c85f7010210dc161857702d207a4188813b069a1ec43d48791002a386c0738125009e014c0dd826b1d9e3b4429080b2802b00340ab805900060f9400283b10c2e00dc33a84d90b11000600180090fb6055c02c83e70702081c1bf84db004a08cc00283b10036003400a8a2f066e3bc40008017085e0aca00bc02f0c2e1f3470f4015839e06fc056808f071e08aa004c05900060f941d08025046619b41f3803f23661f6c14584d3002e00541bf8381001209540c4801f004210a45d4862d0fba20aa010d1b300b2000c1f38025046619b400b8015051600fc1f284d300120dfc12a83a10702062400f802b004200a2015c38106fe0e7c056847d175100a602c800307ce005c3ed85e3035100860128157003646cc2e9401f8bee0dac00f8b710229007e9d0830b003e4ddc1274015802e055c02c800307ca134c1d083e7007e006c8fe80150b4a166c23d921d0f8215cc5a480132796096200ac15700b200fc145822923fa009416b831b0172000c1f283e7000a0ec400d800d0c2e00c400980150052010c1c1814900421214326844103a62ccc30e921f00561eb43d48239049a035c3cd8791019209a437382bd161d00c68fe815723660a2c00687c10fb216643ee81d3006200ac2fb836b2796007c24282d3150e0e9433d86fa80631f641cf82410626060a015c1670cf64bca00bc15700b2000c1f284d3007e006c14580f7002e02f48fe857b053e09641b586ad10ce07642d28d5e802f03dc0ab805900060f9426983a1004a08cc33682d707ce00fc00d828b06fe0e0400b83df08fa0c0a00bc0f7003e005c51787ed005618b423d87dd01b100ae0a38484804b055c02c800307ca0f9c01f801b0fb60a2c647823710261c3488d84d31c420094004833702b500963ed8c8f0aa2074a007c0810175002631c8941185606aa001c02502ae016401f801b026e00241f090010f9e000a004c0090516055c02c803f004a04dc02d800f0762006c8d987db07b60e7c021817100fe107c01580ad006200d477e4031826e2aac905862127ee05642cf85a50a1a00c495c81931662316a01ac00d200a102c30b8f5d04ae3efc3b2812903263aac5cf85c5021100ae8d98009073e010c0b8841f02ae01641ed800f00361584802400f801200940ab80590762006c0068617072200141f0808d06fe003c2da802a801f104c021839f001a17241c88157001e02b401a88090e6e30dc7814035801a185c2c485df0cea0f3c599400f873e055c0068353075624240398f0303ae0ac43a28ed714b63992004c157000a01641d8800d0c2e00242da800f0057136492a400f8056003c725402b801a00242da815700b2003c1f08025026e00fc1d8828b0c2e039c7ec8f9714523aac01585f7179e30ec66680c50eee0b7c5aa402b808e3ffc20c8bdb03f62f3c12e8437054e00ac7df400982ae003c0048efc805706740fa870680130a2c0ab80590762003c1f08e1b01ce00ac00d800d0c2e015411184bd174a2ccc3a48f0300121d442fb841308523b7478780752476027c5bd8169066d003e0ab805907b6003a012c039006a009401e8b78807300940248157000a08cc02c83b1001a185c0f982eb056a1b9c7964035804a01240ab80050466016400d828b05d6132415a803500722de201ac3b1001a185c0f98e970dce00d43288f2e806b3b341d8879d039a0112012c04902ae001402c83b1001a185c33a8589101e1dfc10f9329004a4b2c0ab805909920ec430b800d0cea1624407877f0d2a0b9c002801b236634a460e909701fe33b438a402582ae006c02b833700ae055c02c800f006a0e041d88617001a19d42c4880d0e9602e49948049000a00fc00d828b01f600cc012804d003201b49418065067e471c16c402582ae0a2c02c803f001e00d41c0805701f600cc0b4801b06620dfc20983db0762185c00686750b1220343a985072652138402e8197086e17dc01290fb004e01cc032840b014a2a02032c1570036015c02c91b3183a0a6400783db01720b5c024831b069a1eb43cd800d0d2a2ccc1738233076201dc59e811080bb055c007805907020624145803f01f602e416b8cbf0345015e0ab80590762185c00686750b12) (ReplayFast.packedGroup 6 0x212005c3110172000c89d87b10ff6003c00b81e700c1000e23680eb003a227c022802701c2002c3938051000600e401988830ae21c840118047005a034441c869d024e006416b9122805b138c6c387f90fea1f9c3f5812b019d009e0138023008a007444f803900660fe40168839039e4522016c039004e008c019914f016217f42ac83f9008a0ec400e80d109c600b4074824722e64d1c02384830622078441b86c300ae1fd43fb82390f221e34136826104be02642d1402d804e008c01c8033229e156405881b9018d009e019854d0d4e011400e889f0032079c27b87f90fea1f9c3f58027005a0344276812f221a011c069822501d100b62838839267a0e640e7846f005a112a013c01901722044063401d88da011401c871b0cea03ac27a801d0046150c01b837307020dfc01380e10d4e252c01880d10cb6130c36440318066011401c839907f62db41a7846f003212c43ef81e6804f011401c837f06e619d400280330cea03ac02389770fea1fac01883e9089a01147e687f70ed205442a184f500561cac01380350eda033a01ac1e1062205bc4bc863d0969009e0f081510069001601980450072004c0028026806f0114236803b006e00f400280e0807b00f423680eb003a008c2a184f50066011433a894b003203cc0f3865d01a21fe406983990fc212cc57b403d806e0fa401d846d003a008c07580390cea00f49c3865101c2252c35385431ffa1b2424c88330f4e148a01ec037007611b4075801d0046150c02280390cea10b40028651196900de01d846d01d60074011854309ea00dc0198043007219d42268435086202c40cd85710bfa194407086a7129611446ff8ffd0d061c5c09f85db19f500ee23680eb003a008c2a180390e3619d4023897702a207843fa87f70fd61da401883e9086a024401ac1c502ed00c60a8854300660114622852501a211bc1cc8af7003201948f880d2803b11b407584f5006600e433a83f9003a10d4218856d0ad6038418e91731836017a00ec045006600e41fc80db1f9a13d433a837307020dfc0b1835103de09e435780470a8211bc070897712961fe43f084b080270cb48ac85710bea1acc00291970861001e02c8451001d0016018832d0e56062c00285f5140e49045b28b9d003a004c041897111b10016018818b065a4f640f8800528061af4359803500760e7c05a800704020554164403b8022465c9c34035865a465435e818b0e5607c445b808b034d00c601a8031006500d6380809715e100c601a80310056184c0299311009a37c4117803d07b600ea01ec69f02621eda01dc02b1be208bc0268031270e04c497a8048806b00ac988800b01be3504578804d007900c60158613003a00d401d839f005603742b185c3037e08bc02080311be228d46a04035807600d201ec13113f500ee1cf802b26220f9c005850c806b00ac309805307360484393839f2079009e226802a8033033c2368016800b009c00591b70b2610b42b586d50db600d4002803d09260ed400c83ad099a313c01d40198daa1b3c013856b001646dc01a8005003200f41da842d0db6018c4e58509179600ea00cc41100322c8a01ec44523c22bb2002c02708520f9c01a800b000a00fc78e8492800b1b6c36a80270ad600d4214842d0d9e002c8db803d0b7e001482e8445212500f61f3800b007a396c935403d8016016c30984470e7a47140a74035804e10a44b0842d0db6002c1f080350a260f8401d84f91796135c603403b96ee013a01ac00b0b7e194c31785131576313c7b18a72804f1b5436d803b214a02f401d800b236e1b5436d90a50d9e00d4206806700d2124c39e810b0b7a01b401e8049003a0e645bd8baf15e22ae4151804b004d01a6034806d87de0122033c231000a2f9401e4035880a00d201dc00b236e019c36d90a3007616fc5bd804880771b6c294840f2146102436a800b0aea194c39e89710c2606840154001800200ea035c001087101a6000860e80cb00041f1406180022cea02ec00114fd016e00083b280b300049dc405780020e5a02ac0010a75014e0008374809f00041af404d80020ce2024c001058d011e000828e808b0004146404380020a2201fc001195100f600082aa8073000413340378002099201ac00113cd00ce0008208806300040ae402f8002300a015c001020100a60008a2a804b0004577402180022be200fc00115b1006e00080a2802f00044d6401580022d02007c001169900360008b26801300045a240058e7a0ed400886868007002c17e40018522055c05c805900060f941f38005007e0ec400d87db0516003430b831b004a0b5c1198001001246e40078015002e04ec00f886300420ebc7ea82eb16660ad43738f4280430184415401fa652190400c9282802f46cc3ed8b7710c61cb433b80890615003e14585f704660f9c0ab91b30c42106c00785a50cd210bc75b81e301fd0026000802502ae016400183e507ce001401f801b23660a2c00f839f0086002410e80bd04c6076c32083af085e064419b8fd5083e005c137401f8002009416b831b02ae02e402c800307ce006c00a92f30aa6218c8d986771839005601f833f0e320d5446982d90f621fec83b40098002009416b81570172016400183e507ce001401f801b23660a2c1cf8043000e00242179155003e473400a840b11a6)) (q (ReplayFast.packedGroup 4 0x182007c97700c1002e048806b03e215c49ec82a90aa50016001800f000e227c0008033000a07c403086510c7e19745a1802500420b8c1238361087e18d437a86f712824cda002c00300020012003c0030002004439782e9001e005c1f8800580520c9402a4001800600cc002816900d6006c0f0800106b60c44143801f0682030c01c8045000e002400581510e121d9c3b4874300421fac3fb8329001e28c400e8400800f05a4035801b06220fe4030855b00320cd4007917308de001c00a848309c61b0c3c18a8f050606cc3fc8391258d001e0308519023e001a00cc3f9102a220c2b5851502be14cc929400da29e00e2002c003003600041ab802927b2003c188832700421aa4233800d000a00cc1ad8287003e0064004854702a6459c19e87a50ff61e9c2009107008a0076270846f09764cf400a401980360d8c37e80610ab222c444f90df09c21b2c34d400583d6000c00d400186220004002400b80d600a41e08008800b02e489d87b10ed600ac00180390066011c00d914f256a0022000c00504660c4405c913b0f621fec39281ed0016161c01c80330002091c1958cd2801700ac001804500664c440174005862202e489d87b10ff6002c44f80050662159439281ed0b0e007401c8033001e091c2a38008800b0014005c00b00a2) (q (ReplayFast.packedGroup 1 0x5425f8060800300e40018017000e227c001801b050e007c0618001000a002c235809d002600a400787f50fee04e43b48021149615042b5800911ea) (ReplayFast.packedGroup 0 0x60174000802b0172000c0228033001a467c98880090722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31541 : (runProg 6 (evenMask 217) (s31541,get4 s31541 0) p31541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R Z7784 u116 116),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1906,(R Z5838 u106 106),Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6884,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4278 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1168,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,(R (R Z7105 u54 54) u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),(R Z4787 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R Z5533 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u48 Z2260 48),(R (R Z6488 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3255 127),Z7268,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R Z4919 u76 76),Z702,Z702⟩,⟨Z1751,Z5709,Z1751,Z1751⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6730 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R (R Z7842 u54 54) u118 118),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),(R (R Z5105 u26 26) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1935 40),(R Z5964 u68 68),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2920 49),Z6927,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z270,(R (R Z4416 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1260 u26 26),(R Z5371 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2149,Z6168,Z2149,Z2149⟩,⟨(R Z3122 u116 116),Z7133,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4816 u26 26) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1515,(R (R (R Z5552 u26 26) u90 90) u106 106),Z1515,Z1515⟩,⟨Z2313,Z6578,Z2313,Z2313⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7332,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z718,(R (R (R Z4969 u26 26) u76 76) u90 90),Z718,Z718⟩,⟨Z1800,Z5746,Z1800,Z1800⟩,⟨(R u113 Z2531 113),(R (R (R Z6762 u54 54) u68 68) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,Z5146,Z1046,Z1046⟩,⟨Z1989,(R Z6012 u68 68),Z1989,Z1989⟩,⟨Z2986,Z6997,Z2986,Z2986⟩⟩,⟨⟨(R Z299 u86 86),Z4546,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1370,(R Z5394 u86 86),Z1370,Z1370⟩,⟨(R Z2211 u47 47),Z6276,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3165 127),(R Z7167 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4859,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5574 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2348,Z6660,Z2348,Z2348⟩,⟨Z3326,(R Z7389 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R Z5003 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1826,(R Z5769 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2577 113),(R Z6830 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3642,Z7708,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4110 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5176 u106 106),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6054,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3045 127),(R Z7035 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4726,Z353,Z353⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5509 u26 26) u90 90),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,⟨Z3226,(R Z7224 u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),Z4877,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z5617,Z1655,Z1655⟩,⟨(R u48 Z2364 48),(R (R (R Z6701 u54 54) u116 116) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,Z7479,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5027 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5799 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2671 u20 20),(R (R (R Z6854 u54 54) u68 68) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3710,Z7754,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,Z7804,(R u1 Z8 1)⟩,⟨Z864,(R Z5078 u86 86),Z864,Z864⟩,⟨Z1918,(R Z5846 u106 106),Z1918,Z1918⟩,⟨(R u127 Z2841 127),Z6896,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4294 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5349 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2137,Z6136,Z2137,Z2137⟩,⟨Z3097,Z7113,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),(R Z4791 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z5537 u26 26) u90 90),Z1495,Z1495⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6526 u54 54) u118 118),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z7282,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,(R (R Z4940 u76 76) u86 86),Z706,Z706⟩,⟨(R Z1760 u106 106),Z5715,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2509 49),(R Z6738 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3524,Z7646,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R Z7848 u54 54) u118 118),Z35⟩,⟨(R u84 Z952 84),(R (R Z5110 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1955,(R Z5978 u68 68),Z1955,Z1955⟩,⟨(R u113 Z2940 113),(R (R Z6944 u54 54) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,Z4474,Z275,Z275⟩,⟨Z1280,(R (R Z5375 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2153,Z6202,Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7140,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4820 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1530,(R (R Z5557 u26 26) u90 90),Z1530,Z1530⟩,⟨(R Z2319 u47 47),(R (R Z6596 u54 54) u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3292 127),Z7348,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z722,(R (R (R Z4973 u26 26) u76 76) u90 90),Z722,Z722⟩,⟨Z1813,Z5755,Z1813,Z1813⟩,⟨(R u113 Z2537 113),(R (R (R Z6777 u54 54) u68 68) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,Z7684,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1065,Z5152,Z1065,Z1065⟩,⟨(R Z2024 u104 104),(R (R (R Z6022 u54 54) u68 68) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,(R Z7006 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z317 15),Z4578,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1381,(R (R Z5398 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2218,Z6292,Z2218,Z2218⟩,⟨(R Z3198 u54 54),(R Z7171 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z588,Z4863,Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5580 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 Z2352 48),Z6670,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3353,(R (R Z7397 u54 54) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),(R Z5012 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1830 40),Z5776,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2597 49),(R (R (R Z6837 u54 54) u68 68) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3649,(R Z7724 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z150,Z4142,Z150,Z150⟩,⟨Z1142,Z5186,Z1142,Z1142⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6072,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3056 127),Z7043,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4738 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u84 Z1438 84),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u48 Z2247 48),(R (R Z6444 u54 54) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3232 63),(R (R Z7236 u54 54) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,(R Z4884 u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5631,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2373,(R (R Z6710 u54 54) u118 118),Z2373,Z2373⟩,⟨Z3452,(R (R Z7488 u54 54) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),(R Z5031 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨(R u49 Z2712 49),(R (R Z6871 u68 68) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3722,Z7758,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z7833,(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R Z5082 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1923,Z5868,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6905,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,(R (R Z4370 u26 26) u90 90),Z247,Z247⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5355 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2141,Z6148,Z2141,Z2141⟩,⟨Z3109,Z7118,Z3109,Z3109⟩⟩,⟨⟨Z472,(R Z4798 u86 86),Z472,Z472⟩,⟨Z1500,(R (R Z5542 u26 26) u90 90),Z1500,Z1500⟩,⟨(R (R Z2293 u76 76) u112 112),Z6548,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3264,Z7289,Z3264,Z3264⟩⟩,⟨⟨Z710,(R (R Z4944 u76 76) u86 86),Z710,Z710⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z6747 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R (R Z7650 u54 54) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R (R Z7852 u54 54) u116 116) u118 118),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),Z5125,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5986 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2952 113),Z6978,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z286,Z4502,Z286,Z286⟩,⟨(R Z1286 u90 90),(R Z5380 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2157,(R Z6222 u116 116),Z2157,Z2157⟩,⟨(R u63 Z3140 63),Z7159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4825 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5561 u26 26) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2330,Z6612,Z2330,Z2330⟩,⟨(R u127 Z3299 127),Z7356,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,Z5760,Z1818,Z1818⟩,⟨(R u49 Z2543 49),(R (R (R Z6791 u54 54) u68 68) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3618,Z7691,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4050 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),(R Z5158 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,Z6030,Z2029,Z2029⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7025 u54 54) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4638,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1390,(R Z5406 u86 86),Z1390,Z1390⟩,⟨Z2229,Z6334,Z2229,Z2229⟩,⟨Z3210,Z7182,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4868,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5598,Z1629,Z1629⟩,⟨Z2356,(R Z6680 u116 116),Z2356,Z2356⟩,⟨Z3375,Z7438,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R Z5016 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1834,Z5787,Z1834,Z1834⟩,⟨(R u113 Z2633 113),(R Z6844 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3668,Z7729,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4170,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1154 u24 24),(R (R (R Z5329 u26 26) u86 86) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2084,Z6086,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z7052,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4744 u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,(R (R Z5519 u26 26) u90 90),Z1455,Z1455⟩,⟨Z2252,Z6470,Z2252,Z2252⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7246 u54 54) u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z689,Z4897,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5654,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2394,(R Z6715 u68 68),Z2394,Z2394⟩,⟨Z3462,(R (R Z7595 u54 54) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5036 u76 76) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1887,(R Z5818 u106 106),Z1887,Z1887⟩,⟨(R u113 Z2739 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3745,Z7762,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R (R Z7838 u54 54) u118 118),(R u65 Z24 65)⟩,⟨Z935,(R Z5087 u86 86),Z935,Z935⟩,⟨(R u40 Z1928 40),(R Z5954 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2865 40),(R Z6914 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z264,(R (R Z4386 u26 26) u90 90),Z264,Z264⟩,⟨Z1235,(R Z5364 u86 86),Z1235,Z1235⟩,⟨Z2145,Z6156,Z2145,Z2145⟩,⟨(R Z3118 u116 116),Z7127,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z484 u26 26),Z4808,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1508,(R (R Z5548 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2301,(R (R Z6564 u54 54) u118 118),Z2301,Z2301⟩,⟨(R u63 Z3268 63),Z7296,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R (R Z4950 u76 76) u86 86),Z714,Z714⟩,⟨Z1796,Z5730,Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R Z6754 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3561,Z7663,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5138,Z1023,Z1023⟩,⟨(R Z1975 u118 118),(R Z5998 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2958 113),Z6988,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z295,(R Z4526 u106 106),Z295,Z295⟩,⟨Z1355,(R Z5387 u86 86),Z1355,Z1355⟩,⟨Z2191,Z6232,Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z7163,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4850,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1553,Z1553⟩,⟨Z2343,Z6626,Z2343,Z2343⟩,⟨Z3319,Z7365,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z738 15),(R Z4988 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1822,Z5765,Z1822,Z1822⟩,⟨(R u49 Z2550 49),(R Z6825 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3633,(R (R Z7695 u54 54) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,Z5166,Z1082,Z1082⟩,⟨(R u40 Z2036 40),Z6040,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3018,(R (R Z7029 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4682,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R (R Z5428 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2237,Z6346,Z2237,Z2237⟩,⟨Z3219,Z7191,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),Z4873,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1645,Z5608,Z1645,Z1645⟩,⟨(R u48 Z2360 48),(R Z6690 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3417,(R Z7450 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5022 u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1838,Z5793,Z1838,Z1838⟩,⟨(R Z2645 u116 116),(R Z6850 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3703,Z7736,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4262 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1161 88),(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2109,(R (R Z6096 u54 54) u118 118),Z2109,Z2109⟩,⟨Z3082,(R (R Z7066 u54 54) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4754 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,(R (R Z5529 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2256,Z6478,Z2256,Z2256⟩,⟨(R u127 Z3251 127),(R (R Z7255 u54 54) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z694,(R Z4910 u76 76),Z694,Z694⟩,⟨Z1735,(R Z5673 u106 106),Z1735,Z1735⟩,⟨(R Z2398 u112 112),(R Z6726 u68 68),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5041 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,Z5829,Z1899,Z1899⟩,⟨(R Z2750 u118 118),(R Z6880 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3760,(R (R (R Z7766 u54 54) u116 116) u118 118),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R Z7788 u116 116),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z5840 u106 106),Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6889,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4282 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1171,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1171,Z1171⟩,⟨(R Z2133 u106 106),Z6118,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3094,Z7108,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4788 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R (R Z5534 u26 26) u90 90),Z1491,Z1491⟩,⟨(R u48 Z2261 48),Z6490,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3256 127),(R (R Z7270 u54 54) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z703,(R Z4920 u76 76),Z703,Z703⟩,⟨Z1754,(R Z5710 u106 106),Z1754,Z1754⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6731 u68 68),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3500,(R Z7640 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R (R Z7844 u54 54) u118 118),(R u65 Z31 65)⟩,⟨(R u84 Z949 84),(R (R Z5106 u26 26) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1937 40),(R Z5968 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2921 49),(R Z6929 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z271,(R (R Z4418 u26 26) u90 90),Z271,Z271⟩,⟨Z1273,(R Z5372 u86 86),Z1273,Z1273⟩,⟨Z2150,Z6184,Z2150,Z2150⟩,⟨(R Z3123 u116 116),(R Z7134 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4817 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1516,(R (R Z5553 u26 26) u90 90),Z1516,Z1516⟩,⟨(R Z2316 u47 47),Z6580,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3273 63),(R (R Z7341 u54 54) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R (R (R Z4970 u26 26) u76 76) u90 90),Z719,Z719⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6763 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3591,Z7677,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3986 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1048,Z5148,Z1048,Z1048⟩,⟨(R Z2003 u47 47),(R Z6014 u68 68),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2987 u26 26),(R (R Z6999 u54 54) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4550,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R Z5395 u86 86),Z1371,Z1371⟩,⟨(R Z2212 u47 47),Z6280,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3166 127),(R (R Z7168 u54 54) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z580,Z4860,Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5575 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2349 48),(R Z6662 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,(R (R Z7390 u54 54) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),(R Z5004 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1827,(R Z5771 u106 106),Z1827,Z1827⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6834 u68 68),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3644,(R (R Z7710 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4114 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5177 u106 106),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z2042 40),Z6056,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z3049 127),(R (R Z7036 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z354,(R Z4733 u76 76),Z354,Z354⟩,⟨(R u84 Z1425 84),(R (R Z5510 u26 26) u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u48 Z2243 48),Z6436,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3227 u118 118),Z7227,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4878,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5623,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2365,(R (R (R Z6702 u54 54) u116 116) u118 118),Z2365,Z2365⟩,⟨Z3437,(R (R Z7481 u54 54) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R Z5028 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5801 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2672 u20 20),(R (R (R Z6861 u54 54) u68 68) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3716,Z7755,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R (R Z7810 u54 54) u118 118),(R u1 Z9 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5079 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1919,(R Z5850 u106 106),Z1919,Z1919⟩,⟨(R u127 Z2846 127),(R Z6898 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4302 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5350 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2138,Z6138,Z2138,Z2138⟩,⟨Z3100,Z7114,Z3100,Z3100⟩⟩,⟨⟨Z455,(R (R Z4792 u86 86) u106 106),Z455,Z455⟩,⟨Z1496,(R (R Z5539 u26 26) u90 90),Z1496,Z1496⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z6528 u54 54) u118 118),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z7283,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z707,(R (R Z4941 u76 76) u86 86),Z707,Z707⟩,⟨Z1761,Z5717,Z1761,Z1761⟩,⟨(R u49 Z2511 49),(R Z6742 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3527,Z7647,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R (R Z7849 u54 54) u116 116) u118 118),(R u1 Z36 1)⟩,⟨(R u84 Z953 84),(R (R Z5112 u26 26) u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1957,(R Z5980 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2943 113),Z6960,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z277,Z4478,Z277,Z277⟩,⟨(R Z1282 u90 90),(R Z5376 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2154,Z6204,Z2154,Z2154⟩,⟨(R u63 Z3137 63),(R (R Z7143 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4821 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,(R (R Z5558 u26 26) u90 90),Z1536,Z1536⟩,⟨Z2326,Z6600,Z2326,Z2326⟩,⟨(R u127 Z3294 127),Z7349,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R (R (R Z4974 u26 26) u76 76) u90 90),Z723,Z723⟩,⟨Z1814,Z5756,Z1814,Z1814⟩,⟨(R u113 Z2538 113),(R Z6782 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3615,(R (R (R Z7685 u54 54) u116 116) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4017,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1069,Z5154,Z1069,Z1069⟩,⟨(R Z2025 u104 104),(R (R (R Z6024 u54 54) u68 68) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,(R (R Z7007 u54 54) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),Z4586,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R (R Z5400 u86 86) u106 106),Z1382,Z1382⟩,⟨Z2219,Z6310,Z2219,Z2219⟩,⟨Z3200,(R (R Z7172 u54 54) u118 118),Z3200,Z3200⟩⟩,⟨⟨Z590,Z4865,Z590,Z590⟩,⟨Z1606,(R (R Z5584 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2353,Z6672,Z2353,Z2353⟩,⟨Z3357,Z7412,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),(R Z5013 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1831 40),Z5777,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2598 49),(R Z6839 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3651,(R (R Z7725 u54 54) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4146,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1150 u24 24),Z5192,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6080,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3057 127),Z7047,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4740 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5515 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2248 48),Z6446,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3233 63),Z7238,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z680,(R Z4886 u106 106),Z680,Z680⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5650,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,(R (R Z6712 u54 54) u118 118),Z2382,Z2382⟩,⟨Z3456,Z7567,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5033 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1873,Z5810,Z1873,Z1873⟩,⟨(R u49 Z2717 49),(R (R (R Z6872 u54 54) u68 68) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3733,Z7759,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R (R Z7835 u54 54) u118 118),(R u65 Z20 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5083 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,Z5882,Z1924,Z1924⟩,⟨(R u127 Z2852 127),Z6907,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z256,(R (R Z4374 u26 26) u90 90),Z256,Z256⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5360 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2142,Z6150,Z2142,Z2142⟩,⟨Z3110,Z7123,Z3110,Z3110⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4799 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1502,(R (R Z5543 u26 26) u90 90),Z1502,Z1502⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6552,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R (R (R Z7290 u54 54) u116 116) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z711,(R (R (R Z4945 u76 76) u86 86) u106 106),Z711,Z711⟩,⟨Z1774,Z5724,Z1774,Z1774⟩,⟨(R u49 Z2520 49),(R Z6748 u68 68),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3538,Z7651,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5128,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1972 u104 104),(R Z5988 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6979 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z288,Z4514,Z288,Z288⟩,⟨Z1287,(R Z5381 u86 86),Z1287,Z1287⟩,⟨Z2159,(R (R Z6226 u54 54) u118 118),Z2159,Z2159⟩,⟨(R u127 Z3151 127),(R Z7160 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4827,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1550 u86 86),(R (R Z5563 u26 26) u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2340,Z6616,Z2340,Z2340⟩,⟨(R Z3316 u112 112),Z7357,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4981 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1819 40),(R Z5761 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2544 49),(R (R (R Z6816 u54 54) u68 68) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3619,Z7692,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4058 u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5160,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6032,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7026,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4654 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1392,(R Z5411 u86 86),Z1392,Z1392⟩,⟨Z2230,(R Z6338 u116 116),Z2230,Z2230⟩,⟨Z3213,(R (R Z7186 u54 54) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),(R Z4869 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),Z5599,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2357,(R (R Z6682 u54 54) u118 118),Z2357,Z2357⟩,⟨Z3378,Z7440,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z5018 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1835 40),(R Z5789 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2634 113),(R (R Z6845 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3686,(R (R (R Z7730 u54 54) u116 116) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z194,Z4178,Z194,Z194⟩,⟨(R u88 Z1156 88),(R (R (R Z5330 u26 26) u86 86) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2104,Z6088,Z2104,Z2104⟩,⟨Z3068,Z7058,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),(R Z4745 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,(R (R Z5521 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u48 Z2253 48),Z6472,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3248 127),Z7251,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,(R (R Z4905 u76 76) u86 86),Z690,Z690⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6719 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3465,(R (R (R Z7630 u54 54) u116 116) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5037 u76 76) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1893,(R Z5820 u106 106),Z1893,Z1893⟩,⟨(R u113 Z2743 113),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3756,(R Z7763 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,Z7839,(R u65 Z25 65)⟩,⟨Z937,(R (R Z5102 u26 26) u90 90),Z937,Z937⟩,⟨Z1929,(R Z5958 u68 68),Z1929,Z1929⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6915 u54 54) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z267,(R (R Z4402 u26 26) u90 90),Z267,Z267⟩,⟨Z1247,(R Z5365 u86 86),Z1247,Z1247⟩,⟨Z2146,(R Z6158 u116 116),Z2146,Z2146⟩,⟨(R Z3119 u116 116),Z7128,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4813 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1509,(R (R Z5549 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2302,Z6568,Z2302,Z2302⟩,⟨(R u63 Z3269 63),(R (R Z7305 u54 54) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R Z4951 u76 76) u86 86),Z715,Z715⟩,⟨Z1797,Z5731,Z1797,Z1797⟩,⟨(R u113 Z2527 113),(R Z6755 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3575,(R (R Z7665 u54 54) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5140,Z1025,Z1025⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6000 u68 68),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2961,(R (R Z6990 u54 54) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z296 u86 86),Z4530,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1356,(R Z5388 u86 86),Z1356,Z1356⟩,⟨Z2193,Z6256,Z2193,Z2193⟩,⟨(R u127 Z3162 127),(R Z7164 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4851,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2344,Z6628,Z2344,Z2344⟩,⟨Z3320,(R (R Z7368 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4991 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1823 40),Z5766,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2551 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3637,Z7696,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4094 u76 76) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6042,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3024 63),(R Z7031 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4686,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R (R Z5429 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨Z3222,Z7198,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),Z4874,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1647 88),Z5609,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u48 Z2361 48),(R (R Z6696 u54 54) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3418,(R (R Z7451 u54 54) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),(R Z5023 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1846,Z5794,Z1846,Z1846⟩,⟨Z2658,(R Z6851 u68 68),Z2658,Z2658⟩,⟨Z3704,(R Z7738 u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4266 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2121,Z6098,Z2121,Z2121⟩,⟨Z3085,Z7067,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R Z4761 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1480,(R (R Z5530 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2257,Z6480,Z2257,Z2257⟩,⟨(R u127 Z3252 127),Z7256,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,(R Z4911 u76 76),Z695,Z695⟩,⟨Z1736,Z5679,Z1736,Z1736⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6727 u68 68),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3493,Z7635,Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1900,Z5831,Z1900,Z1900⟩,⟨Z2806,(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),Z2806,Z2806⟩,⟨Z3762,(R Z7767 u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R (R Z7792 u54 54) u118 118),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5075 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z5841 u106 106),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6891,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4286 u86 86) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R Z5341 u86 86),Z1181,Z1181⟩,⟨(R Z2134 u106 106),Z6120,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3095,Z7110,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),(R Z4789 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1493,Z1493⟩,⟨Z2262,Z6492,Z2262,Z2262⟩,⟨(R u127 Z3257 127),Z7279,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),Z704,Z704⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6736 u68 68),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3505,(R (R Z7641 u54 54) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,Z7845,(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R (R Z5107 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1939 40),(R Z5970 u68 68),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2929 49),(R (R Z6930 u54 54) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z272,Z4426,Z272,Z272⟩,⟨Z1274,(R Z5373 u86 86),Z1274,Z1274⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨Z3124,(R (R Z7135 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4818 u26 26) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1520,(R (R Z5554 u26 26) u90 90),Z1520,Z1520⟩,⟨(R Z2317 u47 47),Z6584,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7343,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z720,(R (R (R Z4971 u26 26) u76 76) u90 90),Z720,Z720⟩,⟨Z1809,Z5753,Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R Z6767 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,(R (R Z7680 u54 54) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,Z5149,Z1063,Z1063⟩,⟨Z2015,(R Z6016 u68 68),Z2015,Z2015⟩,⟨(R Z2989 u26 26),Z7000,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),Z4554,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1375,(R Z5396 u86 86),Z1375,Z1375⟩,⟨(R Z2214 u47 47),(R (R Z6286 u54 54) u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3177,Z7169,Z3177,Z3177⟩⟩,⟨⟨Z581,(R Z4861 u106 106),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5578 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2350 48),(R (R Z6666 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,(R (R Z7393 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),(R Z5009 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,(R Z5772 u106 106),Z1828,Z1828⟩,⟨Z2594,(R Z6835 u68 68),Z2594,Z2594⟩,⟨Z3645,(R (R Z7721 u54 54) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4126 u86 86),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1129,Z5184,Z1129,Z1129⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6066,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3050 127),Z7038,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z364,(R (R Z4735 u76 76) u86 86),Z364,Z364⟩,⟨Z1427,(R (R Z5511 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2245,(R Z6438 u116 116),Z2245,Z2245⟩,⟨(R Z3228 u118 118),Z7228,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4880,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5629,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2366,(R (R (R Z6704 u54 54) u116 116) u118 118),Z2366,Z2366⟩,⟨Z3439,(R (R Z7484 u54 54) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5029 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5804,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R Z6869 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3718,(R Z7756 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R (R Z7813 u54 54) u118 118),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z5080 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1920,(R Z5852 u106 106),Z1920,Z1920⟩,⟨(R u127 Z2847 127),(R (R Z6899 u54 54) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4306 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),(R Z5353 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2139,Z6140,Z2139,Z2139⟩,⟨Z3101,(R (R Z7116 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4796 u86 86),Z459,Z459⟩,⟨Z1497,(R (R Z5540 u26 26) u90 90),Z1497,Z1497⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6530,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R (R Z7285 u54 54) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R (R Z4942 u76 76) u86 86),Z708,Z708⟩,⟨(R Z1762 u106 106),(R Z5718 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2514 49),(R Z6744 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3528,Z7648,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7850 u116 116),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5113 u26 26) u90 90),Z969,Z969⟩,⟨Z1959,(R Z5982 u68 68),Z1959,Z1959⟩,⟨(R u113 Z2946 113),Z6971,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z282,Z4482,Z282,Z282⟩,⟨(R Z1283 u90 90),(R Z5377 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2155,Z6212,Z2155,Z2155⟩,⟨(R u63 Z3138 63),(R (R Z7150 u54 54) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4823 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1542,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1542,Z1542⟩,⟨Z2327,Z6606,Z2327,Z2327⟩,⟨(R u127 Z3295 127),(R (R Z7351 u54 54) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,Z5758,Z1815,Z1815⟩,⟨(R u113 Z2540 113),(R Z6783 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3616,(R (R Z7687 u54 54) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,⟨(R Z1070 u86 86),Z5156,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6026 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u106 106),(R Z7013 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4590,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R (R Z5401 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2223,Z6318,Z2223,Z2223⟩,⟨(R Z3201 u54 54),Z7177,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨(R Z1627 u24 24),(R (R Z5585 u26 26) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2354,Z6674,Z2354,Z2354⟩,⟨Z3359,(R (R Z7432 u54 54) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5014 u76 76) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1832,Z5780,Z1832,Z1832⟩,⟨(R u49 Z2610 49),(R Z6842 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,Z7726,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4158,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1151 u24 24),(R (R (R Z5327 u26 26) u86 86) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6082,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3061 127),Z7049,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4741 u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1447,(R (R Z5516 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u48 Z2249 48),Z6458,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3237 63),Z7243,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z686,(R Z4888 u106 106),Z686,Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5652,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2383,(R Z6713 u68 68),Z2383,Z2383⟩,⟨Z3458,(R (R Z7586 u54 54) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5034 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1874,Z5814,Z1874,Z1874⟩,⟨(R u49 Z2719 49),(R Z6873 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3735,(R Z7760 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7836,(R u65 Z21 65)⟩,⟨Z917,(R Z5085 u86 86),Z917,Z917⟩,⟨(R u40 Z1925 40),Z5922,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2855,Z6908,Z2855,Z2855⟩⟩,⟨⟨Z261,(R (R Z4382 u26 26) u90 90),Z261,Z261⟩,⟨(R u88 Z1228 88),(R Z5361 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2143,Z6152,Z2143,Z2143⟩,⟨Z3113,Z7124,Z3113,Z3113⟩⟩,⟨⟨Z481,Z4804,Z481,Z481⟩,⟨Z1503,(R (R (R Z5544 u26 26) u90 90) u106 106),Z1503,Z1503⟩,⟨Z2295,(R Z6558 u116 116),Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7291 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,(R (R Z4946 u76 76) u86 86),Z712,Z712⟩,⟨Z1788,(R Z5725 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R Z6752 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,Z7656,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5135,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5992 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2955 113),(R (R Z6980 u54 54) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z291,Z4518,Z291,Z291⟩,⟨Z1341,(R Z5382 u86 86),Z1341,Z1341⟩,⟨Z2162,(R (R Z6228 u54 54) u118 118),Z2162,Z2162⟩,⟨(R u127 Z3152 127),(R (R Z7161 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4836,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5564 u26 26) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2341,(R (R Z6622 u54 54) u118 118),Z2341,Z2341⟩,⟨Z3317,(R (R Z7360 u54 54) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z4982 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,Z5762,Z1820,Z1820⟩,⟨(R u49 Z2545 49),(R Z6818 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4060 u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5162,Z1075,Z1075⟩,⟨(R u40 Z2033 40),Z6034,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7027,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4662 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R (R Z5421 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2235,(R (R Z6342 u54 54) u118 118),Z2235,Z2235⟩,⟨Z3215,Z7187,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4870,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z5600,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2358,(R (R Z6684 u54 54) u118 118),Z2358,Z2358⟩,⟨Z3380,(R Z7441 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R Z5019 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1836 40),Z5790,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2635 113),(R (R (R Z6846 u54 54) u68 68) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3697,(R Z7731 u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4182,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5331 u26 26) u86 86) u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2107,(R Z6090 u116 116),Z2107,Z2107⟩,⟨Z3071,Z7062,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),(R Z4749 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,(R (R Z5522 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u48 Z2254 48),Z6474,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3249 127),Z7253,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R (R (R Z4907 u26 26) u76 76) u90 90),Z691,Z691⟩,⟨Z1733,Z5660,Z1733,Z1733⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6720 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3488,(R (R Z7632 u54 54) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5039 u76 76) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1894,(R Z5821 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2744 113),(R (R Z6878 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3758,(R (R Z7764 u54 54) u118 118),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R (R (R Z7840 u54 54) u116 116) u118 118),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R (R Z5103 u26 26) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z5960 u68 68),Z1931,Z1931⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z6920,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z268,(R (R Z4410 u26 26) u90 90),Z268,Z268⟩,⟨Z1248,(R (R Z5366 u86 86) u106 106),Z1248,Z1248⟩,⟨Z2147,(R (R Z6164 u54 54) u118 118),Z2147,Z2147⟩,⟨Z3120,Z7131,Z3120,Z3120⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4814 u26 26) u90 90),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,(R (R Z5550 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2303,Z6570,Z2303,Z2303⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7321,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z716,(R (R (R Z4966 u26 26) u76 76) u90 90),Z716,Z716⟩,⟨Z1798,(R Z5735 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2529 113),(R Z6760 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3578,Z7666,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,(R Z5141 u106 106),Z1037,Z1037⟩,⟨Z1977,(R Z6006 u68 68),Z1977,Z1977⟩,⟨Z2965,Z6995,Z2965,Z2965⟩⟩,⟨⟨(R Z297 u86 86),Z4534,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1364,(R Z5389 u86 86),Z1364,Z1364⟩,⟨Z2204,Z6264,Z2204,Z2204⟩,⟨(R u127 Z3163 127),(R (R Z7165 u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z573,Z4856,Z573,Z573⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2345,Z6656,Z2345,Z2345⟩,⟨Z3324,(R (R Z7386 u54 54) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z5001 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1824 40),Z5767,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2575 113),(R (R (R Z6827 u54 54) u68 68) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3639,(R Z7702 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4098 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,Z5169,Z1093,Z1093⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6050,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z7032 u54 54) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4698,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,Z5473,Z1404,Z1404⟩,⟨Z2240,Z6418,Z2240,Z2240⟩,⟨(R Z3224 u118 118),(R (R Z7200 u54 54) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4875,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1649 88),Z5614,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 Z2362 48),Z6698,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3420,(R (R Z7459 u54 54) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R Z5024 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5796 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2664,(R Z6852 u68 68),Z2664,Z2664⟩,⟨Z3706,Z7744,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4270 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2125,Z6100,Z2125,Z2125⟩,⟨Z3086,Z7070,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1481,(R (R Z5531 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2258,(R Z6482 u116 116),Z2258,Z2258⟩,⟨(R u127 Z3253 127),(R (R Z7263 u54 54) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z696,(R Z4916 u76 76),Z696,Z696⟩,⟨Z1737,Z5686,Z1737,Z1737⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6728 u68 68) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3495,Z7637,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5045 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1901,Z5835,Z1901,Z1901⟩,⟨(R u63 Z2815 63),(R (R Z6882 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,(R (R Z7768 u54 54) u118 118),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R (R (R Z7794 u54 54) u116 116) u118 118),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5077 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R Z5845 u106 106),Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z6895,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4290 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5342 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨Z3096,Z7112,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R Z4790 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,(R (R Z5536 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2276,Z6510,Z2276,Z2276⟩,⟨(R u127 Z3258 127),(R (R Z7281 u54 54) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,(R (R Z4939 u76 76) u86 86),Z705,Z705⟩,⟨(R Z1759 u106 106),Z5714,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6737 u68 68),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3517,Z7642,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R (R (R Z7846 u54 54) u116 116) u118 118),(R u65 Z34 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1942,(R Z5972 u68 68),Z1942,Z1942⟩,⟨(R u49 Z2932 49),Z6942,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z273,Z4470,Z273,Z273⟩,⟨Z1277,(R Z5374 u86 86),Z1277,Z1277⟩,⟨Z2152,Z6196,Z2152,Z2152⟩,⟨(R u63 Z3127 63),Z7136,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,(R (R (R Z4819 u26 26) u90 90) u106 106),Z512,Z512⟩,⟨Z1529,(R (R Z5556 u26 26) u90 90),Z1529,Z1529⟩,⟨(R Z2318 u47 47),(R (R Z6594 u54 54) u118 118),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3291 127),Z7344,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z721,Z721⟩,⟨Z1812,(R Z5754 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2536 113),(R Z6768 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3613,(R (R Z7683 u54 54) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R Z5150 u106 106),Z1064,Z1064⟩,⟨Z2016,(R (R Z6018 u68 68) u116 116),Z2016,Z2016⟩,⟨(R Z2990 u26 26),Z7005,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4562 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1377,(R (R Z5397 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2217,(R (R Z6288 u54 54) u118 118),Z2217,Z2217⟩,⟨Z3196,(R (R (R Z7170 u54 54) u116 116) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z585,Z4862,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5579 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2351 48),(R (R Z6668 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3352,(R (R (R Z7395 u54 54) u116 116) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R Z5011 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1829 40),(R Z5773 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2595 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3647,Z7723,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4134 u26 26) u90 90),Z146,Z146⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6070,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3051 127),Z7041,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u84 Z1429 84),(R (R Z5512 u26 26) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2246,(R (R Z6442 u54 54) u118 118),Z2246,Z2246⟩,⟨(R Z3229 u118 118),Z7232,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z669,Z4881,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5630,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2367,(R Z6706 u116 116),Z2367,Z2367⟩,⟨Z3451,(R (R (R Z7486 u54 54) u116 116) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5030 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5805,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2700,(R Z6870 u68 68),Z2700,Z2700⟩,⟨Z3719,(R (R Z7757 u54 54) u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R (R Z7815 u54 54) u116 116) u118 118),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5081 u86 86) u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1922,Z5860,Z1922,Z1922⟩,⟨(R u127 Z2849 127),Z6900,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,(R (R Z4314 u26 26) u90 90),Z244,Z244⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5354 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨Z3107,Z7117,Z3107,Z3107⟩⟩,⟨⟨Z463,(R Z4797 u86 86),Z463,Z463⟩,⟨Z1499,(R (R Z5541 u26 26) u90 90),Z1499,Z1499⟩,⟨(R (R Z2292 u76 76) u106 106),Z6540,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3263 127),(R (R Z7288 u54 54) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z709,(R (R Z4943 u76 76) u86 86),Z709,Z709⟩,⟨(R Z1763 u106 106),Z5722,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2515 49),(R (R (R Z6746 u54 54) u68 68) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3531,(R Z7649 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R Z7851 u54 54) u118 118),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5114 u26 26) u90 90),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1968,(R Z5984 u68 68),Z1968,Z1968⟩,⟨(R u113 Z2947 113),Z6972,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z284,Z4494,Z284,Z284⟩,⟨(R Z1285 u90 90),(R Z5379 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2156,Z6220,Z2156,Z2156⟩,⟨(R u63 Z3139 63),Z7158,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4824 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5560 u26 26) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,⟨(R u127 Z3297 127),Z7352,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,Z5759,Z1817,Z1817⟩,⟨Z2541,(R (R Z6790 u68 68) u116 116),Z2541,Z2541⟩,⟨Z3617,Z7689,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4038,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),Z5157,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R Z6028 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3013 u90 90),(R (R Z7014 u54 54) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4610,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R (R Z5402 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2224,Z6326,Z2224,Z2224⟩,⟨Z3209,Z7180,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4867,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R (R Z5586 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2355,Z6676,Z2355,Z2355⟩,⟨Z3372,Z7435,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),(R Z5015 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1833,Z5786,Z1833,Z1833⟩,⟨(R u113 Z2632 113),(R Z6843 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,(R (R Z7728 u54 54) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4162 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1153 u24 24),(R (R (R Z5328 u26 26) u86 86) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R (R Z7051 u54 54) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4742 u76 76),Z406,Z406⟩,⟨Z1452,(R (R Z5518 u26 26) u90 90),Z1452,Z1452⟩,⟨Z2251,Z6464,Z2251,Z2251⟩,⟨(R u63 Z3238 63),Z7244,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,Z4892,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2384,(R Z6714 u68 68),Z2384,Z2384⟩,⟨Z3460,Z7592,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),(R Z5035 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5817 u106 106),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6874 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3739,(R (R Z7761 u54 54) u118 118),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7837 u116 116),(R u65 Z22 65)⟩,⟨Z934,(R Z5086 u86 86),Z934,Z934⟩,⟨(R u40 Z1926 40),Z5930,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2859,Z6913,Z2859,Z2859⟩⟩,⟨⟨Z263,(R (R Z4384 u26 26) u90 90),Z263,Z263⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5363 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2144,Z6154,Z2144,Z2144⟩,⟨Z3116,(R (R Z7126 u54 54) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R Z483 u26 26),Z4805,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1504,(R (R Z5546 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2300,(R (R Z6562 u54 54) u118 118),Z2300,Z2300⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7292 u54 54) u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z713,(R (R Z4949 u76 76) u86 86),Z713,Z713⟩,⟨Z1789,Z5729,Z1789,Z1789⟩,⟨(R u113 Z2525 113),(R Z6753 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3553,(R (R Z7658 u54 54) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5136,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5994 u68 68),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z6987,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4522,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1343,(R (R Z5383 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2189,Z6230,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z7162,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4849,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5565 u26 26) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2342,(R (R Z6624 u54 54) u118 118),Z2342,Z2342⟩,⟨Z3318,Z7361,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4983 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z5763,Z1821,Z1821⟩,⟨(R u49 Z2549 49),(R Z6819 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,(R Z7694 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4066 u26 26) u76 76) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1081,Z5164,Z1081,Z1081⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6036,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7028 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4666 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1394,Z1394⟩,⟨Z2236,(R (R Z6344 u54 54) u118 118),Z2236,Z2236⟩,⟨Z3216,Z7190,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4871,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1643 88),Z5605,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u48 Z2359 48),Z6688,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3412,(R (R Z7442 u54 54) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z755 79),(R Z5021 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1837 40),Z5791,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2636 113),(R Z6847 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3701,(R (R Z7732 u54 54) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R (R (R Z5332 u26 26) u86 86) u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2108,(R (R Z6094 u54 54) u118 118),Z2108,Z2108⟩,⟨Z3073,Z7064,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),(R Z4752 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1478,Z1478⟩,⟨(R u48 Z2255 48),Z6476,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3250 127),(R Z7254 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R Z4908 u76 76),Z693,Z693⟩,⟨Z1734,Z5661,Z1734,Z1734⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6721 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3489,Z7633,Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z5040 u76 76) u106 106),Z811,Z811⟩,⟨Z1896,(R Z5822 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2745 113),(R (R (R Z6879 u54 54) u68 68) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3759,Z7765,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R Z7841 u116 116),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R (R Z5104 u26 26) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1933,(R Z5962 u68 68),Z1933,Z1933⟩,⟨Z2912,Z6921,Z2912,Z2912⟩⟩,⟨⟨Z269,(R (R Z4414 u26 26) u90 90),Z269,Z269⟩,⟨(R Z1259 u26 26),(R Z5370 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2148,Z6166,Z2148,Z2148⟩,⟨(R Z3121 u116 116),Z7132,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4815 u26 26) u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1514,(R (R Z5551 u26 26) u90 90),Z1514,Z1514⟩,⟨Z2304,Z6572,Z2304,Z2304⟩,⟨(R u63 Z3271 63),(R (R Z7330 u54 54) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z717,(R (R (R Z4968 u26 26) u76 76) u90 90),Z717,Z717⟩,⟨Z1799,(R Z5737 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2530 113),(R (R Z6761 u68 68) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3582,Z7673,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3911 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5145,Z1038,Z1038⟩,⟨(R u40 Z1978 40),(R Z6008 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,Z6996,Z2977,Z2977⟩⟩,⟨⟨(R Z298 u86 86),Z4542,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1369,(R (R Z5390 u86 86) u106 106),Z1369,Z1369⟩,⟨(R Z2210 u47 47),Z6272,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3164 127),Z7166,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z576,Z4857,Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5571 u26 26) u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2347,Z6658,Z2347,Z2347⟩,⟨Z3325,Z7387,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z5002 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1825 40),(R Z5768 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2576 113),(R Z6829 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3641,(R (R Z7703 u54 54) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4100 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5173 u106 106),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u40 Z2040 40),Z6052,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3037 63),(R (R (R Z7034 u54 54) u116 116) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4702,Z349,Z349⟩,⟨Z1413,(R Z5474 u106 106),Z1413,Z1413⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R Z3225 u118 118),Z7216,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4876 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1650 88),Z5615,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 Z2363 48),Z6700,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R (R Z7477 u54 54) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),(R Z5026 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5797 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2670 u20 20),(R (R Z6853 u68 68) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3708,(R (R Z7746 u54 54) u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4274 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1167,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1167,Z1167⟩,⟨(R Z2130 u106 106),Z6108,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3087,(R (R Z7080 u54 54) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,(R (R Z5532 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u48 Z2259 48),(R (R Z6486 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3254 127),Z7264,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,(R Z4918 u76 76),Z697,Z697⟩,⟨Z1750,Z5708,Z1750,Z1750⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6729 u54 54) u68 68) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3496,Z7638,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,Z5836,Z1905,Z1905⟩,⟨(R u63 Z2820 63),(R (R (R Z6883 u54 54) u68 68) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3764,(R (R Z7774 u54 54) u118 118),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31541 ok31541)
