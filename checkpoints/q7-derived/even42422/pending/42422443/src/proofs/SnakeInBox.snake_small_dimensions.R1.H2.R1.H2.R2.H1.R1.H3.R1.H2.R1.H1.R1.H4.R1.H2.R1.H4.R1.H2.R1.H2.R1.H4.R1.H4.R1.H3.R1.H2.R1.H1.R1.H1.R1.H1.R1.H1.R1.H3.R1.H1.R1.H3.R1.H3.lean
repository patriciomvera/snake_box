import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 117653516058648) (lf 2751766537) (lf 2751766537)) (node (lf 7181393995) (lf 1135023662652096576) (lf 7181393995) (lf 7181393995)) (node (lf 1925227) (lf 882786895388639244) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 107212853215260) (lf 2885787659) (lf 2885787659)) (node (lf 7583834159) (lf 1134992876326354972) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192777) (lf 1135043453861691504) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 7231925398996240449556) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 123156241973344) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 9298122875837170237480) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 11140849702) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 13959299108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221199) (lf 8043708236831480463376) (lf 221199) (lf 221199)) (node (lf 103916332482716) (lf 119852807749678) (lf 103916332482716) (lf 103916332482716)) (node (lf 843877) (lf 990902981514461258) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 8560226100085774745656) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 981902372551442456) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5033730061) (lf 113257214492744) (lf 5033730061) (lf 5033730061)) (node (lf 8389533805) (lf 11140382732) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 94565516730412) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 9298167905236374257692) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092925651) (lf 9127583752) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756623464) (lf 8707709960891962720276) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10330428900450345598996) (lf 702640709794234384) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416630952) (lf 963864884029014060) (lf 12416630952) (lf 12416630952)) (node (lf 68725718605853) (lf 14966734898) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 114360350015526) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 85766202163224) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 1117009263874179118) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 15570821224) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 8707800054874742849596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 3020251173) (lf 7822176177757792567324) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285802479628) (lf 954876378217087054) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943823) (lf 1062950674377408524) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233928) (lf 1008906383028650038) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4094107669) (lf 963862685005758504) (lf 4094107669) (lf 4094107669)) (node (lf 121510330785989) (lf 778252) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 129752305074196) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 7895981161854204739600) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 981879282807078956) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1062950674377728056) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 7453367409167124955186) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 92366493253656) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276495052932) (lf 1135007169977516086) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 8707800059272789360708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 954852740864573456) (lf 1122313) (lf 1122313)) (node (lf 12617883818) (lf 1008892084880785436) (lf 12617883818) (lf 12617883818)) (node (lf 8781650092566125265038) (lf 1117009263874408532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 1044946171204288524) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 7516741696) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 981877083783823400) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1062972117538930708) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498287898684) (lf 936849882931986468) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121508719730843) (lf 8043600150440423374864) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 981879284283686956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 990899676537126980) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 7305793459875714990136) (lf 3293453) (lf 3293453))) (node (node (lf 819747502366670982) (lf 123151745138712) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120453701) (lf 1008908578629353530) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 101164197019656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 8707800062571324244042) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 136347495432216) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461643) (lf 1117010363385823296) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040960235) (lf 990873288056143884) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 107213658374184) (lf 13624270987) (lf 13624270987)) (node (lf 4362444817) (lf 8043708243428550230044) (lf 4362444817) (lf 4362444817)) (node (lf 15034097870) (lf 129755190755423) (lf 15034097870) (lf 15034097870)) (node (lf 7986667575) (lf 8560090972305744085012) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 136352529055856) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136281) (lf 1008898683024703528) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 882810541734133802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 15570108452) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 954842293356625936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 138546787123246) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 119854284357656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6241787973) (lf 981902372551442504) (lf 6241787973) (lf 6241787973)) (node (lf 139104127639725) (lf 846774590507466764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706443) (lf 10939269166) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 6715389554328785485864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410953375891) (lf 1044909887320743944) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259417144) (lf 107762072190996) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 756683905322778640) (lf 1269787) (lf 1269787)) (node (lf 16644513960) (lf 1116987273641312300) (lf 16644513960) (lf 16644513960)) (node (lf 8389402717) (lf 846777891391242296) (lf 8389402717) (lf 8389402717)) (node (lf 2023615) (lf 103365502009386) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 1008892084880637976) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 123152819290158) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 15838576735) (lf 7315726437) (lf 7315726437)) (node (lf 3244349) (lf 7453376426261984362564) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (node (lf 33538124898341) (lf 756690506821730332) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 8265123242996786741326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194665) (lf 990895278289027084) (lf 7584194665) (lf 7584194665))) (node (node (lf 114359947894920) (lf 1135009371618508858) (lf 114359947894920) (lf 114359947894920)) (node (lf 1387141674337452052) (lf 1134999473395974184) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 117112149942421) (lf 129749620613132) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 936839987327189028) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 819734300642885648) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 1135001672419377196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 14966816828) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050849) (lf 8707746006181656166450) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 819749693805658136) (lf 352291) (lf 352291)) (node (lf 43435608825863) (lf 8265105215404137693238) (lf 43435608825863) (lf 43435608825863)) (node (lf 6912794663) (lf 747672307484622856) (lf 6912794663) (lf 6912794663)) (node (lf 3424585) (lf 8707854102468317904964) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926082057) (lf 107212048302096) (lf 40134926082057) (lf 40134926082057)) (node (lf 15839232173) (lf 6863008536317934354460) (lf 15839232173) (lf 15839232173)) (node (lf 6510223439) (lf 9150566962934502342742) (lf 6510223439) (lf 6510223439)) (node (lf 16712098005) (lf 990906273405468684) (lf 16712098005) (lf 16712098005))) (node (node (lf 1946329107) (lf 138549404860480) (lf 1946329107) (lf 1946329107)) (node (lf 135801968418967) (lf 1134999473396121640) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 105015977410596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067180253) (lf 882808885621522468) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730837) (lf 79169669562384) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738221912093) (lf 1135001672419770412) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695248) (lf 1062957277017636932) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424537) (lf 8117450199120411656248) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981061849222) (lf 100059853537304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 117653516124224) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820840) (lf 8707745983091911983112) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391829) (lf 8707854105766852788298) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 123151745351704) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053962173196812426) (lf 123152819290176) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 101158828146700) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820593553129611) (lf 107213658521640) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7583834153) (lf 8265096193911231774748) (lf 7583834153) (lf 7583834153)) (node (lf 15034097808) (lf 860280996443275272) (lf 15034097808) (lf 15034097808)) (node (lf 16712130743) (lf 101165002326036) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 79169132363792) (lf 12282159239) (lf 12282159239)) (node (lf 3825541145) (lf 1134999473396514856) (lf 3825541145) (lf 3825541145)) (node (lf 6510321755) (lf 1004403883919212594) (lf 6510321755) (lf 6510321755)) (node (lf 974959) (lf 7231952430489609371686) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 8265123208911926280208) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 136347495497774) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 14093639762) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 7453367414664683094076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1135030259721961496) (lf 129205167038635) (lf 129205167038635)) (node (lf 6241787917) (lf 119854284357704) (lf 6241787917) (lf 6241787917)) (node (lf 130307833233580) (lf 1062947375842476044) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140973577) (lf 119857706909742) (lf 1140973577) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 774711502401011752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 105014769303564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775456441) (lf 108861583835156) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 7822176171160722800656) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 9150404810258172526636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 909832140437930040) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 8707800044979138199594) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 92362064068632) (lf 6509830173) (lf 6509830173)) (node (lf 5704851525) (lf 138546787516462) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 666607512983797768) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 7748542345840383574084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 4094009381) (lf 6862963500321660567580) (lf 4094009381) (lf 4094009381)) (node (lf 131405666967751) (lf 1117005965339525198) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184976) (lf 13153894412) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570453523) (lf 113262784528448) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 9150404808059149271080) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832803989) (lf 882810540257738772) (lf 14832803989) (lf 14832803989)) (node (lf 16846250171) (lf 828760191729549348) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 954842291477266448) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575931) (lf 981879282807144492) (lf 4362575931) (lf 4362575931)) (node (lf 1135030266232520860) (lf 891820484734795844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 114361155321906) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 981879282806915096) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 1135007169977909302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 6789149491433807593480) (lf 15638257831) (lf 15638257831)) (node (lf 3293515) (lf 8707773038774536716358) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92918464454791) (lf 13086752792) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485289) (lf 837755300114546716) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 16711983317) (lf 15838576652) (lf 16711983317) (lf 16711983317))) (node (node (lf 5704491029) (lf 13087146056) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 1008898681950765096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1564708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050845) (lf 909834881834975268) (lf 17249050845) (lf 17249050845))) (node (node (lf 990895282853224602) (lf 1008885487811166224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8389107757) (lf 102258876825646) (lf 8389107757) (lf 8389107757)) (node (lf 12987084341976450596896) (lf 13289119814) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375389) (lf 108863999754296) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 1008906378532012056) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 136347495497792) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 8707773004689676255240) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539285) (lf 127557308317776) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 1008919572671741976) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315529803) (lf 138546787516480) (lf 7315529803) (lf 7315529803)) (node (lf 15772246187) (lf 114354578292748) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020136461) (lf 837764099630121004) (lf 3020136461) (lf 3020136461)) (node (lf 11216124825265393434640) (lf 8265105201110486532124) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 50033483997203) (lf 891817738707189768) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781943) (lf 7231970434992514236436) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759301653) (lf 1008885487810838544) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023593) (lf 94562295332908) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 891817741525762098) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 7674728331454972461094) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1134986279256981520) (lf 1564827) (lf 1564827)) (node (lf 4362543137) (lf 963886874261880878) (lf 4362543137) (lf 4362543137)) (node (lf 1892515) (lf 1062964968028889170) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 111063291478076) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 756690502392545308) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7315431437) (lf 1117015860944044104) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 936849882931986444) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 136350381572142) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094058533) (lf 92363272077352) (lf 4094058533) (lf 4094058533)) (node (lf 51132995624981) (lf 111063492804620) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956185273) (lf 8707800032884510294036) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 9297915697060171284496) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 94562832351276) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218715) (lf 14966784056) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 8560118010396182773810) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 927833887449874456) (lf 4362346513) (lf 4362346513)) (node (lf 125358554259650) (lf 981884780365217846) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638241477) (lf 1044909887320064008) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 8707773037675025088580) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 89619861864464) (lf 11208417415) (lf 11208417415)) (node (lf 7315365933) (lf 9297933718055750565916) (lf 7315365933) (lf 7315365933)) (node (lf 131405532684431) (lf 981901274516242516) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056435) (lf 1062958370958917644) (lf 2056435) (lf 2056435))) (node (node (lf 14161191059) (lf 123156241842240) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 92363809095720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 9932890132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020102025499227553852) (lf 1062947375842476068) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85837127663780156267462668) (lf 79172353769488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124077) (lf 8265096202707324796972) (lf 4094124077) (lf 4094124077)) (node (lf 778331) (lf 945863686705791044) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 8707854092572713254962) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 1135001672419213336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963883583311200390) (lf 102262098165818) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 97865662087176) (lf 16577781927) (lf 16577781927)) (node (lf 3440975) (lf 129755660517446) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92368171745412) (lf 136352529055768) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362461225) (lf 963856087936139292) (lf 4362461225) (lf 4362461225)) (node (lf 5436416017) (lf 9298167939321234718810) (lf 5436416017) (lf 5436416017)) (node (lf 138555110080724) (lf 936830091722522644) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 116558702747794) (lf 1008923977362178134) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655849) (lf 927833889731887144) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139083) (lf 127556167467044) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 1044942872669356068) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 954842291477479440) (lf 270359) (lf 270359)) (node (lf 103916399599773) (lf 4832362542) (lf 103916399599773) (lf 103916399599773)) (node (lf 1013431976714698912) (lf 1044943972181205062) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522845) (lf 8117477220718175928376) (lf 3522845) (lf 3522845))) (node (node (lf 7046766631) (lf 102262098051096) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077023240) (lf 113257214492736) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117020816129425576) (lf 129751499767816) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359067) (lf 129757136912476) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 7046766629) (lf 119852807749656) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 981902372551442496) (lf 6107521035) (lf 6107521035)) (node (lf 7315742763) (lf 909808493555515404) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 1008895937198424092) (lf 5033271307) (lf 5033271307)) (node (lf 7583686673) (lf 927827290380369948) (lf 7583686673) (lf 7583686673)) (node (lf 53331750363153) (lf 105013293342740) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147495) (lf 7305712375291212873748) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 123158389456992) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023607) (lf 981877085260431400) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 14966636582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 1044949469739221028) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778267) (lf 8265069165716397735952) (lf 778267) (lf 778267)) (node (lf 138551150198956) (lf 123151745286190) (lf 138551150198956) (lf 138551150198956)) (node (lf 876645) (lf 990902975072010314) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 8707800052675719594040) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936279962468488) (lf 1008923970718318616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315628107) (lf 963886874261880904) (lf 7315628107) (lf 7315628107)) (node (lf 7584194605) (lf 936842186350477324) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956875) (lf 107213927350316) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 1116978477548830748) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211795902611) (lf 14966390792) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259417144) (lf 7305793440084505690132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428896601853558792) (lf 702640711002193936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136351858475176) (lf 981879282806931500) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321749) (lf 990896933328093234) (lf 6510321749) (lf 6510321749)) (node (lf 2056431) (lf 8560226090190170095654) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 85766739034136) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 1135023662652096558) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 15570108511) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 120958896275516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 4094009387) (lf 7895963154052764991516) (lf 4094009387) (lf 4094009387)) (node (lf 1695823) (lf 8043744299713359953998) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 882808885621522444) (lf 16040911055) (lf 16040911055))) (node (node (lf 114358941237384) (lf 102265520652346) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825508373) (lf 1008898681950552104) (lf 3825508373) (lf 3825508373)) (node (lf 14832804051) (lf 1826828) (lf 14832804051) (lf 14832804051)) (node (lf 16980599027) (lf 8707854076080038838292) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 8043555114444149587984) (lf 14698111115) (lf 14698111115)) (node (lf 138001260044443) (lf 1008900880973955116) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218709) (lf 882810542942093372) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657969217) (lf 7674728338052042227762) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813457) (lf 1116985074618007576) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 981884780365283382) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 81372987424776) (lf 7047274567) (lf 7047274567)) (node (lf 3162439) (lf 120959433146436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 954870333050617872) (lf 13745036271621) (lf 13745036271621)) (node (lf 129754989961386) (lf 85769423536156) (lf 129754989961386) (lf 129754989961386)) (node (lf 8781650092016033906830) (lf 1135023662652325972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1062960569982205964) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 13087146048) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 1008898681950699560) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 105015306240036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599021) (lf 12348489764) (lf 16980599021) (lf 16980599021))) (node (node (lf 103914654638229) (lf 819734304535265296) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362575917) (lf 1008900882047959084) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 1004423676336767044) (lf 1827031) (lf 1827031)) (node (lf 3457297) (lf 7453367412465659838520) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981128999074) (lf 7516569624) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259987013) (lf 1116994970223247418) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 8560117987306438590472) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195219) (lf 120959835799626) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 3825541129) (lf 138546787123224) (lf 3825541129) (lf 3825541129)) (node (lf 1053962173398212802) (lf 1135024762163740736) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 1044916484389896204) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 92363272028195) (lf 11476885643) (lf 11476885643)) (node (lf 7583834157) (lf 8265069172313467502620) (lf 7583834157) (lf 7583834157)) (node (lf 14027440272) (lf 105012487356424) (lf 14027440272) (lf 14027440272)) (node (lf 16712130803) (lf 8707664924895688933396) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 702640708586242064) (lf 5838921751) (lf 5838921751)) (node (lf 4362543145) (lf 9150593959243499175976) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956382669815962) (lf 882798991828877354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 15838576676) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 8043744265628499492880) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 116553870278702) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 13959422032) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 129754720993336) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1135026961187029016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529797) (lf 1008923970718318664) (lf 7315529797) (lf 7315529797)) (node (lf 139104127590573) (lf 11945787404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706439) (lf 13086752814) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 6862963506918730334248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133605361344659) (lf 105013292728332) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756508728) (lf 8117450179329202356244) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1946378259) (lf 6715371526736136437776) (lf 1946378259) (lf 1946378259)) (node (lf 1531963) (lf 1135001672419229740) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 1004406083345154104) (lf 6510321693) (lf 6510321693)) (node (lf 1958111) (lf 7453367404769078444074) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 85769423388696) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 1117015860944044078) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 15839518828) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 9150341751067296202780) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 981897975981359182) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194641) (lf 1062952873400696844) (lf 7584194641) (lf 7584194641))) (node (node (lf 1204243) (lf 4832362531) (lf 1204243) (lf 1204243)) (node (lf 1387139474911428628) (lf 819747495453573160) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 14295916693) (lf 860280997248581652) (lf 14295916693) (lf 14295916693)) (node (lf 16846315739) (lf 11140382756) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 837748699420803088) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 927836086473392172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135030266232520916) (lf 990895278490615868) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018081) (lf 108863597101106) (lf 17249018081) (lf 17249018081))) (node (node (lf 417827) (lf 94562295316504) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 1008906379606097974) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 828737101985251336) (lf 16040927463) (lf 16040927463)) (node (lf 3457353) (lf 8707908145663846449220) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79790579942186610048679940) (lf 10939121688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 819740898383806492) (lf 3154468903) (lf 3154468903)) (node (lf 7583965263) (lf 9298140915524447191126) (lf 7583965263) (lf 7583965263)) (node (lf 16980533461) (lf 1062963868517138444) (lf 16980533461) (lf 16980533461))) (node (node (lf 1946361877) (lf 138551552344128) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 927833887450136616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 122608163455012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180221) (lf 12616957988) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 846764701413228692) (lf 954842291477413904) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311917) (lf 100059853537326) (lf 68723839311917) (lf 68723839311917)) (node (lf 12986944728738600452128) (lf 1062957271447494724) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473689) (lf 8560172056890246201400) (lf 3473689) (lf 3473689))) (node (node (lf 1384489) (lf 100060390408216) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 119852807815232) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 108860778528776) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424597) (lf 8707908148962381332554) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 7516782616) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 1117015860944044096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 103358119837708) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946263563) (lf 92369916395560) (lf 1946263563) (lf 1946263563)) (node (lf 7583637521) (lf 954848890426392604) (lf 7583637521) (lf 7583637521)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 8117396136133673811988) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 954842291477086224) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 9298275998224501112872) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 860290894866645042) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 7674674288259443916838) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 981863891120898064) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 138546787188782) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 14966997074) (lf 1925351) (lf 1925351)) (node (lf 3162411) (lf 107764756545596) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498123) (lf 136347495825432) (lf 129204227498123) (lf 129204227498123)) (node (lf 7315529741) (lf 1117012562409111624) (lf 7315529741) (lf 7315529741)) (node (lf 138554371817644) (lf 846777889042399244) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1140957193) (lf 123156241842222) (lf 1140957193) (lf 1140957193)) (node (lf 4094107699) (lf 9150359772062875484200) (lf 4094107699) (lf 4094107699)) (node (lf 8929206034056095482002) (lf 105015306240012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 8560181044298291658772) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 8043537100045640073232) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 9297978762848117375020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 936853738202202168) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 6936804531906789441586) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 819747494782369816) (lf 2214797329) (lf 2214797329)) (node (lf 6778593349) (lf 1135043453861691438) (lf 6778593349) (lf 6778593349)) (node (lf 6778560549) (lf 74769206706184) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 111063828348996) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 13086752803) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 774704902110019612) (lf 3020201997) (lf 3020201997)) (node (lf 131405532717255) (lf 8265105231896812109908) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896947) (lf 990899676335603724) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 116561319460928) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 9297978760649094119464) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295802005) (lf 909808494965243924) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 846774590507466788) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 963849490866225168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026797) (lf 1008900880974020652) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232471708) (lf 909834889686761540) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3195139) (lf 120958225186866) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 1008900880973791256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 102259413745722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 91268592222216) (lf 16040911047) (lf 16040911047)) (node (lf 3391821) (lf 114362497499206) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92918464454789) (lf 123156241842200) (lf 92918464454789) (lf 92918464454789)) (node (lf 4362461229) (lf 85766739329052) (lf 4362461229) (lf 4362461229)) (node (lf 62127843434513) (lf 1135024762163953750) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980418773) (lf 1062970465587003404) (lf 16980418773) (lf 16980418773))) (node (node (lf 117108525670547) (lf 138551552344136) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 92366493515816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1826852) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050813) (lf 936856480001851428) (lf 17249050813) (lf 17249050813))) (node (node (lf 990895282651873428) (lf 79172353916944) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 102259413696558) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 13288333382) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391773) (lf 8560181064089500958776) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 100063074762776) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 138546787188800) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 114358336749576) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359063) (lf 129756331606096) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 113257214492696) (lf 101166412513416) (lf 101166412513416)) (node (lf 5436432397) (lf 1135043453861691456) (lf 5436432397) (lf 5436432397)) (node (lf 1941613) (lf 294924) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 94568939257900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835160998084624) (lf 8265123215508996046876) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 50033618214931) (lf 909832137216704520) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 7453331363877431509012) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 79172353589264) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023577) (lf 94562832203820) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 936853737799548978) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 107763280150566) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 756690501989793816) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 981901273039798318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 14765514844) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 8707773033276978577468) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 6862945485923151052828) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7315628045) (lf 136347495825480) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 12348489740) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059465) (lf 138549404860462) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094058517) (lf 92363808948264) (lf 4094058517) (lf 4094058517)) (node (lf 46734814781461) (lf 111057050353676) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315186360) (lf 8117513229723985657876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698127515) (lf 774698303832293392) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 927836086473326636) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 990896933730746424) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 8707691962986127622194) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 954855485616750616) (lf 6509830161) (lf 6509830161)) (node (lf 116561454579844) (lf 1008906378532094006) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941733) (lf 1062924286097981448) (lf 1941733) (lf 1941733)) (node (lf 3178821) (lf 7748569367438147846212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 79169334018064) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 85766202310684) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125297862) (lf 9298140914424935563348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990867) (lf 936859778536783884) (lf 1990867) (lf 1990867))) (node (node (lf 12013723795) (lf 123158389325888) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 927833887450071080) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 14966489108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227422780) (lf 846777889042399268) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736230924) (lf 1116971880478523408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 954857686519414828) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 13154902084) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 8707908135768241799218) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 4295344152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 954865383100809274) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 8707664918298619166728) (lf 15503777959) (lf 15503777959)) (node (lf 3457359) (lf 8707854103567829532742) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92368641532038) (lf 89620667023388) (lf 92368641532038) (lf 92368641532038)) (node (lf 3154452497) (lf 1008892084880932892) (lf 3154452497) (lf 3154452497)) (node (lf 7584096337) (lf 1117012562409291866) (lf 7584096337) (lf 7584096337)) (node (lf 136355684057300) (lf 9932406804) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 116558232961156) (lf 117660831318102) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825655833) (lf 954855487496159272) (lf 3825655833) (lf 3825655833)) (node (lf 121510733373595) (lf 129755190755364) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980484317) (lf 1062957271447273508) (lf 16980484317) (lf 16980484317))) (node (node (lf 270351) (lf 981863889644355600) (lf 270351) (lf 270351)) (node (lf 139100906021037) (lf 113254932676654) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 13557555274) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 8707773031077955321912) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 4832362520) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532530700077006856) (lf 1117005965339246656) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 128108541542568) (lf 8707908112678497615880) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391835) (lf 129757942218856) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 123151745286168) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385788735498) (lf 1008923970718318656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 936830091722391564) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 1134996726765027356) (lf 5033517067) (lf 5033517067)) (node (lf 4362444841) (lf 1008892084880998428) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192721) (lf 105015977697340) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 7674647256766074994708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 1117015863829921888) (lf 1677910023) (lf 1677910023)) (node (lf 31339772715033) (lf 9150566937645734903848) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 860285396771553322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 1062963868517138468) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 927820695592353808) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 7516717102) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 1062960575552520266) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 115461069619256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 127555698237576) (lf 117655261069336) (lf 127555698237576) (lf 127555698237576)) (node (lf 6241738765) (lf 1008922871206674504) (lf 6241738765) (lf 6241738765)) (node (lf 8389500973) (lf 11408850956) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956871) (lf 100066497314862) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 1134992876326748188) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361361107) (lf 990896930509520904) (lf 133605361361107) (lf 133605361361107)) (node (lf 1693423836756623416) (lf 7453367392674450538516) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10330428900450345598984) (lf 7822122127965194256400) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16644513974) (lf 1008900880973807660) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057749) (lf 1044940128856637490) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 127554489745446) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 963856087935844376) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 117655261069358) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 15571083368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359035) (lf 127555966140476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 3020251149) (lf 8043537106642709839900) (lf 3020251149) (lf 3020251149)) (node (lf 44535523139655) (lf 8265105228598277226574) (lf 44535523139655) (lf 44535523139655)) (node (lf 131407344877774) (lf 909830483788398604) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 114359947894926) (lf 107214866481210) (lf 114359947894926) (lf 114359947894926)) (node (lf 4093943829) (lf 92366493302824) (lf 4093943829) (lf 4093943829)) (node (lf 121510330785941) (lf 120959097602060) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 8707908119275567382548) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 8264916043329066860560) (lf 14698373275) (lf 14698373275)) (node (lf 7010609527555859234970) (lf 94565516705836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890928797) (lf 909830485197799484) (lf 123709890928797) (lf 123709890928797)) (node (lf 8657838145) (lf 107764085456946) (lf 8657838145) (lf 8657838145))) (node (node (lf 303139) (lf 1134999473395925016) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 1116992771199664182) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 8559955857719852957704) (lf 7047274535) (lf 7047274535)) (node (lf 3211591) (lf 127556503011396) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852209157) (lf 1008895936393117712) (lf 40133852209157) (lf 40133852209157)) (node (lf 15839109290) (lf 1116978477548290076) (lf 15839109290) (lf 15839109290)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 945870276460675084) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 136350381572160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 92366493450280) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917328870719638) (lf 122607492284452) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599005) (lf 1044936275599491108) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506840682645) (lf 837748699823554576) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575901) (lf 9298167914032467279916) (lf 4362575901) (lf 4362575901)) (node (lf 1827023) (lf 1044942878508122180) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 7674728341350577111096) (lf 3375385) (lf 3375385))) (node (node (lf 1035920284480454790) (lf 136347495284760) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 40136939708425) (lf 113254932742208) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 103363220307976) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227987) (lf 127556905664586) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 113254932742168) (lf 7046897705) (lf 7046897705)) (node (lf 981897982089117834) (lf 119854284357696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 1062930883167813644) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 92369916002344) (lf 13624369291) (lf 13624369291)) (node (lf 7583670289) (lf 927827292662120476) (lf 7583670289) (lf 7583670289)) (node (lf 123159329751184) (lf 860268901815189512) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 756683904919994384) (lf 12282159251) (lf 12282159251)) (node (lf 4362543129) (lf 9298167911833444024360) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 12819185706) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 1062970465587003428) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 963849492611383312) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 123151745351726) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 14966980688) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 8707854095871248138296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 123152819290136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436383245) (lf 117655261069384) (lf 5436383245) (lf 5436383245)) (node (lf 138554371817700) (lf 990889780730806284) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1187857) (lf 10939334702) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 774711499179786280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206034056162730178) (lf 81370235961356) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130793) (lf 8560172037099036901396) (lf 16712130793) (lf 16712130793))) (node (node (lf 1946378251) (lf 756683906530738192) (lf 1946378251) (lf 1946378251)) (node (lf 33539064487979) (lf 819749694476828716) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 882810542673657912) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 108863060230186) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1134992876326060056) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 1135030259721961518) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1062970465587028060) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 8707755023276515573828) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 9297915703657241051164) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 9298140911126400680014) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657969257) (lf 909834881834975244) (lf 8657969257) (lf 8657969257))) (node (node (lf 3422724115) (lf 10939334720) (lf 3422724115) (lf 3422724115)) (node (lf 1387141674337337364) (lf 7600878305864728363048) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 14832804037) (lf 828743701672427540) (lf 14832804037) (lf 14832804037)) (node (lf 16846315707) (lf 1044926379994693668) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 79169132544016) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 954857684640268332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008927827197329564) (lf 1062952873400983612) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304157634784) (lf 8707755013380910923826) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1368227) (lf 927836086473162776) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 9150593966940080570422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 9127100424) (lf 16577798375) (lf 16577798375)) (node (lf 3490121) (lf 111063962566726) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760605864921497911300) (lf 100066497314840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154436111) (lf 819740901605031964) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412361) (lf 1008923971792142422) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980582629) (lf 14764703756) (lf 16980582629) (lf 16980582629))) (node (node (lf 46731190542357) (lf 123156241842248) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 963862685005971496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 107764957872164) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 1062952873400696868) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990879889489084564) (lf 963849490866372624) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311901) (lf 100060390408238) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 1062972120760156228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 8707746009480191049784) (lf 3490073) (lf 3490073))) (node (node (lf 2751782949) (lf 954863182198259736) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 123151745351744) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 111059801817096) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473749) (lf 8707809073069113884752) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 136347495497752) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436432453) (lf 1135030259721961536) (lf 5436432453) (lf 5436432453)) (node (lf 16846250187) (lf 107756703219724) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 107213658914856) (lf 1946296333) (lf 1946296333)) (node (lf 7583834129) (lf 9298113862040845713436) (lf 7583834129) (lf 7583834129)) (node (lf 50033618231379) (lf 882810539452432392) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 8560117993903508357140) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 963849490866044944) (lf 14429905047) (lf 14429905047)) (node (lf 8120639513) (lf 819749693805674540) (lf 8120639513) (lf 8120639513)) (node (lf 53332555816989) (lf 1004406082942500914) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 101166210285606) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 1008885488885170192) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 954876376337989678) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 990907373118521426) (lf 1990887) (lf 1990887)) (node (lf 3195179) (lf 8707746011679214305340) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 837764100167843978) (lf 138546787516440) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7315628101) (lf 1135026961187029064) (lf 7315628101) (lf 7315628101)) (node (lf 1135037413930598572) (lf 882806686598234124) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5435957261) (lf 10939662382) (lf 5435957261) (lf 5435957261)) (node (lf 3825623077) (lf 819747494782418984) (lf 3825623077) (lf 3825623077)) (node (lf 1744981) (lf 105015708942348) (lf 1744981) (lf 1744981)) (node (lf 17249018041) (lf 8707773011286746021908) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 8264898028930557345808) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 837764092986343468) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369885) (lf 12819300408) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 7674674294856513683506) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346521) (lf 92363272028184) (lf 4362346521) (lf 4362346521)) (node (lf 4899512325) (lf 100060390490166) (lf 4899512325) (lf 4899512325)) (node (lf 15906709733) (lf 846751500762972168) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 8117477227315245695044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 89619861717008) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 7822194192156302082076) (lf 7315234853) (lf 7315234853)) (node (lf 113813078204559) (lf 963886876006727764) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 1062957271447273484) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 117660831105088) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 837761893963087912) (lf 65424633258023) (lf 65424633258023)) (node (lf 990909030104334484) (lf 1004417076045676564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2072701) (lf 936846584397053988) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 981863889644142608) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 94565516771372) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 127555295051826) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 94565516541976) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 102262098100282) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 120959567364166) (lf 3359055) (lf 3359055)))) (node (node (node (lf 756683911430455428) (lf 10939662360) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154485265) (lf 927827290380304412) (lf 3154485265) (lf 3154485265)) (node (lf 6510223433) (lf 1008926170815397978) (lf 6510223433) (lf 6510223433)) (node (lf 1135043461781422292) (lf 1062977062656868364) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 117108525670533) (lf 1008922875703066708) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1134999473396187176) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 120959097602084) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 13153894436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282853224596) (lf 1116971880478670864) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570745373) (lf 954865381221548078) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890896033) (lf 14966898758) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 7674755362948341383224) (lf 3440925) (lf 3440925))) (node (node (lf 3825541159) (lf 1116992771199516696) (lf 3825541159) (lf 3825541159)) (node (lf 12101424440460528091144) (lf 981897974504865856) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835899561) (lf 120955406614536) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424599) (lf 8707854109065387671632) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 127555698237606) (lf 116555749425176) (lf 127555698237606) (lf 127555698237606)) (node (lf 6241738821) (lf 963883575726948424) (lf 6241738821) (lf 6241738821)) (node (lf 7584194667) (lf 120952453365772) (lf 7584194667) (lf 7584194667))) (node (node (lf 1171471) (lf 107213926957100) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 9298140883638609985564) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 945860934235734024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150697582724241866934) (lf 103364025614356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 1116971880478343184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279021593) (lf 927836086473179180) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369947) (lf 945860937054306354) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 7674737338654227218470) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 774704900767711256) (lf 1237135) (lf 1237135)) (node (lf 1597507) (lf 1008922871206674478) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 14764728412) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 114361826410556) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 756690503600504860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249124504285802479684) (lf 138546787516488) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584210991) (lf 990893079265738764) (lf 7584210991) (lf 7584210991))) (node (node (lf 114909770817673) (lf 100066497396790) (lf 114909770817673) (lf 114909770817673)) (node (lf 3422855189) (lf 927833887449923624) (lf 3422855189) (lf 3422855189)) (node (lf 1531274456545771540) (lf 122609505796108) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8389615707) (lf 120956211920916) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 774698305040252944) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 954857684640202796) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 1044940129259290680) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034785) (lf 103366038880306) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 963862685005709336) (lf 6510092321) (lf 6510092321)) (node (lf 125357547602052) (lf 100063074844726) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676933) (lf 666607514057605128) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 107212047908880) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 85766739181596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 1008922872280514644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990835) (lf 13556596748) (lf 1990835) (lf 1990835))) (node (node (lf 14161207443) (lf 7516717091) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 954855485616947240) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248573974) (lf 990873288258060308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672121417788) (lf 882806686598234148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186389) (lf 1134986279256440848) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107771) (lf 8265105209906579554348) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 13154115652) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 103366441533496) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 4832215064) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 8265105217603160948794) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 7231952413996934955016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490127) (lf 114362765934666) (lf 3490127) (lf 3490127)))) (node (node (node (lf 92368641532036) (lf 837759151358033948) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583686697) (lf 85769423683612) (lf 7583686697) (lf 7583686697)) (node (lf 6510223377) (lf 1117015860944175200) (lf 6510223377) (lf 6510223377)) (node (lf 138554707312852) (lf 1062930883167944724) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 954848892909928580) (lf 1008926174237950042) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 9298113868637915480104) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139035) (lf 882796792805621798) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980484285) (lf 13288128548) (lf 16980484285) (lf 16980484285))) (node (node (lf 778273) (lf 1008885487811231760) (lf 778273) (lf 778273)) (node (lf 139100906021021) (lf 116553870213166) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005126304) (lf 13556768842) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440927) (lf 114361557975096) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999399) (lf 113254932676632) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 116555749425216) (lf 1663051) (lf 1663051)) (node (lf 136355080093864) (lf 81366276538380) (lf 136355080093864) (lf 136355080093864)) (lf 3473755))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 7516717080) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314800843) (lf 117655261069376) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 9932275724) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 92369915854888) (lf 11476787339) (lf 11476787339)) (node (lf 7583670313) (lf 85769423749148) (lf 7583670313) (lf 7583670313)) (node (lf 123709085573265) (lf 107764958093380) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147447) (lf 97866467393556) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 136350381572208) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136297) (lf 9298140890235679752232) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 860288695306485802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 14764703780) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 8043735258429244735504) (lf 778263) (lf 778263)) (node (lf 138551150084252) (lf 136347495432238) (lf 138551150084252) (lf 138551150084252)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 120958627840056) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1008926169741606936) (lf 1400875) (lf 1400875)) (node (lf 7315480589) (lf 116555749425224) (lf 7315480589) (lf 7315480589)) (node (lf 110016824881924623630630956) (lf 1062942977795899404) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892722831) (lf 102265520603182) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 774711497971826728) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361377491) (lf 1044940126038065160) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693419988264484920) (lf 7674728321559367811092) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10330428900450345582600) (lf 702640714223419408) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136351858475176) (lf 94565516558380) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555767837) (lf 1062954527366152242) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 101166478721066) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 981870486713761816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 119854284357678) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 15839256684) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8707908141265799938108) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 7315234859) (lf 8264898035527627112476) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929465358) (lf 963883577471844430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 12616957964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233928) (lf 102265521045562) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1387141674337452068) (lf 1116985074618056744) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 14295916741) (lf 129755190755340) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 828753594659684388) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 774698308261478416) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 1116987273641459756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218653) (lf 12819333180) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 8560172053591711318066) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 94561087356952) (lf 319523) (lf 319523)) (node (lf 56630151028807) (lf 954863184077553718) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798631) (lf 8707529810309797806088) (lf 7986798631) (lf 7986798631)) (node (lf 3375433) (lf 129755526299716) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40133852274697) (lf 89619862257680) (lf 40133852274697) (lf 40133852274697)) (node (lf 129754989961386) (lf 1134992876326207516) (lf 129754989961386) (lf 129754989961386)) (node (lf 5436465225) (lf 981902374027870294) (lf 5436465225) (lf 5436465225)) (node (lf 16980582643) (lf 13959299084) (lf 16980582643) (lf 16980582643))) (node (node (lf 1220629) (lf 136352529055808) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1116985074618204200) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 105015708942372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598973) (lf 1062950674377408548) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719763613) (lf 837748703044780048) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389140541) (lf 1116987273641852972) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1044942872669577284) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 107764488110136) (lf 3408153) (lf 3408153))) (node (node (lf 8486322021408760414342) (lf 138546786975768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 116553870278720) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 107761266884616) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 129755928952906) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 7046766601) (lf 119852807815192) (lf 7046766601) (lf 7046766601)) (node (lf 1053955576127045770) (lf 1117012562409111616) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 93461307228172) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 92363473551400) (lf 13624500363) (lf 13624500363)) (node (lf 4362412049) (lf 8043735265026314502172) (lf 4362412049) (lf 4362412049)) (node (lf 123159329751184) (lf 105012487553032) (lf 123159329751184) (lf 123159329751184)) (node (lf 16712130775) (lf 7674674278363839266836) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 79167924404240) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 1116985074618597416) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 990885382885965866) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 1062977062656868388) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 9298122862643030704144) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 7516782638) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1062972121565462608) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 8707908139066776682552) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431499) (lf 1117015860944044056) (lf 102815948431499) (lf 102815948431499)) (node (lf 7315628113) (lf 1008926169741606984) (lf 7315628113) (lf 7315628113)) (node (lf 1135037413930598572) (lf 1044932977064558604) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1140973581) (lf 13086818350) (lf 1140973581) (lf 1140973581)) (node (lf 1089973376418857106) (lf 8264916056523206393896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 12818087948) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130745) (lf 8707745989688981749780) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 756683907067609104) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 819749697698054188) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369941) (lf 891817741928415288) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 114360618450986) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 774711497837576216) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 136347495825454) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1062972122370768988) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 7674755369545411149892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 774704900902060060) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300559) (lf 1008919573745631310) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584161873) (lf 936856480001851404) (lf 7584161873) (lf 7584161873))) (node (node (lf 5570207763) (lf 13086818368) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 819747498674798632) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 860290892853379092) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 936842186350477348) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 79169669414928) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 963864884029227052) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 891820491177246788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162371) (lf 8707773027779420438578) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 954857684640038936) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 1116992771199991862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1044909887320260616) (lf 15638257863) (lf 15638257863)) (node (lf 3244363) (lf 8117477228414757322822) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605869319544422404) (lf 10939269144) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91277957943849737030778894) (lf 837755296893321244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434569) (lf 9150593984532266614870) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980582613) (lf 15570108428) (lf 16980582613) (lf 16980582613))) (node (node (lf 5704458261) (lf 10939662408) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 981877083783888936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 111057050353700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050861) (lf 891820483057057828) (lf 17249050861) (lf 17249050861))) (node (node (lf 8117414157133615939732) (lf 981863889644290064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094009373) (lf 100063074762798) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471084095471648) (lf 909835989198389318) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522841) (lf 7674737348549831868472) (lf 3522841) (lf 3522841))) (node (node (lf 31338833174565) (lf 981884780365135896) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 7516782656) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 8560199052099731406856) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490133) (lf 120960238452816) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 138546787188760) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241787979) (lf 136347495825472) (lf 6241787979) (lf 6241787979)) (node (lf 16846250155) (lf 111055640756236) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946263557) (lf 94568939110444) (lf 1946263557) (lf 1946263557)) (node (lf 11215908652483279650832) (lf 8043744272225569259548) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 63228026200147) (lf 882780300131205128) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781975) (lf 8707691946493453205524) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 981863889643962384) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953443865) (lf 837764092583591980) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241869909) (lf 882810542271004722) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 8560118003799113007142) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 1116971880479064080) (lf 1269903) (lf 1269903)) (node (lf 4362575929) (lf 113257214492718) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 108864268189756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204834) (lf 6346436651858344083484) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6241689613) (lf 123152819290184) (lf 6241689613) (lf 6241689613)) (node (lf 138554371768492) (lf 909828284765110284) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5435957257) (lf 13087146030) (lf 5435957257) (lf 5435957257)) (node (lf 3825623061) (lf 837761893560336424) (lf 3825623061) (lf 3825623061)) (node (lf 51132995625029) (lf 107764957872140) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712016057) (lf 114359142055956) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361547) (lf 756683909751963664) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 837764096207568940) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890978005) (lf 12348809272) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067553) (lf 101167015591986) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 92363808899096) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115941660810297348) (lf 963870381587300406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908965) (lf 9126903816) (lf 1908965) (lf 1908965)) (node (lf 3522881) (lf 8560199085085080240196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 107212047761424) (lf 13355835527) (lf 13355835527)) (node (lf 4094009357) (lf 774704905331245084) (lf 4094009357) (lf 4094009357)) (node (lf 131405532717199) (lf 8265123246295321624660) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023667) (lf 13288128524) (lf 2023667) (lf 2023667))) (node (node (lf 12013707411) (lf 119859854393408) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 837761897184313384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 12819005460) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553884) (lf 11945787428) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85837127663781805736280076) (lf 1008885487811018768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 927836088755142700) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 936856487451033668) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 129754318340146) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952419553314) (lf 1116987273641295896) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575865442498) (lf 1116994970222854202) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 93467615510536) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 127556637229126) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79174032212100) (lf 13087146008) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583686701) (lf 954848888547180572) (lf 7583686701) (lf 7583686701)) (node (lf 7583965257) (lf 9150593986731289870426) (lf 7583965257) (lf 7583965257)) (node (lf 138555110080740) (lf 801722100888141844) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 85771907383428) (lf 1008923975214694486) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543159) (lf 8265069178910537269288) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439131) (lf 120952655151140) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 990899676335603748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270363) (lf 1134986279256588304) (lf 270363) (lf 270363)) (node (lf 95509714830349899919622172) (lf 102262098051118) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214564942032) (lf 1004423676470984774) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490077) (lf 111063023042616) (lf 3490077) (lf 3490077))) (node (node (lf 2751782921) (lf 102258876825624) (lf 2751782921) (lf 2751782921)) (node (lf 99135754491495030974873608) (lf 1008919572671742016) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136355080093924) (lf 127552476479496) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473751) (lf 127558113624156) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 127554691580040) (lf 1117009263874179096) (lf 127554691580040) (lf 127554691580040)) (node (lf 7315480645) (lf 1008919572671742024) (lf 7315480645) (lf 7315480645)) (node (lf 7584194661) (lf 129749620129804) (lf 7584194661) (lf 7584194661))) (node (node (lf 3154255887) (lf 94568939651116) (lf 3154255887) (lf 3154255887)) (node (lf 3959873587) (lf 1008892085954936860) (lf 3959873587) (lf 3959873587)) (node (lf 120410953392339) (lf 12818907144) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 8117414150532183326740) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 6198808649475800924176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614297257) (lf 954857684640055340) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241869853) (lf 12819251250) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 108862791794726) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 85764994203672) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 116555749425198) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 14967079004) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 8560226102284798001212) (lf 3359031) (lf 3359031)))) (node (node (node (lf 107762072748165) (lf 3219847) (lf 107762072748165) (lf 107762072748165)) (node (lf 1417261) (lf 756690504137375772) (lf 1417261) (lf 1417261)) (node (lf 12249052440094292082700) (lf 8265096221399022469198) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449731119) (lf 1044936275599491084) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170760) (lf 107214598045750) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094107685) (lf 954855485616799784) (lf 4094107685) (lf 4094107685)) (node (lf 1531274456545656852) (lf 1564684) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8389615675) (lf 127553281785876) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 7822194185559232315408) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 963864884029161516) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 1062954527768805432) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034753) (lf 8117414167024857743410) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813393) (lf 981877083783626776) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276495052932) (lf 1116992771199598646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876165) (lf 7231790284410349322248) (lf 1876165) (lf 1876165)) (node (lf 3293509) (lf 8117504248913009967172) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 89619861930000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884139) (lf 954848888547033116) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297806) (lf 9298167936022699835476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880275) (lf 990902974870536204) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 10939662400) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 963862685005905960) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1062930883168428052) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050138345532) (lf 891813885987192868) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 121506572230805) (lf 819734301314039824) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 963864885774172204) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843423) (lf 14966882372) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 8117414170323392626744) (lf 3293449) (lf 3293449))) (node (node (lf 127005875314855) (lf 116553870065688) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 981886980865081402) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 7305739390291907379208) (lf 1908841) (lf 1908841)) (node (lf 3539279) (lf 8117504252211544850506) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1138699) (lf 89620667170844) (lf 1138699) (lf 1138699)) (node (lf 4362461201) (lf 1116978477548437532) (lf 4362461201) (lf 4362461201)) (node (lf 7583965201) (lf 1135030259722092640) (lf 7583965201) (lf 7583965201)) (node (lf 138555109966036) (lf 6936777493816350752788) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 116558702747780) (lf 1008926176385433690) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953558569) (lf 963862686750916648) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 12819152934) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980353213) (lf 1062960569982205988) (lf 16980353213) (lf 16980353213))) (node (node (lf 221207) (lf 79172353982480) (lf 221207) (lf 221207)) (node (lf 139100905906333) (lf 117653516058670) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 14966931530) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3490079) (lf 8117504242315940200504) (lf 3490079) (lf 3490079))) (node (node (lf 3825541157) (lf 116553870213144) (lf 3825541157) (lf 3825541157)) (node (lf 6107553867) (lf 1117009263874179136) (lf 6107553867) (lf 6107553867)) (node (lf 136355080077480) (lf 828743699054886924) (lf 136355080077480) (lf 136355080077480)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p29584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158428143bb874e0eea1e0c3a707810ee61d383b888270eac209440d87561032205c3ab081511762b2845c88b7159422d44618aca1182176c39505d90bc61ca82f085e70e54179434d87260d321a3c393068d0d161c9834483c707340f141e9839a07a211dc1cf04750aa60e882a8855b074415644b3875a12ca0f0c1cd03c10f761d483dc89d7158c27544e98ac613a2273c56309cd0bae1ca82ea85df0e5417742b183a20ac2155c1d105550abe0e882ae847b073c11e43df87520f7a1edc3a907b50f5e1d483d687b30ea41ec440f8756103a208c3ab082112c61d684b089c7158c27144e58ac613922bdc55f0af5142e2b0850a8a0f158428345058ac21412284c5610a1115e62af85788aef157c2bb457d8abe15f285ec3a9217912b61d684aca13f073c84f50278ac6409a82ec1d120b940c61ca903083cf07340f350cf807a1f42866c5b70ced432e09090c9900e1da641a8768a18f036407e50c5806a0eda861c5950ced1e8641a87a0a18304e40b550bf828603e285ec05d0bb60f7a1dbc39f076d42ee2ab87450ad942e62a1857a90d3050443444af875a12ba85bc1af06aa42d60978154a167028c0d350b18e7a149c4d981b1101e05543bcc7b90ef142be09986c1092a13ba856c6c9068d15c62ab8570877f00ec1df4bbf900e20ce41a88329367155c0d885270ad90c1e1838bbf136a0c0c4d94bbf86360c245654307863a0c1c18c89e893eb17442fc44af8cca12ba17fc9f505fd12be07184ae95a30eac30c85a486930e4c1a449f593ea0c5c1808ad093eb2b9c1828bbe85ff27d44e182ff141142ae06c84b0a1531c6c3048702895b15842b184ac8bb317642ea872ea14f0a0c5c350a5875a0364257481b8d920d223afc3ad095d1d4640d865390021d7a2e3c1cd0ba2078a16ac5c70ca60b542c381db0ea220521a5c3930695428e1c986c90695428609c8170a13f1864047823aa13b1ccc36d509b837e031284cc5ab0bd908a60e480810451425e84b8fc507d63eaa84bc3f107ca3f5a84ad095212e394c20f8e72a12f425484b841d1ca9425e21190959cc6397c21a8e4ca12710c4216841b1f69424639087170d75423e39a86daa11b0e4c32c865d0699422e21284211f9108b60e480850459422633c865b09a91efe40087bea10f16ec37e8676a10b03c40aa445f8abe121c053845e9043210c4228820a1071ce41cd50818f261e0a83fc6c30e8e1cba83ec3a90aca158c1ef507b8d621ae43975079810a08aa064c6230c422d92061c0c9031e030a83bc27d0522253283ac0a7018141ce2d286670c590b5e1c782d6a0d71d743de42a58046405415282ee9fc33ef421c8e668f3321443cc4773908a1dca361c6c50d8616927e0c6110c8907960e681e49cd739ac7e0906b1f5d39ae7f08421083e39aa7f0cfe10872396a838c615081e102c00d86cb0b4941be2db86b70bf141b609884f0a0d7109c20f8e4e894b1b2c2528506a0d341a47e084371cd541a621a843b1c9d419e7348ff508723efa832c5b50c1a18c2831c7b51017203440550618abe15142bd505f8ac20e4c369872e877b00f41de505d8cca038c15641758cae1694346867a82e705cc0c58174a0b7022c2cc85970b2608f409e8022a0b307c482bc1d320ab01b441fc7850ebb20fc3ae46278c92189a829c4331ef941463f988510ec9413e2148f7ca09b08240e947bb80061eea825c4211c754126101824103a5411e2c7858907b541161018ee2a08738ec820c4211eed2076416881ca07f09ac793503d8c9217aa81dc5bf1ece16ec81a8f8aa073080c0e950379ece40d621c8e3aa067107c7bb50318d360454177502f87da3e22816c0b31bc140ae008800900ed40a633186d3055d409e34d811509cd40960d881890ada1dec4288802a0471ab4359872e81ff1db4406883881f31b1c283407d81fe002c07c407b80fa001c03d457f8abe15fa80fc3ab203d079e2e8821505c201640f350218f8603da80fc619011e103a806c5a50c8a196439747c381aa034c0d3479183a240323adc56508bd1d463ad879080071d443e14001800600042e281d88fa30e9c3e84793907a1e4a40cc5c3079d1d563aa8818a03b16e480d47c58eaa1f123c7c83f0f1d406e1d383bc8fa316fc26983c08eb31d643e850198f1e20fc3ca50178e761a923c6c83d0f191d8e40488270ec518de0878113004518ce31b858b0c654056088810d0045404e363813b0a0d19fe0388073004519e633f858d0cf140468089013062a0bf44f45013a0222efc17d8a08a0230c3c17b830d13e9389e12a82530482389a807cf0b04b6386a7c7c64f0c963e3a806c0d70cba0ab2805c18d032a05c27bcd00b1ed210847bc500b884a10dc7b15009a0123dec21c8f62a013109c2108f6ca00f10e47c85005839a005c2cb81e8a007063c0cb8170a0030f8c1f88dea9fff0b6c19241d3838a074a7d3c1cd0b2a0a8c0f448698e3e1c5c117834a90af215c471885d050622aa42bc857116e09fc434494b85020a544a54dfd8c96193c7d34dbd986e11f44bf498388ea11e4233898290f30c3418788789b6711dc23d846b183d215e140829510ad36c602a8059034d256e140829512b5009e0138db1004a00a46fe4db1804e36f40178db0804f009c01680331b653fe67ff8e71086e3fe27ffc439086a39b27fec1bd0735) (ReplayFast.packedGroup 6 0x20628eac38d0d7e1c528e9c79f0f591f063e081d28cc3198c33051d18d7e1b720abc095035a055a8e7c6850d414736243871b0afd472e5df86aaa393183c316512b814244aa8e3c4391d514716342810909b9470e0a286d30a0d45b639b916ca38306dc0338483226946fe05180a5004546f62a291bb8e9642e2096c093025a055a8dcc12f0d7e0cc28dbc69905e546d628883ff08d23f7a8d9c74b091615fa83bd0770dc146c68d8820f04023b928d8cde30406372a8d7c807101220cc40991ab8d521c4432840c9a35603245b14c5f8a42146c62f4a8d890211b454651ad88e22a1a7dac3091f690b6618481070d0e0b628d5c0c90c4a31fa8d4c14d029e381a589c5e11625403e80791a784aa094c73851a5822a13aa4d6c5131359468e35e9078a34306dc092519f8d0a1a927dac1072331038684a83071f6a10e47f440dd81c203740d3519d9fce39c42108fc6a33700ec03c4ff99ff23f0a8ccc73d222306dc8884bdf8d7e1af45ef5197836a0d9c39c830d073546561c98139034d464e09c834aa323183c11c513786fa44da8c7c47b08d231428c6c1391035462e40d91898cba19ea2ffc547038242822fec5fd0b1217fa8c3c3dd08c502c624f84e6815f04bc1c681ad0162054405780b30ef71dec3b4811c81631dd43b887690eae02c408e517ba2f604fc15451858b7619da8bdd05d22f60aaa8c1c17f0239460607581ab02a945fe0d8847b223d45f635e86dc8f471db43d15101a202056a8bdc6630a0d45e601c8076a2ef1f6c4045175826a03cc0b65173853e0cc28b8c0d7055145be08a84e8a2db434483b86daa0f31cdc83c516b8e42141a8b4c3ad075614128b3c01301ed445688a87d8a2cb1df43ef5163827e069a8b0c7170e3614248afc1970eb545763bc8156a2b71de436d5159832e1422095c49f204d03a6074812aa2af1f0c07d5129872644a28aac03920e2008a8a9d07721a1454601d83baa26706c407691331365453e09d853b02e1453606b80faa297028c06251498b16166c33d5143845e450a8a3c7f5100d45163bb87b4a1e71d2487951438542008a86fc74921bd450609a81370cfd44fe0308124a27b04d409b8022a277075417851398ff61f5a89bc139214544d62b89133a192049a898c7190e421c0a897c6930e5d44b61ff912b8c7e111a894c6cd06921986330872ea24f1d543c251258d8e14e43815123900e44863e483f8a23f14b439b856ea23b03e482e881aa237183c11b4e2384a6388a88cc1bd0e8a15c288bc8110f5d1f2e3e58808a22b1fd426e51138376019c888c571219204923e0c78b0f81443e29c857aa21b1b041ff84f0a2170e6c86a8124a2134054178510781421122882c4650aed440e369850a825704ac0aa50e98c421cd429a81310d7a0ffc36e90e909e144063ba8769024121360a285088ef31de442650ff85420baa87ec23d04c943ee1138264a1f301440f25079a0f215ba87bc5d103c943d62de83b8a1e707042a3857ca1e307042bf50ef82761422876c63b088d43ae2ed83dc8183065c06050e98f9a212a873c1450da61422872c0ed02a9438e39284e8a1c31ed44058570a1bf151c85c50dda0c615ba86dc63b078a112286cc1c30af5435e0e1857ea1ab1db43da50b9838215ea857c3c507f1422e24a84eea10716e41dc50798dba41de4088804a0e714342bd5071809a013c0d3477f800a1dfa836c01100e9419e35e880ca0b31cdc29690d0a0931e94198502581c619941574ffd800e004c07e485190221b82427c46501850a961ca82a4908b16ec83948438aae409216ac1c705a920f601490588adb1cf42b64835a0d2419a416c55f2171209e2ac90ae860f109c84542ff860e0bfa412c29320ed20661c59082902b181c83c480d8ab241b2400c3a110311ffe1d590708f7316b4824422b839208aa202c3a3080915be2ab856e879b0e841e643d187420f4216cc38f05b1076e0e381da83af071c0eb41d9838e0762137c39104dd12761c58ffc87370e2c1cd43cf87420f3a1e9c3a107a50e961d2849c89e3156427844478aba111a3bec7b90ef91ede3dc87b68edf1ee43b74189901a06223f7c80d0fdd1dde40687768fbb20343ee47cd901a1ffa3d5c80d0f991db6406876c8f171eac3c54005900200123b0c8010ec1204e41388248fb7209c3ed47cb904e1f2a3f5c8350fd51e7641a879c8feb20d43fa47c9906a1f22408c84510851fee42287fa8fd321143f447d3908a1f4a38ac8510e291d5e42887568ff321443fc47f390a21fca3eac8510fa91e9642887a48f3f21443cf47cf905a1f3a3d4c82d0f511e6e416879a8e9f20f43a747e1907a1f8238ac84f0e29161e40885868f0320542c3477f9026161a0c4c77f03111df63c081888ef71df40c447578ef60622002c75700091d4e3a980048e9f1d3c00250d3807a133c1e0432f871a0cba198c38d06610cce1c6833289df156427744db8ab6136a26cc55b09b113762ad84dc8893157422450d18aae15b22b4c5570ad115ae2ab856aa17f158485f50bb837a42ea856c39321590efe1d383be81f3158407c50a98e4642a2568c1cf15a1206e1c9881aa1570eb4855422d8c0e08b2830c1c120c1411e0299046a053074481443bd874e0ef2252c5610949404e2a0901288c715942314235839e08d211cc1cf047108de0e782368a07)) (q (ReplayFast.packedGroup 6 0x34128b2cd5f084235fa24dc55f0ac213349139210888f459422343cb89360f2c3a750bd84a633ca681c5630aca340c85e8d74a46f014403c5235895a364a919cd9f084a35fa918c65d245f035c157522d9b5610e46af522b8b7618d637e8634a07b197481e52298df61542908c55f0326066c2b090cf2421489e37f854a9a27344c1cd5225977e1aa2911c5630aca481a869c5bd21a512ce2b185610aca103420580190b3612ca600cc0118c60a045d152218ac2159404786190825487e37f854ea43b19741574a318ac21594206840b0012162c1e04a2b88f6286a513c2f30649269e4d38a31144e14b45154a318a2a1484518521b86fe1c0a90cd1170db512b632d84aca42305ac2a6520f8ac21594906c60d0815481e02983d8a40b1cdc370520389ba0fac3544a95952a144c54752018da605141a551ad8a521a945df90d0a1d7073410e4a8d80ba43aa541cbbf0d4926b654691ad1505269e4d389ad135103060c580c0a3ff173c1ed51f98d8e140a31ac60f04be18d28f0c60f0c61476e306840ea34b1864208509986fe09a2835c54b0aa604ec285503d866a0aba1e7c5c307d601141e745ed8b860fac2f64da185b60ab26b8c08d011e0d2a6b7c69b2349356e2c5858908960f6c6acc011081d1ea63d487868bff0df42ff4d3d845e05041a24d2783da074a692c73f0736348e67a86a49a3b0e4c8f04d1999e248249064cc7883e331a689c7570f59341637d8cff8b7619f267dc2b91a3d33d63db883a99d31e340ec4ce38b6a17da665c44b0915097612e81d2994b170c6524cb380da1d442f54caf996e092c6844ca587ce322e32785ea806300c40158025196d00c664a8031191509d613a82891709324e2e185ea991f0a0c14a89da8f17134c07d45878726329a068ccff072a483c06885c7042e32946658d5b0b0e00dc0158c8e8b0f0e542e881e90026001c2c3879119c61e2c1598ce88f1703dc0b48caf086e33d22c3c3950ba207a402085c703d6085c8fc85b3056a1e2c2c38c9307ca48146594cf9976a0c245f84cd18b3608f2665cca519e20b0c66b4cb18102020c68492171aa532ae01583b720d601b2653c26904c2183c11e4ca5872a171c10a8d34993b0c2418d8b2c99370e5480840d1a41e034464d85ad0b5633b264dcd650b6633e2068d20f01a233fa64cc5930c5932462dd8675191b166c31648018212467c3dfc0ff02410e7e14a828316f9072e2dd86fb0ce9034606881ca849b16ec31642498b3619da068d1f907261e2c1248d4f19da345c1d081c505720af415a8d43049a334469685bb0dfa0e7c4008383192a132c11f825f005201146ac8cb701a23422124c24919e1170632d80d909961d7a124d1f907260e5401b824905720af415a824d0b7617046a38383047e097c0e987890f0a1d843df875519223234028839f03d234f4697859521321a7c8434c8da3f2329c64c8c8d07c6200425a83b699230e4c1c1823f070a051c6488cab199602cc040809a992347e440084b5212e0eda400c3950cfa16540f48007002603ea2e0c6fd1a8d0e7e10991da849b07ac1ca8203240109263c591f90b0e349412481eb0412476c6494249849200dc12681d284930e4c11f911b1a0a09248f08d12849b0f8c2dd87890f0a1efc3aa83b7213212d434f867b0cf2196c37d8d1d096e348a0f1c7850eaa42620e5c1cb073e17048fc8393072a161c32a878b19c6349c01b81e30b2620040f081eb1922074c11f824d23fd32460f585c3207920060f18593006e0e4c0088051047a324c6828209243209340e941e3806e0e4c1ca81e303d207ac0088051192648640e9823f049a480a3c5c393072a0aac15485950f03004c0f4458787260e542c3465587260e5432a45c187260e542e08655a3da345a2e0d1f907260e541f18587a3da34621cfc393072a47b469241cb9b4232c467d8d5b1b4e107c2c392170396180c64891db04260ad468341cb883e161c0e58655073d161e01b85c123f2326c6b7825523b60f8c0f59210873f0e541cf81eb03c2078c8ed80110b26327420884f3086a32921cfc0370b8247e412a81d30f0a1d5432485eb07c635c20e5c41f006e0e7c2e081cb0b0e1e043e2878b100207ac12a81d2900347e41ca81e103c6476c02080110b26326464d840f07c6110c40045c1a3f20e542e085c303d2014464c4cb19962082467dcced243633ea658d207196233c290dc439195d484e2c981e89963356c01483eb2426369c21c921903a6093465852198b860fac81e52138b86484c90b8d850842331a90bc393242b1864047823ca42710e420f9213011e32e2909c393046a08fc908c1d3207b1e143aa903ca41f16fc67f8393072a0ef480d8007001607a42ca82b119e2483666b82bd1a3d482e2c9840ea4130e4c1ca91eca40f47e46b852058166094c82b483f907e074a901c2351a0948061908d3ca3ff08dc68251fd888602b424551fb8f06000c40040d1810203440e98005800a1e228fcc39523ef176c02e81e8a3eb16e41de51f38896407a1e6c5c3079947c602983dca3df18343164b31968e0c04598511b8726446a8f6c65d055547ae1ca8324a3d316dc33d43d187d6170c02283d0a1330f8c2e19098a3cf173c1ee51e581b203ea8f1c03b2035478637e8382a3bf196c85551dd872a0c828edc39523b301440f051d786ce) (ReplayFast.packedGroup 6 0x19c47748b5b07623b7293ecab124fe2d9c93e903a858f0a741a782c6a4ff16dc934c71b0e4a1aea76fc58924d2089410d85f50b722d9c5aa927f1b963b7476f83ef253e3b8294bd2a304b24a5c95692aaa5731ccc35252ad869e2d149568b67042601844ea873f05ea1c940da839b0f621da43ce81250202041c59782f3053a0b1a95bc009002201e295acf0903f23b2a933d26716894ace0de846d21c14ac639e92af836e15c294bc25925462d1417a834f0b1616244ea8645164e09fc4a380c308ca121c94b52ad85ea2754336867116d22d6c8cb80ef0f621e7416652aba54649a69348b44a55311a494a4edf9dba3b7c6e552a783ee3b2a80cc1072221076680c81d8a54b150c244529ba54a192c94d52a59e1e193c78252a38b6e4a72950c4510c894a7e228805d07b54a7678586491e114a6e3248f02a24344843ec51d39b9a3bd41f28efc85b30b648e9839a9dbf0f9476f49c98606272294cc7cb0ae149e60e1858b0b1249e294bcb63252b06d48705293884e3f92948c16900f94a3e4e58281138d4a368658570a5170f1426e5289a5120a041488aa6a5132ab413e8b18a50f0494080810705e22cba942c2ef250704040925281837a438293fc31513a949f618e89d4a4e349c493dc19d017d49e606390bb814e19127d6c3eb07e23eb2831d0bb20c61272870c74521c212723a8c75100d949de5a2894704fe2c9a937cb3916370a0458d4b29968e0a0459451018356440249dc93b05060a0449e493b96320a5449d425984b249ba912d2250ae149d618a89ca94ab03bc52a5273889a407a938c58b0b121cb49298daf0c8949be2db8f08a4db2d241408b2aa4d7014c8ff52699562499e13c8b26a4cb0d2406d867ea4c31cec930526388a21222930c68724bf1944354925d9066208a404c8091026194292dd259061e0c345195259982e0c54503525795ca2c3c18d89c0a49f19b4778c36716d13ba618689d49c8b0a2c13b8b869c2f2d1c6b8c30d13ad096678582591ae1384e722841f1c8535c6324858b1c2616fc8d18ee91ae2385670b8ef1084e385270bc439083e385a8d1c42b08663852774cef308723862709c5bf166e3ba421c8e129c97108472547818b1a162c2c491a305b61e041564b37a49e2cda92aca4f0502294a929c18b032e02fa928c0db0559493e1a88b449dff3bfc2108e1e9ae31c8c2268d71081d48460df816aa3bf0a841794eed80a60f6a12cceed04b2095c70f4eed9c26096c77651b9837e02fa8d1c723068e0d240458238a26b06dc89a514f8c221042152c5a1054944b628991a2a227120c889511f8b9648426c7c1b11b1d0976017825c895b16ac2564c5f8a2a317a886c0a12259436e099910c8c0711bc86d456d8aae15b2127c24f0c0542060889080a09b00a4826501386c246e278ec1c1229d23260d8911e902b1d2441641c98392205224ec7450939221626591de8ac31584809487d8316065c06245c58b86171478e4357a49e0d5c464835511090d5e1ab836d10f9493e46188e906c221fa926c3e71df9492e1c1838702720d328d8d1b103fe08346e746038102180c11547d180721f42924c69b22dd491e2e585cd0e5d49162dc91e2a2ff14fc8bf52438d0e0b5a8bfc49f248141de3a0862120ee45fa920c13b0a0d48ee0e08578a473165c2c785f6a46b016c1ec5233a4660fbc1f48faaa46737ac1f08de6a45b06540c6816ca443184420952118c1216d42d25165843201ea8b1c5d307b5435639687250ac6044c27490d380ae069a862c47508f211dc4ca508183ba0bc283ec20b23613b5e76b8e87057239ea76bc2c505763b5a75dc661055d36be2b280a7034d36860da81209b2f07341d485db0d85363e28a90d09b1b06bc0dc81b5121531be2ab855b18dd29de53b80f101d627fa53bc9a101de29da6c4c4950a363aea6bbc619011e15042084d6d8c8216926b1c7230eb5340e04684fb082128be2b091628f7b06c40aa460186060c0451744ad87c6431201ac0350937330c24d8d9f084a35fc907843b1b5500d62ef807f1abe12b46818a310b5600d41db87bd0eaa358c30085eb040633ca6b1c55f0aca193c2448d8c9a5719746d04d158cba19da54aca95152112e62358af6895b12b425a9234895b12b425d8d5e895b126c25a84ad1b3e12e46c9422da10208b2688c00707813386337838680ff01fc6614cd599aa0ad415f8d1499ab34ac15c8d10991716b41018c8a94630f8c6af48a1861a20f6090881da1aa0e6a313c4c3095901fe03f8cf28c0317142e18d028a97006407e44b3803203da1e5c043107901fe6c4920f1b12157c2b2807f19c210cc2448cd480ff36942a5807f14620f2c6d784371ad90f2e21c843b1ac501fe910826520721e0c129802f038a158c2b0856509661034205807f0022164c83e86010c922d7c5b08b57114210ec6cb83cb1aed18066d7843709a635b22a5cda50a96133c916454ba0721e1c40e87890ec2094c01785ad0abe15842b2840d0a9a152c205807f028e1b54300809b015a02d424686271b1d36269198cdb21a645949208d892476484491c523b8abe158491d5241884e35fa8b2c4cf22c9434e8699164a47f035c07b5039805e16b41299038a47b2f541418b70a47705a42a65239884235b2826c5ad2099489e2d681d2a43f05a42af856109a2487a682c65d09a2))) (q (q (ReplayFast.packedGroup 6 0x2f46d7527194fa03ac23a9134a49f06fc6d7505182121d748288124a15f14b41b690628f5711bc39d85e10ca21eac85741c5836e071249dc275127547361ff8e5ea34f043c2584ee99d523ac41f18ebe8ebb04247744753820e490a036c06d0eba1d4a84bc5090a0604fc3af50098bc206f40e2500186c64a02777c52b1ddd3f463a28eefa1ba1272774c3c50d0a137276fc81110613b163a085709cff1cec92f4e598a7214226fdd097200137c61f883eb1ddd37be9378b549bb703ac0ac4dc7939636ee4e3828113a901062dd80409b7317840e2425984b209dc14589da84b3281c13989e2808309648d380409ae31f0c08b4bb7a2220404083810909d22eda592c48721ad21461458277258a17845c341c58e8220242b8406b8a5e1b82020c2710082018403589d510a20bd45a281c5063e2cbc083866d249e2da439c910a903b1d1488841c580d61d8c5aa871b038a119423a90d716c5194e0da80eb06ca207409141c580d6010403089d510a22d145b382590ca607145b14b1b83864732329c73f05ea194a428c06b163621445b34b1b8e363ba4138485180d627545a2831b20750e8e06f81a680d701ac58d806b1671033642887ae80d70e8c3b18259008201ac0668b24968f03fc0924b258e860a0417a8061251e2c9424086539d8a4a021d1c04104e201ac17a806107460c7c4e58b2d020e194c3c0c741090244421d1c06b13962d1c1d18653838a2d0a1d1c5e10e760bd424081b7239501ae138871b0e4a3b7c937903b0e361d8c02080610b16162403583a3038619142d3c4870afd0e8e4e58b43168e06dc1848741090217845968571100e1f2441983f90786473c9248b3e853740247208e35083e38da0e2c763019b070c2c585890c8a121c85d406b9ae20c6c94740418ec609c42c5858900824c0c17a806b019a17d418f821f13aa2d140e28b2f020e0a6c9558b6285371d1488540cda60601045aa827116ce0a6c0668b6285371d8c2c585892555033617a8475168a06f494080cd0bbe087c0e2c34f0f022cda066c73d0ae2201c41982f50d5501ae02087630b16162413881eb015a09642d3802903a61e1c3cd864524f22d8c5aa829b26060bd423a928124e206fc1b28a56808349bc035930325fa09c40f58259038a1d8c2c6858b0b4e16243228451089a36e42fa831f043e07a49388653000e010400981bf0c920ab407b8dbb1cb237c46e38ddb03a60e8c04180cd000936e697e858b0b121914226806b165217842db86539bf637bc2138db880d709c403585b7043d01ae3b1858b0b12191493c82590b4e09c40f5802903a61e24329930305ea4bf423280ad0b1a1c8c10a927124a606fc7e8831f03d2001c0208011002603dc0358239055a4bdc1a68281166a0e045298b2d01d60d6c14f8e7e9fa34bf42c585890c8a11342288b290bc23f442df8fc4a60709c42db8224a6030d948314fd187ca395c21c84211fa14bfe1408b24a5fb030c3b152fb9fa60f947de52f9964a0a045a143d38b920f4a97bcb25149e2c640de90e1069e0d541a58b16a5eb00a482683eb008a4152979c12501fe1a92978cb2704fe2d12977c11505e14bb62c585890c894bae3b481228bd3170c2f44ce999d21e0a73ac01300ed1eae3d588289b7700a40178dba9cb339d46dd83eb1cb149de391871b06fa1c0a3b1c27524ed02e60dd85710ec602e293bc93b24ed4ba675f82bd1ea94b9606f92aca51306bc1b68818a4cf3fec73784391f890b1e05f82c701853f661d88fc68ff71fec3d74ec5858a44d26fccf5b057a3b123b6cdf91f8e0f947ec427184e21db4944926682b305640bb815a95631cd43ba87771066212c84e86e10e164b923b6d289156105e6232857e824f1aac41c876d0247049c0bc8122a397472c2b852e782fe0552972c6490d4542ee2c5858921750a36145828d12d54b8e09e867ea5c3404481d52df841a07d476652dd8e7e442a5e7cbcf062a0bf44f94bcf979e0bec5194e45a5ba0a2c13b8e44a5bb4964139830f175d3916722831513b53e3e7c78f830c923e0296dcaf908d22c2296cc31d140d4b5e10781f71e2d4b564e08ae506022b3a85dd0bb01894b4e51283c51435442e0da910aa5a33c049268f08a59f409417952cd807601da77fceff1df5468e4db80eb147d387e8d18efb085a387a962d2c525970a2c13b8b78a593373478083ef1de90a1e61e8bef186e2a1c296906284e309c41458277050e2ae212cd00f04b14b1e608846917f14b165c7827317dd4b0e0a2834c84e309c4572827315894b0602e81e4a54f37240fc8dce9c1f4a9c6e642759c1e09d212dc25b1e15383e13b828d0516253212dc25b048e383a16cc73f036a0b6295fcf05048e3b3a95ec39b19ea1aa295dca0720c628b2800cdf72002379a956c337055d4aae93c8644a54730441398ba8850b06dc343873d254509d613a897304e62562138c28504e22e12951ca830ae14a5e41986a49bd340046f45287853e490a942cff10c923fca93cc48724f149fe0df8489018d49f607782cc858f070c244425984b24a8c94b82c716893ba63928edf8bea1aea163cb5524fa3b7c030834f0e4a3ba45b382c7042e275439f81b506360e6c3d88769250d0b1e76f927d1dd22d9c030821d00a2275439f834f0b121c940da831b07361ec43b4879d03d20b1c9424ee98b7e) (ReplayFast.packedGroup 6 0x2d12937d275108649bc5a24a5186ca0d44528526f94ae0d94936c52b20c5497e4218b6324ea210c92f411185de0bb408881e4a4bf2d145b4925586ce4c628b7c73701d64d82063c19d018d3f6607587be9e4706740624d238636348c8cb4b239086251c42192f089431284273493b8e6624ea421c843251d2c8639d862124bd2c760ca80f8927706c4791484392761c6c9a3884303862c848de857b0afe49542a18537090e49b458e837321d22c8a590c8431642437c937804107724d1492a807d168303b41d88ea8964301049ad926d268a3f649374b1d963a2cea421d347168219bc13893471682210c17a926d25f206dc23d87410ae2203c3db88030faa0104392919705f6226c44e936321024c7c58c926f0e4a2cec8b180a10c0645bc5904843808249b45a092f9036e11ec3a08571101e1edc9a3919711362274421931f8c8619045dbc6690b49210e9378b1925f206dc421847b0e8215c440187d5127618e43928b3b0142441c30183c3164213a4924819d176e018493f4fd9877218847ec513b8b3a19125a0d34501de4be40db847b0e8215c440387eb24de148c1d884be90874be442193470cde495407581b70e8224ec31c872524da0e1c296837321a24d5c4038803100a0bd418682fb0ed21e643b98b1926c61ef40c08131025e2d049a79201263e089c0c6913b04dd210e92a92f9268a4da40db85270e8226cc402877301da4d7417a936b269e0bec9b1830d113a226c58c88030faa201c3f5934700821c8c25e849326da210c59d86430c82199c2d2484387221d0423880a12256210c1fe812902624cda9b6c2710e4a4204020872d0e461cac38d810102120bbc1788b21054617646b785a50c82458a98fc1b70e461ef40bf8129023e0d2c0308613263d4dae097835b21094da692a934501da49b41b9838726cf01f474e535d8e8226cc40387eb0a4e03b4138934712761cb4391872b0e361c948998f2500c2041c084936316420c7c97780c30bb24a7c6b7849309794d1e49d871b268e16542cd8645164a2ca493a8b2925f24d949b181b704e24d7423d9305100e20cc49d81bf0e764d1c2ca859b0c8a029c2d185a10e5a1c948cf8b21022a36bc09b81350cfe031c22884e8a6bb4d7459447a381d60a7c09087a324852c8e591828116814d9623d8284a6c72c541408b2ca6c314b49ab535b8c1218ba427c061109d4d1e38d934726c241849ad4b1d85022c729add2f9165249d40db935aa6c3010438d934712764d840e1882d0ced4d86594935d25f14d7e0e681d105d94d7692a81ab24ea4d6e39d926f239711ec2f091ca977f2efc35353598a564d5a791c3731e454d5e0d590d1100e20143b4877326ab4b9c0904f238a5a3c8a9a9c1b701d605540bf9302a6a343243814b2196420a0459f534f966a0a0458b534d8b9617da9a5c7410a4a4ae4353870b0c921b5a9a4c1050bc241529a3c0410cf5293e1408a4ea0ab00a482a904ca68b2c7c1408b3ca19318243184d6d8c8635b27cdc3fd1cb22d827cad0c9023d392e7cd8e4b1f294d0e7548eb107ca370a9a0c30d10794cfe1b98a529b433b043248ebe93b319247e340ff81fe36824e8c9d113b140de81b8f8a93a343a44e8483d836a20f299ec0ef26154cee04a8e3aa67303ac8e3483d81d60d9441e53378a162d0295ac4e709c6044c1ed4c9d875a0ea42714b31993a2cc2865c11505e6409c822c1d1075a19942d24f25836e03b486589b294ab41147c449cf9e4a4ad24ceca55139e03c44ce4f25840607b479253358cb619ea8e3cec1238e381a355c50b16c11a9e35587070d4d4cce37f8678a3631a14354507da0fa46c295fc3c51f55095e12b92bea6631cdc998532f8a521cf49974a838e7a148c5414eef837a0d9477753318a5215a2997c569100e201441988110d4a4cb6385909ca6572f948868beaa65310ec72851a789d2469c2715327810e08e2992c75f0a154c367f88fbd07c63f4a86dd0db22724432798c50b032a13aa12bc2551e61042e050810b04ad3cc679882411e094a56399930d0d5549861b5831b10311fbe419881124c101ae29783b101de01ac25f87ef1095376e18d929485ab0b5413746898132376a12bc3c50d12095a987c52f076203bc9878120a6471e8416b532186ce418a5dbc737036e15c440787b7232e2eda98fc239010e02fa98dc10726354c7610181ed1ba94c6e39b9110819b1ccc8cb836701993dbe7c08f6f07c63d9293ac30f24e94c5e94f8eed043d2a0e54185689e074c5c78153198e6614a40db8f23a2da1c2c8d64f039e0607b47915317840607e47645315841e07dc1008ecca6271ec43f584be9c4f1ccc035425b9c4e096a988c0ef0a5e0ec4091930f897e1fa43b350dd8e8a06d429490dd232d43be2a090eea61b3b7c370530b8f7e1a92983c09901d64c1a984c0eb06de1ccc983c6250a6a05643bc86e0a60b1cf42b85303a19615aa902c11505e523260758373119214b440388050ed21dcc08f817f0f79454e8a99204a5fb03ac0778a92a5ef04240574a5581d62952955c1b70ae220143b980eb251a44d40bf80b302a14a1e4b18967020e4a1a930c6d90e161a9292ec5e124c14456328925d0d5536e62408db8a0a312040e247f7820e1e023aec18b0a0d095e88a844884a3094412b8e1a82f70f143ae90510fee05ec3ed8448a4f3)) (q (ReplayFast.packedGroup 6 0x992954c64522764aa29b1c7230e3614f438152a3a5462fc29acc62317d9095e12b8c108c47188c61b53518e7e1d0c61d532f950e0a0452e5309984e0a045c553078c8a4b1e309826482b70d949ad914502b54b162e592a98baa087a5fbd2c708f611ac5fb4b9197220a0461d52a385022e42930c5b5269929965328281154529865308a9ea2771cb4391872b0e36491c9a6858b0c8929861408a60a20329cc5f9893b17d939160788eaa9c4f1274605c7b110661a9a0a8c1af06ca4d6c8a2815094e30d941a88a70954b165c89d4a67954a0a041b2836714cd2a961b283671549096639687230e561c6c12c4bab869a0e125c6cc7d2502305a4d1c611081d2146608932f18311a2605384888c4b31f460982811755188e1408b8c8a27302c49d8a7880af015c1ed43698bce2b9213ac08b034d09662ec81e884af306449d8a7c846f144c5c0404187ea010412c40999276268a020c2710c4a0da431180410e461c6c04c82750d1215249a883f504e60df411b8c1111c6237c02092c5219219ac23a8d6d0912095a344c3f506d209cc3118099182e09d460881b70e7a39140208bfd01de4a5c9378c07177a19ec32d902684eb437c312409987ea0da413986230132305c7228a7d182203ac1b7873d26b1026604c862504ea1c6c41640998c464bf41fa836904e618e460b8e4514fa2ff41b780990a621a2488087750ee206143b4879d10661e64091927d0d4e018412085df043e0754137462587ea0da413986230e36306460b8e4506e22144312906126323042312cc1906e2305c3998bfd0c4a01ac962485198320dc460b8733260e29f22b6c325042635bc08a904505e50da6311827507ea0104396872b0e361c945d788b5116e0da453190c91c4e15b495190f3090e418433d85950b3640322b6cb85063622dc45a87230e3615b45cf866b0a9235b43818b97069e4aa22b6cb85063606d40df85230ada418c40383530ed22ddc89b81390c262142713c62306d2298c5d783f50e362ec43128b85036a0dac93087b50f5e202c4088e27173e4a3c83092a2a51f1ccc29490d086d3188c5d7827507ea4c245d8928f0e362e141b4926d254620b60e1882ca4db0c6c936531f80c2030a947c623175e0fd45cf8b850e7e0c6c94753098c462ebc1fa809926113c8e0c68f22a5f30c6c90152cb86364be213ac27507e944fe07581ab0e6649ba3bcc6bd0a4204c43bc48518e5a1cac11c80a3034e02fc080913e8c470fd472283f504ee0a2c3118b870e7618e49658851253f11dc88a42378c2608da5bdc47116f54a3e1b480ed0a624a3a94bc1090d0a0c5499e527f83aa0c9411150b18d0a04243dfc7bf0d513f662f092669f37013c08b4f2583563f6259bc5e101d6049a593c5e11f1128362388a0c90873c940bf8842964706dc451d305100e20cc8cf484381da42c23ecc0e724dd1aae34392968b4f149c9ab44d98dfa19f21fac843164e2cdc02089d507ea2c8c26c88a3113e4c7a26ccb450e362d5c26c8b63038615ec2bf85430a6e11945b48b61232e44343ee87b489b32d5c050855d036a2d541c886390e4a159c236874522ee15c45af88030faa441c1e184e92492138c080819d165e127c3ab830116c22074098806124fe295a1fac84313aa2c9c391871b16462d145aa83f50b4e13645928b6289b32cbc180810716b606d43a2847509b1169e5978301020e2d6c5aa8b570b4e2d8c050855d036a0e4407781210eca1da43ea87570f6204a48cb8b6908ce44347cd912a8b4f2d5c5978301020e2d6c5aa81b50e8a11b426cc0ef25190fd642189d516462d141388b3700821c6c9b18b630386169c4218b3716b609c418f81c3253e2d7c5aa8b45036a2c9c31c8b570d56018423383c50212441c3ec87690f921fd408f83f509761362355c843166e2d6c138831f03864a7c5af8b5516ae0f1459380a10e4a42048b18109168a06d41c887230c724da42e58fc10d56119c88346ab8ab61f643ef87f50efa13640948493092a1aaa9b4c843168a01041868b551bbe3dcc1f883b91ec14a7e38d872524924bbc2bf85d3253d4d8e18f8b5b13aa2d540da88a3113e2c9c38d86390e4a1d149b18b5f0d76172c8bb8b570c8216943338b69061a4bc28bbc46d078a45dc2b85363863e228c44f872d0e461cac38d872525de40c42ec93630c8219742d253638e4a0c7c840916324914d862e585faa2ef45dc883535d802a0f6a9adc1af06ca0e6a990c1cd04354c061008dd2a5e314949905073861e4c0259bcb371086275259bcb3710862d9a59bcb370e3641cc8308315166e41cc4218041168a4bc44a38b5b269e2da487984870cf64d562ca859b0c894d3e0da873f23ae14bc1b38d230f5e42763858811213941ce59b927520e54d1e0758365251d41ce421871b168a4bc452b873f128e070c839520382121a140da873f06da206488587b10fea20cc901507381d60d94839928f83564a3c1cd5337836a0d9441e839b02fe1ed43bb9084a5f303b40da836d0a662064947c7b10f6a1da43bb93548ef305543bc909ca4df041c343930a966f210c4ea8843166e2d9a92fc18d09cd2cde4218b3716c5462e0aa8151086210948954b37a4de497c93a928f10860104391871b113e228c8648b370a9219ac381834f255235b45ab4b3796b6148c831834f166e04e48c5528f9086) (ReplayFast.packedGroup 6 0x1a84385916c865f049c18a936e824f4dbc39d812713c24e043af91ca824f017c9b7873b00c201042898a5d069e0dec59b8f2304ca089c9ca80a3018a06a4197812694c3194c530432f8e761c94713847b00c244d42b8911114d6200c0bf87a514de0cbc14e939385de084c1794a6f81d629ba713cddb0c9e389a59bc0610e5a1cac23280bb017a2cdc0d3938f84ca44060459394966f1cec59b4a5d84d20102289c05f26de01049b48061271e2c8c43e8a5d1e460994134834f070a08bc19a85130cfd297639d8127a6b2178409380eb2725144e39d8a5d0a2612048804513a26a44440738a7702120394251851294bb376c140906309022e4c2968a5ca71f017c9b780610082119405d80bd271d29ae53580eb050a29ea9c7c73b0e5a1cac1328269069e0e1419d81a7166f04048cc92dd26b22cdc53d536f80be018431289e514ca4a4c3af936f270b496c60b87450ca54dbe02f89e50c4a018402086390e4a1d049b682f5202230545f88b87090215c440388030ed21e6408f818502020bc40ea90fb04dd4db63a091350ca612045f8531788ca4b844f09281140d4ba67aa92dd182211d488852e19eaa0184396872b08ca02f40d3810122224b746085299a27619142ea821c87f34a641fc52c784b20872954c1d101be19fa45cc90711ca0a0445c4c398b32167c3224c2d8e7e0e6a591c3a92405017e02f80c30c122c8c24392a89647017c061926108ca49ec929860900821cb439292a9044a087c05384511b5e0bd40e691b909d206a461c862b258e4d649c192e1185a30ec5918a12a5c31d047629381101e03ac3db928d26b604245f452c79bf60e9c1dc866b1ad942be4d590af14694af603e80e498730bd431685bd18713e8629580eb26ad3e7e7d086491f3d2f463128bd113c94a762108eae94d703ac535529393ca03ac5324bd1836e306c607862122592f2e8a1938f272929b65de8bd114da42bc5e552858cba0ab2533ca6726d9480e1d58aa520af029c22e4a7194e22f541ad8a7c9eab1cf439f8c109bd71cfc95e4da1a53a368415e8f54982b0c3c98b4bad808a2a7e0149056944f01140218f1e80bf017c061493b862a24ea143c287187a0db45f74a17942e289c1f983e71bd5289e6fb83e91fad285e6f98fd307d63fc24d3d2850c9e192c7fd475f837a06c40db89a0813302641408621175902663108c1480bf010402f8487142d017e93d804124a6017c99284650ebe1c8c3928489014e114422691b909d2289c284809890a34ba47844099844a09a417a834f01324ddc4d3929310a21894940936e90a31784428928118da2a7c9018c7e944f154c2a884c10a15285e96392a880bf1d7c0208a172276114489d80a723724d3491c872524f609941348385066a017c513821b05de0962513c215144d017e02f9385042a4b829a9c72d0e56408250bca170082494c9a981bf02e246e41bc80a3272a09929a9d27b0e36285c86c84650ebe1c949cb845109d24d4c61ccdfb0133026461c53978e36285c9c4409981324e0c97d852d25022fca9b6cc1906e629f204cd38325f602627aacf550c923d5a50bca17090e4db402053958c2608f29b6c72d0e461cac38d821f0bb24c1a97dd38314ce0dcc5f952639b5e122250bd2630e4a49ec2748dfb24a614343af87230912029c22691b90aa615449c193530a1602642628a6726d9026661c8a17013203ac9c6475f8ebe030a919d23325f637ca9c9ca6114f54ce66f98fbd07e23fc28e3cfff043d046e08d8eb68ebf0104391871b238e19043af870306f64ce42df938b20354ce69c893530ebe01048e380a708a2121c320864308ca1c6c391870306f60d3c8dc9369017e4e2c0d4933900fa03dc339866b00421692992c5b926991d7e8e380a723721d7c2268451090e46e4391872524a649ec27484cd07760ee42a6800b0b1a4c92949ce6f25263fea9c5c00921f91d7e3af939126a70bd4112475f8a1a471c2268451090e1194392938b0a9a4d4c9a6858d272640ec10a83250e461c94929927b0a160bcc071875ea6a701f49c98dfb270630e40d8856b100a1dcc9a9836514ee36845f75393a4f613a29c5d1c708a2121c05384650e4a49ec05f84e903524e2c6fd93918b6e4d329c7c019055d4e2e2869383187215ac402877326a60d94268936ca6a74e2c9a99380987330e45f6538d8e824d5a9c5cb8d17de30dc39e8eeea38f1c6c8e39389a1b21222952c5d307ad49ee0c6927aa38f4bb48e392a507714c5e18689e593ca28ca92cd259061a4e028e3caa522764c5c8b18489038614e486f8543017e028c910807d1bf64e0c933919d238e19240788c26a70f4a043115317814a4c5c9c2832504494e1600a8011000e077480a805ea62f174c98b5259a4b20c3c61d4a17987a2fbc50b8a1294ff2ffc1408ba094cb299453f49e594120a044f25383a65e29ca9c0c9fb050227729bfc9fb1fb2281a9bec9a106e6282a9bdc1af036a26ac140899e93c328b4502828113c14de677e8dcd07d63c229bbcfd51fee0fac6fa487990f2239c18a8870942f1ce49a340c7831a031a04cca150132285a9bac26504d20de411e49a9836a06bc0de89a8a6e728140d58a7a9873284461c8a8518561cfc9b8c10910794dbe53f916f18352c8e39e8b22a67337ec9b690e114224ce4542536d93f64ce45395369839e)))) (q (q (q (ReplayFast.packedGroup 6 0x264304824c8717018431292a30e8212041c5913506fe039c07781730a9229fa43cc11f037e017c04c92610ede43ac304872d10f22c8c8a083339b5e4a6208fc333062a017c3b78333182a404403080410c721c94532862525264a8c5c381ab0e8212042b88807100620143b487990ee6047c0c2810102fe14ac17887bd03aa0d3c4fbc26f1057089c130476f8132017c039807100c2010417a8213066606fc192876f10560dfc13089e7032a04345f1900a93cf073c0df872d0e4a0bcc8598139228636bc552482b8e76186c31c882b26b2178494f482b8e7606fc304861b0c721c940db8db911e60bcc14e882b069e0de44f38465217618b24f3c1b72222376c982817f17e62f4c40186bf209120ae0df872304c220ac85948f382023c8c23291109057073c85081390692450c28688cf019a23ca3b7c04105ea0ccc0df805f0132186c03087230c4a22e43a092a30f0212041c58101226a0dfc0738261242204e4859438b8e8206dc0df80610f02120408491350ae2039c077880f14fe1edc4f388e7183630248a0917f02d6303c1a7912c8667026402f80610c7227dc39d861b06664d645308a7b0bc211dc075865102461dbc41543338ebe36e41c58333270527de3128a6525264db21c5c47b2609049e396872b01b60e8a04cc041024e02645368b4114b9026602f804126d2049c04c89f710ee45045038a1313ca496c5168a6f07164d549768a1b166e4acc1b38a3494df281c43b93690e4606747919317069e0d4413390fb13f127de02f80990082049c92d81bf26d201cc030872d0e461cac38d89f714da2d04552914114de2ecc0d38bd18176435a5d9c71b037e04045d9834f25ba2fbc60c931120c22ff25d9c19d0e5a1cac805816b0a8a455a537cc1718762ebc6288c8108ce465c3da87dd225644341fe8c7b0a7614224fbc05f0082049c0df89f7071629ba59bc7230e360dfc38185490cf527de02f80990082496c9b480610e4604040ca819d1e4611944fb91991206304498b834f06a2099c87d8be093ef189440e8c168133010409381bf26d2017c03987230e3618e404c9011182a0bd443c9141176606747919015021a045459b8487089a2c8c04889e113ca4e04500822f0aae1cf42f089f717a2282c1bf870317c705ac2a480fa97a31a148ea882f239d2c8e791846500c20c5460a8b2297671cb46d78a6e964718943a081b70ae2201c3b48101023e039c16080ef245a29fc2a4853f17a10266020812701322c8c5a0c7230e36151c90d4b23813229b452ed35525da19da04cc09900be010409381bf14de02642448f2293cf0a048cb8bb28133049c053909b08ca02644f089e52702178452e89e714162efc99849e785024a041b389e68133010402f812707160404053909b08ca018431c8b232332297404c438b814e06fc396872b071502669ac85e101312976020837f14b9026639d809922292c8e0208127014e426c23281bf00be0184396872b0c4a1d048888101071736bc8ca938e824f2c8c92d8b23024e017c0208073071629b40e18a6f80e609941348a6f21650e2e5a08a6d154a01049b480610c7204040ca819d1e4611945f18a13140e26ac4f1851314360e2c9bd8c2d0aba02843da81890fba04bc895910713f20ff4969863717f708bc0484be3a5da4d540208677215e0d3c1bd92dd17aa2e1453e8bf9071a04bc0d580eb0aba49925a0ca6d25da4d54030804113ca29949498c51182e2ebc0d583650ca6048c39c87650ece32043ea8773215e0dec8c5812f17c51dee1b2838b14da3144050855d035630ec0e180610e4604040ca819d1e4604743bd935308ca1d943b4813123c61f543d88c7b168244ac40c8c6107fa32042a185089647049c53680411c4e049c53692ed00be478c5fd91cb164644ec9bf4b2380822c8c0938a6d26aa4bb4857837b03863f6413290b38e5a1cac9ca910121653f6602f81270202472c0208b2314da4d5497690af06f6478c5fd913b00c22cdc19281151fb24e0c5f48bd316f22f940d5812f01d6156c1c6926581421dea8e5c12714da4bb402f91e317f6472c9c085e12276499a8e5c12714da4d549768b23215e0d3c5fd937b185a1ec43b4804106f6070c02f806100821cb43958265272a44040519283034d29d69c18a7502f629e28b6c14125c543ee117926497f7049c53692ed26aa017c038916300c201044f28a6525262c8c857834f06f6389c4d6c1ab0e361c944d68b8717f62f5c1c8855d014204bc3bd8101021213a460450af8e461c6c38185430cf5389e17a8b3784ca184c94c4b2380be049c5368073008209a41c28a6f954a4da439282650c2608bc19a8a6b253129b60e180a7090e0312535c213064a405417949ad83560cbc3d887b50ed21ddc86c811d0a1a4b9a197c7430735049e020936900be0184392936f024e496c1978a6b135a27844d5852b257526b67aa89ad182249c45f749ad9eaa4dec61687b10ed2048c97e8a611bb6119459186730cd635b432989ac94d701041a782688a27281c1b289aa866703ac9758806865f496c5338257065e42bc4f0432f84ae018496e8101020e29b41328269070a0cd49c94127a6de010439d8127182a0cbc4f0938113421d7c2f084810ae2201c40188330f4a144c134834f06f627dc09790fb06661c2c35045138ebe2684505937d0a5a) (ReplayFast.packedGroup 6 0x9fc531836501d63a324adc29504fe2e7c9a78bb092af4d6c4a9c2811241247618a89fa9237038c2584909921225d418a891092130c34187891c91e723cc5de490794fa240e1418a5a91f730641418b8890530a0c41443d380960f4a05cc0b902f5120e4af848312c523ce1418b6a91731cfc39d897290f3219c140885890ef09fc5b744838502252205cc73d00ce120c8898185017121d646f8283115120fe23d895886672574140899882f70ccc0bd48298c422e22289c1af0a251eae075883d02fe0542354c8230f561a1408486a912e6249c39f883c8d530a0439d89231e4a1aa2411c94d12b224844a9874326e11dbe4b4876f12fd1f263bd86258f56254a26dc62509b51dee3e4828304fe301a312c77b052a18923e4cb7f052a2e9226dc4db13291eae4b6828113191dee608827f17511dbe140894e87f70fec3b78c1704fe2eba3b7c95b214d0fee1fd899680df20fc037456d8ada323c4888281121d1dae4b9935b124d18961418b828adb281c48d827f13c5144e1b28dea89b7255c140897087f7256c4ba438b9b9a0fa477e4333852a0a0c5bc42a59c4209ac71242879cae0fac737411b9be6046c7be417b971e09fc5f741278e461c94798412587c6324a08fce7b005e381a04ccf711f120f8c7b3405f80be01c403080410c72026430d8609023e05ec0df8287054a458c9aa8aa525da30e48a0812713ca278439e81251426278c50d8a0724b606f49599177069e0d9c512817102d628d46b784c50a8242aa092c9e513c24e04092900913fa1eac9248a00854b017c08f817b0132498430d80610c72029c536909b08ca1134152925b13ca278439e93810bc2194441188290f92202c1fd8569083a10dc73042a580be047c020817b13ca29b44f0873d0aae029c84d844d08ca0a1c0df80730e5a1c8c31c82a510ea278c43b8a0725020e448a081bd069e36bc2b88101022a40544038803144a02443fa868509b643ec38a849313f2142c3608a28854b05ec053909b08ca017c08f8a6d13c20a1c4f281bf0132186c3968639270217848048e7f10e221bc3429141140204546d7417b813205ec58d92ed0c121c6c31682578df643620bdc11f0132186c31c89e113ca1d7c0bd8a1324b6281c23a8513250105ee6dc9380824b04945068a10824b12042378a18823f0264304805f0082047c0e1812514da2a949768c392282049e316854706fe05c2092c11f0386026402f807300e21c6c392828704ae0bd4109812516364d5455292ed18720a9419981270afa3c8c06287010ad9049e1a7935500c218e423280bb024e040408a817a8667017c03880730132047c143804104ae0bd4109812516364d5455292ed18720a94304864500c218e43928261179646dc5358d3d02023c8c08a8a7108ca05ee96e8bef17f205ec60342a583860184020871b0e4a29949498baf182e1dec1798bcb0ca6098439c8127190202ec380857c84af182458d9298824b026408f8b1b25da1c6c304862d024a04de38090d8824f1cb4395872505e6069c09392ac824b0264304804100be047c143821316364bb43168c39154a19149aa82a50c3601cc03880610e4618e439282611796416c80f91b714d634f472c81011e460454232812526f606ac53a4125824a04dc96e8256826f04dc12b8124854b0a1c08f805f0132498430480730082299445c9293054a4a640e180a7090e4d4c19942a580e22c6c8b19355154a0e2c152456da37e477c1c2438b869e4bb430480610c5a0dec4d642a580e2458c03980610e4a09845e58a6b1a7a0a92199ce950c9e3a3a152c9ad06b60d945eb42578e761d943b587d5102619442f0932b16f104de39d937b050204943b588130ca217849c1835516e5047e02f809924c21824030811f04ae06fc92d8287071643ac1998f55026e04040ca819d1e4604544798c6d18221a1497081b51a464cf41a78c7f18ba15240b84137837e01cc038872d0e561c941779299014e36bc8ca8127026e0a941574333837e01843968c7d1212305c8a0874511e60cca1c5c28700be047c020825724b60264039806107163d542b68195033a3c8c16e88f31202240c60892e1202a0d3c1a88d3d17c115b6109860900e601c4396872513ce0bcc13081d106fe15b4976862c8adb06fc6d7862d0b1e45021c5c213037e01cc03880610e5a241c63e8909182e45043a288f313ce36bc130918f069e2e32143c05f013249840388325258d095e1c5805f023e0264930807100c201043928f5524b6095c3b7856d050e21e452e8a7125d2040408482ef0c4a0ea487188fa94bb4984875860900e601c4030872d0e561c941bd88f305de4a6413080a722860cfc0d383a9017a480a43cc071258d15b65308c10850f0c94109862b1eaa182403880610e4a0a1c53892e911e6042417986250752165c2b688fa8edf4e0c3298bee8c4b40940308f5511e629c439292e9021218948b184eb180e4acc623462583a218ac32e8d6c850f01cc03880610e5a1c941bd826111e6073c1799143067e0ea455292792405095e02f811f24b60e2c7aa806114ce095c1438a6108ea376a143c28727050e2e08f805f154631f40309384823f017c04c92610c360104391876f21d6047c43c838b0c4a0dfc52e8b2726b1297639d8041037e0264304805f00c21cac479929904c2029c8ca90b28c4b)) (q (ReplayFast.packedGroup 6 0x4a3441185ab09e20614082832d08020b52250c71b0ada22e49b2848306fe215c11f81eb0e4604e48c98349039e0a74151847b04da05cc38180e7131a44d403092c484db06dc982880710661fac3ce850d0a9227e407784bf0d4e44d494682cb07e2041482a40cd80be1c6c02080af12120fec45c856d0666033426d826d069e0de4250897312ce465c35f87af10221b6c830852f131112861fd8333117218e43a986bf09421b64324864b106d12864238833109909b638d805f015e0fec2b68909019a136c19988b91e3a09b44b98993232e0d9c35e87af10221b6c8308519131109b6057805f07f6242406684db1e3a0ccc136875306ba0ccc05c86210a3a29ac94a426d815e017c1fd8909019a136c0e090a10a8a19e205cc0b912dd0336479856c81730a044aa40af80be15b40668779015e01f448380eb0ee902be066804104da017c42b86a90ada1de448380eb10ea02e41fd83150f56150c3b387090ed612945ea84a1015e04243e444a58a860dec2528c0d012a147c724476b8a860d3c3ec90a9181a19cc335851f1ada02545fc840b23991d9e02f856d01d621d41fd831510ae010451a876b069e0dec3e4876717a91eae48380eb10ea0c5442b84db1eaa1eac60687d908fa4aaa3ecc34f094a29c23d5c1b30a2a04c46c78807100a1da43b981230166054a3bcc0b900be15b41fd80cd062a1cfc13f8a630ca602cc3d5476b8a86128205cc05f0ada0fec066826d0d520a5439d8283120e03ac05c876b00fa1dd604a8e068ed7017c2b680eb10ea0fec18a8857008228d42a1834f06f612845b887c90ecf156c97b40b981d60fec39d831509b6121489a80b301711aa602f856d019a06cc1fd826d062a1d9c50d8a670e661dac48380eb0ef2200460686a90ef51dae3998315036609fc53180eb26e24b2c3bc877b173e04ac5d347678ada0fec18a81b3052a1cec14188fb120e0dcc07588010ef21dec5c086a9825619e2312c53321c9033602f856d07f609b445c8a25019a2424354876b12e6249c3da87770c4a20fc4c4462580be0fec2b688b9121225cc9b8862501d6219c020876712ce42dc28687750942136a3bac97306ca49b23b3c0eb10ce25cc42b837b094a29844c984db0a2a41ca354c05f008209b406689090ada28941fd823f03d61e8c07587d90ece1d4c09787e90d5225ac41187750a624212411c7690f3a20cc0908123108649f2354c05f04da15b406689090f4603ac3ec87e9104621641fd8543094229ac354482389b614ac9c647e980be09b4066804103d61f643b387530f4615b4075890907f622e411f895705021fa43d887b510aa1e744198777216e143441184a112a249f441e865310874d2435344a1822a017c42b80410e361c9492484a10aee174c228898d260d1d9e3d1856d01d6242451283fb00820dec43b88590ece29849b3476780820dec3d183fb1172136c421876712d521de020837b01d60fec45c828110aa1fa45308951107f14c499b47e98502136c41f92808fb31e8c2b680eb121228941fd88b900820d3c1b288590fb229844b592970c4a1fa4418884d94d61a9a3f4c96b0a621fa425e8493204d1f663d1836506b625941a780eb07f622e402084db0ece25ac89985271366201c3f58833097e1a9c1f8876e8ecf21643d18a251172215c2528a7512de14546c78803100a1fe43b9815312de145445c863912da1dbc6dc85e1244a109c385880c894b1c8c9b1853d24020514315884d094a35b480f40cd80be15b451283fb117209b41998909019a25cc4938a67259603ac4c487791002264c0958624819b289445c87a301d60dcc0668a7b156205540bf8121261642743b347a392a6248a3a9c94b12c90b6631091d084db09b41a7805f00820fec2b684830f460b641bd81b3020e0c2443b890701d604843b2879f0ea60a7c91e42d98f46017c2b683fb090609b41a781b305b221dc47d47a380be15b424183fb04da0d3c02087d906f62894083830910ee248c3d189648fb3120c45c87d9066503363108281019a14d449047d98d0e0c24691913f124509b602f83fb0ada120c192826d0ada0c243ec933b120d1f660d9830912ba1cfc3ec42d98e661a1c1848d23227e241a136c05f0906041c1fd8309071e1c8c45c8a2515461dac4b9892712b21ec43d683650f420b646948753250e09b43ab829d02520d22551c05f07f6120c512830911721aac3d88957124603ac93748778d0e0c246f585df10ed27e64fc896a90ef041c18492dd05b2018493f448390ee120a53fc3730ef1056e075815a94f714d44914a7592de04c44914a6fa65a4ae2535c5e10edd20de3538837102618843284a65a58a26323d5c3150e7e1eaa51ac1b30e461c6c2a187030cd620044c68a350ef5298645c88570e461c6c2a187030cd62976400898d0c4a28d62e9924894530e7c506ca0d17f928960da81ab1245286e47d827f1761283613f8b9e93fb25ac4c489f9850225424f3c6090c5927965c4835d16e127867468f33057a3b6a4d6c22704dd0cce1998976932f0d745ea4995852a09fc870835116ed2636304897f8c5616924bad0e106a2252c4b348f3836e1cf4479897312ee4a3c3108529235a2014385897190221b5a479d25506651eae14a827f0f56298a43bc8f3052a21da4b6c47b12e5258e3a28eee92bf0c542b6495d852a) (ReplayFast.packedGroup 6 0xa0c49649af8e9615ea4d4c1ed03fe3c5a4cbcedf0db1265610d893f8ba217da146d2330b9e17da144c93f051a0a541448b5a927f25ac4c4828b127d0a3659e828d17f926362cc935c92eb00f41dd496d86ce1ce490c919692cf18542054965822a49248138921259d00d601a8da492bb1d2c2bf495b8b9e17ea107c0450c9216a410785c307d632ca4abca3914920a0451e49558b7a18b2480c3a91201254e3a0873718311cae13e8b7a8d531cac354439f9ede0e7c7b583e11ee52546563828115cd1fa630987e88b5f16cc2d745eb8e9217aa4a6c1b31449252e39d8f548b6318fc883425d8b620972493c6c721dd248e34d92ee9243176c960491b86fa4632223c55d088d24262289162920f10cc20c8e369203174c2d248899cd62224215843308323932479c8f311f723ec21584331c6923ee71c84391ec923ce7c18f6d085a3902470cfc31cda10847f148dd838615f245cc1b71f29228e005801300f122562e585b90bf52246308840a9113222420d842d1f71222672a84151cc521de7de8875886e399a00ac00d002a01e2433ce671fba10847de481d8b6a18c23c0c781103a2b92341c68310ce2e3c13c8bee90cf09f41488b7890b711dc23a8467189d21662de91e290ab174c2298eec8eeb01443ba484d832a141a421c41d1cb520fe28f852b18ad12e696d847b097120f613c8291173d20de13c8b969053070c243907490473e240fc8f148e571cac13c829117511aa63548ae2902f27044da8281136120265658ab505022b3a3f5c741101215ba355c6ab15c91fa62ea86448fb32aa455789af1f6a2aca3d5c433083239723d4cf7d1bc20fcc7c447a38ba64a823cec1b726051dee7238eeb04963ca23b5d0bf23b5084698a931d254d081e55f8add05022bea0fec211040e373c6e481fd1b95081e3b5820703de37523b5c76b1bc5084696b821103f6081476645af8b5e16ac78747798b5a16c42d98fca8eeb17540f2476b83e637423b3c5cb0ebf16d42fd475384fa276a395cc1104fa2e0a355cad706aa2922354cb0905022b0a353c6a70d52238c13e88aa8d530a4413c88b68d4f2254444828111211a0e55d8ad905022bca332caf308d62baa0f8cde11dc607c478a464b88ea11dc480460188d230822f5c5430af913c61eb916306ee13c427b90d489e3458c1bb8013096112f6332891a894b11dc2338b56871b26a41c644a19662272a166c2cd08f611dc5f6449388d62d2a242cb311392275a201ce4108363dea200c46b22190e7e7b783ed07ce3d821c6c75f26e50dde39285d3256a4a92183cdb3186d0b2630082c9063627c216ac2ed022d0b365f7847518210b2e0588550859318045e6429d8df615ea142c4211ee909be39e88a284db3a4477182bd1e6d08de308844d0815076e921817f0661062650d829511f506163d1892681c342540708307087610dc7dc41338a7642e2066c7b7232d02e66059196815f29dc748406b99ea4ae2031c1cf04c1017e02581da80834854132400580be010405783fb0ada02e4002818506fe06cc42b81eb0e7a11f4982880710061fac41987f9062a0a14241806b019a265409988e111ba2ff40778a830a461a9c8e0928d226a1c2c34184bf097a05fc081810500c616ac24985eb0ac2205c606874f080613c2099c3150e7a0e7c077826e819b0dfc39e81b308fa4c144038833062a01ac36a8147047e1c8c195813923260d240e7829d0546033450683150e7a03bc89a806114ca09a2066c31503664c1440388330f3a1cf414a839f01de1a9c16482cb226a0ddc3d4904c80d71c942a481732016132c8cf84e70ef5001605c805f008202bc2b6885707f608fc066823700d61c6c00290b8813f04245a3919e800b286c16a8733062a06cc28685450a762f7c4ad86db17aa23845c288dd17fa3034423884b071a027c077855902661da43ce88330f9a062409182cd0d4e13c4081810500c64134201800480d70fec14a828313ca1c6c85c829511f61cec2a2839f105201ac0bd42378382010439687230e5604e41bc9193045e0d240b581cf01ae455413489e70b6a09b2066c05f015e15b405c83fb09b6033450d925b046e4c6416ac367132d08de02f8041015e15b405c84db07f6033492d873d06f208dc0b980e704df47040bd426da38e089211bc05f008202bc2b680b909b60fec0668a1b24b60de439e81b30a1a434440388051066204495c870b0dae089e30d8268819b1cf40d98723052a0a0c24288fb260a201c402883310220c5495c934b233e1a9c385839f0ef6192436b917f046d02e6057805f019a02e40c2d0df09b502e602080af019a0dfc02f89090ada06dc05c8973030a259c4ba835120c61434218842902e6433c72141858082219c4ac81b706fe1c6c1fd88b910ae08fc39186390272464c1a48227053a09b4151818502e61c0c0738a5c830b06dc286854921a22624403880301de1da43ce87eb10661e6435381230596048425f85ad030a0fc41e5826e84db06dc45c848320ba1aac2b088071326144486840b980be010405783fb1212033425087530ada22e49b28483036e0dfc11f81eb0c721c9423d930512ea200c4a6885b0f3202e40b9900b01ce48c4179928d03aa06144fb40b9836e11ec98288030ff21e6440388330fd614342a4854104da27e405c80ef097e2a0c09986c10d4e))) (q (q (ReplayFast.packedGroup 6 0x11642ab85a511da241459185df10e61efc46c44a7971e11668828459094e14dc60544a788b2055c2ad8c5508ee308a22cc459015a44142ac84a70a6e264a253c45902ae28a222cd1050ab2119422c84c3099a14dc81390d712c2245c4b7897b06022c8c61c91651a6d11660ab85590aaa11942bf90d7031a063c0c88987094e16fc2db8b2312f105e62ac855b18060c6c510415788ca11642bb815708b205e42ac855b0a723022312cc1b1b51116622c815782ae1a7c25a8678896f18846d444598ab6155c0bc855918ca11940ab869f096a12dc22c854115321bec078807d0b83337c2198cac88b315642ab855b18ca1b1c47b88f9096a155438184590b76101c2e08a990a62352c31291c306b62f72312c4b52669170636387030b7604ec2b0865b0b8216946b6816f031e06444eb8460896f1bfc37e8b4116ae36b222cd0970cb6140a0adc1450da60d220abc15702f2156c2ab8a2302f2055c63785590aae156c632815b153203bc25b8c710ac217046418458896f156c0ab855702f212dc1b38c04896f1b542ad81570aae05e463780ef02b62a642ac8c65096a12dc33e86590cb6189492089e718da188466f81691a9912de2ad85570b7e16ec2db8c6d164e35ac66f8d4d0b8205a46cc84b71b5918962aa86590cb628e49208c8302d232120adc55b0aae056c60244598ab6155c47b88f90ab231942aa86c7150629ec3978bc90d5e0bec666415b81da051c2ad855711ee23e42ac8c65096a1c3c2aa818302fa1c2422c8c710d8e2a0c03e830d19063334357872e82af05e42ac817d0e12156c232857721e2435c28681571442300c54b898b012a0c340ad41578a1a05e438781830e12156c29c898f0c4a2694500891506da456c0ab462582f21c3c0c1817d0e12156c22c896d14f111661b986248397173c8f8417988b215642ab8179185e11640e581790ab2155c5ea41798396063c0bc4b1b98f62ddc6b344598396063c232857f0396068c2aa84591472029c2ab8465083231f422d83ab10ca2c6c5324c73875611946398a6498ff36742188cc098fb1c8426f8c108833029c0d1819d0aaa11943978c7d07520f5422a855710ca10645d44c7d89d613fc22d445983960674392845909d131ee1f683f3192d31ce42f8c518b7e2f5e5eb8c5097bf15545eb8bdf0e5e13e4628cd61085636b25efcc8708563222312c53322b618925ebc429085e35aa5d3c5bf078200342d24b6f8c860f5423048ad974e0fb41f38d508397072c5eb48618b7e0ee242fc3ab0b762dba0e5c4b50aaa155c23288610eb611841d5840707aa2c6c1dc8bdf1b52313c2d28ad1039a217c6858cfd039609ac45941cb8aee13cc60381ca90bf155c23283b111da435c45688cd04fe217a627ca390cb6313a5efcb1b08562f7a627c657033e139a5efc4b517bd2c6e2df8d5d0b762c6a593c6471b4521862ab846510c621842df85bb0b6e106427984530aee30ec61b8c1b164e35aa60dc42b0c8e359a430c46510c6196c3928c9d0c82190c43085a4883316ec2df841890c71c9460784e708a63082430c725096a119400683c1183615dc2bf8539031a279c27484531111129e4318861175e313c3928d6d094e139a627cba90e5e1d6c34984070b492ebe2ca859907aa299220ccbaf083235524c7c55b131e11fc6394c4b827e008a259c0090965311e4be847f186d29966b6845b08c2101c0ce8a650b4930ee6ae83e11ae530e66ae83ef194130860ca819d1ac6142a60dc5570c95305658d8d5c9823065c22a850a981f1394271819d0e4a1182606d34d1b45302e2ad85591813319c23b8c28980f2574347925e97f31564536899297db45141cd4a1b8e92286a5f1c981052a312a5ebcbd708ca156486b899393262f8c618499388f211dc4c94be388fe25ea5f0d1e301852f7e1dc8d5c97af155c2ac8b8897ab029c23c8990979b06742754bcb8d8e142a5d9c45b08ba1c8c8ac45038a061414391915e97630514881486591da11e44324419883235aa5d7c42d082a32ea093c12708b52ea636586cf0b491efe18d871302fa061c38487be974f35e41f08d66974b029c2304b8f8ab62e362ab8c2b08ee31b25c4cc2f170f11dc63a4b81a69a17dc2e7846096ff02342084b7b8e4a114c2754b7787de32a25b9c0a72135152e004854a8c97192c4764b718e9615da5b7c60d0b492d5e2188cc8969735742168cc0810b15742ac80850c0e10125a3c5930c612d062178d9c967b014c03c4b3788663302598c53b24752c9e2148dac964735741f68da2963710ac6d443cd8aba156c1e640cf8ab2156c06783a495af036401143d180060f42559c5b31a4d2ac62258a66955f3b148a384dc95531d042b74aa5837a3f42551c5bb191a421a541c6670cda35b253dc3950d221cba53ac08f2349299e02e8a6694e336c40f44a6b9ca2395c1f18e6e94cf176c1ed4a658d2e13a2530c661055529762de901a9473196432b872e946b1b241a64a259a7234d40d3468b8d1a1a2c2d2497f8c5225fa50dc5430aed28360df92110e0205b2270c4e100b60f724fec68f09d1194e186865293f316242c692b5234e12c400983da936726cc562893704fe2b924fbca2913f927c6306841293cb0f5c95289d78bae1cba4e4d2470bed26564ca85fc8edf174410d417b82f61dba4d9c9b3052a0a0449449b39572) (ReplayFast.packedGroup 6 0xbc0f68d53080a072402587950f26353c3c787830b9e074c2c08ce303ae195435b82d11a5900066a184470c96342406881d5190e0e246b281f9000208ac11f8cb719da0874658802f20720bd420287830f121e1c0258049008e1e4c3b0879b1a9e07241148d53016a0a5c14c809b0c9a06bc0978d12816b02b405a8ccb1aad08ae68e8d42800332dc0688d6503f2350c223864b1a1208ac6a9824503921e543c9878f0f0633b400087b8888f097c88d422b996203446b281f90726068c1c4819107fa485c684864b048a2adc55c8ced005e1ee429f87830f12012c02480470f261d846a7822b0c0a26cc05680c50136119422581af025e111c55e4399a42e33b4657802f196203440d181910c9607b4202804b1a9e49ac1cc844b1a5a355c0628219016a24a2202cd0901a2192c0f681d88733485c325839524d6112c6ab8399080a32dc05a89490602243a202c0d1072a2dac16886548733117c1cc867524d50fde0d1819101890e661cc895b0b6a1c221ccc70f034649ac396875b196e32c42328d53015a110c1e18c8701a20e241ca85df00c207ac10c8ced1a5a00bc12986570732191c6b483f70d4a1f1c6848607039214fc3cb804700921d843ac8757013604c4202470f8c961a94384c6571ad11a962da911b12b6097c10c8d43072e34b222fc5cf24d60f0c1d4872d0346177c03086750eb6117c6a9846519c632dc352864b039e183c42246a596f22e0c5c289db084a0fdc0db87cb0b0919d60d181910896031232bcd53084e32da325c0d104d63422323cb6d06022772312c3af106a10b42148e728bdb1f0c01c80fa837306d40dc8918821718fc085420f85f6120a059c0b3041d1706135853e8b0b11ec55445838e720c3c40c87b10fde1eba2bcc73722a515562de91ee8a7f02040ecc53f0b0616040ec822a8a7f074c17e87830b0a1e4c11544558b5a082482691270bd90bf667481d283b70bf414f86870d7e076c41792b883b71e7c3d281da830f04ec0e0853b02dd060e34784e282fb19c45db4127837e05c2060c0c108ca2d2c093817d02af15542df85790aee062c3a581570cb6131c33a417d96960304093853710c1049e2e081270df614fa093cb4b0b821334232870902fa060c2ac855d0e1e049c0608bf5189a11544ae818688ab070454481c3130214341b6809508a917062ae81270ab211940608bf50af2070c5f145558e9214e42bb41578a0e1c5c2bb41438286312a060c5570aba049c60f855510c2155c093855d183e055c2ad8c450ab23124232849f099a260c8f180c7018245ac058457f8b3619f22aac12718722c8c9358c3a8a7f2cdc6d444b78dfa093222ad15d0db5055e2db85bf0b12049c2ae8557183e22b47768b1a824f049c22a85b70b7616fc29f85570c4a30da093c1270e32155464e84650a7e12dc0ab871b0aae2ebc32585a5080e1d6c05390c5188d15562ad8b8d0a7f12dc09387490e2e119429f853722c215e4203818b049a141c2638bd68a7f049c1abc74906ad061e64881868a07085c2fe44b78ab2155c5fc8c2f17f215642ab8b8688af16dc2fb4419838615e20bcc17906360c0c4f7417994060c245dc4157824e10643a4874b02ae115c0bc44a78db6445c61641798ab615646338c69180631ac3898709144205e425385df0d46033441d44a78c9e368a22cc5e11b45115e09384190e921d2c0ab865b0b1a165438c846509ce409c2fb818d0af2143422b845910c22c8a22cc7130e1e15643848c33186230d45e18a0f06121a946d188310c8e25c222bc59b08ca13341929011049a23ec6a044198aae055c2ac81270cb6156c6328c2f08f2264438c84651e46139a0abcc7f024e166c0ab84cd0de2093460a4157824e1bc40ab84190ab6155c6368c710b1a166c31684b68833049c37883578e9619e20abc1270de2196c2c6871b0e2e1c64232815718221d6c8f7818790c230520abcbcd08c1049e232815708b2129c20c81270cb6195c0c383571842139a1abc58d0ab215542ab8c57185e13343348c4f1646177c6064187824e196c253855508ca313c2298c0e824f049c2dd845508ae106422c81570aae3094268853f0b822a140758a10824f11942538457024e106422c81570aaa061c38485570a06073c0e888f5093e133429e853f0256218c460886511da029c61c875b00c213ec27c834d10e623641ab83012215049e1d683ab0752049a281cd6d175e29945d485a5080e1d6c0d18c7d0e5d115e20c84a708b2055c2ac85550aae119447f8c5711fa130c2668c0f07aa30bc59184551ada169422b87210e521a3c4e4445789ce06740cf875b0c2a1cba20cc4590ab2155c20c8b8888ab16fc22b4419894e11640ab855708ca11542818bb3075a196c24f84df07aa23d4612857f08321d6a2bfc64112022e9c22bc5b716451156253845902ae15542ab857f032e068c22b84551472106439086970a0e127c47a8c728aff101c25384590aae11945b7857f0e421c8c32c864b0756169442f85bf17bd15fe2aa84a70f7e11945b78407075623dc2bf8c510b4915fe22c81570aae00342c8857e91ef155425387bf08ca2dbc22c81570aae16ec42f800d0aff23d480d857e8f7f196c283819503322dec51c457f894e155424f8507032a06645bd8a390e5e1a3c26a80e70afe16ec5eb457f894e11945b784070756)) (q (ReplayFast.packedGroup 6 0x2484194882292a305045fd493988e22baa449c951161d1cc6288852b0a462a3a1efc5fd0533224c14c4341887210846c2429985320bd44d488f907be014c48484651242488c030868304e21cc403c88a3007224e413282611a321cbc43b86eb0c5a16242c6904723e2121c1a086a89273014c03c80391a32263a398c8f907be02ec05e84651242488c03088170e961aa438f873104e20bd488881010212041c0d3893910122594431833f066e098214cc9a911f20f7c232892100c20f0c34188170532481c4918809020e1aec398874b0d5206dc3c089610ae10a664d4881704e21a0c451805300f20f7c232892100c2121c35482991246202408382fb0f010a6647c80bb017a488c02983dd0b12164c4bc862d04d24e2c132839306760cd414c498fa56e073c47c83df017602f4029890908ca488c030872f0c2e0cf411c823d04d20d0c4c78683102e069c08087810d52121c823862c91f3175c34791f0867b185c19e823c904723e496f8822935324844e749a5886e10846c0496190060c043ea895d957216c456d4341902e09c417a8781020e202453d832110c60abc1a0833904c10f7e1ef88938b6e256a1efc05307be01e401d8039037e1a0c44689210d5211d478189570a5625847338eb710ce3fbc0a4860d1f3a1c0412643dfa446014c06280a707be0f6c8b185890b26068c48091e3111218b43a386e30e5d22360e1895c910f224c4438281111926663c98b1093270c3417d8aca93232b24588828115d121de304860b0e5d21d643a8877086239424c7c6c9075244a439785d712fd262e2c48c98876f16cc1db49878d36432a4c1c999051e30624b5c29112d515e6292857893034bf407889aa92f71a444bcc7470d75094e77582531c8d25861cc8ff28493162c124491984fe298a020c04104e123de48c82fb12c11de681391f68947128c08788ac8b5f02a447b45a98ef216bc77d85a91df11f06333866d0b490ede01b87c1076d25de0e180c492c30bdc503495993122bec1478bfc85270a4c14a8adc929337f47cf493995fe2b041408ade92531a3c34d8326923327cc1868bbc87bf175c34783de922f322c8939038841f083c2b649158d220bca41ec83d16fa09f45fe490f89a24a42482c25f23212096412890504f609e44b9490592b20a3c5c24901814e028c20748ffa07e3c5247ecf81085a38fa47dce11085a3b8247cc203135108ae11588f890eb10a443a422b882a08aa47ccfdd085a397247bc4090eb523d637d91ee91db1bec126420d841a07fc78448c18e961a3c35d48ad8d1e139a2fcd03b0bf23e22439c48122463b12432c74b16490da62f0836890c71a6c90247bf89861efa059c025016520ee30a84f9082120c6044844f081920be29d807c905716542c685f6903313e44b347cb88721f2c7a247ef9ab6112c80d80070012482c1ed47d188960f6a3e5c43b1ea61f1e26688608f7f196c27984b08f730c2492e457f8b1615fa3cfcff104323df23cac20925e91e4e3c98939052a2ba23c9c291052625da223d0890ced093e1278cbe84bb1334999424f888e369c67880d1072607b412e87830f26093c6869215084e35ea223ccf10f2a00042de879f1a8e03441c9819103321bf41c1838503da32fc01784470086327c3e883bf099a05b23cfc79f19ae0aec9048d1e8f3f33c41c9839522e233ea223c23f01a2111c2e08d0c8f2b32fc3ca8da70f3e1bf467892091a3e0e4c15e838519ae05a421b8d9a8f571834126479f99e2482468f82b91a8d1e6e2da862c8f2f13cc4424795887232fa127c26b049d1e3e14f8f328f0f00d451c45638ac644ba3bec52920f11d662c6862c8e2716ec318470f80722b5a1c7c38f020e1df2384c709145a11ac50c470988d228aa352c32905e10cc6385833085b31cd416c45ab808616ac1f88caa86bb16242ca867c83b70d740ed4275846a021c13a46758d221aea32bc431085e395232ac7250eea0bc2326c60d0821192e2f985f50b49191e6b881a6850b0a1471a8e39082a38da142c2851eca106c7b14285885a0a12312c5990b2217da250c42b0c49121624284a08c0f103444446058b6616b47b5445f885a10e478244058b9e338a123c5b5048e18b21d1cf671f0a12ec74843999fc210cc2158e5087130c6496c42d594660c5c60b429985aa069a14bc2970f563f742138e66852f3fcc738841b1fcd091e2c9858b0bf1075e879923b03ae07042a2895d1921090e2cf85910c5908ae2108e668453394420d8fb283ef16742c7862c83af48ec2a28b3103ee29d40eb41f784ca070459881f714da452c20641f98b26162c2fb41f7a47643cc319854503af454444441c9872a04341d180ff8d220bba024c73f021203fc8d84031a27a05aa000c0490062000413240b5889649aa024ccb7072648546a98001084e35a2023cb2f06022752018c0011ad20e4c018909f0cad00c60008d691a12192c1238395162a0e4c58b9209053e345a000c393000200c488d8d090c96090c58c8351162d00c667680010726011c684860f047a00640188393072a0aa2023c34f105500c615c8d16800303446a184471a12192c0008c95008607dc115823f196e00c429f8cec8003350c223864b1a1203441ca8001008e33b40f68241154e2c6458a82191a5a0c044e34047888e192c68480d1047e32dc67683991962) (q (ReplayFast.packedGroup 6 0x219a12ad19d04aa0cb2169c8e105a63ecc2128e50872f3d9c15a8f4484ab107c12a43919fca108473741f7805e14fa015c3a9074e0cac01583ab1f6603f41c883a9074e0cac6fd9239075600ac7d981f7073a3e4c1cb86b71ecd0e763808e51084a3f0a196c32d1f650e463b6832d884e3942195c8af11e20a0407e402b805603f2169c41d086e3972015c02b115e0a04478425588723972116c39701f900ae19683a9074e163c2ce91d300560cac169822d07ca374c02f878d0f062acc11f82550c621db2116c32b05a60e9c1d491d30b6600ac1d58fcd073a0e44116439d87520e9c91c8dfa87230e9c1d486b71bf50cae1d383a91bf6163c2cb832b042a17ea195c3a70752474c2d9802b07560e441f282011f9a08b67b882c3056a0afc7588f4b1f2e48c419a832b045a3cb21c8c3a70752474c2d9802b075637b46f081ff05860ad415f8dc31bb2379491883350656375c116c241045a074a196c3a90b420b3c01082ad074e37ec2c7859707220cb435b85f687230b3c802432d87520cb41f28f4b1ee20b4478f432d9bb237841688dd285b31bfc26a402b805600dc6e642d39c1e07b498042998b66074a02fc5c900bd03f619688db053222040d882d308ca233c4558021074e003c295856b10061f541c888d7221a23441ce82d911a6153407e83b11c890e761d48857014e0eac23180050d4d0b6616c866f11d50e4619688db053222040d882d308ca14ac2b588050ee60b6447583ab075a2ec44f7853d1406231214cc8ab11c611c4455839110ae238c31e832d11b61d041d582d911d6249c46b82d30a2211942b488030aae0a6446286c10e2a1a1c473866f05b223ac1bf8857078e234405383a90756118c14c88c5124e235c19688db05a6144423288e30e8215a440187f90e4a008400783ad11a6209c46a84eb032a03ec9084299837e008400e859d001e44dc1ce82390a9203ec14c43c785a60cb42218488873b0df409c812685a7233c19688db10ae0b6447583a707520eac82b88d108da0b4c440892711ae0ffc8da8faf0a920ec446942d3865a236c46783a910ae0eac82b88d108da22ac050863f0aae0b6447583910b42008400b83a70b2e0eb40d8852b0ad6200c3ea8449221a0f1446b88d5176227bc29e84451ade0ac4469812903d222fc1d887571e320b4c7a1432d919e0b6447583c711ae215c0e183a907560f2416c88eb078e235c42b88ab07520eac232848711c6234431e80a107fe44343eb87d50fa6207c21f832d1102147c1ce880d0c361c1421e865107620f8c46985431f9d0cb616c88eb078e235c455858f003a16742a385ff13e608f4462863121b60dfc196443f85b223ac1e388d70e92110421f851720c2234a220c2d911d60f1c46b88810a3e233c21fc2d911d60f1c46b885703860ea41d5843f0793415c2f588d111a60ffc1e4443f85b223ac1e388d710ae22ac232848711a244341ff87d70fa6110421f861b076227cc2a188d2865b23142d08021074e0eac21284371e563e4419682af1e8111161d583ad17950b6616c862111c50b6647182d911b612642868857088a1cdc24b8871036e2aa44b8880489331b540fb89f288e309dc44e444587520eac232847120ae234216cc2d9110211142a286d50b42163c33e44458daa111447181f70c420b64440896111ae14741d58fe907fe23442438856888b0b64440896111ae14740e086d507520eac2be871b11c607dc22d86211fb623447fa84451fd1125e1d583ad0d7e263a16cc6d503ee238c16c88db03621cdc29a81470daa22ac1d383a907560eb431e862108f616143f588051022233c4e388c5176215447ed83e31f910b6645583a907560eb416c8361118a2ec424c88d111c60a0c24b885c8933235c29a88ab07fe419c3fe87db221a11ac47142d991c622ac1d483ab0506217416c88d1092f121c82b42d99156188431e87350a6a0e9c1d583ad21d211ac46b8bb1118a0b6442588490fba204c2d88651119e0f8c7e343c9874e0eac46783b11f650f1e29c89ee873b214c1ce83a707520eac1d689f30a8614e446988d707620ffc7d48fb91f6239341e483c70c3a187c24b8499012e024c3bf4a03a6d6234a500c1b70b0927ce1d383ab01c127be1d583ad23f12036876913910191a1e1d483ad0d0e1a1445f8d6f11a9258629d8960938f0d848e8498f918a1af45d888d692c304ec8b44809a43a409406f80f88f0325d40b6431d9c2a3bfa18cc31d0632282a1fcc6f50dd21cba165c2cb0aa50a16142807a87bf112c8ed436995b209fc55d429986f24302142c96100a601e401d92b70532248403083df138e0da4903832912460bfc142881711263ed4404428588ca476c142436992c20a641ef892100c20f0c3418817112606dc39e89ef08ca0fe47da898f06d220241cb89650f02040435249ef92c20a641ef88930e7a205c0db868300c20f0c5b9895708ea0fe44c7836506d1271e4b0829904e20f7c03083c304d20d3c3418817112611d44c7c73d036e0fe46ed836892cb175c34d91f092c30a644908061078625841ef898f240e0ca449182ff102e224c4048683138e2b6c4b28ae4938f041c34381b50e7e4bca4c7ca6d0d5125962f0846f224216c24b0c299124201841ef8ac3158e26c455c8a6d0e7e0c6c0da92070652248c55a8687020e4bca1efc3df0532) (ReplayFast.packedGroup 6 0xd45188880806b01fc01a8da503e61c742af8d9f0c4e364c25d8853076d01fe03f855f1b3e1bfc0c981a110ba348238ec71d00ff21fc679807f058a352243fccf30abe367c43f84d11a920b1466d487f8b6e064c35b81a12312348215cc6b70651068643f82b919e5064e0d0819290ff21fc44c489f8ada03bc4fb48999a921c7638e8cda8e4f001c8b3471d8abe487c6cf41a1914a33cc15f82f50e4e068444c82ef0abe367c38e86ff1a911c7632e855f1b3e1c742688cda9133227c44c48a5858633ca38ec71d0e4e19e441f86ba913f0bd42af8d9f0f22487c66a8ce5056633aa44ec89d06220c2c4fd489d936e0c3456c489999e60b0c66d4897807203da443c5d10bf522069118d7490a742f466141a5836a214a0cdc6b70cf1064e0d281a10326066c51243ab82120eaa43fc2bd19e515962cd858d0c61157e2af887f1afd157e2af8565082e10942448cbc90ff483c6d5843b198521ee1c9855f0e921b243e040b9862a02e243cc5110b0921c629c88dc90db0024836486b836e03ac296918323011a4e490924889cb1a4c08784e490bb16dc35b8d1486bf0c5417d830d06bd215e43782f710d9214e08488a08a4304c42904845839a087c35b821a89b316ec26c483f8b6e19f202dc05b21a5209e2948584903f051488e480d8f5a05b23fec08f0c3208e2055c0ab00451fee23d89628fe7127c058853d16391d463fd9288816f080c2d68029008a02dc3a88ca48d27138c924869305591f6e39a862122f917c626290a4899314dc2bd818d0161036601e80d9099203ea2f7c5d1042e17ea2c0c5f10b0217ba3e0c5d313ad01ae187806b23ad003e00787c08faf003c4bf470f801e1c3a325c00f0c9505f6007817c8fa7003c5d44143801e050a018c00f00611eb6007913c8d17003c34547a7801e44223d2c00f15051e86007916c8f1f003c8a04787801e4aa23bfc00f1ad91dee007911e8edb003c8df475b801e45523abc00f20fd1cde007884482eb003c0ba46c3801e1b0a38ac00f20191a8600790148c6f003c31b467f801e19fa011c00f0045169600785a485af178423b86510e221a82122c7b10f5a1e843d282d6848309141208e22848b3b3c1228e188dc3003c811861702f91b7e07c83848057066401542a58a3a0a921bac375110d1a1e06887868943119425042998e7e1a1a0dec037053106e60de81b88d831d144a945af8c8216ba060c0c11b1513c62e984f08d4f06c4464430790b60c1a343c31b26e1144e18785128c7f1ce4691461f862a4d3a2ccc30d268d14fe1b9916e86a70c6c96e40638a6220fa00ec01d00c60cc200ec01d0a7d09de222827704fe166213bc8790889007603181d1039e0074856861f06a609dc222435380c607440e7801d215a0d4a30fc89906a2226a30ec0a70eb517fe2a081268b3b237c23d88d88b330a0c46f45918b2216642fd4375888a09e42ce436b8e9244921afc8e50b4222f2198c44504e7168c44d401d803a14fc198401d84e60cc411f81d1039e0dac1ba835f003a21fa139c331088a09cc47445218a4246022cfc35105ee1e3a198c59f066211142d1c281113d16860e881cd063e00822cfc06311350cc60e783308b3b09f446f41fb83f63b2a2cbce7d056e3b622c7ca35070115f676a8ee1056e39e21afc89b11d20d7c4614353913e237c1a988c68ad346f419445478e2e42e2222c445112e22d414588a88a7f073c3bd45338b22167c31845278c364da2222c8b50a4e22ec45485a303a216440e686770cfa0d9c29988b30e9646f443d85470f5a1ebc3d288110a7e22c42228537114e15ec809829f031a2454452453f8a4208b2299c8a911760d9c299887b0a7e229c35f85470f5e2044294908e8a8f22a48cb886a8a7f07440e78379003914ce45488bb06ce14b483b452780c61bf49b443318486098a16bc33105ad11160a284448a0b070c40a44eb86fe05ca24cc1c10a8a05b2224c6e10e0a1b7a1e2c3c50faa1fcc22487112515125e34685dc88e3146c299852718f111160e881cf0da60d32220c825136510fe28585050d8e154a149c959052625ac498443d8e820eaa1ffc3eb1ec10ea66ef83e31bc503f61f283f11ee5003e07e83a9001d0f2634882f0878f3de471e43ab836e4a321d4c273051622da1d3c31b25110d861b090b4873b4c8c3d34391891212441a2c0a708c50cae1b69181228a465a152c3ff20cd05560d7813102a908b635e87390db500ae0cd872e80431a44176401d82720d1200bcf9707c63e92007c32b003a003c353802b002e086471d4017874e0ea4535400f804200740158017001e0eac03c83910432410200ec021075208b400e84211cad007600e83c7045b08b41ce401d8056005c00780790722085c0f58021003a167470d8e210b6600dc14c804b0b921e0c17e878d054a017c11e82d11c560cd41168e46878f10840104391865600841d583c707c60e421e3c02107520cac1d383ab1f9a108453543ada61a0f841f68fd6873b00841ce832b07520eac7e68f9907c63f9437f859d074e0eac3cd825480430e9c77a839d00420ae415e8f93121e3aa2010c3a71e8a0e9c1ce83ad1d523bd401585a10042005c2c7800f055a0f1c68a82c31ece0c7c03c43c7874e3bd41ce86ff058a3e4a1d6c3a70756341412a439d874e0eac169432d8e0218b2114c22b0452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10847df4415882e10525d9c9fb01d629ca48bc265047a23ee132833504d1239647d8edc8be33df47c48e3b122e3b8a253c733094d142e28585f111c92ec617582f103a21a523d3d35f0f4d0b661bd902505b12c5e18a8bfe94170c3c1868a1e88632c5c50584311c692ebe2df91e293df1e841c242c9859227ba1a6c22f06992ea671d8f67085a3df24f5c2f7061a27aa5d3c24f0ead2e5e1bd823c854f0074153834a971f037c0d34b2396462bc45528ad895672acc78082b51ea12ace55982b51e960f847a241f583ea034259ec24f115128fe59e80d086db28fc57a836d15b1282e58b8f68860b0c145054a6594ca27125c6ced71d3a3bac15e8f3c97131e845c1487590ea39b47f7842d1f852e1e39986a2854f08c41538348970b3fdc7838fd50f2a37d25c1c08b04792c9e19e8264934b26946624415964e424c20a4b7ba4ea385a5bbc6fd00392dbe7c48f71207602641f591e31bc12db624d892303952dae05e80bb034d158e2b186268b1f163c99f8b4896af06d42c1c3670b052d2e3458b418dc6189a59ec1ed19cd23c619c82aa811b023420648eb91d623c245dc8bb03c92cde2948b48918b0e1c4628382966337841008ee294b3093c3e1458f86ce0d9452c42058b1e0e1a0f7c20503de374a2ecc0d10bb125864b083828d271a4c4314b279f7e424c7294b2395ea2bc42968a3e963b00740b8817300721eb258dc19501221a82288c5110a5629121f3c52907cd0d1e1a5813d0cc20d1a507c3950d42008c0d380df05e5282650781a68853050c5bf430595d20c145e044178862105c2148e4c8a4714ac2918a4087cf14d452343ada61a0eb47d583e71f890c4e188830b0626282234bc03b1679177634b85dc962f413c7bf842d1c7912ae25580f886a704241a94a9d8726069a50ac66f0781143e2878a9c87170e2c78049078c6e1a8450a4403920e100a575caeb1c252bde2df901a95d7109c80349679552259a56fc86314ce4922540c9b5061e270a50ac5cd0d390c0e56f8a1513d60c0c4fd437186c60dbc1b88a80822f1a3c08b4adf99f20c0418d8bc495af1a541774ad38d2a0bca55bcab704352b26440906e958f093c3134ac381de03c44cf4abb8b6e1b9c45546778b6e22a433b4ab78ba22292368c8770c611b3636686d10c952ace77a83e11df9105620a8e5e84a3403c11f8a0504a12aa636992c2954f1a340f44a7b849e29ea317c5bb049218ba54bc13d034e036c1a6492b91524612486c92b05f62432507c011141d29fe0758a7e951f40c45464a898322068c05f4981a5fa260450e4a83837e05b2459c58b20351be645980e08ddb1bb437c4a7b8d2a189a53ccad925022bc2518cee714623a5a538c74711311df60db877c94cb0c0456944e5a0ba1392072c0e50045298630586cd0b49158e2b186970b4908ee2cd823a8af306dc2bc4287850e36da4f7cbbb13de304a51cc1b712211be637c8626946b4a7475a4a339c02383420f8e0287b71f041ed4927924e3ab46e283e51d65249e49383f107c63702493cdbf07d63a8a34ac6990d2a169230ac6150c4d22e645c92ae8f0f1e1c4934a31857a3cea515c6af0d6a189a514cf091dea0f8c77e4a239b9a3c241f88ef494432a346fd4a118c1e1692507c019022d281637e863294071bac37b862693e72ed417d89fa93df0c2450249e58cfe1db404849d78c6e48d24e4c01d0f420d2a4e3cfad1bd126ce80f8888931f407c12a497f83aa03440d386a111490a9e15385a492e31bbc454496b842643e24b4c2db23ed24969aa877a923b24745f842538bb207a2128c25104a5035e06b80229227244c07780f11215244e48980eb124925860df813902d924e690e82ab021a24e24acc08d034d254e0a185068f0f022c3c3494f81b6045a49cc3c905e217342fb446d88da11ba19dc265067609a242bd1c324290d7e1af8856924f036c0d349158d1e4ad2478cee103da3c4a475c1f503fe3b22474c94f12d209e4497446d97ee1aa413c82910d0611b45cb46618cc20ab2473c615082523963e9850891c7099413848e191c20b0c15a8e8491c33a3c15e8f3491b70af41618f3691af3adc78082bd1ea123560a0813d0045234e2da91ee91a3131c43048cf8b7a2f82464c10d01c9231e2409118918b06fc43f446f918a11bc4978af1174a24e2237c48108de24d45d28af6918b2bcc584893708da2e9457c45a781de0c343a283650b4d230e2da895a917f0cd481248bd8e92443a27bc4df09ea13dc3138035121122ee02c8055034d22de01c872e916b022c0d348b3881e103430a850680b7069c3d6872e806b00d402d47c1806a1f02370c0350dc122c601a8a6090ef00d443b43f9806a0fe2323c0350c8d09d601a82748bdb00d42f641c9806a0722457c0351d7522ae01a89c8915300d451c48a7806a2792452c03514e1226601a8a7a910300d49234661806a198243fc0352329037601a80dc8eb700d43ad485d806a41c22ecc0350bb1214e01a907a8eaf00d43ab47c3806a408a38ac0350e291cbe01a90208e3b00d43e14627806a1cba0d3c035034d0d560d7835517da42da2afc03500b60f6a24dc051042e43da0f9c5950b1a17ea0c9c7850eaa324a03fc5950cf500d6679807f1b4a064c24d80351abe0fc46514035806a357a0c9c1930936357a0d0c4cd22a1064e03f8da5075e) (ReplayFast.packedGroup 6 0x1ab49b092b704e21ae41c9879b0e3b099441e826883eb09c43848ca7047a0dfc132827d0ece1c0450181f50a56205c1888d3a8d731c2411e879b04c90be631c82f90d3e0a14341809903c60b0c514469785360c7433ec2c308e50be601784410c720c841ca92b7091209c41ba867d04d20be4132467d817a0caa32acbcd02f90f1e7bc83c71696107471b45e78bce28fa31cc3290bfa12d430ac08308bf0a1404c845e83c73aa47038eb11d7e078c73d45f19d2a3b9415e8f3886230c444c9445f9f123b8c22f8f6688e728cc51a842708723a92234c5890cf9078e81c820303c5117e1288203076d10c643b8610873311b4205438981f6093c38e432b8b761ad45e088ed049a15ec33386e314e21dfc244431782620caa09ac3950d4228bc0d381350aa10c4e942865d0617037c06d8a9d05550c16236841085f319a4338877f067a28aa04dc31106160be44f440758baa298a017c02f060a01d404788e280eb00bc04d830508821854791887d07ee1a5c9228075081e29b46d78ba50d5206fc392871b07ea1dd413e89170a5609a478182f3069e0c8435d80831f1e2a94572430590b2026a14bcef308be386204dc28500ea00bc14b82f50626026c2ef9069088209c4791861504ca09a448089b312ee03145d2849b0d52485432a81a90c7223ac1bd88f7060a18843f54313852e026c2da84411e46020c17a8285114622742fd85950ba22acc1e482ac852f0a5c4798297013600bc19483210d721ac41ca846d08823c8c1388265011e0c4a14bc09b00ea17f47be802f0882183479185b506ea1a2c19083950b6a4adc45187670ec217ec42989f10ba20a5a03ac075005e11043ec846907321a5c92284411e4621f41fb83171b5e2e9435481bf0e4a1c6c3ba847b04fa1aec41189c115ca0d949368b0e862f11a41cc8697248a216c2f8407588d20e6401d807507ee21f41c48697248a0c5c5d2926901050e260e1885d00f101d61cc84690d2e491401d807500a2208c026804f01060e2493483c908c226e4239890c873311a40178399050a10c443684411e4609c413289b314da2392436c02f08d20e64218860d0f3621b43b0807a90db0c5c8ed920d10e221b2218c43111e61bec4694399805e11041cc87d994da25dc80f80a323b6238a1ccc399050a110479184690fb223965d286a90caa11ec47b47d9862e0e661428469073e23941cc864f04062bca3c6c65d0cf91e2687c85890b2a1764372867c8ec316d43b3895b1749185630c88e288d32ebc03d8329111a11a404d8285174a1d9c15346118cde09322e2c67d09734d54454446d8c221852189c49b17ad0b3e11f8acc852f40a4179424791ce488444c412381d6048a0f6c2490499071e72784251f5d051e2bf824c81070c4c540830d062a2b9a017c44107ee21f401781c310ba051c04192451111020e142919b0105051e220802f21ae1d244468247088200bc86b87191e460a1444683290e92020c4aa8bbd05e20bfc474402f852e051c2de803b005e285422081470d2e49142de8271038e07b48e4826083db09c482b825f139e12e47908f011cce3f4c797804b04d607da0e3c1470b7a2ef431641479112026c220828520ae02b43b3846d10cd026e1428083875a1a0a02fc75714060072017c441015a0a1482b81ed248a27d44e784b9050a09440308ff11e423c047338fd31fba171481c85ad038e012c041802f07421e0c3c482fd0f1a1d3c3b0826b00be032c04d8f2f059e0a5c0a387d9112e097c56d49f583da00ec91b41ed88820a1482b89f503da219a4facba913ea16d44444ba9850a0eb4194889d175107b625c822b03d92f5e48b82f297ab23ec1574bcd8c2e184c5154bcb91f648725e2c30b062227fa5e1c6fb0c5d2f061ca869110ed0c2635a8308977b164c87c4bbb996a10e469f4b4b9ef238d2532c47708ce2be2528c7090f35179e2f38a51182d28fe5288ae4936326c496a49578cce1f5a41bc62b14c51cae73681491d7909f651f827d0522255a234c6a909722fdc3958469106d0c16532830485630cfc66882b08713013c02883c910464b5216ad25707120b52384c5930b1617ea18bc70917ee0c5c25c483d867a189a103c83d040d11be232846e968f122453a939508c50d0e11e83930c4e0d0c5b5415b94ea056c90a4adb9d6e399c0a48f9c947f28fc53e4acd8ffa096a55ac74d20bd26c61408ab5060226c24dcc9b9159a0c0456d4abf8c1e0932531c7471695296e307879a94ab3fdc7e183e31fa908361068a5494a317942f08ae6947f255c13c8a6284fb255c13e8a5a8da316ec37786d093af16245a3498d87f210622f8cf891ee2170c2f847598d2a1e9a2c7c59b0eb100b608f802d1c350c26357887702f9092e399830883ef092c0fb4031803a00c220ac46508290d8e1b18a5086e30dc42c748f1931a275a3edc51d0fb502de1f980b680930c6c02441f583ea28fa331c66311e124c60d89058821b043487f48718e9221c22ecc1d50bb10c26184926e91fb1cec8d748a1836a2282395c2910e550fd612883f491d33df471d841b1eed0e6647e8f6a854f0e647e38e71085a3fca09ec13d054d07b677a81ed1e350a3e56e893104fe2afa13dc8e904f60a3c5bc4a7f835629fa5dcc12f23012ede177935f0d412b5e56b81cd05d50cee134833b0709105e20a8fdf1cd2)) (q (ReplayFast.packedGroup 6 0x4de03a81370e922892519c24f052d2896314862b04ee087c6fd8a1f8f4647dc6cb8a7a826f01d424883ee80eb01d409b88538f36182c2da89e710a527fe12783f8917706442bd413780ea27fc3a4817b03862a2453680bf014604dc2da801d194e249436488ba93ff01d42da89ff0f36279c305885383f2093c4294a1583f21e6a229c4530c8927fe34189ff072601d435b8a0f8b6a1b8c37788aa93ff1bec03a817b0b6a2a24061848913fe1ac42f9805f089a0b4a4ffd26119c6173c2e68a030ae127d653d83248ae3098465392150ae127ce1278a028ae3021c23141b1836215c24f8d1ef10cd25f66de847f08f625f24f5d01f04c107d62c788e7028e421c1c991bd070901d60fa80750486087c8ee88e693c7196c32e8669257923ae126860f04c107d60ea80d100ea090c47340758dfa01d40fa8749003a0ca41908957072a1bec3718a2b0c861dac2bb407583ea1d2403a870121b205ea03ac1f5003a087c03a81d501a21d24315832503be0b8c36188ea83eb1a0c0fa89e3157d27a6002846293c707d410f81cf00ea05ec0fa80c3091218ac30781cf064a21c413c4601843e0c7c8fb415f82be3ff2183c30708f618024dcc58f131616ec42f89e708c5239e2c7898b11ce051a03ac1d501a218a4315807512ad21c63d280048e631de454640638e6221c40314993808a47ea4a8c2e3064924de2c7922e925f1524275491d9512494c93d80c3037e498a452c21f063e22920fac8e903ea051a486c21f065107d6341821f03aa0344474824303ea262c18441f58d06087c474832503aa034417181f491d7001431348e98dfa0982473c309230902ae1b98ae8815302a405548e590ee1e8c31348e38efe122a3b5d389091517763b5920c87ab0f542ee48db8c7a18ec55e47d78bb21f5a227cd03089d1ca639484e682cb0c44192415f82ca057c0d348d388ee11e449b48bb90a622aa31bc0910c6d22d65f98b93050230f2451cb13162121fe298852f1499018e398806290db1c6443648718a2e14c454d45199542146454d486d8e421c942b144318d5e10c2394c7210e4a1ca42b148438c1a2dfa185c30b055920de21084391fd520d658c85b116750db61b68b22904700d40d3855f0152008a40bc08711690c3e50f830f13fd1fae2eb8dfa8fb30f5c1ec85931ab10ffe8168e3a8753088c13840fd87fe03f41d446959bc21a547b347a784a22dea1f9c68d07e51e264f589f2889f113c0d34775a4b2247234ac3e51ee10ffe7b583ff1bb90bae17682eb0d2a06743068b1a8ec3067458d40898112069a3a9c7530ec210dc21c8f8c8ec3390421a8e3c8eb719ac33985a48ea73db47b4843b1c691c76010809a8dc30f2404d427b84f60da2170c2310b49017602e87a68137026c17046d18df618ca35cc5bd07791a763e390d88ceb109c7ba450f8b7a143a32bc46309150da61b4892e8c73176445d45d794ce175a105c1cf0dc214920ffcb3103fe082c59841f1910216920f7c1ef03e1185634a82f08baf248c1eb92350bae0bc21f9c68f07b90fbe99c83ef1bee0fb46f343ef87e60fbc7e245e38016406a2e3c6270f821a722b4c1110b8d07ee30986170f8507be0f781fa8a4b1acc3568757115220fa287c4cd077107fe0ff8dcc894318f482841fb83f63732234c079055d117e23885250a1d105e7548ef5057a3d1220acbf10bc62fba1d1ce0b057a38ba1a1cf0b1d820af47ab41c7906a128432b8fc90866394a0b3c415082e059c0e3433b90ee1e6a031c06315210cde4a8802286570b7419b81a68623255c2e98a62852f18a441b42919c3e0a5a13cc6ef0dc629ea0fac24d0e9a21da0b3c437108505860b38161034d07ce3488a0e83c7162486140d5902e0a444f18279140d01e606d8b8e805f1b443194015802a00bc1ba807910b2466c03d92b711461c9c13880bd04d20574127875a80f3005401c802f01aa01e42fe8441017602f495b88a3112e03ec1388709009e21fc30890fc81ab035400a8039114603ec44b91bd010615a41428b6f0d05035606a81e3002a00e491b8079009e0f24142831083c70a1400a803900f2013c0178441017602f4451889710fe09c495b8321072a2dac0ae813b168e098206ac02f088202f405d801500720ca404181e301f603540698a2483c712d41948614802b2ebc0f181f50bfa1d2c22081f30e12005486c883f11da1bfc1348270864f1b8c2ec873685f31d2c33a429185221d4a0fac01505f20c9c0f186b303e61adc2db86ad256e20fc2fd86a903ea093c3648880864f0be400a869106ea078c38486b303e61adc2db88a3107e17bc9b08a7b05da1b2490e41e385f20054142869f03c6081c13880f101de09f440b820d139e1ad40ea87890eea43e434384eb08d10be600a85fd05f20c9c041845f20764cd41d142f98bfa005414292490652020c22f8e911dc6236c25783a2802b00bc22080bd050a18e417c874b102a4adc45190d9002a0cac3848a510ce2130c3569361030609c47cd834304c90cae00a828523b20c46190868310460264170c311102d0056220802f05f24adc31c80bd102a1d2c1ca8691002a294433893610e3a09c200ac4410c7200bc17c8691072a121c95b874b21b214dc2068015017a20548de86bb065609c413e833b08e62dac07582e1139e205a17cc6390ce219bc17c87090d66) (ReplayFast.packedGroup 6 0x1f041ee4867905647a2254c94b161e1d04585447d88fa292a21fc4a9087d216e87a805690a72adc11245c7949e295a2c4d34516b5117637186ef0b8d0d661ac845d146d01fe2c4807e847716d424490652192118a045c08b067e08ec23448379eb620dc717484393b23f122bec3ef23ce48ca27dc8e10af9023627d808c906f20dc2138fb68faf015c132479d95d6392a344c68901851b7e8e186de8f2710ec2128fe68f0f16f431890c913ae29743068007230d1a2634480be882b179c20a474f95e6188457a42b1834e01e41584661911a15420ddcf0d1d860af47ac41b9837206ea272d24909c90dbe2dd836e837706ec51c4137826e198237bd05f14e90dbe2b2867a86b30dbc1ac8a3a8deb36344d046eb8aae156c2ae8c448dd324cc581829515c11ac62ec81e8827b006409e823c87cf1ccc36b40e58f5a039204fc733013d0aa61f382a91499193611e8b83010e2822154c52b16190a861548f9c83eb0a840fa46379f0e38ec21b8f668a97152c86380f90c9917fe33586e30dde1f5a183c85b060d0ac604582b0895704ec2ff413f827e12aa1eac64307a9174e309932681af074406b45c3839e28422b8c65d1271142e3e9850a8a3301cc4f2451586e621aa16bc73b05ad125e3798aba88ff07344bf445f952a117c28c447d960a14545854479832a067431b446786ea053c0a68dfe88bb0d6c55540f381ea03cc01143759d1a3d7c0a58e3285571d8417740df855a0aac06f90a28113210c044864c86670ccc23d847d128d0cce4a2847f16c50c8e156813d05550c464af83fa85533adc1628f00852f16f4146c3bd125d06160c2828d123229f2146c2951205015622d845d00aa09620fac8690045068e862897c82071e4c4c18b1080af015c00d80ab8432005200bc0171f25006e081801b015623ac12181f511ce068c1fb89b909110a164ee82811425058e0b1815d10b908460058e7482cb11dc2338479130902a60548460828f056c130413787260aa2082c0531211040e02b80150156006c2dd807300a6262c2c7824311ce09340a391ef07ba46140cc860f09462792055c01b1449019675682bd1e8d006e00d80ab020618ac02b8105075a0dd4032866709122ddc3bf41058e5a18a431585d302ca0c8c4b582848037006c02b80150426041424b8b7712ad04161278322803702ac00d87490c524364380801d0c561ba44fa401b8156040c00d83ad049e2ddc108401b80ae006c12780ab064a259450181368037015c314862b0912112c45d801b020a0b4a0b2c5d323e10416314862b051902ae02b80150426040c13b86290c5602ac3a481050e461cb414b83ad00a61f041ee898702c90a5e13b8871091504160818057015609dc314862b052e22ea055c2770c5218ac248824f075a0c4408280ab10e9040e0bd833300ca015c00a83330426040c14e85710c56199c3bf86fd0df612242c3c261203e059a2b8c29d092e255a214c5ed02d50dd602b800500290cce02b8015000a0ccc3a486290c5605ec86c87010dd200744fa4333820605ec14e8057047e0bd400a81eb0426093c1088ba5060e3f4c3cf8f011f7a3c842e180370b5a012c17e826b1e5e407c433421180ae122405e80bb04210a7622288ef05022332108c463002a01c403986290c5610a4108857104c21b2411783490f0e19fa032c1c300c90a5e14b819100c9040e081829d0e5a0c8e314862b16ee0c4214ec17b00ae040c47c87470cde1bf437d86e3145600ac093807d1a310a36380858701550a164c3832481571c0400e80aa84231bac37b89f482a7084c00a410380ae040c082817b23d61d2402981530dd629b41ed41538e9218a4315801d01564362081c057020604140bd81370dd61bdc1fb832512ca189a09bc01d0c5218ac1fb80ab10e9041600282848207015c02986290c560bd423289090912040c1a786eb0dee4e1c19288cd14f5040e22586290c56007412782d300a62424055c6e90dea158c3e091f080af04dc02b80c280d31d2446e405780ae214c02b86b7026e01a402b40758e924362034ca89141d015e02b807500d2090c0fa406980d201d637e805680cb1d1c14e4057826e01d403280ab0386121c05f898b00ae37ea055c06500d30a34191813700ea0bd40348211012724846fd40698d521b0424480a7237209f406a80ab1f410196146832304c2183c09b801d0e8e019447690d880cb183c146862b0d161d1c09b925324f62a2423280750c360bd424480a71b5e46e40d480d50d5209f407589630a561e742b5817f0206041440388050ed21dcc091918102a601a4032835b01262ae4572888f11162b5431e874f0d9207143c188e5207237c2191c0750c0237ea146c0751bf60ca4191825f026e0a3410f8fff14ce2ac453680a723720e14554855105a502ae1b280aa86470ca414680751bf604dc130832524f647cc10f8a67151a0b8c53680a723720b2c169428d851a37ec03a428d8c5218ac19186eb0dee0a340e6821f06e90c8e19486290f460074315821f04f247da146c7a3143e29ec10f8322826f04dc35b813700ea0ccc2da828c8667124409b8333142a1d2c3588a3f8f3628d61278876942b0ccc50a8136866704dc35b8137092218a419948bb84f20c92199c749141e23b445d413780ea0fbc09b8440831306241994137826e2896127827711cd))) (q (q (ReplayFast.packedGroup 6 0x5406140698c2e189a031c43d11c9017e42c8056808f1c74041401f802a01cc05a85f52036017c00a80b50bea17cc023801f23de1834048800e803f005410b8069003e122402382cf028e0994038805f017a02ec05a80730432018c2d0802103e6102432e864a80c70e8418682fb1659011e0a3801500d2007c244805f0432177c030806304ca096c1fa88bb074237bc1a281b707862db443980471689018e0a3801500d2007c24480b50bea01c40398063033e090c4f38633068a09840e5847916d61eb44f7419f80c6051c034801f017602d43a388e9103a08ec47c8876812316841af406380be00541ca835f060601a400f84890e5a0d140e580bb028e066404880150002067c05a851909460c7421f854d00c6269218ec0b5002a01c4506870f11590c0e034801f09121cb41a281cb0332051c00a80b504861e6c28c84a30afd051e00a80b50bea17cc0e781470002485c18185c30c1e003c2c743038682331c65c4147839e0054034801f0912017c05a85f50be60fdc0a387a5039e122432089e7063a03841fa8269060605f42a9430393ce03840b4867c828f005405a85f30bea082a02fc01f002a02d42fa85f30432017c0a3830307ef49cc1054303853609ae2e181f78cce163a0a3c001196a485c2108d3080bf007c00a8071043207ac02f80d1000232d46738d0704d610840fb8d3100961f44697405f802a086481b805f0606007c0a380bb002a02d42fa806900e608644f391ef048618cc1a283c704c2072c23c816105950c0e0a38015043202d42fa872511f20d148f7903680bf007c0a38015043202d42f985f50d5a017c14d8753089a1bb400e875680bf1d1c43b805f103a11341308701078d051e00f80690911007e05a80150432085c79183c907ee007c93585f50be601a42ef8303028e14941fc80150f3e38ec2168f6687f31e2455983f50cba15c43bd88fa860702d400a806907ee17cc35686b3028e05f423688771111051e2ef814685930944198401f814e005405a887d1e460fdc06281bf0592007c2fa86ad0d660c0c30e88a908da192a181c01f13c61dfa164c01500d202d42f985df028e19fc16482a6845f0994134822f07090b262d78736828f073c164859d119a09040a3852711350b2600e82c90dfa090a164c445039e099412d85a2828f111446c886f0942237a085c589074203b42e340b58c4a20ac0fc8069002a085c039821903d64914085823f059202ec05e8489060602d42da8ce324c218b42e685cf068a051c12f8a0301a200046838cb51a5e339c02580370b8102d600a80690592122405e80bb02161894415807100e609a413280b5083a11340478a75242e008c51789070ecd02d600a82c90606491410c80b505350c0e00a821700d20b2424480bd0176042c312807100e60864181826507f210745b69010883b00141a243f9811e29d490b802320221a8451743038c4a20ac0fc85b519c6498431685cd0b9e0d140a38c9b1405051e0a38261011e1d6418542c9821649140fc8069002a086416485b519c6498431685cd0b9e2e941838303083a326c1fc441d8c5a2e941278a030b0d0c0e6998f6514060fe44f58f7f083a3dd2164d245002a08644798015089e029c164800508c10b262278b73002a01a410c85df00c20f0c5b6838d06060b244398bce889f042c922810f93660992085c1f9248a2074153806904a2005424480bd03f22074922821900c222ec1d0810f0f7e2dec23281b70a1a15ac403876905364684080844e80d3005410c9245021601a412884848f7f239c7fc448583f220745bd9036821f0e540008485177501a608581f900d2121c08785b519c6498431685cd0e9227fc3b5410f80d2121c0878264821701a492280150be6042c0e7813d0c1e1cda09ec487131d043e80f924504a9043612781fa82171d2c00a85f50be601a4243926b248a119410c876b021a094408584870e961dac368825482171d2c83287ff1f822264087810b027a40da085cb3b16722c64596810b167d043e4fe810f0f7e245209ec13d060236ea09ecb2f05022c52086c01500d209943a585f5090e1dac13087010c5a182c4f38a5880d322344bb9245021a07e44808069103a2222034c26504c216d4316870100d1043600a81cf11de04f4446810c827b0fdc5368019039e16d48c88905124a329c09e85cd131a262a09ec60f003224148c881cf14c204f2086c5fd0c4a23bc10c8217003207e411e810d248a404447948ef80e61db44bb48eb8bfa18ac2fd85cd0e8e2d02473c8e726523f1a473c437086a39c23e8c5cf0fa11d7606e87be899314dc24f84c90af61c843ae48b18c4e0b7c458406f805201ba149c27b07620a4a3e9c3d50fa523965b19281168923760df925302e11cf639e88dc8bd7070c2f546178c2e08e2450c7311bf50b8e90a80e084a7189c171825290e321c445048e18b8e03ac1d0472b91c246a439548e19d3a391c0a58fa291bb1d045b348bb84a22d0c97f8b6291432d5423d8b52911f233c02b488b8b7a015a438c47508ee2d8a21ec871087a2d0a438c7431141022e16e808b034d1396272894e90d72cac5a4828116d11d9e90a8a7506f62ad22e3c2510b8e294a1d0c2511b8d01b61d0804500d9162612885888b2317f438485910b6a1d9c528868b07f11a8e38586a28f8720fc37287c290d3) (ReplayFast.packedGroup 6 0x210409591d50d0a2fa208ec6bf0dba436c4258beb0fba44ac1fe85470a1103d60688bef04a237bc036837f17e618841bc8bd30d7e0d3c4fd9359059a1df2074c17b01a22fbc1288def00da0dfc5f9862106f22f4c35f8735069e27ec5bc850d0dba212c40587dd01d228049ac40e997de29b429d8be508022faa036c34f01a227ec5f782511bde29cc0d5806d17e60dec5e9812f01ea46043b988050b0a4d6437f80e881eb0344539806d17e603d4295935881eb1434074c07502f501b60688a730a6a03445f787350daa29cc1a78621070a2ecc0368448812f070c29b89ae80db03440bd89fb03562fbc5bc863d11961a0c0f580ad108e212c424876910161ddc3ee88130b0a04b48c080e902b24d640bf8131012e29b45f58be50da611ac2d8865100da177c08e82f50eea1e24934874b1131034610188b5050a03445c8831b06ce03d49ac893b25020a5c99740f5840622d40688b91093a03d4297930881eb05ec0688b91040622d424e81c3050a107c8cb87b10ed20c6c0da829d0d06436438f8535265e0cec541917501ce03d43b683d12371127614291970f5e20443d8883306ce0c6c537441fa32e1ebc40887b110660d9c18d850d14dd080e101817b04a237bc233932f01a24d442cc8284840714340bd82511bde119c997852b00ea188a068c17b050a0a7406887470406188c28290df26124cbc29880ed10c201f41b2830d093a436437f85390dca3a647468ea1199e28ac20f87a511223a6a24ec6fd0df63a7a101c0d102f609446f78467265e14ac101446786fe07ea101c17b050a159c0da8365061a03ac1018aa50f621ed423287690eee030c3de806123050f4603081a70202047219dc78f24a503460bd80d126b222d414290dd061a465c232847b052e1ec43da8a870ed21ddc98f851483f709a4104826081a3119c0bd82511bde0f4400f88290d0617d42f9874b053a1ab410d81d501a20cec38a81fb04c90f461e8846782f622d414291970f5e20441b3874b03861ce4357857b164a143422486db045a188435f8c3117b214dc82f857f06ba19121e8c17b0d060894038821d078f1d2c35d82f9154d08e640b8238877f09a41b841ad835606b40d78910873f007c1fb41f583ea2ba41b28a4c86eb3e9c2d281df05590c3e23383751c7a052474942098c1e16ec316839f002a007c2dd860f039e1bbc18785a5001e08240ea80050d0d08261cf85bb039e183c187875b077e007c10491e0861f1bbc371839f003e1764187885904110e7e1cf860f039e0f1c37186ef151222040078a0e878f296c1cfc5bb23c216ec30781cf01862a241e88225073e2afc37d86e30dde0ee40ba862724e60f1c3d18dfa878f22741e3439f87a20894915925324f616ec307839f0c590db644e836c873f183c0e7866f0bfe0e7a1e8c5bb0c1e073c02b824d077219bc2ff890c861f16ec8f0420980ae0fda101c32f093a30da0c9c4b301ad04961348b9704c901be2258eec808b00ec187402987d600a201bc0370b5a09441019227224e0492014c209008a00a403781d3153e11540c981b30f061cec40083d089c707ac00a44a18fa6158a247c197031e05b2242cf8f16d106e60dc84da88f3484c11e444fa4f60bca1e5c05107ed0ede1db8dcb1dca3b742d58ec6876f18141db8ddd07963c4221ed26914c50cde0e68079089e0cdc2344403880610f2227c1cd00f20b944ac8022887f2354851443d9f0619d471c4199833218b220ec5fd1bed102643684e2873f18ac00e861504c20e7c53a921511da207a1cfc0830c560e7c80d80090016329c942881a873f23b41e34327842a1022100c25104022a7a187c05300ed064e2d68209209a0fac0c942d189e629d2146c2510c9e2d520fac37306ce28f20c8c01b032205bc81b419186fe064480886670cda07d42c986c506461d1c00d870311ee05bc00082671aee1e7415988370c923d3c71884211e9107d60c890110cda0dfc3378001003a05d44bc419180360dfc00e81910a9219cc898866f0106420414681df0d861c0c1bf801b0a9244c400e892f201603d417781f524610a3680582f0832300044bd828d03220ec43ba419182de0dfc0c8428d861e282c58b41919f260afc77a401b86fe007486f8191051a006c2448491014e06fc3c78071163a48442a4824f0bd9006e168819102de0004314862b06fe006c01c88ed02e5006e815801b003a01dc02980510eb205ec107839e85a30a340c8862906fe00743c788ed024d0a5e232830716e6068a146c015032300040b7801b044a06420ccc747064d064686f81910922068c0b7800100363df41f7889c8323437c48e416f83324262015cbbf2561000684c800106fe007486f862b0c521bec37786e3051a12440d1819900ae0a4c67192611156173413c802b03220e4c0688d3302de48c468d82d109050a4e333864a851b007c46e4199852e43d2000c37f000216d41344001800219bc2fe40018bfa0a3484c819926c223ac149800083330dfc84c8629037e1d1c00e86fb0dc61cdc0b8819911010a3684185b9051907c637886e5115207c2204c5b9110d0fe65bd875287ef087400a4395a366123a1afc5310a562d621a0c24f037e17b405f431da4a60c0e3c780148477089413841f382e61cac2e3419fa0ba470c8bd41478262422a08bc899022d02d630687128123)) (q (ReplayFast.packedGroup 6 0x156c1ab91c3081e116461443578f2248c426c83568a2b02146608439086e36b226cc5590ab6134426591c3204e30a2204c0c1010a0ebc66084090c75103e2ae85590ab6409c621435786ae00248a643578cba1e44852869b022a0d5c22584e886af1224207835708d911662258d6e881319743c884d10f2e453401c84091bf6409c2a34409907e47a428a8654859f132c32d84d8810b02146ae806d198203042df83b9099a478c6508d9d1b4610941f58d7d0fde35ca0abc5590aae31dc22c8c74810b357404285550b7e0ee4468901d099a0024006815700831acc356866908da0c1432591c30081055e6ae901d001a00242df83b9099a234404285550ab6155c2fb81f90b9e1044207840923860b3c90a826516ba055c24387628aab16fc30683b90aaa184434140859aba16fc66086db010a1b746c386fd12aa279c3058a5903f11b763e3843b1b05021686780850f8e109466e40858f8e218425a84c7084a365406787e50f9e109c0428dad2456343a36dcd5d219e33043e386db084a334c6a282c519dd1b6e67b8cdd058a352a149c5b70c1a0f8c8f786b30e6e1b8c2e041cd8ba207343af8ce30c1a0a4c3cd40b18e2e02c2304c44b00a61822369c53b027607040b644ad8b7623d21f1c60d0d061e6a1e6c3e3079a12b2362c60b14b1127e2ae85570dd6127c61f43d38aba156c1e946c3998210846be463b886e36721e6c7bb0799182624488190ae60f6a01bc649006d180e04d80ff010515a6304800f13cd02260e3808902cd159e620910d18b111ae1fa8ac687b300d41ec4467800227da1aac05704d10d1e3259090865f00d48ff42278a1a01d2101c30d05ee27b20cdc1bf0f1e10a2000c00103362e740e1820316fa16245cf874313be0c341138a5f00fa03ac74e828b18020dec5ba856706a90a2e29a8598844f00045be819b173a080c5cf89df036a0c3419787af10221d2c86f8ba30fb604cc5cd419b84062df42c489df036a2e7c186832f0f6a202c23d8963104e21e452f819b1801080e1a781fb0b11066e1018b9a8003089c5d08b9f171617840cd80011fe22e7c5c585e113be2df418d84890b1200047c4828b10b63fea145cb7d0b122e7c3a189df0c423004233807514be14342cc422797422e7c5c585e113be2df40cd8589063600047f88487173a4ac46ed88fd069e089a0cdcb8b08ee2e7a000cb7d173e1d0c4ef830d03360d1c1458b9d0ae216240008a5e85172df44ef830d003e177c5cf87431052437c5ca8a5f00fa18ec1b280eb26b63a34145846b0f662c7c409837b0ca205445ba43478d6e219a0cdc19b13be2df45d191970f6a1f74405801f173e1d0c1a38b8b118e2e744148569172a2e640848603268202748dc8a5e868f277c5be8ba3232e1ebc40887b110660d9c18685df173e1d0c5d08621068d1afe1ad8bb88d4706dc762880710661cec8cf46638d562c3c6928ae484a7077c0ee86c304a5128616d8662849f093c2504687849e493a19bc24f066d10f6127843c8d07093c5074163849e058a33ec24f102d07c612781f08813093c2044677849e22c233ac24f10d1022e127808a8657093c1954665849e1d72129c24f04a51646127859088bb093c22e4655849e1f0a327c24f10a5193612786548563093c1584089849e0222323c24f0c9910a6127842882bf093c0af4645849e2b220edc24f03b510c612784308c73093c411462b849e18e20bdc24f02f511a6127846881d3093c0744305849e0c1203cc24f00f1058612781608c4f093c5e6446d849e11b21ccc24f073112e612784b88c4b093c41e402f849e00ba184c24f0611188e1278b6a8ac7093c2b14497849e125a30ec24f0ced185e127892a87b7093c1ed4605849e25c227bc24f09ed016e127805a8bff093c45b455f849e157a01ac24f006917b612787c08bcf093c3234275849e09d22e9c24f115d171612788aa8b87093c45345c1849e220206ec24f01b916be127885c8b57093c38a4471849e1cba0d3c24f034d02c6058849f1099117e22f854f1f463f0c6fa8fd507ca4bea22fc45f18be11c462d852d18ad168e15a82c31d123a041f18e828b430ad41618e88827f00648a4867b027e104a2cecb4d169e36245a84415882a179c56c4587863630b22c2c0bb03ad15c61b28653109e4a02015c5e1005515ae12785c48ad3093c3a588c1097220fa2b3c50d135d153612788810bb2088a2a3c44b0fb1149e1f28bac8a4b16e44ad451b803e030a28ac237089a14e42444509a1be1222255c03d247d08e61278238893b0afc15982c11ced0d1e1a386d8887f1adc9c8441f94ca1992200c225043e25a41024069849e174c03443fd9bf601b20d6c1ad129a1bd21e8c5d10ad10e4e1278a2a869b228c57a41b1901606c2179c96505e505460978355087605421a3c7050d450cee2a4854109790aae00e843e853b00f43c541478a36051a142c393152d09e60e685fe84170c7c00a414182820d32101c37f0955076e4528224826b002c09a417b8b6e14920acd35f055504c612189b8825b1804112411d87260d1a07ac1cf171103a62db820a81a316ec13c406d82f601b412881fb1bdd01b6068825102f637bc036837f17e60de45e986bf17de1cd4341829d06760d3c5bc863d0c4203a407a8a6d17ca1574235811d0a3a14bc5f58be7237a2fc40ed86d9176a) (ReplayFast.packedGroup 6 0x65c23480df24a501a632e808900d20c4c23482dd0d92069c19f808b01bf272400a408b80d20c4c16e9253034d01a6034808903f501a60cb8251011600c4044865d00d2037c85182db246204fc33786b7063e26744e783591d3904fe32e9025014e028c0cb867b0df214f409f40698146067404587fd047209d4313832505be01a437890e702ad022e12880890cba08840459251064a0ac433e87470d5e09a4034408b84420b7433e82df006212ac04481fb0b8e022c0348747033d0886018808904c6171c32e80df05b612ac0cf866f0d6e082c18f899d139e494c74e8aad21460d8a0cfc0890cba19ec266872a82af0c943df813f85be1bc4182825481f309441fc40e385be0b9c10d40db9d563abc21d8e0081131b9c37e86f30dfe022433780db1132038c07c825b006201f486c813f0b8e26741af8ebc827f1b9c37e80890de6036c44c80e304c903e604486f30dce036c44c82430dfa09040e8865d011219b437986e701b622643bf86ff0cde04fc07040e3866a40f400c939481b7022433680310dfe1b9c37e866f0cba1bcc3c8925123da0ab482e819f115a0dec19a800b002619d41e080db0422096c2e3899d2686167206dc25b0b8e26742ce9343003e3ba2044c65d01b60ab400991ed06f61bcc3738497064a1ac404440db81b605bc16f82e702ae16dc044865d25ca1bfc07181570ce612bc07c85b701b605bc34c82e705be1a0437986e7069e08fc1bf837b055e004c33a824d042240ec1108082849b4364126415781b605bc17382df0cba055c24b808906f6178c157424d815a0fdc1c6822120fa2e14041846f08fa17e433185e114f1055e06d865d0cf605bc17382df02ae125c04441cda29e03820abc37b24620b6206dc6f30cba1b9c00282430e4a0abc00980db039a1a92071c6ff0de61b9c32e869b204e49240b780e3204a17b40ab91490962114c8734157a04e40941bd865d0de61b9c92485ed0d3605bc0e893910dfa055c45f92e50ce61dfc77685d708020ca20fec1fd076d04fe37f86f30cba0abc404813e8483197412082af00162bda123c9a711c9090e1bd83f484830dec3b142298b6e17042fd41cd8bb2079209fc0190826091c2c5813e833711441eb416d843a05b41124085810a0e3a0b7c6f30dce2b1a0b6c0510d610576112821f072625420abc33b24ee4092044c3f7075100c6044803081af035c5db408981120642062c2690ec502260449099006300c43b14089806202240b78762811300c4031c0570ec500c60df90df0d1200c40318169003a152404480150176066a031c1bf00c600748018171060646e2031c03101ce022423281bf21be0d3c1bf815d018a1a1c344810100c2094445d83a100c622e41868741168903162848088806300c454184eb24a60b241814031837e437c344801500e601c437f8030811306fc43e80c5014e028c0e6808902da28342a08606811307340df80c50146029c0448541081a08a2044c1bf018a028c04880c300e621f42d780d712360734791815720060dfc13a824123ca1584044424181e611141208272839b06fc06280a30122030c039887d0b5e3c8c0ab816f039a400c541837d04ea09044ba833101e507362a483ba82f30eb40364157837e437c06280a7060d053e18f8136829316dc59e85a481a32a3c8fb40cf81a21bf4067801d0ef50346121898b0181033e34186e314b103063bd85b719c61b142d24085998202140688179049a35cc0608cd90976033c1e687e31b461f141e984391a0207346d440c1818205e40a781490aea055c6c8424d818205240bc844b006a053a0abc4f3106219920a7cd9d010a10dc6604149810a15642ab8149185e0ec42ac85570292315c2ac8557029230bc0428cc1086e055c0a7835682af03042ac85570aba0524624844b0ab631946ce84c30306055c1f18356829f052418e9229059d052606084891982021421c8149081e05e20a4c31d018202142ad8557029e052454c8a851106171c16785150762101c22682930b762a44256824d04f2093a0a4c14f029202146608437059e14546a58407096d053e18e80d1010a33042ae8557151628641ed843701da33720a4c0d1198205240a78cdc87b7034404283af0aba155c24f84d5187d0c761ed8515018203441ed81730dfa090c248831d15050f6e1ab86fb0b760214660842123de35f21abc08508b23302167c0851982108421b8d8281a303440bcc6c3010903461ed80d10a2902c62648719016103461ed8357059e132c060860d095a16ec04283af0ab2156c12680b500ae184437e86e30bba171400e844d089603442b18409185231a40bc809888131bf42ad8557238603e40c5881517922f742cf8c04859f030430684ad0b760f6c204865b214a221416784ff0a0200742b1844d134643244f380090036152a204c60d081212b62dd86ef0c59102604280c107b6136422684ad081218342dd87ab0dfa1b8c00e85628813156c2ab84091855136630685bb0bba18b2256c60d018216ec243824d04ee1d243718175158d103e20388ed1b510f6e0428cc1087212b46d44035811a20642ba8573006a0f6a204c55b0aae0ec4629435781821e44918840909b2103c1ab4459887236a2207c7970aba156c20790271839103e3cb85590ab6155c2258d6f185220bc615435781821e4491884090ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x1414018807904a22674239410b802a01cc03c80310e9202cc12d810b0cba19ac4ce8112821701e412d801500e201cc15580310e9202cc08581130a0a2672089ce9d093a3a42085c74903862f4423440c182163a72059c1c317a211c203cc63300f202ec05e856504121bf401885ff002a01c403982ab08d22e3203cc9d710b2159403c8a05003a2f0c42f816680f301e4337863280f3275c00a8071003e01e410e80b303d202de348802e816701e442c87a7006d01e61b786af005d010e05d80bd00f23cfc0a58e28800740ec0018de123c600de81d80031bc202cc77180431ece17bc7c480b71f1600dc7b88ab1206502de71d8f67009640ec318860d208102ce0018de1073e012c3b14043800637840218f891efa012c81d80b30519012e0018de12076478c81d8f671c7640dc31b84211eee1834025832d03f502ce05b80b281030264036404b8006378481d806d23c63d9c05b848b0096026422590428097020481d80031bc201b48f18f67206a3e2c1da83b3076202dc11f85ef049a3c547b8804b0b9227dc4128ee305fa23fc8e485430c6d02de7be8043205d02ce8f18f66810312440d18f7c8087000c6f08043248a3d9a021c0031bc2010c7c58f7d003e09dc0408f710b9e072c0d18ce30182301a040c3e100d9010e2158f7c804b033c0fb882a8007000c7c480b304a23b8c03083ff03fe00943af932101023df40208f670b66149c0218f70810338ec2168f670166000c7c4841b0aaa3dda012ce3b016e3c9c040806103fe0944771802500063e242e785d1144e3c5447f81d8816f000c7c480b300c202dc1958ce2816f02cc10480031f12018405b85f3048209ea05bc0b3207609aa059ce3b00063e247c5826d206d010e2e78f671c7618dc21081131eed000e0018f8b00863df42198e3a808701b41f88f6700063e2c71d842701663dda001c0031efa010c78a85df00c23b8c11280b712423dc2001c61b0bbe01840018e3b044a09ca001c5df00c208ec7b38ee300863c5411f904d0f06000c8258f7715623dc43ca91fd079d010e0ea85df00c2088c1208ee300c2010c2d683ff040109ce7c4824104e208fc6f0903b1f16406c13980091dc63ddc1ef91db209a3dc4221899284e73e2c212850f1f0d02ce3f780b31ee109b6020905284833784120827304da3df41f485251ee109ce1208e3b0f5237847c483eb1ee21fbc7bb87c7084a3e1a136c041048337847b3903b07ca0fc47b8895b1f11030632d80c083cf17440f440598482085c0f3818d032a0164172864e80b3079c02c826d0482085c0f380d3053a1a54036405980b217448f384e10ef1099e4898a77052a2602120c05921ed02c629b80b083df4bf49b34041863a16e48f18041110e07bc1334041863201043a5869d0b72406c0068319077217cc0be859b048209cc074833184ca1d8a120c5b92036003412088e284cf0c742dc83b9063201043a591bd2036003400488950a4a1c24443866f0f8e23444d7876b03ea062c0c6818f0c2a118c04d84110dbe3d72020c3190922122400782670a4a0d1413985b92036003400483b90f8e234402042678922003c18c82730be6099c074826484cf0c642f98491001e12242dc901b001a001c19883dd04ce0d12198c319092216e41dc91e3077a1a3c3378331098249ec273433189221224053833082e725840b94331a4f646e42e388c50e550cae3b785fc86330c6418ec6b70b720c7486185f6863b09cc2dc83bd0f8e1adc2fb85cb0b9a05bc11043198b72478c4ca42738b7209cc1dc4303865611a216fcac70672174a16ec1bf10190b663a486fb0aed0b3e2da822485632a3410d42ada492409c27b84bd0d250a4e7028ea708723ae213ac03b079601da139c0cf0cd6163a133c6b30291093e3778ac6849b173c0828ce314b219640674229a08a2b5a0a4c6ad08da0522101c319138a0c6c574419b8fd209920a0ca7704060a04561400f8486003c3208488801f007c391871b04524e4442285b70486172c392817d001e169432d819b039a050411c906a839b0d0403e419b814e16aa0a0c5cb003e1c8c38d8229272221142db82410486169432d865d001e05f438d872324a649ec54185070e52066c22f8387070a0504846863503990906121801f264a225442284890c820902121c01f07ea4e4421f87230e3608a499085cb090e16dc2b485cb260d09062e5932502fa420a11cc44d09110176008805c844309a40f941d188c20674274419f84d209941bc816905c504fe1c288fb070d044e2a387d10896001c0098113091202342ba863881c705bc2234069811200c4034866d0ce60c9403e82df03f607cc37886e508d5022e0e88623017602f43d0846880d3022403486c924621b9409f406981c6022c03481c3011200c400a8073247e09440fd85c710e22b6a071c0c30117067c110808b00d2062c0c68623011207ec0718157046b0fd41c941579ffe2432071c65d03a21adc32291e90b820c94071875b0c262b1a045c08b011200c432e87470de219ec0fd87fd21ce07cc26984b302ad08860cf80890cba0abc00c81fb0469067e034818b01160224018834b04ce171c918819f0de21caa0cfc3f50ced022e034818b01121b8c104834b24621bec09f40698112197403486fb0dc60824045834b246204fe0fd81f281bf07ec1fa408b8412) (ReplayFast.packedGroup 6 0x15b43e481ad03120c4439990b082f705ec192817b0d6e00e40bf803d025a0ff20bdc17b02ff0c8404d8139807a00da07cc17f030203e4060803d0272015c0cf4139801a002400380c1007200f40058225043617440cf82cf19c61a440cb8261194e183c09c8a6106ea0d220cbc0c1001a002400380f313ee00c40c4803d033e186c2b6834f0af2136c3a58a3e830303e401880c1007200f40fd927b06f2067c02b82cf044a265449b80fe81f300c40068009000e03cc0608039007a11040fd927b06f2067c006800b000e15fc90e80f919fd05fe060817f0642026c025417f818200f40cf80c1007a015c0bd4143828611020bdc0070072050e11281e7043503063b18271028600e41d0927b04a20fd400680071bde00ac0b3821b0ba207a40b580c102e31a442fa8ba682d709444354167842a1adc22b832503c601a48db4143828609c41288039007a087c26588a11bdd050e3b1814304e200e4929807d037e00c41ae86790d6e076a0a1c27107ea094401c800d000e089410d85d1074207a4001806d0f4e17d43488ba700560c345a44123869e0efa08fc6410c8605f2019c5f302f500b608f8033005904668488861091237ec460874b0b85042e93d83c8812b19a43bf8a588057042c128809500562d8c43892b1101e1edc8cb8b448057042c18a8251012a178405c802b1685025604a810b04a21b5431781e308ae04645a285e10c423fea08cc0950232042c1288b7b036a0d9c69280b90e161a142f084a716be02c428e8b6082330254089c6d50cf1042e04a825116522d9a04ac10b012a044c28691ba8227044c04a810b237a04640898095021646f41288289168a03bc1d89313232d046616483f50daa0a2431983b106ba21840bd88428227025408591bd04a21b542c480170c6603bc41483b10a5e129425f87e70fe21fb43ea87b71026465c5a28b19106a1cd431e86210786194443089c68217025445d810b022606fc00b86888227094449e830d06ce0ccc940410b815a1d8a04ac2510b8e03ac1b981ab012a09c436a88bb05920e1c29f852d1d3a24c417a82fb061a1c9c2598803100a2d145968b190f321dcc34880d70c7a0d848c08039166a0604094821b044a1b341a581d51359025612885c701d60dcc36a874b070e3a74259807d012a042c04b90d9164a18cc20684cf0f39042e0758373127a0c3494487390f6a1ddc2908943099206944a040958e4e1b541c385c7015a019c8bc80951b690406808800281f316542c681e515a50336310873501f22c84328870b019903e6388870d132e2e1a066c8210db1032609791728057120401540b390564332057c26907e901e674e89e105860adc769405b8dc6093a021c07d015d005e1288043002e01e443880c9074206dc00a801f21d601c40398061019a2d143a08ec5100e20143b4877300b600c42e3852b024603ac35f88b9166a040405988d50c460afc94d405b836e2d14762880510221d040308b49166e188435385c70f1e016c224806105820afc45c81010c463c1202dc05b1f05033600a801f21d6018418687450ca6444494085c702020d9c018878f0c461212064c043002e01e45a189d3061a2d8c3a18871002a007c87580610ca6171c018878f16ca03241b38f832216040431140c196f6000a059c17f02321ef2021c017074222ec02182510e7a0bd400b8871059200540598079003e018489a80e701d6171c0df878f02d60d3c12340b3802e010c128887105ea005416488bb07421cf402dc061222244d408080eb0c461e3c2e3404384a2082c17a801700c221c403688bb0086016c01889630b8d016e59689cb0fee2d12021c06111760e8436092af2032203c59680cd1665005e0e180170166010c4d786e50469010e059807900b6010c03a853900fa4544536900f2292267420584728167010c02d807d06e20e1c06040438386205402d81c3016602ec2ff80428167016c03c801f0bd622341b883871292106429b8a6d04a2171c0858b6916ce29fc5b0405b8062161402d81cd0da6454453680790afe102c12a405b802a151403c807315ee1efa00bc01714da005402d807900e6263c1dd91bd0f4e000a02dc01714da407c059838706e201e400a807315ee1e7200bc0b3002a007c87581c300e201cc53680f906e20e1c12885c7002e06540cb814300b63a74075810b93aa27444e64043870e0dc4021401781f202cc1c38371002e225c021c8e11d39005e05980f9070e01e400f80190086005c08980bb0a6e01f4085404381f202cc1c385c706e2070c20c80bb0bfe3a7418782b70085044e536840d00f202cc07c8251002e02ec3308b7b0805005e05980f9070e0dc40368a6d0386007c00a8073034e23c457b801681f329b40598015003e43ac0e1807900e201cc3c781d70176188c0b3838301f207348a882dd0da615cc08985190ec20a1484890110535044e304817107320ba427240f98166070c00a801f21d61e3c0eb80bb02ce0e0c536807900e201cc2a291bd0932044c28c8171067207644a980d901f1076603c801500e6102c45980f882e30e0c4b3924a82cf10a42a28170822715148ba410b86e23a744a48980816700c4059801500e6007c87580710702235408580890409042e2829151016629b480f80790dfe0382059c01500e600c43a480b300f20dac57b810b14ea)) (q (ReplayFast.packedGroup 6 0x5417a89c1036a20a409d8af915fe027409c8afa813b2bcc4e0810915f2107c0a38a4901da04843b283c5013a0b1a0a3c9c100624c3c588413b802a20a457c874b03860bd4446876b02720ab419041398e9646f4416813914921d4458841398e9646f4416809714922c44095c2a5160504a67dd84391cc9040e38c87210d3605b2075c59b054608f205fc6cb0d9e0d1a050c21122f2058c44b408581aa03ac13e405d8a6e20a4206401b88ca230c1e180bf13822b9456281b500ba121c0e185d715f22b3c05085b10fbe1edc042812907b2157c460898b1126006c43d86ab0329017605f8ae5138211944908b090e8a4abc40387f500ba4b54001405d9382230c1e1892315fe042426e91c50d02224c02e897913160f7205fc01508ca24841e1861b01aa04ac55c863d02062b8c3a092af038a200c20a87d512ba029c07380bf0791040e06a84870206175c565412b878603540da801508ca2484140812b0bae248c053848715821aa40848aaf0d020bc405fc18d017d04ae4d8800282071194461861b090e236c3dc889311821d2c1eb85c30dc6262a073c09b000503362e68ce281731c840ae406b87ea02e45b180e713aa2d140358b5f0d3603340ea81030e922b1c3648763070214140f740cd80d62d7c0738b4513aa04e45b3803116d2465c1b387af1022187c5ad812b16c21474116406b968a27540da813916ce1a1414c806b019904e613880e713aa0c7c5a280f1861a000a073c0b916c6040c86f80f1168a039c4ea81d50cde07ba073c32501cd03c65a2834f01722d8c08190df0b8e1d2407382f507ea06bc1c086c9158e04e428685430a722d6c5b080f102aa1dc43b987f90f5e0e6c616870516ce051c3478b5e827302e45b18103024f1d2486c876282072da44ea802b16a9039e5a28b2f13aa0c0400140b993aa2d1418680b901ce14ac2e340e7806214a45b440cd819a171a05cd06301723bc2066c03116d102e6831803103a9019e56184668093019c0188049017214bc08140b9840e012405c8529019a085457140cd80ce03348de81fe819b46f404140b9933201264c880490a521aa2024c0490172039c066834c81cf143403381bf135d02e62868067037e02e44d788928173012405c80cd8a5e081a05cc0490a1a019c57e82030a2e2c1c09d8af50d3e06fc1d885fd0f020ca47b540499322019c8de88930a1a14740248139082a02e4058813b01ce03343a78b56819b06543d887f50bc22bfc1a983eb238902e61058aee809346f44498049137e02e45704049a37a224c058813b01ce049c02489b70106270423b80cc80931ccc0ca831b00921ec43d98aed15fe20cc40984770c4246aa093c0e715b22b9423b889301060332073c34f024d012634281b5063601246f580e7069e061a033c067055208040fb814d0a3a14d45228a49133628f404b8621036a160c449414d80ce0aa410081f7149a2c444e28ae90a3e1d0c0d58b0703e2025c449868504060d346f5814d21610806033887f148214d457e41f78402019c29a899880cf07dc03386a8842b24d414a8b0880cf089c033420b8bc22c0a033c20b0a620a3c105851f0dd2019c05889bd136a19bc44981390d0a144a033c0670cde0852033c66f15b224b4033807b082a107210ac893063607fa105c1f7148e1d2428690d90403292451e8295123d07fe194800283ef14ac2888523133619bc4498a4908f607dc449899b0d46290c3f98929000507de18d8a3c83e32c1c0588b0083cf128c01141e58dca153a0edc08300050766370808283af215c53a41d586ca171a0d2c497016503261ad80c8832f022468a405d800e01720cac1b50b0d064e19b830a826b006409a4117822e2b1a0bfc60508b905ee2db81f0808f0bd40234171839e193209bc13705ce0b7a0a2c5a3145104e64e089c30bc226da085c727007a064a07cc6fd154500d6225803509110306547802081270b2c43a403d81f2024c060803d00ae05ec01c800b0012001c07381450272042c87b892107f9042e049817b01ce002401c80c1007a015c07c800b028a04e4036810b042a01f40b88dfb204e2ac426280e082e32a341fe413990c604e493d844f0d220ca40b3821e828b2f542cd89168273110418f821f0bbe07e4092817e82170304085803d00ae024a085c039012605ec060803d0012001c132810b11f604e403683ef0afa0854431413980da1a4c2be410b82e208f2049c0390126030c0a284408127024c0608269007a042c48780e08217024c08580f900fa05ec34880c104ca09a40a28039007a47cc337813f07fa0f44010410b828a042a049c1450126042e0418138812705140bd8039012616d4443810b0881024e0bd82f901f20514220803920fa05ec3488465028a00f493d83c912f2024c1b641718c3222220a2c039044a086c2e8817b001a03e40b88ce3028a1d2c03e8bc102f9051606080070012002c006817b0072086c1128171059e1744671819504c203e40cb859b0c5218341c281a50aa2154c0a2812b0a1506960b881970c1a00f416941978072086c0b882250ba2338c00680f9032d065612f860f194e1b341ba8349032a03fa0b8c039044a03e410d85d108ae030413282690072089410d85d102f600340d28613046205c41c241a58072089410d85d1001a065e0be807c8303174422b417f87f6) (ReplayFast.packedGroup 6 0x8bc3d086a10c4501be02d800103c6005403886790986007c1fb8325204e0f74045801704ca4da405d80bd091204d433f8005010d0006000806c805b1e240014001802a02ec05e80ff00b60d7407d81cf00e2007c000831f039249a417c867f011e19f408a83dd07210006000801701fe016c1ae808b175e00b40378254805b022c5d783b1002a01cc05d80bd01fe0e24016801f0b5208fc34f81eb1452074c3c2875524ce3eac42185e8800302ec05e831301fe005403983890116007c6d0800081ff03ec0458baf027a19a433880fb039e007c087926901fe2b440be81cf002a01c40398017072208cc0f391f081ff044c00f810f0cd203ec07f83f7002a01cc038905b002e2ebc05d80bd003e077c2ed81930f12179c0a240ff803e043c93480fb039e0054251867f011e03fc2ed839081ff007c07f41138006043e07d8baf002a02f400f815302e20c7c313801706aa043c1bc80ff0c8d043e02d8baf01f6005c1aa808b0d6a1abc0e7822f0c4a047c24441098fae005a07fc3d5091103ee0458265002d022e02d801500e2007c01780fb0116262c0f483f681f7016c0f6408b80b616ec8f78015003e00bc875820900e61a443b081590cba022a02dc05b0cce02ec05e80fb0dfa0054039807104120aac234801f005e43ac336874701fe00845e0819881ff016c07d80150dc6007c017874702d9019e53b89810502019a07dc01500e6016c33783bb01f5037e0fd801680b7037c02d8673002a01cc80d80fb81f6005a06fc05b0cd602ec05e86fd002a01cc0388209055611a400f802f21d619cc00b800304f20bac808405b802a007c8a480ff005e16ec37e86ef21d605d406f805a81ff005c00a8073077603ee0fd86ff0f7d034e25a803d00fa03ec8a6803101a606240908113021e1f2408480ff261e01b207fc2f501fe083a087c121096a00f407d80d3021e22b2089c121096a01f40188189007a03ec069810f02ee06e40da81b312e6044c39a850d0a7625bc31086bd0dae212c3e684ef092a22b43e44121896a01f4018818907f604840dc81b5036625cc089850d0a7625bc35e862107ce211c424806d1066204c16b4121896a01f4018818907f61ccc08780ef04964a5c24190270f91046608c81890062061429880ef1d790466077852f1d79044e0188189096a46ec089410f807a4792086c5971dcd041e16182b51d1503e65e289bb061a2b72076c11b0ad903261078002818f0074064407f8be6073c086817c803b1adc2db85f70b9607e4083801d005e078c0bd807f00ea031203fc1070d6e01fc2db85f703c6172c2e7802f018e098c1c8815b00d21242063c2b901561d8c93d816680ff1adc2db85f700fe078c50d85cb021e173c2e681d1018e03e417a838d034603b2087c107005e043c06280c781560ae40638166821f122435b81f9020e00742db85f70b96078c0bd874900ea122c2bb41078d6e069207cc6b70b6e17dc01881e281db136c1fd826f0f9103262db809d132902d645e91a680c7050403e934280b30164177405f805e000a000c00117fa262413f84668003017c6318a1d17fa465c3da873900020a2c54940018fba202c031805f18c6000462e829726610006000874b111a219409984650acd018e50e8c6117fa018c02f8c630002465c31f8b5706ce4c643da870b18ba1f744b6842f084644ac5368c4080c728741868bfc80bf28745fe830d184e2ff40188a9306ca01f44c08e9d00c600bc50e82070b120dec5ed805f178e0c7c630873f02a23b02031c06321be064462e806b08ea4002031c07d13023a4202fc12f061a06bc1b28107053e09141cd87050e0e0e740644057a4562eaa017c05f10c200bc35a8430805f017c02b802f01da433c2dd81a30542065c46b405f805e018a02bc02f01da1242017c0ed021e03e424480a7004a00bc02b805f10c2234410f82790e6204c2017c10f0b7603e40768489014e14cc31986d1016a00bc86486ef00d21abc192825310c61e1c16940f98186223c00b40ed8b7603b4319874904ae1d8c076c025021e03b402b90f510b2098410f8279239103b608c80572036003402b90f50dfa03b407c41198c661c04093405b80b6185a087c32904e2222c02b901b001a43d433780ed93160c22059d27b1159021e043808f08c502c60e582b0813b027401280b1003e099481580b3021a07e2059c26504d20cf40928a59016502c604e8025003e126c92280b104ca02ac81587250c26245c17680ed041e23ca076c49b01561c941768025248a007c226820f053502c6245810e813b007c3b1409788822b9404e8afb012e14140764097823229244e08b110e72025c584852d0b31025e00a81191492027457d89c1012e20a44498af315f20e9c97c87b515fe1f34058812a8233046404b8892823304844e0831b06ce465c3d887af106620440248a6e813b270409d8b09012e224c04e90df0c3e2c4204ec9c1012e224c39f8a490092166204bc1190e96025c04e41199612046404b813915f5027657d809d161204ee08c81399382169c9788a49024300c45884119861a270204ecafb013a22340e190d9164a2bcc00a8af902320ec4841800325aa0ab42eb92bf15fd025e57281210e96025a090cae501db27045848745061a00542b8891d1491025e4e091bd0a0a025c86c8a4916222c0c2868316813b))) (q (q (ReplayFast.packedGroup 6 0x9840088a5100b6086c3a581368023089483e88d306d1003e0078001119d003e01786b9001e01e437e850f004a07b48488011092246ec4d7818b00ad004627d8b710345003e24e8e91058a0aec7684005801e001400080c30a3601b423b8475002200bc0118859075a299c53682cd01e228b2008c0010122030c039801115ee071a008c0010122030c0398001054e13341dd400f8002005c061400580024c7c007800500022ebc7de400f801e0ebc0008011005e0a9a008c001003e0ebc0bc801f07ee005400888550036007c1fb8a8d09ae00045338b7314da138c00a801121d607ec1d7823f052209940e3808f14ea0b4433f84ed019600b425a86ff0aa500b60de87830fc20ebc1d281291fd9006e0008a6716e629b454681fb1e460ebc08189f301250046000822a801f00046f9400982360352002c0c30003003c00086ad001e1c9400287190c3a000600787250e4200040ae800f0002011c0198005001200040078047041a07d404b8011071a1a042328083112612a480b8d25107228f40d88ae2801300d400787250e421c6402f801b001200040df91b924f6494c9b481fb04ca028c052862b06f248540168169007e039433b81d9053500d6007865f000a00d435690cc806b00040078047006a089404d86910105011e39287210d5e0574194403580020014007865f006a130c00d80090ea500d639287210cf220fc357869102ba039a007c00100c6003c00280090022000402e82390aa213e4563874d00da296401a402d80360024070400f803600243df4005801e00740048001000a0ff4016812d064100b60078005003a002400083fd0d5e01a418f8921089d0016007832900be006c002802d02de09a2016c00f0652001400e80010171003e016800f03b500b6007805f032219bc03e808d005a1c94007805f0036000404d804726be02243d2927b04c61fa40ec404781361c9408885d5008d00b6007802d00671a44073402d80be0644337874700360024008816f158e098c36386c903ca0b8a007c001264200b402587470cde1aec00780328097031c0008224805b002400087190e421534016804b20221a6c22b87751442088a016c00100121a44356868f04462a346fd802c8097012c02fc02b00360024008800108ca09441fa806b074200c445d81b70b8e23843a0852b0ade20143b986bf00be2cd4364807526ae0d3c92990a310361ff4034829a80eb2dec17d8a711659017e18687fa806b00d46fd405d8036002412a401b804a00bc004800124f6029c00d889d0c06076402e810b12420214493401b8166029c00d805f047e01d425a802f0012000405681fc8167029c00d802f0022119402e80b3012e26dc57891a30e823a441d5803d0e4e48fc576903103c102ce017820c8037017c0178009000203f44d4801a814f0004017822480bf017c1288b7b07420c3417d80b71659006e01780090002006c07e4075805e000403a8025044901d601780110002122405381cd237201d4046c0851d2101d60088489014e073400480f9113a0ec40428ea880c706fc008868880bb06fc00880010d1101260ad879c801b3c3470e84391ded00260088489009200bc02e87c70b7e433c430901b0012003408f8393002212240538001237208845938ce080bb012402087c711a216fc8678861203600341948011005e1224053800100ba087c132873103ae27a202ec00103e60174379866b0dce1dfc0ae8ac680bb05cc1c3404980020104112800320fa01243e390cf1e0e0b0c75e401180da02340e1848700020b1c92980a3016a090c020832f01761d2c00189af00ea004402e88190a76226403188f680eb070c05d80b3011a000405a925300821d2c03a82551782193a05dc001090e02d402082c703f2240403ac25500ea1e6a05ac0010166023411240b38166026c05a85fd090e070c020874b048622642fe89af0b22206412a40b5816601b40468001017602d483e82d5009202f43e38ff6817702cc036808d090e000405d87eb05fd02f62f085e5112502ee036808d090e00043a588c1017637ea05ac74b0d3901d637d80748167000c046c001003a070c24380b3016a1f1c036808d1bf502d600e81c3135e01d40f1824907ae00bc163890100da0a1c3c99376816702cc000801d090e0c940ab8ade816700040e184870e961abc4d780b3158e02d42618377030502d697684b909e202d42b540b38e96070c4d786af0dca02cc26184f513f215aa046d25307b1004640c808d081a08dc41881a70022006408b40bba122170a045c731142d021e2dc893e80e3433c7de406f81d60b84157405b8082338c87a8a1b1315016602c82ec805701b41d0802b02d5008e01783f6800303ec011806f00b6000412481e301162ebc00a8073017602f407080f5011e11fa011cbaf003e0fdc084800100de016c33c808b175e00540388073017a073c011880d01e6023c0704023802e02ec05e85ff039e007c1fb8001064a016c124808b002a01c403981fb045e04fc01180f501ba2322037c05b0002022c5d7801500e201cc05d80bd002e01bc0a9808704ca037c047825481bf4da401181352022012a043c06f0116005c9b480df00b600040f18679002a01cc05d80bd0a8a0e1411787a108fd01be045801726d2037c02d80010cf20054039801f07ee0c940378545070a) (ReplayFast.packedGroup 6 0x660068df8802b00341d140138026005402e40138062004c00c800d006a01b200cc031005e006415e801304a2002c46885df043e16b417a80290e623ac200cc01304a207ac0058027244e1e143aa88d10bbe087c006801b0032097434f812d08aa16043248f4c80330034715801908763d4a00dc3eb0e623d2a009c00d001600f46e1400d801a0014011400d80ae003400e800b043e12840ab801d0016087c695801305b61ad4358400d80ae0014044865d00160894866883f00fe0994015400b800a008c5d7801b001a054c01d832510c60014055809100da105c00c84350872002c53586ff03c647c200dc03b0122105c00c842b0872399c0038000801b024401d80050066006c0d2800d0c92496c001401b813a006a01dc077000a2f2c02e401b800601dc00282c300361d2c17c86bb250a00ec3c4401b80e60004149400f80e6000427d400d8b4217c2004c009248a007410d8056801300245468a670b72221c043832723ee0304813865d098e012425e808f14b100260208087064e17448fa9245001e003422d80090135003e00d8087004a47d4193924507ea01b41c5819b0e461ab400b85b9001e1e3402c82b505863a1a00dc01b008600fc1fa40438e46021c2dc8259001e344201fc0250335006e01280870ba203a4006805504ca47d4193924504a2006c08d83a0807b0af46ec403b91f2051404c403587e2105a008c011043d00c6018807d09961344269802f01c2075c04940318062134c017819f00b900c602780a10099008e134805c803701ac2528492802f005c011866f006201f404f804c802f005c37f866f006201f474e80310cde019a00bc6670cda006c018866f00fa00d401180ef0092005c0048eb6806b00c401a804506ca00fa01ac031006a26ac141899e806b0d945038365007e0a0c4ed401b8cda1b943a3839311321bfc018803503aa0d441b2801b014629a201ac6e50e8e2b1c346839311321bfc333866d0cde00c402e832300fa010c53b82b31d0d008e337804e80372264563811d0462016a00cc005068500560178268801f16dc046400d8d66020a004c09700d9001602e8009001e003431485bb005e009403d800505b2005c00486fb0dde15ec0c68ad7002a404404040158dc61bbc2dd845100be05fa006c1ed0b7618b4305858f019e00143a5800d005e05b402b400d805e00142c781ed019e0be2004c009250a00bc03b8013010a0026002802f004a0be4017801b0005001602e802500ae00bc1128001005e0014037926900c616ec03989f0800b00bc08085bb001a01b40028009002a000450b4009805e0014036800d043a077400083ad012a285a002c06d001a00bc002821d03be1cc454684e109be08a451a86290e990016017801500020fbc1d7800500e20022006c02f0b6a338c2fe80cd080a07e493085d121022ec400c8003033a008c0068774804711945c08306801b00bc04e800d0082026a00cc02f007a008c06b8019006a00040344035860e00ec03883af0069028e17b8002801b0004919400b8376002c00687cb08720af406d400b9c5a382415e8e1c800b0014005406f800a09d201cc03900dd028600280d2813f001408c409b800a03b204bc00502c9025600292cc812700141984091800a0282047c039017d023601c8094810b00140a140838072052203dc039087901e6002820e80ef00141084075800a0622039c005034501a601c80a880c700e4519405f8072158a02ec0050ec5016e01c868a80af00142204053800a120a027c00513ed0136002856c8097001426d404980721dfa023c00520550116002890a807f0014488403b800a123201cc00504ed00d6919806c806728c4083810c802300cc5d780108067000c003801b800a0c42008c005005e004405080c48023001403d802f000e00d400880390af61c6400d819d091e08840178325027e4e4a00dc00500f6084c17a801b01c60c942c683032726218c91681ad006500e6017800500f6084c17a81a90382006c192813f10c600ca00dc02f01890046017800500f6001c01a902b0e9215ec0c5818d031e006c1b580108037001403d8213006200bc8158089064a0bcc32b801b04ca18640924035805e1c9438d80af0af642e40c683252726022409f4033800a01840c483fb0ada027c3e44011a2620c140704007813a001400382f90191001e0198007237a19bc008803b000a01ec3a58211205600bc1c9814f02460cc419e80488067001c0028277023e122a003c011007600e40028007020a01b444f8ee8800f004401d8039000e001403d874b205600cc4d78035007e0874017889f08e500fe0a983c6806b20ec44c839302d900ce00b8011007600e40038005038215d43a5806d006a112c1f980e1005e1aea00bc00509150046002874b205601dc029804d002e15d42d780330d5e00441c984fd060a195a008c005002e15d413b8011023e0e52008c005006601ec10c802f00ee005c027804d00222ebc029803f02c202ba01fc00500da00d61338ee88067001403b8051013a0fda00bc09d0e9642e45d7800500ee014c10880f70e9642e40368a6b002e0612016c0050089008e0029178803f16dc4ca401b8ffa0812000c0010921005e774814b14a90046268815e8017119400581a3143643d2005c6330b7a29744f391c9001e00ec00581a3005e)) (q (ReplayFast.packedGroup 4 0x40368091043e002401280030b9e17dc0028d5b04a900060008003000e007400f4007813a0006003800100da23445d7808b043d001e000800700d90006036800f0002087c00588d10e610006007800d04260684000400f800a0994036802723e60952006c22500de0874002806d004e2ac434b4007802600341f6801480030044000400380ae01b4001801d000e002c00386010005001e0078003063e0bd4030802d002e01340298075001a006c00c80072636012a007c0270052000c01788f90fae1ad40184003800600ac0078021043600d401991f6806b00240114033801e02c40608115006622fc4564033800a0992010c5f50be601dc023821700f20014010803904c9003e007802b800a09a2007c005044a0994048802b00a2011c0378077067a005c019800f0e96230433a8007075900ce0028265044a01441bc937508f2164c2c5803901a2009a007c005027e003a018c2a704aa49cc37b92148057087402b400b80164de2014c00b1445009e0058a28804b002c96440238016474a00dc00b25a10066005924c802b002c77a401380163c02006cf090017015c009800b044a00940048019056a00540068e2b08723d5a00cc009006d00560068396802700c400d801d002600bc0068065003210e400a401b8062004c004800d10a1) (q (ReplayFast.packedGroup 1 0x1b400180910015000e00180090a06008a003c0050002001c004806d0122008a003c0010122087a002c00500da000c0c08001012200a406c8730800b) (ReplayFast.packedGroup 0 0x5d00ae00ac00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29584 : (runProg 6 (evenMask 217) (s29584,get4 s29584 0) p29584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h38 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z982 24),(R (R Z5006 u76 76) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1879 38),(R Z5737 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2700,(R Z6891 u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),(R Z4148 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1191 24),(R Z5147 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2047,(R Z5872 u120 120),Z2047,Z2047⟩,⟨Z3018,Z7097,Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4710 u120 120),Z512,Z512⟩,⟨Z1400,Z5302,Z1400,Z1400⟩,⟨Z2339,(R (R Z6275 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3223,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z732 15),Z4878,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5459 u87 87) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6614,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,Z7670,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1020 u82 82),(R Z5042 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u38 Z1931 38),(R (R Z5765 u100 100) u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2767 38),(R (R (R Z6927 u44 44) u70 70) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4303 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5189,Z1273,Z1273⟩,⟨Z2112,(R (R Z6011 u44 44) u108 108),Z2112,Z2112⟩,⟨(R (R Z3092 u44 44) u58 58),Z7126,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4753 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5321 u87 87),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2358,(R (R Z6432 u44 44) u108 108),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7378 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4910 u76 76) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5492 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,Z7716,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u24 Z1077 24),Z5066,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z1948 38),(R Z5820 u120 120),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2846 127),(R Z6980 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z401 u70 70),Z4454,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u26 Z1300 26),(R Z5216 u87 87),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2167,(R (R (R Z6083 u44 44) u70 70) u108 108),Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4793,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,(R Z5368 u96 96),Z1491,Z1491⟩,⟨Z2384,Z6487,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z7589,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4934 u76 76) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1763 u102 102),(R Z5607 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z6739,Z2594,Z2594⟩,⟨Z3641,Z7752,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z5098 u87 87),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2028,(R Z5850 u120 120),Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R Z7013 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4543 u96 96) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R Z5263 u96 96),Z1375,Z1375⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨(R Z3203 u58 58),(R Z7231 u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z707,Z4833,Z707,Z707⟩,⟨Z1510,(R Z5409 u120 120),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6555,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,Z7643,Z3378,Z3378⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z4962 u76 76) u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1819,(R Z5702 u120 120),Z1819,Z1819⟩,⟨Z2664,(R (R Z6824 u44 44) u108 108),Z2664,Z2664⟩,⟨Z3697,Z7801,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R (R Z5010 u76 76) u96 96),Z986,Z986⟩,⟨Z1913,(R Z5741 u96 96),Z1913,Z1913⟩,⟨(R u113 Z2727 113),(R Z6897 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4196 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1196 24),Z5167,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5947,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z3037 63),Z7104,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4724 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1404,(R Z5307 u120 120),Z1404,Z1404⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4886 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1553,(R (R Z5463 u87 87) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R (R Z7679 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z5048 u76 76) u120 120),Z1044,Z1044⟩,⟨(R u38 Z1935 38),(R Z5774 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2788,(R Z6960 u70 70),Z2788,Z2788⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4326 u87 87) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5195,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2122,Z6019,Z2122,Z2122⟩,⟨(R Z3096 u44 44),(R (R Z7132 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,(R Z4769 u87 87),Z618,Z618⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5325 u87 87),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2362 38),Z6451,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3259 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,(R Z4917 u76 76),Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5503 u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3601,Z7733,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1081,(R Z5070 u120 120),Z1081,Z1081⟩,⟨Z2002,Z5828,Z2002,Z2002⟩,⟨(R u24 Z2872 24),(R Z6988 u70 70),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4510,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5221 u87 87),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2171,(R Z6095 u70 70),Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R Z7181 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R Z4800 u87 87),Z688,Z688⟩,⟨Z1496,(R Z5372 u96 96),Z1496,Z1496⟩,⟨Z2393,(R (R Z6516 u44 44) u108 108),Z2393,Z2393⟩,⟨(R u127 Z3293 127),Z7595,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1772,Z5639,Z1772,Z1772⟩,⟨(R u49 Z2610 49),(R Z6748 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3654,Z7764,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z161,(R Z4040 u120 120),Z161,Z161⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5115,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u38 Z2032 38),Z5855,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u122 Z2994 122),(R Z7018 u70 70),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4550 u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1383,(R Z5267 u96 96),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z6190 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,(R Z7238 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z716,(R (R Z4849 u96 96) u100 100),Z716,Z716⟩,⟨Z1514,(R Z5416 u120 120),Z1514,Z1514⟩,⟨(R Z2475 u44 44),Z6562,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3434,Z7648,Z3434,Z3434⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4980 u76 76) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1825,(R (R Z5711 u96 96) u100 100),Z1825,Z1825⟩,⟨Z2669,Z6846,Z2669,Z2669⟩,⟨Z3708,Z7813,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z5017 u76 76) u100 100),Z990,Z990⟩,⟨(R Z1922 u102 102),(R (R Z5747 u96 96) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4212 u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 Z1200 24),Z5174,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z5970,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3051 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4740 u76 76) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1408 26),(R Z5311 u120 120),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u38 Z2350 38),Z6404,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3241 63),Z7333,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4894,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5471 u87 87) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3506,Z7689,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5053 u76 76),Z1058,Z1058⟩,⟨(R u38 Z1939 38),(R (R Z5780 u100 100) u120 120),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6969 u70 70),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4350 u87 87),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1287,(R Z5205 u120 120),Z1287,Z1287⟩,⟨Z2134,(R Z6042 u70 70),Z2134,Z2134⟩,⟨Z3106,(R (R Z7140 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),Z4777,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,Z5350,Z1470,Z1470⟩,⟨(R u38 Z2366 38),Z6462,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3264,Z7472,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4922 u76 76) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1723 38),(R (R Z5507 u87 87) u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2548 49),(R Z6713 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,Z7742,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1087 24),Z5076,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2009,(R Z5835 u120 120),Z2009,Z2009⟩,⟨Z2880,(R (R (R Z6996 u44 44) u70 70) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z426 1),(R Z4524 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,Z5245,Z1343,Z1343⟩,⟨(R u122 Z2181 122),Z6130,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3165 127),(R Z7215 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R Z4806 u87 87),Z692,Z692⟩,⟨(R u26 Z1501 26),(R Z5377 u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2398 u102 102),Z6535,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3318,(R (R Z7613 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4947 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1789,(R Z5651 u120 120),Z1789,Z1789⟩,⟨(R u113 Z2624 113),Z6767,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3668,Z7774,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4080 u76 76) u96 96),Z173,Z173⟩,⟨(R u24 Z1183 24),(R Z5135 u120 120),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2038,Z5859,Z2038,Z2038⟩,⟨(R u122 Z3005 122),(R (R (R Z7029 u44 44) u70 70) u108 108),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4580 u100 100) u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1392,(R Z5273 u100 100),Z1392,Z1392⟩,⟨Z2319,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2319,Z2319⟩,⟨(R u122 Z3215 122),(R Z7249 u82 82),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4855 u96 96),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u26 Z1518 26),(R (R Z5443 u87 87) u96 96),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2479 u44 44),(R (R Z6582 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3451,(R (R Z7655 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z973,(R Z4987 u76 76),Z973,Z973⟩,⟨Z1834,(R (R Z5715 u96 96) u100 100),Z1834,Z1834⟩,⟨Z2673,Z6861,Z2673,Z2673⟩,⟨Z3715,(R (R Z7824 u44 44) u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,(R Z5032 u76 76),Z1016,Z1016⟩,⟨(R u38 Z1927 38),(R (R Z5751 u96 96) u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2745 113),(R (R Z6910 u70 70) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4266,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1205 24),Z5179,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2090,Z5994,Z2090,Z2090⟩,⟨(R u127 Z3062 127),Z7118,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z568,(R Z4747 u76 76),Z568,Z568⟩,⟨Z1412,(R (R Z5316 u87 87) u96 96),Z1412,Z1412⟩,⟨Z2354,Z6414,Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z7355,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4902 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u24 Z1623 24),(R Z5488 u87 87),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2533 113),Z6667,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3536,(R (R Z7707 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u87 87),(R Z5058 u87 87),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u38 Z1943 38),(R Z5784 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,(R Z6975 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z375,(R Z4362 u87 87),Z375,Z375⟩,⟨(R u26 Z1293 26),(R (R Z5211 u87 87) u96 96),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2143,(R Z6070 u70 70),Z2143,Z2143⟩,⟨Z3115,Z7156,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),Z4783,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,(R (R Z5363 u96 96) u100 100),Z1480,Z1480⟩,⟨Z2377,(R (R Z6476 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z7575,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4929 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5603 u96 96),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z6728 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3620,Z7746,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1091 24),Z5087,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2022,(R Z5844 u120 120),Z2022,Z2022⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7007 u70 70),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4538 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R (R Z5258 u96 96) u100 100),Z1366,Z1366⟩,⟨(R Z2211 u44 44),(R (R Z6151 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3199 u58 58),(R Z7225 u82 82),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z696,(R (R Z4810 u87 87) u120 120),Z696,Z696⟩,⟨(R u26 Z1505 26),Z5399,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6546,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,Z7628,Z3326,Z3326⟩⟩,⟨⟨Z940,(R Z4951 u76 76),Z940,Z940⟩,⟨(R Z1813 u100 100),(R (R Z5669 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3683,(R (R Z7789 u44 44) u108 108),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4116 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1187 24),(R Z5142 u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u38 Z2043 38),Z5865,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u122 (R Z3014 u90 90) 122),(R Z7046 u82 82),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4680,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),(R Z5289 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2329,(R Z6222 u82 82),Z2329,Z2329⟩,⟨Z3219,(R Z7254 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),(R Z4861 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1534,(R (R (R Z5454 u87 87) u96 96) u100 100),Z1534,Z1534⟩,⟨(R Z2502 u108 108),Z6591,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3458,Z7663,Z3458,Z3458⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4999 u76 76) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1843 u44 44),(R (R Z5729 u96 96) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2695 u120 120),(R (R Z6876 u44 44) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3733,(R (R Z7844 u44 44) u108 108),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z983 24),(R (R Z5007 u76 76) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1880 38),(R Z5738 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2707 49),(R Z6893 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4174,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1192 24),(R Z5149 u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2048,Z5883,Z2048,Z2048⟩,⟨(R u63 Z3023 63),Z7098,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4712 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1401,(R Z5304 u120 120),Z1401,Z1401⟩,⟨Z2342,(R (R Z6276 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3227,(R Z7275 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z734 15),Z4879,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5460 u87 87) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6615,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,Z7671,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1021 u88 88),(R Z5043 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1932 38),(R Z5768 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2769 38),(R Z6939 u70 70),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4304 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R Z5190 u120 120),Z1274,Z1274⟩,⟨Z2113,(R (R Z6012 u44 44) u108 108),Z2113,Z2113⟩,⟨(R Z3093 u58 58),Z7128,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4757 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5322 u87 87),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2359 38),Z6434,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3254 127),Z7380,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4911 u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5493 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,(R (R Z7723 u44 44) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1078 24),Z5067,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R Z6982 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4470 u96 96),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1302 26),(R Z5218 u87 87),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u122 Z2168 122),(R (R (R Z6084 u44 44) u70 70) u108 108),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3151 127),Z7168,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4794,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1493,(R Z5369 u96 96),Z1493,Z1493⟩,⟨Z2386,Z6494,Z2386,Z2386⟩,⟨(R u63 Z3273 63),Z7590,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4935 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,(R Z5612 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2597 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3642,(R (R Z7759 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,Z4024,Z152,Z152⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5099 u87 87) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2029,(R Z5851 u120 120),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R Z7014 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4544 u96 96) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R Z5264 u96 96),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R Z6182 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3208 122),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z709,(R Z4835 u120 120),Z709,Z709⟩,⟨(R u26 Z1511 26),(R Z5412 u120 120),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6556,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3395,Z7644,Z3395,Z3395⟩⟩,⟨⟨(R Z965 u87 87),(R (R (R Z4963 u76 76) u87 87) u120 120),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨Z1821,(R Z5705 u120 120),Z1821,Z1821⟩,⟨Z2665,Z6826,Z2665,Z2665⟩,⟨Z3699,(R (R Z7808 u44 44) u108 108),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z987 24),(R (R Z5011 u76 76) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1918 u102 102),(R Z5742 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6898 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4209 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1197 24),Z5168,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5954 u70 70),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3045 127),Z7105,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4733 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1405 26),Z5308,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2347,Z6311,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4889,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5466 u87 87) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6635 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R (R Z7680 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5050 u76 76),Z1046,Z1046⟩,⟨(R u38 Z1936 38),(R Z5775 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2797,(R (R (R Z6966 u44 44) u70 70) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4328 u87 87) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),Z5196,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2128,(R Z6030 u70 70),Z2128,Z2128⟩,⟨(R (R Z3097 u44 44) u58 58),Z7133,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z619 15),Z4771,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1447,(R Z5326 u87 87),Z1447,Z1447⟩,⟨(R u38 Z2363 38),Z6452,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3260 127),Z7445,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4918 u76 76) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5504 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z6684 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3613,(R (R Z7736 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,Z5071,Z1082,Z1082⟩,⟨Z2004,(R Z5829 u120 120),Z2004,Z2004⟩,⟨(R u24 Z2875 24),(R Z6990 u70 70),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z406,(R (R Z4513 u96 96) u100 100),Z406,Z406⟩,⟨(R (R u26 Z1312 26) u58 58),(R Z5236 u96 96),(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R u122 Z2172 122),Z6110,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3162 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,(R Z4801 u87 87),Z689,Z689⟩,⟨Z1497,(R Z5374 u100 100),Z1497,Z1497⟩,⟨(R Z2395 u102 102),Z6519,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3296 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4941 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1783,(R Z5647 u120 120),Z1783,Z1783⟩,⟨(R u113 Z2621 113),(R Z6752 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3656,Z7766,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4062 u76 76) u87 87),Z162,Z162⟩,⟨(R u24 Z1130 24),(R Z5116 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u38 Z2033 38),Z5856,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u122 Z2997 122),(R Z7020 u70 70),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4552 u96 96),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1388,(R Z5269 u100 100),Z1388,Z1388⟩,⟨Z2241,(R Z6192 u82 82),Z2241,Z2241⟩,⟨Z3212,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R Z718 u70 70),(R Z4852 u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1515,(R (R Z5432 u87 87) u96 96),Z1515,Z1515⟩,⟨(R Z2476 u44 44),Z6563,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3436,Z7649,Z3436,Z3436⟩⟩,⟨⟨Z970,(R (R Z4981 u76 76) u100 100),Z970,Z970⟩,⟨Z1828,(R (R Z5712 u96 96) u100 100),Z1828,Z1828⟩,⟨Z2670,(R (R Z6851 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3710,Z7815,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1004,Z1004⟩,⟨Z1923,(R Z5748 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R Z6906 u70 70) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4242 u120 120),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u24 Z1201 24),(R Z5175 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z7114,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4744 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1409 26),Z5312,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2351,Z6406,Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z7336,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4895 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5472 u87 87) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3517,(R (R Z7692 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1059,(R (R Z5054 u76 76) u120 120),Z1059,Z1059⟩,⟨(R u38 Z1940 38),(R Z5781 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6971 u70 70),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4354 u87 87),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1289 26),Z5206,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2135,(R Z6050 u70 70),Z2135,Z2135⟩,⟨(R u122 Z3108 122),Z7142,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4779,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1471,Z5351,Z1471,Z1471⟩,⟨Z2367,Z6466,Z2367,Z2367⟩,⟨(R u63 Z3265 63),Z7567,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4924 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1724 38),(R Z5508 u87 87),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2551 49),(R (R Z6714 u70 70) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3617,(R (R Z7743 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3930 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1088 24),(R Z5077 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2015,Z5839,Z2015,Z2015⟩,⟨(R u49 Z2927 49),(R Z6997 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4528 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5246,Z1355,Z1355⟩,⟨(R u122 Z2182 122),Z6139,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3166 127),(R Z7216 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R Z4807 u87 87),Z693,Z693⟩,⟨Z1502,(R Z5378 u100 100),Z1502,Z1502⟩,⟨(R Z2400 u102 102),Z6538,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3319,(R (R Z7623 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z887,(R Z4948 u76 76),Z887,Z887⟩,⟨Z1791,(R (R Z5653 u96 96) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3672,(R (R Z7777 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z179,(R Z4106 u76 76),Z179,Z179⟩,⟨(R u24 Z1184 24),(R (R Z5138 u96 96) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2040,(R Z5861 u120 120),Z2040,Z2040⟩,⟨(R u122 Z3008 122),(R Z7032 u70 70),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z492,(R Z4588 u100 100),Z492,Z492⟩,⟨Z1393,(R (R Z5274 u100 100) u120 120),Z1393,Z1393⟩,⟨Z2326,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2326,Z2326⟩,⟨(R u122 Z3216 122),(R Z7250 u82 82),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4856 u96 96) u120 120),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u26 Z1519 26),(R (R Z5444 u87 87) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2494,(R (R Z6583 u44 44) u108 108),Z2494,Z2494⟩,⟨Z3452,Z7657,Z3452,Z3452⟩⟩,⟨⟨Z974,(R (R Z4988 u76 76) u120 120),Z974,Z974⟩,⟨Z1837,(R (R Z5716 u96 96) u100 100),Z1837,Z1837⟩,⟨Z2682,(R (R Z6864 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3716,(R (R Z7825 u44 44) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5033 u76 76) u120 120),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u38 Z1928 38),(R Z5752 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2753,(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z268,(R Z4270 u96 96),Z268,Z268⟩,⟨(R u24 Z1208 24),Z5183,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2096,Z5998,Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z7120,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,(R (R Z4748 u76 76) u120 120),Z579,Z579⟩,⟨Z1413,(R (R Z5317 u87 87) u100 100),Z1413,Z1413⟩,⟨Z2355,Z6422,Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4904 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,(R Z5489 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,Z7710,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z5061,Z1074,Z1074⟩,⟨(R u38 Z1944 38),(R (R Z5786 u100 100) u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),(R (R (R Z6977 u44 44) u70 70) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z386,(R Z4366 u87 87),Z386,Z386⟩,⟨(R u26 Z1294 26),(R (R Z5212 u87 87) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2145,(R Z6071 u70 70),Z2145,Z2145⟩,⟨(R Z3122 u108 108),Z7159,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4784 u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,(R Z5365 u96 96),Z1481,Z1481⟩,⟨Z2378,Z6478,Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z7576,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4930 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5604 u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6729 u70 70),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3632,Z7748,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4007 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1092 24),(R (R Z5091 u87 87) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2024,Z5846,Z2024,Z2024⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7009 u70 70),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4540 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5260 u96 96),Z1369,Z1369⟩,⟨(R Z2212 u44 44),(R (R Z6152 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3200 u58 58),(R Z7227 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z697,(R Z4811 u87 87),Z697,Z697⟩,⟨(R u26 Z1506 26),(R Z5400 u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6550 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,Z7630,Z3328,Z3328⟩⟩,⟨⟨Z941,(R (R (R Z4955 u76 76) u87 87) u96 96),Z941,Z941⟩,⟨(R Z1814 u100 100),(R Z5690 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6816,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3684,Z7792,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4130 u87 87),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1188 24),(R Z5144 u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u38 Z2044 38),(R Z5866 u120 120),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u122 (R Z3015 u90 90) 122),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4684 u120 120),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z5295 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2330,(R Z6226 u82 82),Z2330,Z2330⟩,⟨(R u122 Z3220 122),(R Z7255 u82 82),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4863 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1535,(R (R Z5456 u87 87) u96 96),Z1535,Z1535⟩,⟨(R Z2503 u108 108),(R (R Z6610 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3460,Z7665,Z3460,Z3460⟩⟩,⟨⟨Z978,(R (R (R Z5002 u76 76) u96 96) u100 100),Z978,Z978⟩,⟨(R Z1844 u44 44),(R Z5730 u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6881,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3735,(R (R Z7846 u44 44) u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R (R Z5008 u76 76) u96 96),Z984,Z984⟩,⟨Z1897,(R Z5739 u96 96),Z1897,Z1897⟩,⟨(R u49 Z2713 49),(R Z6894 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1193 24),(R Z5153 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2050,Z5911,Z2050,Z2050⟩,⟨(R u63 Z3024 63),Z7100,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4714,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1402,Z5305,Z1402,Z1402⟩,⟨Z2343,Z6298,Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z7276 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4880 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z6622,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3489,(R (R Z7673 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5044 u76 76) u120 120),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1933 38),(R Z5770 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u38 Z2773 38),(R (R (R Z6941 u44 44) u70 70) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4318 u87 87),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R Z5191 u120 120),Z1277,Z1277⟩,⟨Z2115,Z6014,Z2115,Z2115⟩,⟨(R (R Z3094 u44 44) u58 58),Z7129,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z590 u44 44),Z4761,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5323 u87 87),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2360,Z6438,Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4915 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5496 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3589,(R (R Z7724 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1079 24),Z5068,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1978,Z5824,Z1978,Z1978⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6984 u70 70),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4472 u96 96),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1305 26),(R (R Z5219 u87 87) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2169,(R Z6086 u70 70),Z2169,Z2169⟩,⟨(R u127 Z3152 127),Z7170,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4795,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1494,(R (R Z5370 u96 96) u120 120),Z1494,Z1494⟩,⟨Z2387,Z6503,Z2387,Z2387⟩,⟨(R u63 Z3274 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,(R Z5615 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2598 49),Z6745,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3644,(R (R Z7760 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z156,Z4034,Z156,Z156⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5100 u87 87),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨(R u113 Z2958 113),(R Z7016 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R Z4546 u96 96),Z455,Z455⟩,⟨Z1381,(R (R Z5265 u96 96) u120 120),Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R Z6184 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3209 122),(R Z7235 u82 82),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z710,(R Z4838 u96 96),Z710,Z710⟩,⟨(R u26 Z1512 26),Z5414,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6558,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,Z7645,Z3432,Z3432⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4964 u76 76) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1822,(R (R Z5709 u96 96) u100 100),Z1822,Z1822⟩,⟨Z2666,(R (R Z6834 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3701,(R (R Z7809 u44 44) u108 108),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z988 24),(R (R Z5013 u76 76) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1919 u102 102),(R (R Z5744 u96 96) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6899 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4210 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1198 24),(R Z5169 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5958,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z3049 127),Z7107,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4734 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1406 26),Z5309,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2348,(R (R Z6330 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z7288 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4891 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5469 u87 87) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,Z7683,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,(R (R Z5051 u76 76) u120 120),Z1048,Z1048⟩,⟨(R u38 Z1937 38),(R (R Z5776 u100 100) u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6967 u70 70),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z353,(R (R Z4330 u87 87) u100 100),Z353,Z353⟩,⟨(R Z1285 u90 90),(R Z5197 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2130,(R Z6031 u70 70),Z2130,Z2130⟩,⟨(R u122 Z3099 122),Z7134,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4773 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1452,(R Z5341 u96 96),Z1452,Z1452⟩,⟨Z2364,Z6454,Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4920 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5505 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z6695,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3614,Z7739,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,Z5072,Z1083,Z1083⟩,⟨Z2006,Z5831,Z2006,Z2006⟩,⟨(R u24 Z2877 24),(R Z6993 u70 70),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4514 u96 96) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u26 Z1314 26) u58 58),Z5239,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u122 Z2179 122),Z6123,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3163 127),(R Z7185 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R (R Z4802 u87 87) u96 96),Z690,Z690⟩,⟨Z1499,(R Z5375 u100 100),Z1499,Z1499⟩,⟨(R Z2396 u102 102),Z6527,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7603,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4944 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1786,Z5648,Z1786,Z1786⟩,⟨(R u113 Z2622 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3658,(R (R Z7771 u44 44) u108 108),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z164,(R Z4070 u76 76),Z164,Z164⟩,⟨(R u24 Z1135 24),(R Z5124 u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2035,(R Z5857 u120 120),Z2035,Z2035⟩,⟨(R u122 Z3002 122),(R (R (R Z7027 u44 44) u70 70) u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z472,(R Z4574 u100 100),Z472,Z472⟩,⟨Z1389,(R Z5271 u100 100),Z1389,Z1389⟩,⟨Z2295,(R Z6194 u82 82),Z2295,Z2295⟩,⟨Z3213,(R Z7246 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R Z719 u70 70),(R Z4853 u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1516,(R (R Z5433 u87 87) u100 100),Z1516,Z1516⟩,⟨(R Z2477 u44 44),Z6564,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,Z7650,Z3437,Z3437⟩⟩,⟨⟨(R u24 Z971 24),(R Z4984 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1830,(R (R Z5713 u96 96) u100 100),Z1830,Z1830⟩,⟨Z2671,(R (R Z6858 u44 44) u108 108),Z2671,Z2671⟩,⟨Z3712,Z7821,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R (R Z5019 u76 76) u100 100),Z1005,Z1005⟩,⟨(R u38 Z1925 38),(R Z5749 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2743 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4244 u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1202 24),Z5177,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2084,Z5990,Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z7115,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4745 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1410 26),(R Z5314 u87 87),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2352,Z6408,Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4898 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5481 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6659,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3519,Z7695,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u87 87),(R (R Z5055 u76 76) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u38 Z1941 38),(R Z5782 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2804 u102 102),(R Z6972 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4358 u87 87) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1290 26),(R Z5209 u87 87),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2136,(R Z6054 u70 70),Z2136,Z2136⟩,⟨(R u122 Z3110 122),Z7150,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4780,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z5352 u96 96),Z1478,Z1478⟩,⟨(R u38 Z2368 38),(R (R Z6474 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3266 63),Z7571,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4926 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1725 38),(R (R Z5598 u96 96) u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2568 113),(R Z6720 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3618,Z7744,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3990 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1089 24),Z5081,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2016,(R Z5840 u120 120),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6999 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4532 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5247 u96 96),Z1356,Z1356⟩,⟨(R Z2184 u108 108),Z6144,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3177,(R Z7220 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z694,(R Z4808 u87 87),Z694,Z694⟩,⟨Z1503,(R (R Z5379 u100 100) u120 120),Z1503,Z1503⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨Z3320,(R (R Z7624 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z917,(R (R Z4949 u76 76) u120 120),Z917,Z917⟩,⟨Z1808,(R (R Z5660 u96 96) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6776,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R (R Z7787 u44 44) u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4110 u76 76) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1185 24),(R Z5140 u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u38 Z2041 38),(R Z5863 u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u122 Z3012 122),(R Z7034 u70 70),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z503,Z4658,Z503,Z503⟩,⟨Z1394,(R Z5276 u100 100),Z1394,Z1394⟩,⟨Z2327,(R Z6218 u82 82),Z2327,Z2327⟩,⟨Z3217,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R Z723 u70 70),(R Z4857 u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1520,(R Z5447 u87 87),Z1520,Z1520⟩,⟨Z2495,(R (R Z6584 u44 44) u108 108),Z2495,Z2495⟩,⟨Z3454,Z7660,Z3454,Z3454⟩⟩,⟨⟨(R u24 Z975 24),(R Z4989 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1840 u44 44),(R Z5727 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2688,(R (R Z6874 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3719,Z7828,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5039 u76 76) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u38 Z1929 38),(R Z5762 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2756 38),(R (R Z6913 u70 70) u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z300,(R Z4272 u96 96),Z300,Z300⟩,⟨Z1235,Z5186,Z1235,Z1235⟩,⟨Z2105,Z6006,Z2105,Z2105⟩,⟨Z3068,(R (R Z7123 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z586,(R Z4749 u76 76),Z586,Z586⟩,⟨Z1414,(R Z5319 u87 87),Z1414,Z1414⟩,⟨(R u38 Z2356 38),Z6426,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3251 127),Z7363,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4905 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1659,(R Z5490 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3566,(R (R Z7713 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R Z5062 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u38 Z1945 38),(R (R Z5787 u100 100) u120 120),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2815 63),(R Z6978 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z397,(R Z4426 u96 96),Z397,Z397⟩,⟨(R u26 Z1296 26),(R Z5214 u87 87),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6076 u70 70),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3127 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4788 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,(R Z5366 u96 96),Z1482,Z1482⟩,⟨Z2380,Z6482,Z2380,Z2380⟩,⟨(R u63 Z3270 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4931 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5605 u96 96) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),(R Z6731 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3633,(R (R Z7749 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z5092 u87 87) u100 100),Z1095,Z1095⟩,⟨Z2025,(R Z5847 u120 120),Z2025,Z2025⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4541 u96 96) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R Z5261 u96 96),Z1370,Z1370⟩,⟨(R Z2214 u44 44),Z6155,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3201,(R Z7228 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z703,(R Z4812 u87 87),Z703,Z703⟩,⟨(R u26 Z1507 26),Z5404,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6551 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R (R Z7638 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z951,(R (R (R Z4956 u76 76) u87 87) u100 100),Z951,Z951⟩,⟨(R Z1815 u100 100),Z5694,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6819,Z2645,Z2645⟩,⟨Z3686,(R (R Z7798 u44 44) u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4142,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1189 24),(R (R Z5145 u96 96) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u38 Z2045 38),(R Z5869 u120 120),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7051 u82 82),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R Z510 u90 90),Z4694,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),Z5297,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2331,Z6255,Z2331,Z2331⟩,⟨(R u122 Z3221 122),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4864 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1536,(R (R Z5457 u87 87) u96 96),Z1536,Z1536⟩,⟨Z2504,(R (R Z6611 u44 44) u108 108),Z2504,Z2504⟩,⟨Z3463,(R (R Z7668 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z979,(R (R Z5004 u76 76) u96 96),Z979,Z979⟩,⟨Z1871,(R (R Z5735 u96 96) u120 120),Z1871,Z1871⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6884 u70 70) u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R (R (R Z5009 u76 76) u96 96) u120 120),Z985,Z985⟩,⟨Z1911,(R (R Z5740 u96 96) u120 120),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R (R (R Z6896 u44 44) u70 70) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4194 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1195 24),(R (R Z5154 u100 100) u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2065,Z5915,Z2065,Z2065⟩,⟨(R u63 Z3025 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4722 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1403,Z5306,Z1403,Z1403⟩,⟨Z2344,Z6302,Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4884,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5462 u87 87) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7678 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5047 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1934 38),(R (R Z5771 u100 100) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2775,(R Z6944 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z335 79),(R Z4322 u87 87),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R Z5193 u87 87),Z1280,Z1280⟩,⟨Z2121,Z6018,Z2121,Z2121⟩,⟨(R (R Z3095 u44 44) u58 58),Z7130,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4765 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5324 u87 87) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2361,Z6442,Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4916 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5500 u87 87) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R (R Z6682 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3593,Z7730,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1080 24),Z5069,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2001,(R Z5825 u120 120),Z2001,Z2001⟩,⟨Z2871,(R (R (R Z6987 u44 44) u70 70) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z404 u88 88),(R Z4502 u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u26 Z1310 26) u58 58),(R Z5220 u87 87),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u122 Z2170 122),(R Z6094 u70 70),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3153 127),(R Z7176 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R Z4796 u120 120),Z671,Z671⟩,⟨Z1495,(R Z5371 u96 96),Z1495,Z1495⟩,⟨Z2390,(R (R Z6514 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z7594,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4937 u76 76) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1771,(R Z5635 u120 120),Z1771,Z1771⟩,⟨(R u49 Z2609 49),Z6746,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3652,(R (R Z7761 u44 44) u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z159,(R Z4038 u120 120),Z159,Z159⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z5101 u87 87),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u38 Z2031 38),(R Z5854 u120 120),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u122 Z2992 122),(R (R (R Z7017 u44 44) u70 70) u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z459,(R Z4548 u96 96),Z459,Z459⟩,⟨Z1382,(R Z5266 u96 96),Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R Z6186 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3210 122),(R Z7236 u82 82),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z713,(R Z4846 u120 120),Z713,Z713⟩,⟨(R u26 Z1513 26),(R Z5415 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2454,Z6559,Z2454,Z2454⟩,⟨Z3433,(R (R Z7647 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z967,(R (R Z4965 u76 76) u87 87),Z967,Z967⟩,⟨Z1824,(R (R Z5710 u96 96) u100 100),Z1824,Z1824⟩,⟨Z2667,(R (R Z6843 u44 44) u108 108),Z2667,Z2667⟩,⟨Z3707,(R (R Z7810 u44 44) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z989 24),(R (R Z5016 u76 76) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1920 u102 102),(R Z5745 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6902 u70 70) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4211 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1199 24),Z5173,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5962 u82 82),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 Z3050 127),Z7111,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4736 u76 76) u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),(R Z5310 u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2349,Z6335,Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R Z7290 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4893,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5470 u87 87) u100 100) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6648,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,Z7685,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1057,(R Z5052 u76 76),Z1057,Z1057⟩,⟨(R u38 Z1938 38),(R Z5779 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2801 u120 120),(R Z6968 u70 70),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4332 u87 87) u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1286 u90 90),Z5204,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2133,(R (R Z6034 u70 70) u82 82),Z2133,Z2133⟩,⟨(R u122 Z3101 122),Z7135,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4774 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,(R Z5349 u120 120),Z1468,Z1468⟩,⟨(R u38 Z2365 38),Z6458,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3263 127),(R (R Z7469 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4921 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R (R Z5506 u87 87) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6696,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,Z7741,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1086,(R Z5073 u87 87),Z1086,Z1086⟩,⟨Z2007,(R Z5832 u120 120),Z2007,Z2007⟩,⟨(R u24 Z2878 24),(R Z6994 u70 70),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4516 u96 96) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5244 u120 120),Z1341,Z1341⟩,⟨Z2180,Z6126,Z2180,Z2180⟩,⟨(R u127 Z3164 127),(R Z7195 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R (R Z4803 u87 87) u100 100),Z691,Z691⟩,⟨Z1500,(R Z5376 u100 100),Z1500,Z1500⟩,⟨Z2397,Z6534,Z2397,Z2397⟩,⟨Z3317,Z7610,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4945 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1788,(R Z5650 u120 120),Z1788,Z1788⟩,⟨(R u113 Z2623 113),(R Z6761 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3665,Z7772,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4078 u76 76) u96 96),Z165,Z165⟩,⟨Z1155,(R Z5127 u96 96),Z1155,Z1155⟩,⟨Z2036,Z5858,Z2036,Z2036⟩,⟨(R u122 Z3003 122),(R (R (R Z7028 u44 44) u70 70) u108 108),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4578 u100 100) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1390,(R Z5272 u100 100),Z1390,Z1390⟩,⟨Z2318,(R Z6203 u82 82),Z2318,Z2318⟩,⟨(R u122 Z3214 122),(R Z7248 u82 82),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z720,(R Z4854 u96 96),Z720,Z720⟩,⟨(R u26 Z1517 26),(R (R Z5440 u87 87) u120 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2478,Z6570,Z2478,Z2478⟩,⟨Z3439,Z7653,Z3439,Z3439⟩⟩,⟨⟨Z972,(R Z4986 u76 76),Z972,Z972⟩,⟨Z1831,(R (R (R Z5714 u96 96) u100 100) u120 120),Z1831,Z1831⟩,⟨Z2672,Z6860,Z2672,Z2672⟩,⟨Z3713,(R (R Z7823 u44 44) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R (R Z5020 u76 76) u100 100),Z1006,Z1006⟩,⟨(R u38 Z1926 38),(R (R Z5750 u96 96) u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2744 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4254 u87 87),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u24 Z1203 24),Z5178,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2089,Z5991,Z2089,Z2089⟩,⟨(R u127 Z3061 127),Z7116,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4746 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1411,(R Z5315 u87 87),Z1411,Z1411⟩,⟨(R u38 Z2353 38),Z6410,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3248 127),Z7340,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4901 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u24 Z1617 24),(R (R Z5485 u87 87) u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R (R Z7700 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u87 87),Z5057,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R u38 Z1942 38),(R (R Z5783 u100 100) u120 120),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6974 u70 70),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4360 u87 87) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1291 26),(R Z5210 u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2141,(R Z6062 u70 70),Z2141,Z2141⟩,⟨(R u122 Z3112 122),(R (R Z7153 u44 44) u108 108),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4781 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,(R Z5360 u120 120),Z1479,Z1479⟩,⟨Z2375,(R (R Z6475 u44 44) u108 108),Z2375,Z2375⟩,⟨(R u63 Z3267 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4927 u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1736,(R Z5602 u96 96),Z1736,Z1736⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R (R Z6726 u44 44) u70 70) u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3619,Z7745,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3992 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1090 24),(R Z5085 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2019,Z5843,Z2019,Z2019⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z7004 u44 44) u70 70) u108 108),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4536 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5255 u120 120),Z1364,Z1364⟩,⟨Z2189,(R (R Z6150 u44 44) u108 108),Z2189,Z2189⟩,⟨(R Z3198 u58 58),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z695,(R Z4809 u87 87),Z695,Z695⟩,⟨Z1504,(R Z5394 u120 120),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6542,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R (R Z7625 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z939,(R Z4950 u76 76),Z939,Z939⟩,⟨(R Z1812 u100 100),(R Z5661 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,(R (R Z7788 u44 44) u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4112 u76 76) u120 120),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1186 24),(R Z5141 u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u38 Z2042 38),Z5864,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z7040 u82 82),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4678,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),Z5288,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2328,(R Z6219 u82 82),Z2328,Z2328⟩,⟨Z3218,(R Z7253 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z726 15),(R Z4858 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1524,(R (R Z5451 u87 87) u120 120),Z1524,Z1524⟩,⟨(R Z2501 u108 108),Z6588,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3456,(R (R Z7662 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4991 u76 76) u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1841,(R Z5728 u96 96),Z1841,Z1841⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6875 u44 44) u108 108),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3721,(R (R Z7843 u44 44) u108 108),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5040 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u38 Z1930 38),(R Z5764 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 Z2765 38),(R (R Z6915 u70 70) u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4302 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1236 26),(R Z5187 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2110,(R (R Z6010 u44 44) u108 108),Z2110,Z2110⟩,⟨Z3071,Z7124,Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),Z4751,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1429,(R Z5320 u87 87),Z1429,Z1429⟩,⟨(R u38 Z2357 38),(R (R Z6430 u44 44) u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3252 127),(R (R Z7365 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4906 u76 76) u87 87),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5491 u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3572,Z7715,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3868,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1076,(R Z5063 u100 100),Z1076,Z1076⟩,⟨(R u38 Z1946 38),Z5819,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2826 63),(R Z6979 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4428 u96 96),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1299 26),(R Z5215 u87 87),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R (R Z6082 u44 44) u70 70) u108 108),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u63 Z3128 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4792,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,(R Z5367 u96 96),Z1490,Z1490⟩,⟨Z2381,Z6486,Z2381,Z2381⟩,⟨(R u63 Z3271 63),Z7584,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4932 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1762 u100 100),(R Z5606 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6738,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3639,Z7750,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,(R Z4010 u100 100),Z139,Z139⟩,⟨Z1111,(R Z5095 u87 87),Z1111,Z1111⟩,⟨Z2027,Z5849,Z2027,Z2027⟩,⟨(R u113 Z2952 113),(R Z7012 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4542 u96 96) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R Z5262 u96 96),Z1371,Z1371⟩,⟨Z2229,Z6163,Z2229,Z2229⟩,⟨(R Z3202 u58 58),(R Z7229 u82 82),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z704,(R Z4827 u96 96),Z704,Z704⟩,⟨Z1509,(R Z5405 u120 120),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6552 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,Z7639,Z3357,Z3357⟩⟩,⟨⟨Z952,(R (R Z4959 u76 76) u87 87),Z952,Z952⟩,⟨Z1817,(R Z5699 u120 120),Z1817,Z1817⟩,⟨Z2647,Z6820,Z2647,Z2647⟩,⟨Z3688,Z7799,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z194,(R Z4146 u96 96),Z194,Z194⟩,⟨(R u24 Z1190 24),(R Z5146 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u38 Z2046 38),(R Z5870 u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u122 (R Z3017 u90 90) 122),Z7096,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4696,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1399,(R Z5300 u120 120),Z1399,Z1399⟩,⟨Z2338,(R (R Z6274 u44 44) u108 108),Z2338,Z2338⟩,⟨(R u122 Z3222 122),(R Z7270 u82 82),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4865 u100 100) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1546,(R (R Z5458 u87 87) u96 96),Z1546,Z1546⟩,⟨(R Z2505 u108 108),(R (R Z6612 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3465,Z7669,Z3465,Z3465⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z5005 u76 76) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1873 38),(R Z5736 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z6889 u70 70),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29584 ok29584)
