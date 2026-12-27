import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 7305793459875714990136) (lf 57349)) (node (lf 1466531) (lf 7084360451406527102992) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 981883682867068980) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820872) (lf 7231754255613330292744) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109960827576454) (lf 3473761) (lf 9003002007648207601732) (lf 109960827576454)) (node (lf 1581201) (lf 1008901980485435416) (lf 1581201) (lf 1581201)) (node (lf 53331750412305) (lf 8855446067257749012544) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 891787499989942280) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 95668450738200) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 131949449314328) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839069209) (lf 8855419057754612645974) (lf 5839069209) (lf 5839069209)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 105561169879104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900736126696718364) (lf 7084360467899201519662) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1827023) (lf 93464864358442) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 8707691956389057855526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3293509) (lf 8707773031077955321912) (lf 1597579)) (node (lf 466983) (lf 864770301345923088) (lf 466983) (lf 466983)) (node (lf 13490487432) (lf 1080963973643927606) (lf 13490487432) (lf 13490487432)) (node (lf 9224444023324234301610) (lf 9002677715489687502856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3285391) (lf 1062970465587003472) (lf 13624500363)) (node (lf 102816619585683) (lf 900819985864507416) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020456222074355730) (lf 109959216529480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 9003074032256896827400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944596496389) (lf 138549404860440) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 7084369465202851627036) (lf 66524279136281) (lf 66524279136281)) (node (lf 104575551798932480008470554) (lf 1135039055815180400) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719085) (lf 9002839851673342902292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 123156241842260) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 1008901980485746734) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 6979838012) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 990883183661285414) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 909834881834975292) (lf 10000375941)) (node (lf 1342130966965346314) (lf 1008885487811330064) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 15906463941) (lf 8265105217603160948794) (lf 15906463941) (lf 15906463941)) (node (lf 1974509) (lf 765686708812726280) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 3473785) (lf 10537246853) (lf 10537246853)) (node (lf 7852171315) (lf 1135012667535654936) (lf 7852171315) (lf 7852171315)) (node (lf 64327135158341) (lf 1008919572671791182) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908639412) (lf 9002758782482003574796) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 98966516703364) (lf 864790095440904244) (lf 98966516703364) (lf 98966516703364)) (node (lf 12886417588) (lf 7600959364060951412764) (lf 12886417588) (lf 12886417588)) (node (lf 53332555817045) (lf 105012488110088) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 945837292588253204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 1135030262339436640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 7600923348458071916596) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 990900776048754758) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 909820588183748650) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3227993) (lf 115455700910140) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 837755296490422296) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523139655) (lf 8043708263219759530048) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 9002839845076273135624) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 105564055560256) (lf 13892706439) (lf 13892706439)) (node (lf 101167217918100) (lf 119852807913496) (lf 101167217918100) (lf 101167217918100)) (node (lf 65426780905495) (lf 9298239990318203011150) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 891789697402585100) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 927843788759089210) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 981870486714220572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353243) (lf 882786897200971796) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 801731997163995174) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830173) (lf 1080943082922508304) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 8043708256622689763380) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 129749620613200) (lf 7986798631) (lf 7986798631)) (node (lf 3260715) (lf 1062947375842558002) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 882806689014251576) (lf 90119)) (node (lf 1368103) (lf 8264952072126085890064) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9298239976024551850036) (lf 7047028805) (lf 7047028805)) (node (lf 7315742795) (lf 6124985639985762959368) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812045835) (lf 3309923) (lf 909835983359918150) (lf 1812045835)) (node (lf 1466419) (lf 864790088797028376) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 9298239982621621616704) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 9002920909869565952008) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 105564055535640) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 783712102706954268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256153) (lf 1008923972329013334) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366109) (lf 801722102901522452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 1008916278633300040) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 7084387489496965791790) (lf 516143) (lf 516143)) (node (lf 141302345474209) (lf 97860763222066) (lf 141302345474209) (lf 141302345474209)) (node (lf 3285391) (lf 91264834306086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3227975) (lf 1062950674377605176) (lf 872488965)) (node (lf 7046897703) (lf 8043681215233716191248) (lf 7046897703) (lf 7046897703)) (node (lf 12175328513094792527882) (lf 1008906380142968886) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 747672308961034248) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206973497100812292) (lf 3482023) (lf 1099008059235991632) (lf 1206973497100812292)) (node (lf 8929061901273753084066) (lf 100063611633688) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970954113218) (lf 8265123239698251857992) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389300) (lf 666609714691473420) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 837755298235498524) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439179) (lf 747672311309844488) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975724) (lf 1062930883168141332) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 990879889489084564) (lf 13087211604) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 614467) (lf 8265123225404600696878) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 134148203733052) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 990883184466690086) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3244369) (lf 107759119401020) (lf 1105927)) (node (lf 12550758539) (lf 963849493148254224) (lf 12550758539) (lf 12550758539)) (node (lf 15906463885) (lf 1080966173204283450) (lf 15906463885) (lf 15906463885)) (node (lf 2072813) (lf 801715505831755784) (lf 2072813) (lf 2072813))) (node (node (lf 1140973575) (lf 3375485) (lf 1140973575) (lf 1140973575)) (node (lf 64325524332597) (lf 981894675969933336) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499029) (lf 8265105228598277226574) (lf 7852499029) (lf 7852499029)) (node (lf 7986798647) (lf 7453313345080875483148) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659591) (lf 98966986227764) (lf 5838659591) (lf 5838659591)) (node (lf 33539064422427) (lf 8265042150715703230492) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398294557) (lf 1098953083654496264) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105567) (lf 9003074038853966594068) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 702640708586242064) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 8855301945472603127860) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 1098987168514957382) (lf 893029) (lf 893029)) (node (lf 3178789) (lf 882798992432857130) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1140924421) (lf 3391835) (lf 129749620686908) (lf 1140924421)) (node (lf 11142328850567594819598) (lf 85767544340504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131405532717255) (lf 9298086860234290741312) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 74772159889416) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 810737552788455440) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152566751380) (lf 138546787287064) (lf 134152566751380) (lf 134152566751380)) (node (lf 999917328870719638) (lf 117655797940308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 1098955282677825548) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 1134992876326518812) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 1062930883168428052) (lf 15101304989) (lf 15101304989)) (node (lf 8658034785) (lf 8117369124431514189862) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346513) (lf 6862891436130552741904) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 9298086853637220974644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1098993765584724050) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 9002893911361545863218) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 891813886658396216) (lf 1106053)) (node (lf 100617059360903) (lf 7379517363785671557136) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416009) (lf 837769594302578742) (lf 5436416009) (lf 5436416009)) (node (lf 16846266603) (lf 7231790284410349322248) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 3228009) (lf 945864780378947654) (lf 9597722763)) (node (lf 32439284424723) (lf 963869282075574296) (lf 32439284424723) (lf 32439284424723)) (node (lf 12396716465226540187664) (lf 8265069196502723313736) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880243) (lf 1098953083654373384) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 117658683621400) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 7379508363183486566428) (lf 3825655861) (lf 3825655861)) (node (lf 8120967241) (lf 8855446081551400173658) (lf 8120967241) (lf 8120967241)) (node (lf 114852675792889672658419804) (lf 828743699323617300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85835946946058649289785356) (lf 113260637093966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 864786791604420654) (lf 1564847) (lf 1564847)) (node (lf 140752589668512) (lf 1062947375842844722) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326217) (lf 1098969576328626214) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3195211) (lf 9002956965054864048184) (lf 106501)) (node (lf 860169) (lf 927820693713305616) (lf 860169) (lf 860169)) (node (lf 15772278987) (lf 864793388674187322) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441600868452) (lf 7748380183268449107976) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731940491) (lf 3277173) (lf 1099008059235991656) (lf 9731940491)) (node (lf 1482805) (lf 1135009369000722456) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 8855446071655795523656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187076642734132) (lf 6567788564747913576460) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840616371454885892) (lf 981874339434151964) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 9297996768450533867548) (lf 8120705081) (lf 8120705081)) (node (lf 121510733373595) (lf 882780300131205128) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204256988) (lf 8117450179329202356244) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 117660831383638) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 945863680263340100) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1098969576328986662) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 111056043720764) (lf 10134560903)) (node (lf 1400973) (lf 8855446040869469945872) (lf 1400973) (lf 1400973)) (node (lf 15906611341) (lf 900825484228100160) (lf 15906611341) (lf 15906611341)) (node (lf 7449927727) (lf 7231952413996934955016) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154239495) (lf 3539325) (lf 3154239495) (lf 3154239495)) (node (lf 4094074901) (lf 1135017065582231576) (lf 4094074901) (lf 4094074901)) (node (lf 7852433429) (lf 8265123242996786741326) (lf 7852433429) (lf 7852433429)) (node (lf 16577781943) (lf 9002839847275296391180) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665754) (lf 927827290783072284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 891789698409218060) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 7231889380094826070054) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 837748699420622864) (lf 1826971) (lf 1826971)) (node (lf 98531217821732469624815622) (lf 900818887158333492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 111057654505546) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 828760191998033970) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899151881) (lf 3178845) (lf 891820485338775620) (lf 4899151881)) (node (lf 11745419407) (lf 85769960259608) (lf 11745419407) (lf 11745419407)) (node (lf 999912930287337614) (lf 105561170018368) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577312605488510992464) (lf 1098953083654209544) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512728588) (lf 900809545336029200) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855654) (lf 117655797940248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272597) (lf 1135026961187029076) (lf 6510272597) (lf 6510272597)) (node (lf 16980599019) (lf 7231871355800711905300) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 900825489529700416) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 8855419025868775440412) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 91263693455398) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 828753594928267302) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329821) (lf 702640712344371216) (lf 12953329821) (lf 12953329821)) (node (lf 4899528773) (lf 98964100251700) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 129755190755432) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227955) (lf 882806686598266936) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 9002902921859335503928) (lf 1138823)) (node (lf 1035927981531652258) (lf 7379562399781945344016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490503876) (lf 8265042165009354391606) (lf 13490503876) (lf 13490503876)) (node (lf 16040943787) (lf 7748299118475156291592) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3195245) (lf 990907372917112912) (lf 11476787339)) (node (lf 102816619602099) (lf 98964099989528) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020456222141603906) (lf 963880277192114248) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 990866691792273416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 123158389325848) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 8264952078723155656732) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691900407449786155080) (lf 9298239996915272777818) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 114852675792886373586534460) (lf 7748461254658811691028) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663780156267462668) (lf 1135020366734786638) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 8855337970971087274030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 876647) (lf 105015709335608) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 9002893904764476096550) (lf 3293453) (lf 3293453)))) (node (node (node (lf 565253) (lf 3342667) (lf 1062950674377801784) (lf 565253)) (node (lf 32438747488267) (lf 927820696129224720) (lf 32438747488267) (lf 32438747488267)) (node (lf 129207314800843) (lf 9298023806540972556346) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 9002758780282980319240) (lf 1941739) (lf 1941739))) (node (node (lf 9731940485) (lf 3375481) (lf 9731940485) (lf 9731940485)) (node (lf 4094074931) (lf 963875879145439256) (lf 4094074931) (lf 4094074931)) (node (lf 5704933397) (lf 9298239987019668127816) (lf 5704933397) (lf 5704933397)) (node (lf 1135041812513980596) (lf 7453232280287582666764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 85771907383428) (lf 1134996726765027356) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 8265006121918684200988) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 105012487913480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007711) (lf 990873288056635412) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 1135026963804553306) (lf 778267) (lf 778267)) (node (lf 11953868501719538221060) (lf 7379535397975390371892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8929278100447367282850) (lf 1062957271447494724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 828755795293700138) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 120952453726268) (lf 13355835527)) (node (lf 15839084684) (lf 9298239956233342550032) (lf 15839084684) (lf 15839084684)) (node (lf 129757137682572) (lf 900825486644019264) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194319) (lf 7748461248061741924360) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 3506559) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 1008919572671741976) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 8855446074954330406990) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1098955282677465100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910037) (lf 1080963977066709046) (lf 1677910037) (lf 1677910037)) (node (lf 138001260109979) (lf 8855364982673246896156) (lf 138001260109979) (lf 138001260109979)) (node (lf 12839492374438441861148) (lf 105012756545548) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 8117333095634495160358) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 79170474541072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 900818889574252596) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 120952655151184) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 9002839868166017318962) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79174032212100) (lf 3342685) (lf 1098986069003206724) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 837765192095219736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412361) (lf 963875881427320896) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194349) (lf 882780300735184904) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 1080953530431176720) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 1135026961187029016) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272585) (lf 131949449314388) (lf 6510272585) (lf 6510272585)) (node (lf 16846315707) (lf 9002758786880050085908) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 981890282822516800) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 9298167905236374257692) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1062940778773078054) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 828753596270444582) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075617) (lf 9297861653864642740240) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874311) (lf 963869284357554228) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 5460866824533992112136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 990893079265771576) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 882806687403638840) (lf 90117)) (node (lf 434181) (lf 7379508356586416799760) (lf 434181) (lf 434181)) (node (lf 5436416069) (lf 8855446060660679245876) (lf 5436416069) (lf 5436416069)) (node (lf 1925227) (lf 630578719991365640) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576452) (lf 3490145) (lf 1062957271447568452) (lf 109960827576452)) (node (lf 1974465) (lf 95665565057048) (lf 1974465) (lf 1974465)) (node (lf 62127843434513) (lf 1008911877701107776) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 9002902895471056437256) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 98966985670680) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1135039055815114776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885273) (lf 981902374564741206) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 6789203541226405904404) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 810743598491795502) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 105014769811498) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 9002839861568947552294) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3342661) (lf 9002920936257845018680) (lf 1335443)) (node (lf 319497) (lf 9298023783451228373008) (lf 319497) (lf 319497)) (node (lf 1663051) (lf 8855401025763917086774) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 6272640657369000624136) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 1098999263142838352) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 100061195714584) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 1135017065582329928) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 6124985642184786214924) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 810737553593761820) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 9297978754052024352796) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608357357961242) (lf 120959097626716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 882786895388966932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682645) (lf 131952334995540) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 1080959575597416494) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 12818645052) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 91266445082662) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 107757508788284) (lf 13221601413)) (node (lf 12550791339) (lf 1080943082922999824) (lf 12550791339) (lf 12550791339)) (node (lf 13624713357) (lf 8265123232001670463546) (lf 13624713357) (lf 13624713357)) (node (lf 16980484325) (lf 765686710423339016) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155205) (lf 3539321) (lf 1155205) (lf 1155205)) (node (lf 64324987412501) (lf 927851479636181016) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 1080977167783460942) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 801717703512834060) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 900805693018800156) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 74773770788872) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105595) (lf 9002956945263654748180) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 131952335061104) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 864790090139303988) (lf 13490495621) (lf 13490495621)) (node (lf 860261) (lf 108864469794886) (lf 860261) (lf 860261)) (node (lf 3473695) (lf 990885382684377130) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3277145) (lf 1098993765584617532) (lf 1122313)) (node (lf 11142112669538808283150) (lf 864776894657298456) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644900102929465358) (lf 8265069192104676802624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 882780298319200264) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 123156241842243) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102578) (lf 123151745450008) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116164807) (lf 981902372551442516) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 990868890010124300) (lf 8389615723) (lf 8389615723))) (node (node (lf 3825410057) (lf 102265520816186) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998013082) (lf 1008892084881096732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853149) (lf 81370236452884) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 7231925408891845099558) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797329) (lf 79172890460176) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 8265069185507607035956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 134148203995216) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 1098976173398392882) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 8707746009480191049784) (lf 155655)) (node (lf 3691372583) (lf 8855247882485865283600) (lf 3691372583) (lf 3691372583)) (node (lf 4899512329) (lf 1135006070466347060) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 6567707497755597504520) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3539303) (lf 945864778902536262) (lf 2885787659)) (node (lf 32439284441139) (lf 900818886352863256) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192721) (lf 1135012667536113728) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 945830694042075144) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 105557613084696) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868937) (lf 9298167937122211463254) (lf 8120868937) (lf 8120868937)) (node (lf 68727329366077) (lf 801722104512135188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 1008916280780783688) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 837765193840148526) (lf 1581247) (lf 1581247)) (node (lf 140752589668572) (lf 97862910869554) (lf 140752589668572) (lf 140752589668572)) (node (lf 3318163) (lf 990883183661121574) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73733) (lf 3260743) (lf 1098979471933440056) (lf 73733)) (node (lf 7046750217) (lf 8265042144118633463824) (lf 7046750217) (lf 7046750217)) (node (lf 12175328519691862294538) (lf 1080963974181027894) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 7231871349203642138632) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1206980094371930122) (lf 3506545) (lf 9003002015344788996178) (lf 1206980094371930122)) (node (lf 8929043885775664726162) (lf 864793387331960856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 981902380672499858) (lf 8855419050058031251528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582258228) (lf 7231790286609372577804) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83417800140907063963435012) (lf 927831143905607708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639541) (lf 8264979100320919928860) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 860285394489851912) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 1098959680723976212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 138549404860500) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 680003) (lf 1008901982096457774) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 891820484734795844) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8707854085975643488294) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3260753) (lf 1098986069003108412) (lf 4764803079)) (node (lf 15772115115) (lf 8265123208911926280208) (lf 15772115115) (lf 15772115115)) (node (lf 15906611397) (lf 9298239979323086733370) (lf 15906611397) (lf 15906611397)) (node (lf 7584211023) (lf 801715507442368520) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3391869) (lf 3154255887) (lf 3154255887)) (node (lf 3825639445) (lf 1008916274136809496) (lf 3825639445) (lf 3825639445)) (node (lf 6241820693) (lf 8855401038958056620110) (lf 6241820693) (lf 6241820693)) (node (lf 16577880279) (lf 828739302619283468) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 107214464286772) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 8855337961075482624028) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605853) (lf 765688908842614796) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105535) (lf 6567806593440074252326) (lf 2105535) (lf 2105535))) (node (node (lf 1269911) (lf 783705503086870544) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 864790092555223092) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 111057050402890) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 909820590197129258) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1677860873) (lf 3473755) (lf 134148204068924) (lf 1677860873)) (node (lf 11745452199) (lf 981870486713761816) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 963875879145603136) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 990866690986704904) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361882121) (lf 819744752043212816) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152768102548) (lf 981902372551442456) (lf 134152768102548) (lf 134152768102548)) (node (lf 1108007568553951382) (lf 1135024762163740756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266875) (lf 6567788569145960087572) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107144219) (lf 1080966176089964602) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 8043744272225569259548) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1098959680724262932) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 801732000116785190) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830161) (lf 7084252365015470014480) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 981883680853753908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 120953259155548) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 97863514849330) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8117459206319666413624) (lf 1138821)) (node (lf 127005875364007) (lf 819734305072136208) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 864791192066850870) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 7305577260705321746440) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3309929) (lf 1098987168515031110) (lf 10403029131)) (node (lf 63225878470707) (lf 981883680853491736) (lf 63225878470707) (lf 63225878470707)) (node (lf 12396716473473078722576) (lf 8855365006862502707272) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846315731) (lf 8117513223126915891208) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 117660831105048) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 7600869292068403839004) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510157849) (lf 1008926171352268890) (lf 6510157849) (lf 6510157849)) (node (lf 114852675792889672658419772) (lf 7231952420594004721684) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127537679366701088780) (lf 1008919577168183374) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 864786794020339758) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 105015708975160) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 882796791798988838) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 990893080071340088) (lf 4630618117)) (node (lf 7046897673) (lf 8043708236831480463376) (lf 7046897673) (lf 7046897673)) (node (lf 13893197963) (lf 8265006138411358617658) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 8117315064743311228936) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537246859) (lf 3309941) (lf 10537246859) (lf 10537246859)) (node (lf 3825639475) (lf 900825483422728216) (lf 3825639475) (lf 3825639475)) (node (lf 6241820755) (lf 1008916275747618888) (lf 6241820755) (lf 6241820755)) (node (lf 139104664576181) (lf 6789149493632830849036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 1008895937198424092) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023577) (lf 7379562406379015110684) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 891817738707189768) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056879) (lf 882786897804951572) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 1135024764781297750) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 819754096281436212) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 990899676537126980) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 828755793951522858) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 990902974870536252) (lf 11208302727)) (node (lf 1941675) (lf 1008885489422041104) (lf 1941675) (lf 1941675)) (node (lf 129757137682628) (lf 8043681241621995257920) (lf 129757137682628) (lf 129757137682628)) (node (lf 7449731119) (lf 7305739390291907379208) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 7852236853) (lf 113255335444504) (lf 7852236853) (lf 7852236853)) (node (lf 64327672045637) (lf 8855419053356566134862) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 882782497342455820) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 100066497560630) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 909804096918732812) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 7453250308979743342630) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 864770297587499024) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768159698950) (lf 8043681235024925491252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 1062960569982378058) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 7231952437086679138354) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760533807327459983364) (lf 3244381) (lf 945863679390908484) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1134992876326060056) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998050958) (lf 1135012667535818816) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242064) (lf 7305793433487435923464) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728584) (lf 927831143100301328) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407855638) (lf 1135024762163740696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167561) (lf 1080987063388209236) (lf 5839167561) (lf 5839167561)) (node (lf 16980599003) (lf 747678907372978196) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 927847087293972544) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 9298140883638609985564) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 91265841102886) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 7231952430489609371686) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813469) (lf 8043483056850111528976) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 1135006070466052148) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 129749620686943) (lf 7584161895) (lf 7584161895)) (node (lf 3277107) (lf 891813885987225656) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 909828285167910968) (lf 1204359)) (node (lf 1035923583015338118) (lf 7600923328666862616592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514207752328) (lf 8855337975369133785142) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846250187) (lf 8117233999950018412552) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3244397) (lf 115455700910160) (lf 13624270987)) (node (lf 100617462112403) (lf 1135006070465789976) (lf 100617462112403) (lf 100617462112403)) (node (lf 102157552558725185994768402) (lf 981894675970031688) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 9003001974662858768392) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 131952334995480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 8855247889082935050268) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691792315561036808216) (lf 1080987063925211232) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 139105067245805) (lf 8117396136133673811988) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 117658683621460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 927837186387722286) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1062950674377728056) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 7748542329347709157414) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 1098979471933636664) (lf 9463472261)) (node (lf 58827831894059) (lf 9298086833846011674640) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768011) (lf 9298059835337991585850) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175177957) (lf 6789167505832317108232) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537279629) (lf 3408249) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834773) (lf 1008911876090232856) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995625029) (lf 1135017065582624840) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754100) (lf 747674509326467084) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 98966516703378) (lf 95668451049518) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565532897460) (lf 8855301932278463594524) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029609626) (lf 74773166686216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 81370840432660) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 1080987066810892384) (lf 188431) (lf 188431)) (node (lf 11953940559313576148996) (lf 837768494790950964) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 1098986069003329604) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 828755796904312874) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 6979977276) (lf 11208417415)) (node (lf 1433647) (lf 1134986279257047056) (lf 1433647) (lf 1433647)) (node (lf 1062970471896088716) (lf 9298059838636526469184) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194287) (lf 8117396129536604045320) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 3539327) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 1080977167783411736) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1008919574282502222) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 882782498147827724) (lf 8121131065) (lf 8121131065))) (node (node (lf 18143619751945) (lf 100066497855542) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260044443) (lf 927827293198991388) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305051) (lf 76972794044428) (lf 15101305051) (lf 15101305051)) (node (lf 9445859000902036996286) (lf 765703203097755686) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214830105) (lf 963849490866044944) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 9298059832039456702516) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 6979977279) (lf 7047274567) (lf 7047274567)) (node (lf 3457321) (lf 882803388063383602) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900799099506311300) (lf 3318163) (lf 8117513256112264724548) (lf 900799099506311300)) (node (lf 1581231) (lf 864786790262095896) (lf 1581231) (lf 1581231)) (node (lf 62127843434569) (lf 9298122889031309770816) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952557) (lf 9002893888271801679880) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 89619862323216) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 1080987063388209176) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967255) (lf 1135039055815114836) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 6567806583544469602324) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 1008911880586788928) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585720348) (lf 1080949680529866780) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843423) (lf 1098969576328912934) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 7748461264554416341030) (lf 17248952513) (lf 17248952513))) (node (node (lf 1008911880453062800) (lf 6641611572038928285712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120453641) (lf 9298122882434240004148) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098345) (lf 6124949611188743929864) (lf 8121098345) (lf 8121098345)) (node (lf 3506487) (lf 101162049568824) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 7748515317645549535288) (lf 155653)) (node (lf 827445) (lf 7600869285471334072336) (lf 827445) (lf 827445)) (node (lf 57729796874309) (lf 1008905280631341108) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 8117197971152999383048) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3514795) (lf 1098986069003403332) (lf 1138699)) (node (lf 1974417) (lf 1135002771930857496) (lf 1974417) (lf 1974417)) (node (lf 62128917192777) (lf 9298167925027583557696) (lf 62128917192777) (lf 62128917192777)) (node (lf 7718199347) (lf 909801896888844296) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 100066497314840) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 138546787581976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 9298140915524447191126) (lf 6510256201) (lf 6510256201)) (node (lf 68727732084845) (lf 801722101559345172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 927851485340483656) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 6863008546213539004462) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 93465468461098) (lf 6510321745) (lf 6510321745)) (node (lf 3219847) (lf 882796790993616934) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 945857082321141816) (lf 7158066364012550996100)) (node (lf 860199) (lf 7600959357463881646096) (lf 860199) (lf 860199)) (node (lf 12175328519692063694914) (lf 8265123229802647207990) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 6567788562548890320904) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3408241) (lf 129749620686928) (lf 1155085)) (node (lf 133603213598867) (lf 1008906378532012056) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 8265105225299742343240) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 6567707499954620760076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953542169) (lf 7084387479601361141788) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357895706) (lf 860264503768612872) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653533) (lf 81369229656084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 131948912214083) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 95665565368366) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 6980100156) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1062940778772955174) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 945863679390810172) (lf 13221666949)) (node (lf 11745452171) (lf 79172890951696) (lf 11745452171) (lf 11745452171)) (node (lf 15906611403) (lf 1008908579166224442) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 6789203534629336137736) (lf 16980484325) (lf 16980484325))) (node (node (lf 1286285) (lf 3187075) (lf 1286285) (lf 1286285)) (node (lf 4094107701) (lf 109956800512024) (lf 4094107701) (lf 4094107701)) (node (lf 64327135158293) (lf 113257751412814) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147479) (lf 828739301277106188) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 1008905283517022260) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 7896107269240841109532) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 1062954524547579912) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105591) (lf 9003001981259928535060) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 1135039058432458864) (lf 1319063) (lf 1319063)) (node (lf 15369543813) (lf 7896071253637961613364) (lf 15369543813) (lf 15369543813)) (node (lf 7852630117) (lf 108858631249990) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 93465468174378) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1140924423) (lf 3293529) (lf 120953259130940) (lf 1140924423)) (node (lf 11142328850567594852390) (lf 900805692213133336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100949364644900102929432590) (lf 8855365002464456196160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 891787497708158984) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 89619861536784) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319124) (lf 131948912214040) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 1008923970718318676) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 76972793921548) (lf 8389615707) (lf 8389615707))) (node (node (lf 84626873552489231146975240) (lf 963872585778118714) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227823600260169882) (lf 1080949679992766492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 7453286337776762372134) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346521) (lf 1134986279256260624) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 8855364995867386429492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118569510) (lf 115455701016658) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359023) (lf 882803388868755506) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 9002893914660080746552) (lf 155659)) (node (lf 3154436103) (lf 810727105817378832) (lf 3154436103) (lf 3154436103)) (node (lf 57729259970569) (lf 7084387493895012302902) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 6789068426640514777096) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3178857) (lf 108858631127110) (lf 5033271307)) (node (lf 32439150206995) (lf 927840484519739416) (lf 32439150206995) (lf 32439150206995)) (node (lf 12396716473473078771784) (lf 927851480038883400) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443662515) (lf 74773770665992) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 109964249595928) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 6862999529118679597084) (lf 1515577) (lf 1515577)) (node (lf 5704851481) (lf 1080981566367072342) (lf 5704851481) (lf 5704851481)) (node (lf 68727329235005) (lf 8707664924895688933396) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 1080973872671359048) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 8855274920576303972398) (lf 1564859) (lf 1564859)) (node (lf 123709958095008) (lf 105015306682418) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326211) (lf 91266444918822) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 8117513249515194957880) (lf 4630585349)) (node (lf 466953) (lf 8855337954478412857360) (lf 466953) (lf 466953)) (node (lf 99740291233317385788735498) (lf 7379562422871689527354) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441600868458) (lf 7453232278088559411208) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1206980094170578948) (lf 3539313) (lf 1098993765584797778) (lf 1206980094170578948)) (node (lf 8929061900174174208146) (lf 102260219002904) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089988771729391762) (lf 981894677983346760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 666609716033650700) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980732527781374738436) (lf 89620667334684) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 8855274910680699322396) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733439131) (lf 105012487749640) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606910172) (lf 882786896194338836) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990878240020267148) (lf 1008923975214694486) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 1080959576134516782) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 909834883244310596) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 9003001991155533185062) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 108857020432444) (lf 4765048839)) (node (lf 15771984011) (lf 981863891657768976) (lf 15771984011) (lf 15771984011)) (node (lf 14832672909) (lf 1135009369001230394) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3416479) (lf 5301739535) (lf 5301739535)) (node (lf 7852204085) (lf 1080973869248479256) (lf 7852204085) (lf 7852204085)) (node (lf 7852433477) (lf 963883578008715342) (lf 7852433477) (lf 7852433477)) (node (lf 16577880247) (lf 8117396131735627300876) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 1135006073083625524) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 900805695434719260) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 860288693293219852) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 6789167522324991524902) (lf 2056439) (lf 2056439))) (node (node (lf 1269903) (lf 810727101253746704) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 9298023803242437673012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958565) (lf 990902975072010314) (lf 958565) (lf 958565)) (node (lf 3227941) (lf 990885382684540970) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 1099008059235991612) (lf 40133852274697)) (node (lf 11745452175) (lf 1008892084880637976) (lf 11745452175) (lf 11745452175)) (node (lf 131405532684431) (lf 1008911876090396736) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695761) (lf 74773770502152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035172900632860393480) (lf 837759150552727568) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1008923970718318616) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1008926169741606996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 6789149498030877360148) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 102265521111098) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 8265105201110486532124) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353181) (lf 801731999512805414) (lf 16980353181) (lf 16980353181)) (node (lf 8657969249) (lf 8707664934791293583398) (lf 8657969249) (lf 8657969249))) (node (node (lf 6510092321) (lf 7379400270195359711248) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 1008905279020630068) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1062970465587028060) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 1098976173398556722) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 891813888269008952) (lf 1204357)) (node (lf 127005338427527) (lf 7084387473004291375120) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028745) (lf 9298023804341949300790) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 7453151213295266594824) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3342697) (lf 990902974870585418) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 1008905279020367896) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1728595) (lf 927851482454802504) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 945830695518486536) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 119857706909720) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 810733700471226396) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967193) (lf 9298167939321234718810) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792889672658288700) (lf 7453313349478921994260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 1080977171206242382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 900815588623450158) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 909832140437930040) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 882796793409601574) (lf 3244301) (lf 3244301)))) (node (node (node (lf 172037) (lf 3260747) (lf 8707854095871248138296) (lf 172037)) (node (lf 1333122668064718856) (lf 8265069165716397735952) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 15772377291) (lf 8855301948771138011194) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 747672311913824264) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155211) (lf 3342709) (lf 1155211) (lf 1155211)) (node (lf 31339638579221) (lf 927847081589604376) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933445) (lf 9298167929425630068808) (lf 5704933445) (lf 5704933445)) (node (lf 139104664461493) (lf 747674507984289804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 1080953531236483100) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639513) (lf 7600923335263932383260) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 909832137216704520) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 9002893894868871446548) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 1008926174237950042) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 9297978767246163886132) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 107764958167108) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7231952432688632627242) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 111057654333500) (lf 13355786375)) (node (lf 15906201741) (lf 9298167898639304491024) (lf 15906201741) (lf 15906201741)) (node (lf 120959836651660) (lf 8265042170506912530496) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 7453313342881852227592) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 963883575726948376) (lf 64325524299797) (lf 64325524299797)) (node (lf 51132995510293) (lf 981897976518230094) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147509) (lf 76971183144972) (lf 8121147509) (lf 8121147509))) (node (node (lf 963870385950048390) (lf 981884785264377910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 8043708243428550230044) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861204) (lf 76972189941772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 765703201487142950) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 900799095143333904) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 8265042163909842763828) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 1098989367538212938) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 828760193340211250) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110510650499207) (lf 3277149) (lf 107759119499332) (lf 110510650499207)) (node (lf 96218744414351) (lf 810743593928343576) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998018190) (lf 8043744292016778559552) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 882780299124572168) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 89619862028304) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407757334) (lf 1008926169741606936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120885333) (lf 123153356161108) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 8117315071340380995604) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 105564055699520) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 8855446047466539712540) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 105014501376038) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7305739406784581795878) (lf 17249050849) (lf 17249050849))) (node (node (lf 12953329809) (lf 8264843985735028801552) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 8043744285419708792884) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032807) (lf 134148204068959) (lf 8121032807) (lf 8121032807)) (node (lf 3359031) (lf 909828284765143096) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 8117477220718175928376) (lf 1335431)) (node (lf 1035927981061849222) (lf 864770298930003984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 8265069186607118663734) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846250155) (lf 666607518621007880) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3309933) (lf 1098993765584617552) (lf 11476885643)) (node (lf 133602945179827) (lf 837769590141796376) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438002440724053245970) (lf 1008916274136907848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415253) (lf 1062924286098735112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 10939727896) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 810733702887145500) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 828743702276407316) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 117660831105108) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 963865983540953134) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13060808272824844976194) (lf 107758515421244) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3375377) (lf 909818391173873702) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 9003074058645175894072) (lf 10000343173)) (node (lf 1342130966965370923) (lf 963849490866536464) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478159274122) (lf 102262635135034) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 765686707470549000) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537279629) (lf 3424633) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299827) (lf 1080969471201902616) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 963883575726997582) (lf 64327672045651) (lf 64327672045651)) (node (lf 134706416615604) (lf 8117315066942334484492) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 98966046916740) (lf 95668451344430) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416630964) (lf 864776898415689756) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956382669815962) (lf 945830694914506760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 1098959680724140052) (lf 974943) (lf 974943))) (node (node (lf 778263) (lf 123156242038880) (lf 778263) (lf 778263)) (node (lf 97926681115941660810297348) (lf 9297996781644673400884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 909835982755938374) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 8707691958588081111082) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 129749620490300) (lf 13355901063)) (node (lf 25841409253391) (lf 783712100156669976) (lf 25841409253391) (lf 25841409253391)) (node (lf 129757137633420) (lf 927847081992372288) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943823) (lf 828737105206640648) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 89619861889040) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 113257751363608) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151175) (lf 9298167932724164952142) (lf 5839151175) (lf 5839151175)) (node (lf 8121032761) (lf 8117450174931155845132) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214797333) (lf 1135007172595253302) (lf 2214797333) (lf 2214797333)) (node (lf 855786745484361882) (lf 9298086840443081441308) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218715) (lf 1062926485121916940) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 8707628905994274553894) (lf 2105473) (lf 2105473))) (node (node (lf 2214830097) (lf 981863889643962384) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 927840484922605620) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 12818645072) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 97861904072754) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900799099506311300) (lf 3375457) (lf 945863680867319876) (lf 900799099506311300)) (node (lf 1433745) (lf 900815587817930776) (lf 1433745) (lf 1433745)) (node (lf 44535523123217) (lf 8265123235300205346880) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541484) (lf 891787498379329544) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10805715081) (lf 1134996725959720976) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 123153356161048) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272537) (lf 138546787582036) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 6789167512429386874900) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 1080969474624847936) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696767540) (lf 9298239962830412316700) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1827035) (lf 828755794152849450) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 8117396146029278461990) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368227) (lf 783705505637187600) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 8265123228703135580212) (lf 7047028807) (lf 7047028807)) (node (lf 7584161865) (lf 6789032397843495747592) (lf 7584161865) (lf 7584161865)) (node (lf 3522871) (lf 1062950674377441336) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 8117450199120411656248) (lf 548869)) (node (lf 160535408967684) (lf 810727103401459728) (lf 160535408967684) (lf 160535408967684)) (node (lf 44535120437257) (lf 1080962874669400116) (lf 44535120437257) (lf 44535120437257)) (node (lf 8255283307) (lf 630578721601978376) (lf 8255283307) (lf 8255283307))) (node (node (lf 1006739467) (lf 3162467) (lf 9003074065242245660740) (lf 1006739467)) (node (lf 131954281660560) (lf 819754091852234776) (lf 131954281660560) (lf 131954281660560)) (node (lf 53331750363153) (lf 1080969471739166784) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 909801898499457032) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 102265520603160) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 6641611578635998052380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967253) (lf 8855446079352376918102) (lf 8120967253) (lf 8120967253)) (node (lf 68727732084797) (lf 7231925398996240449556) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33537051025421) (lf 981894680869027912) (lf 33537051025421) (lf 33537051025421)) (node (lf 516151) (lf 7379517380278345973806) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 1062942977796333610) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227907) (lf 909818389160493094) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3211591) (lf 101162049732664) (lf 1089541)) (node (lf 3825524745) (lf 900799095949033488) (lf 3825524745) (lf 3825524745)) (node (lf 12175256455500754599946) (lf 8855446061760190873654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 6789149491433807593480) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887580933094851559428) (lf 3457393) (lf 134148204068944) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 1080963973643681816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605092909203) (lf 963880279473832008) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 837759151358033948) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 7379535384781250838556) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825607806998102042) (lf 630578720997998600) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664527069) (lf 81370840268820) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 720662262378037388) (lf 10939727956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 1135002771931168814) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 129749620613180) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1098969576328790054) (lf 3522833) (lf 3522833)))) (node (node (node (lf 882786900221427845) (lf 3211601) (lf 990899676335603772) (lf 882786900221427845)) (node (lf 15772016811) (lf 1134986279256752144) (lf 15772016811) (lf 15772016811)) (node (lf 14832722061) (lf 9298167921729048674362) (lf 14832722061) (lf 14832722061)) (node (lf 1941733) (lf 801715504489578504) (lf 1941733) (lf 1941733))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 963880277192015896) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820741) (lf 1135020364117213262) (lf 6241820741) (lf 6241820741)) (node (lf 8121147447) (lf 7231952416195958210572) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 1080962877555081268) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232307) (lf 8043681221830785957916) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725718605909) (lf 1062924286098661384) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105583) (lf 1098959680724336660) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 138549404860536) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 8265006135112823734324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 1062958370959122502) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 882798990822244394) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 1098999263142838332) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 927827290380009496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644899552838074382) (lf 927847084408291392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 909801896486076424) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 734172510832263184) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 8053751832) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568553951430) (lf 1080981565829988436) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 990868890815528972) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 981886984287633466) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 85769960718364) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980386013) (lf 81370840555540) (lf 16980386013) (lf 16980386013)) (node (lf 8658034801) (lf 801731998506172454) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830169) (lf 6641530507245635469328) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 927840487338524724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 882803390479368242) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 9518817189505810874372) (lf 3440961) (lf 7453376419664914595896) (lf 9518817189505810874372)) (node (lf 10847144912193109417990) (lf 9297969740255699828752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7047094345) (lf 8855274924974350483510) (lf 7047094345) (lf 7047094345)) (node (lf 16040960235) (lf 666607515668217864) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033517067) (lf 3211625) (lf 1098987168514834502) (lf 5033517067)) (node (lf 63225878454323) (lf 98961684070424) (lf 63225878454323) (lf 63225878454323)) (node (lf 12396644407632502259728) (lf 8043708267617806041160) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880275) (lf 1062924286098538504) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 13086916632) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 7084360458003596869660) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120868889) (lf 1135024762164019286) (lf 8120868889) (lf 8120868889)) (node (lf 68726792364093) (lf 9002812830075578630164) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 109964249989192) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564855) (lf 7379562416274619760686) (lf 1564855) (lf 1564855)) (node (lf 1153045214564941984) (lf 97863514972210) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 1062940778772791334) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 945857083797553208) (lf 1409392645)) (node (lf 860217) (lf 900799098364952592) (lf 860217) (lf 860217)) (node (lf 14698537163) (lf 7600923351756606799930) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441399517284) (lf 747672310303211528) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094371930116) (lf 3178869) (lf 1098999263142936668) (lf 1206980094371930116)) (node (lf 8929061901273685835922) (lf 102262634922008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 9298140907827865796680) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676543674628493180980) (lf 6272640659568023879692) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840614172431630340) (lf 963859940924637212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 837755300651417628) (lf 4362543129) (lf 4362543129)) (node (lf 138003542139083) (lf 882810539452432392) (lf 138003542139083) (lf 138003542139083)) (node (lf 1139548161054703836) (lf 7748515297854340235284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489035404) (lf 1080981569252753494) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630403) (lf 1135002771931463726) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 107758515519556) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 1062940778773151782) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 108858631045180) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 9298140877041540218896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906414733) (lf 7600959383852160712768) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 828737102253850632) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239499) (lf 3506557) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 109959216431128) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704818709) (lf 9298122896727891165262) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 828739304229896204) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665770) (lf 9298059818845317169180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 882782499154460684) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 765703200144965670) (lf 2056431) (lf 2056431))) (node (node (lf 1564827) (lf 819734300642705424) (lf 1564827) (lf 1564827)) (node (lf 98531217785703672605851654) (lf 7600959377255090946100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827461) (lf 111063493050442) (lf 827461) (lf 827461)) (node (lf 3260709) (lf 93465468338218) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899086345) (lf 3539291) (lf 891820483728162884) (lf 4899086345)) (node (lf 16040452267) (lf 1080949679992307736) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 1080969471202066496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 1062924286098374664) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035389073414974177288) (lf 864780748316999696) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633258007) (lf 1080981565829988376) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1080983764853276756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 747678906030800916) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 1135009371618508858) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 8265123215508996046876) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 860288695038050342) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 9002812839971183280166) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 7600761199080276983824) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 1080962874132299828) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1098999263142862940) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 1098976173398753330) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 8707755016679445807160) (lf 1335429)) (node (lf 819750800901554310) (lf 9297996761853464100880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 7600959378354602573878) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 666607517010395144) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3178861) (lf 111057654382666) (lf 13624254603)) (node (lf 11289920815357093109778) (lf 1080962874132037656) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 50033618231379) (lf 9298086864632337252424) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 9002956938666584981512) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 123156241842200) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 7896017197248293535772) (lf 4362543159) (lf 4362543159)) (node (lf 8120770585) (lf 1080983765390327898) (lf 8120770585) (lf 8120770585)) (node (lf 114852675792889672121417788) (lf 828743700665794580) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 113260637388878) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 8265042160611307880494) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 101161445752888) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 8707745999584586399782) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 9003002001051137835064) (lf 4630683653)) (node (lf 1400875) (lf 8855364976076177129488) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 864793391090106426) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 8707610875103090622472) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3252619) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864371) (lf 105558753935384) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852433491) (lf 1080973869785677896) (lf 7852433491) (lf 7852433491)) (node (lf 138554908754148) (lf 7231871351402665394188) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 810733704834072708) (lf 89620667629596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 864776895999770652) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191345281055680184474) (lf 909801897895477256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 945837291111841812) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 1080983768276009050) (lf 221199) (lf 221199)) (node (lf 11953940565910847266882) (lf 7084387492795500675124) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990819) (lf 107759119622212) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7453313361573549899818) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 115454224498748) (lf 11208351879)) (node (lf 1941645) (lf 1080943083460100112) (lf 1941645) (lf 1941645)) (node (lf 129755929673868) (lf 8855337980866691924032) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194343) (lf 828737103596027912) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 7852171285) (lf 981897974504865816) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 9298140911126400680014) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131113) (lf 76972793757708) (lf 8121131113) (lf 8121131113))) (node (node (lf 13745439023113) (lf 1008906383028650038) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 8265069172313467502620) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406669852) (lf 990868890211549196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958111) (lf 7748398214159633039398) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 927820693310210064) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 8855337974269622157364) (lf 127007486189767) (lf 127007486189767)) (node (lf 134156258156740) (lf 115455096930384) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375401) (lf 828760194950823986) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110510650499205) (lf 3293533) (lf 1062957271447371844) (lf 110510650499205)) (node (lf 131403384971431) (lf 819750793317302296) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092016033906830) (lf 8265105220901695832128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188991568) (lf 7748515291257270468616) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9731956873) (lf 1008895936393117712) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 119854821228568) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167513) (lf 1135030259721961556) (lf 5839167513) (lf 5839167513)) (node (lf 16846315739) (lf 747678908983590932) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 963875884313002048) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311901) (lf 1008892086491807772) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 91266445205542) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7453313359374526644262) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813457) (lf 8855139796094808195088) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 8265105214304626065460) (lf 5436416071) (lf 5436416071)) (node (lf 7584161893) (lf 1099008059235991647) (lf 7584161893) (lf 7584161893)) (node (lf 3424567) (lf 101160438956088) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 909828286778523704) (lf 1204363)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490503816) (lf 8855364996966898057270) (lf 13490503816) (lf 13490503816)) (node (lf 15772246187) (lf 8707529810309797806088) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624369291) (lf 3342701) (lf 120953259130960) (lf 13624369291)) (node (lf 133603213615283) (lf 864791188308672536) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438020455122562727954) (lf 1080973869248577608) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415221) (lf 1098953083654569992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 13087211544) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120639543) (lf 9297969746852769595420) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278219) (lf 1135030259722158176) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 8707691946493453205524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230805) (lf 119857706909780) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526433) (lf 981880382318870574) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 6375997500) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 8707773021182350671910) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 891820483057057852) (lf 13221568645)) (node (lf 1342130966160039946) (lf 981863889644453904) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14832722117) (lf 1135009369000935482) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 7453250292487068925960) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 3449251) (lf 1187981) (lf 1187981)) (node (lf 3557187605) (lf 105561169854488) (lf 3557187605) (lf 3557187605)) (node (lf 51132995624981) (lf 981897974504915022) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980596) (lf 747674510937079820) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810733704834072708) (lf 837768497676632116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417590) (lf 9298023790048298139676) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 990866691188293640) (lf 1810525) (lf 1810525)) (node (lf 909407) (lf 8117513229723985657876) (lf 909407) (lf 909407))) (node (node (lf 778255) (lf 123158389522528) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 7379562419573154644020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 108858027147334) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 882798990016872490) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 134148203872316) (lf 13356032135)) (node (lf 61026049810471) (lf 810733698323546136) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 7896134310629814681664) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 8707691939896383438856) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 89620667195420) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 117653516222488) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 1080977168320561230) (lf 5839052823) (lf 5839052823)) (node (lf 113643749955258445950943288) (lf 882782499758440460) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677893641) (lf 864793393975787578) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998078634) (lf 963856087936303132) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977949) (lf 1098955282677751820) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 6789203551122010554406) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346525) (lf 1008885487810838544) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 7896134304032744914996) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927719) (lf 6980100176) (lf 7449927719) (lf 7449927719)) (node (lf 3244331) (lf 97863514685490) (lf 3244331) (lf 3244331)))) (node (node (node (lf 109960357789828) (lf 3408225) (lf 9002956971651933814852) (lf 109960357789828)) (node (lf 1974447) (lf 95663149137944) (lf 1974447) (lf 1974447)) (node (lf 62128917192783) (lf 981890279936835648) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 7748524298456525225992) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 89620666875928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 1135030259721961496) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885321) (lf 8265123247394833252438) (lf 8120885321) (lf 8120885321)) (node (lf 16846119099) (lf 765693304540315668) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 105564055994432) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227950108) (lf 1134992876326813724) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827031) (lf 860288695306485802) (lf 1827031) (lf 1827031)) (node (lf 1157563658807279808) (lf 828753597881057318) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1400995) (lf 783705508053106704) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 8855419039062914973748) (lf 4899528713) (lf 4899528713)) (node (lf 8121032777) (lf 630578718649188360) (lf 8121032777) (lf 8121032777)) (node (lf 3359035) (lf 1098979471933276216) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p30513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa2277c57f09dd13b62bf84ec89d715fc2754303871e0c0a183c38f060d0abe10082ae8553080415442ad84020ab2127c1ff049d0fae1d783ea87cf0ebc1f343e3875e0f8a1f2c3af07c912be1d984ae89cf15fc27344e98afe13a229ec57d0a7914e62be85388a6f15f429b453b8afa14ea2c6c57b0b19162e2bd858a8b1f15ec2c7512f875e472a880c57f2201441e100912e917f0e3c8834137807a466c09b47b1917e1ec210dc5ef043547668e38ef9099e3e628ebc037077947562d586b88fb322fc3ec51d38a8e2fc23fbc8bf0fed474637f8c00a39f090c1ae51cd82e6069a3ebd14f0fad472e02f85ef07d5036e06f80db00490ef61d283bca39312dc26884cd1e5d12b61d984aca38f13442668ef0a38b131483d51c389b2131483e51c182fa03540ec51bf832a1ef640b87bca37b05b437684970a4546ee37a835e878f00fc1e351b98a1e141c27a8aeca36f195c32a85b8917b22fc45e4a9f866a0c7c1988a9ea36b02ec0d64e059cda381c0c48e1c9bf346d4702818d031e37e2702ce1b031238128dace0f1bfe062c73551b380a646c601e8078a35f3cd425c907ea3433d1484084c3215512b634b84ac9827304c8d051ad82e202cc0d351ab8ee618fc39451a98afe1b3c1ed84ec895b046425651a7959e01ac517452182d6125c29051a58762187c2dc4ef59dea3af40c48f8a86c30e341b051a380a601e2609c32f063a304a8d0caa9062e2afa8cfc10f095d467601e81392337006c03c519980a608728cbc5ed0bd21d6a61ecb67187a0da463851958766043c25651938dea0d821d1c777074546461d984aca1df032c1c3864d0eda122c89e86750fcb43bc3f2518f819609a21b1c38d06c546361c686f506c5462e0b981aaa3131d7c3518714a30f2ecc8c246638cc6197c2dc43b9874a0ee28c2c08b048116463bc8590a307145c65251818a0613f42808cb2a2ff10342e083bc976743ac3c9430f861e45fc8c08bb106662eca8c0c31906422f2a8bfc30f15322a1c18d8a88a2fb1d8438a50dd8752183486e9178a2f70e34344868d06bd45e604782409d37171c1df482190f62082749c105006a0b5c262910321fa04ba3d6c87b0f591ebe40487ae8ea31d4426b84bf1d2d1d4674984c51d351c062d485ab0e011aee2f786ba84271d443a7874d04260c2c0e98278842b1d443a7821504f111ce2bd80d908e545de1c5877d03f20e8a8bac77d0b1d45ce3bb872ca2e319341c480cb04cd229646588cd114945be3b28398a2db15cc3b6848b0b0d45ae1d285c7077545a62e2802b2229459e0459122a2cb1714385862ea2c71724305808b223608fc8b0d0eb0f9145763be915ca2bf023c11f47ef918a1fba8aec57b03f216428adc0d901fd421e2e685c9210d12c608c84b085e70e1c179478f805a0eec039878f103544d61c19134a2b300b41dd421b83fa017c139821aa2af0bdc35d5155894a32fa8a9c3830eda44dc89e91519016453e46a87e4a29b07240eb80fe8f6f23343db514b8cea43bc41d51498de21bbc2dc514783fa086a35dc1fd0d7545161c583a2a28706dc078514182d6149289fc64d0ce944f6326820b04d11cc62c080e30e6144ee2b981ed226a161c89cc813110722144415137870e0c5c89ac1ed073944ce1c3820b0c9a09a40dd82f4a2631bb40b68350a25f1a5c08c82aa835f1a1c35e41ad835a070c0d7511d8b3a4474317512d8bc601341e8512b813a16bc2d685a9049e05dc01251298f961e3e463878ea24f1664315512591361f32891c02901d602a2890c7831031447e2ce911d912e2314443511b8062081a88cc66d222f1824315511585a6081a889c60b0c554446385862ca21f0eec317910d903a226e45b889aa2170b4c884c70b0d5d441e3698153060d20be41788c5103100860108013078d441626281050261440e2e682d7040d4406369815309d543fe09890fd8f9e1eae45087aa828320bc46287928277062c05740838282005409d40818106004404046318af61642316c6310b2a18b287dd0f5026d43e6304862ea1ef001487950f5821604240ec47318cca11ca23bc5810cca11da397c72f0e861cc2863c20105ba431a871c0070006438a879c683052943562c084728fbb43543ee50f18e8219d446990ef91aa228a412c8c5105d1e0e3c18824a1db043409e50e5800a0af487250eb918a1f72874c8271061439e00188578c1608fa3c4c78910ad223e00380010bb60f3a3c2c785111d43961a28683052d1fce3c487f2904f1e1441350e38c1210a2870c833116e215286fc3ad078d437621490db8f161f8a86cc62f21af20bc86ac8c5112d1f5646387d4906f043409f478b8f1620da3f8c7f10fbf22dc3ef50d391021e8e45487a2a1a305340a88024a19f053c0a58024a19b1bcc0ba85388d83032c07946bb80be08721cdc7ff11aa232218ac38307350c4e36085a30d750c3e1878313065a0c5454f4313861e304c1898abe861f0c9c18783251551432e284850709e22bc2864c4b3098e4012863c10d0d1a0aaa862c1c5039606aa861c1c7039a06aa860c2f7067542f62079048854707f42d582a3043d42ee85e90bb059a0acc7f150bd858a42f285fc74b0e8605cc1b050bba17642f616982b91fb142ee7e882c11ffd42e67fd866d1ff942de020813ea16b0e9426783b8a16700ac01a80311bf1) (ReplayFast.packedGroup 6 0x4a3458e528fa4063002946ca0d03ba4874409888324b6301440688a10f7620243b283772436476c82c5221963a0a0c13d8c0717064a346058777251e4884602528f941a07743b6925922da192492b528d941a09ec5c18283180e2c740ee876124b2496c945d15d18094a2691f83bc8ad71dd42b5528784220a84012525582d24952942c16f02e2009292ac37124a9491e0b3816b248d4a0e1978a98a50305d40d5527f8d16465293ec301055549ee3d187c2a4f317f403791caa4ef175435e52758e8a1d3439652738f36227a378c0c50c92462c0d5872d02e21bc4938c24f04b149be6038a0d17060a1c3b681eb03e245d492c916ca4db1b2c3ad526b8ca6118a934c6910eb51f1632982668f171e2c3e2526780aa01ea932c61d049d45d629f854322ea06aa931c7c9040d4566065864d22b149860b48369032d48761bb921ca4bf032c078525d8ea609e292dc5510ec6161a92cc881114e1e8c43e914f0196193489f88d3045603ca92bc53f0a8a1cb43798c00a4ab1b9c1a952538ef2163a928c5d521bd493e3b2924d862a492e38b924991422032923c53b180101b603680f2a48b05d4903524383da44e2920c7750ace47a291fc7d3104548f68a7879ca477433c184523981a6119291bc6ff0a7948d631d85b8a3e3192c8f85233862a478c07852318e2e48be3de88d0a45b05b43768352a45705b429252298a122a62913cbe70cb248942378bf987aa2fe2912c423085e4454600522380a6451a8d7d1af0b0d450e8a18196a44307e48f3521f8cb619f290ec7650629486e29f855b18022fc40b586e50a4606542628714a43305d429d52178c96118a90ac06f01e5484e2f783e8a423073407f520f82d6152c906c6e50a49482e58e8bcb15320d040418bf1065e04942a98f1aa41308c474751eda3da44e2903c42f0a7548162e4912d224a18ba8a0d1412271480e2178730a40310bc0bf86ff0a7547fe1ea8470a3fb04940ca51fb87aa11d433bc75309d919c633b87330ce147e60ef91f78ede0c528fac06b1531478e3d288128ad715ac8f151f38ee20c5289cc771062a44e42c351f1819a118a8f7c8a70ce947b62a78bf0a3d7192405f845c915b205445651e983ee163a8f3c5670b1d47961978394a3c707cc2c747b38f66204a24bc16b0dca125c29151e18b0e477e44188aaa3bb0a0404051db8aa62fc28e7c65304d1472e07987a70ce947063c4881ea37b1b9429151af8e2e228443f518f8ad2163a8bfc1f30c61457e22e8457085e15ba5fcd15f17f145d60ba8c00a2df013c02881d8a2bf13c45f848878382221a8acc0f10ce61e9e3d388aca28315345f8513b8cb219f289bc3d509d9445637288a8a21f0334079510b82321a5c15651038e2a171438b50dd874a443a3c7c3a50f1d42d68e491ae8a4315d4290413b805e04ea74dc5cd2215304e1c1913a953f0e348e748db8afa470246cc5752379235e016917e91ab023c86e48d38712463a466ca9f1825232e2bd9174918f0e0c8b748c5874a3a6a45bc3a522b122c6306915e915315d48a04885806a440a43dc5cd222921b63b89136873b0e0c1ce42678712099a216c3a908591b060f486c08b0f15cc2c343cb874e0f2a1e8c3a707a10bd61c382f484d30e2413442638712098a214c3a908510bc61c382f0869f0e141a74265871209921ccc38307310e5e1c18396872b0e0c1ca43bb874a0eea40bc03721690ede1d283b6877f0e941df449d875612721e6c3a707990f3e1d383ce87a70e9c1e9449987561262250c3ab0941126e1d5849a8a4b15d429244638af2118a3e0c8170f81205640b88148ffb205c3fe47ed902e1fb23d3c8170f4d070644281c08f7722143dd4841910a2102404c88510d91e9644287a48f6722143d9400f9012003a3e9c8090fa51e6e404879a8f2320243c8487790f621da432c87b10c9213643d884c8f3321ec3cc485990f62162453c8a9114d20fe454883e8fd322a43f447db91521f6a450c8cd119521a646688689003233440047c791aa1f1a3c6c8d50f19219e46a88669077235441d47ff91aa1ffa3fac8d50fe9222e45088b090eb228443a48639142218a403c8a1100d21ce45b8872909322dc4244833916e20ca402c8b710091e5645b879490bf231c42f4847918e211a2cec8c50b391e06462878090a32314428474191ae1d02444c8db0e81221e46c87408f8f234c3a045e5911617922cec8870b391f16444859c83831f140e047c38f8607023e0c7c703811efe3e081c08f1b1efc0e0400f8f1a003a3c3c787001d1e063c0800ea377171488a4351870a0d421a9c38506a5149e2ba85268a4715d429144678af2119a232c57908c9109e1d4842688570ea421544258752109224fc3ab093d46961c691ba878f0eb41e345918af616421d1c38b074546660fe9198a33f07fc8d25193871a464a8bcc3b3233d455e2f79156a2db07ac8b651358ee244d2898c60d22f1085606f821489631a5c258512d8b92446a866c385226116061d3912c8acb15948664279872209e229ac57d0a6910f61d8843c88e31604238446f8b0211ba23ac58108e90c161c7830486130e3c184430b871e0c2a254c3b309510d961c6836486bf0e341af435d871a0d7210ec1fd043908660fe8218843f07f410f42a784020a9a155c201055512ae1d984aa842f07f410b43e9875e)) (q (ReplayFast.packedGroup 6 0x120c5154a25891611fc5124c93945a324c2408cb0a583129c27752698d2a49a295fc6e70e2d4af63bc91e8a577072c29e526b81a649aa95cc0bd03de06aa95bc17f0dfe14e295ac0d501ae00928f3c77523cd4ace8f1839ca56305a43738350919707e446552af8c921cb2956c7630a86161a955c1f70c6147b60f5848123d94aa62a8819698030dc460052a7a19e009414d830699ef152c2a48cf6a51b4a34242847f19294a96242847916b14a8e23f8b4aa53b0c840a286c705e9460e281850f19c946068c08afd159613fc5765181a302460c6845299a5322b9c2828ace89f34a7428984f8a543054c277529f8a8629ca8d7c6e5235d4a7694e8ca70a2a2b1a94ec4fb09fa2b3a27cc51109f22bc2089c1170226076294dc5130a12328294cc5110a0e2b1294ac38d02e60762949c17306c549f60ba84350a750a8e151927ca51b32dc23c8cde947328e468d8a570902337a51cca390916120c66d4a3994a611fc51c528b8cca038c23a5283891632ca90dc2b1243642ea93dc04502792006400880ca3e707b48f9526f82e6464a92bc68d0d79450e0ee87a50f76450a869d0d301e1491e93d80f0a463174435c52298dca1c5a401c8030329489e0a58302a44b20fc440521b821a0a9a905c15309d91ff63fe8888a35f1d8c8d75207886e05f429d51eb885e46d28edc7c1108547460bc81d8a36b1d0c3a38c0b8a76301e0e690d4980b48bc0cb48038f76200a600c1690dce48c40cb4bf1a45e1c525f3c1cd0a752f6623284630bb61e2c2154b8380660eec506c0a90ddf1e6c411416f835a430c0d58c0b01fd05b60b786ef02da2e0c4a5c1f324a52526062918a82db301c377816f17e228340f7816d0b1a30120b6cc0117ce05bc0f786ef02da252c4a4848517b202f48ad81ad0356302e01e8075250930060b781ef0dde05b423f8c0523d202f42bd874b035a430c87a80ff17f300f409e4bf18dde05bc0b6848b180a2f2e0f9858c8dfb1bf41258362963b00f48b780248ddf05bc2b48b828d8345bc03c416f82de1b043778b1d180a07dc2c787752416302a377c6ef0ace2e0e6028b1da4522fc2377cb1d02de2f2c0ef8c0b243a204c40483770d82300460286ef180e0a1436046ef8a7e05b4242847f17b22f9c06c922517f211c2360cb830dde28348da8c070c7b1dcc31e86c0a36b05b42458c0522eb1dd42c550538de6481a377cb83141a05b42b38c050916301c3b986ee9707302c50691b522ea30145c18c0717771de42c54b83a36a2c740b78bcb03be487440987bb101205b42418be7170602948ed837703be48940cb926102d6491c8e88bba97072c748ed816d09062f9c8da8b1d02de2f2c0ef921d1016453c40988090eca0ddc912873120a611645c1862322e2493437388d4a36b45d46028b1d02de2f2c0ef921d101a228440987bb10121d941bb921aa2eb2c740b78bcb03be4874409880902da122c24384810aa2301c9138bd895330f64238474984463e3a0b7c28102de2832377c16d09022f9c32c856b8c7a19f20b7c16f0506301a0b7c16d09164a2a0b6c16d153207bc4a5894901760a045e5874922ea15ac60286ef0a7e46d40d5803d02de05c432491eb004a1cbc2ea807521bd45d68ba8c0aa3eb43d409e51d382ea157c0d55175a2ea30140b6828117962a6405d91d2a2eb05b41408bcb153202ec0f791750ddd1d260b6828117962a6405d81ef01fe430c29f874902da2a6405d81ef01fe463e2b490c2953305b41408bf117962c7454c834101060cbc0928f16a28316842d886bc980348743b28813101a20243dd88a1243521fe1ea841890fb3a341128e2e8d831cb43a7867c82db21f40628a0d10fa05b43604749980a1bbe3b8929482db15ac60286490ada1cbc22e84590baa108c5f886bd0dde1a34345872d0e921dcc85f8565180e2eec60086ed02da1504292916d10d221fa360ca0d231e2f2c0f48c0b0eca4504603827f170647d436087a310224a0c1ce522183e615a49295141a31e2f2c43e8669228230148e9c1f30ad206ac8c58175177630041b591d320b145068c78bcb0eca28340f4887d24de45041b58bbb02e6090c1b186ff1802150c94a518f90fa031413d8b830506301c43e81f1141a463c605856b0eee30140f5876d24b245b429f86f0a31f0a0c13d887d03e249bc602877d231d47960f1913980d603ca43eca0d163a07749108bcb251a302c43e80a504ae44e4603877304fe2e0c92f87a31102204492b8c050ace077439686f517762a641b491e4a4af1dc492b8586a5230c54947c197250f1eec4095139a4424a3443e82512526095c6058bcb163a030c05a9139180a1dd42b3872d0dea2eec54c834106d20cbc7fb51398ede029450681dd12962524948872f22720da45dd86f5231a46948bd872d039a05dc1558747250e09e289cca0d03ba48cc89c80cd0a8a4a3c5f35291814a283429f844722da1cc44408be70f4647b606680f090fb4a3460592211796283458e81dd0c924a4460291ed06d22eec43e92978486096294ad283182521f69468c0b24422f2c58e8a0d03ba19249488c0523da0da45dd86f50ee22e0c0659293180e1dcc92b872d0b0e304c2b0887d110230048a788670f4605ac360822711a6098c39b865311aa1492949c669050d4a463ba85670e5e117439685d50dde1af2946d2211796) (ReplayFast.packedGroup 6 0x2d82744c6ff02fe0d8a70fc37706e22aaa70ac7650dca49326a2c5c71a8934e602f92129a574a949518b4094d729ac94f8a6c90b3070c90843e98f5a21641f447ab811a34aa3a8c2c105ae382a1d5c59b093d009e01f8027002a004424a83ab1a721eac3a8844b087e3a447508e890b92384c9968e9e9c27023430492fc8f5700fc69c83ab020a009c7098e89011a39c41688189015a04c43cbc7ab0f2d384e01f8d390756041401384411d42172487f8e709ab3173416b84c50d0204146ac885b116a127435685031d2534e61d585cd05ae009c69c43e9825e140c24e43ab807e011470e803f008a388402180270756387c220844b1c2a02347078df926850eae01f80451c421a042e683c30756188c1f48e130bb64cec70d84bd0e12385c1fc872f19454cee01f8045087e385c70a860926890fa601f80450d0217341e1801107560fa425e8e1b087e385c70a860922324d1444b85d9104a4cec1f343e9807e011434085cd0786009c00883ab1c2e19b41f493450c12385421f8e1b0e1218b444f87d32376383a1f4c6810b9a16642ec85dd25ee0fa47048897113e136c42887d3093a44b408382cd1c16455c70653478ea619f29a2d11f25ed4d0e2e682d325f6081a9a0c6d70a314cb62e18207057e0b2c1128e4d1cc238e417b932d0b56087287fc2d1031243fc103533d81d602ba99dc45f22094cde04680a8a20b023430484289a4b176c2008d2491670b5469a818911661eb4882532f85ee0872996c2b105960aac17b8e60a63b1d343a2931b8d6a1ca2950c6d325412016046860921b210a21bfc20706fe20143e64e01806200ac7005309849205ec1ae514d820e0ae414b914d040d495e01a8345020609043f090eb0fe61f2414b8597040d1f5616e92568f971f543e552ff8d164bae2949178a52300e42e783bea463173c01c8206a29b1fbc3e45109a43a1e3440550e383be4a426f8c7272461377600682969b9f173c6e1c03925fd36d6305862e9b2720544614d8d8ed60e726c1c5a10b621ada618c371186135be1108d989ab31f4c4424d45877e44343154d399a7222126a0c68d05b60aa269cc681098a04143e487d10f9e21443d6888b093a04bc28186ac9a6b131434091089a6700ec07c807a9a5f0e441c582869a57147c215488f911e35046b7823125964c946954d2da24a18aa692c04b1ab1223e4478d25089e1d643a5867d07220e2c6d14d25a67a35bc965914d07220e2c3208286911f35bc447931d04623502447cd410462223c6a085c31ade349410382b91a5934966a085c31ade4c243e8882126360eea447cd6f007200c40158d25111e4c72692cd831add223e6b7844f259600ac01880391a8235bc9848d2f1a4a34cc6a290e3088634e44478d349b074b2c6924d5988c20f3a6a0cd6f259635bc6a0802b1ab236346c18df1089e364a6c1cd411ab236346c18db5266e207444d92eb07220e2c31586691b4702fc1434d83a5d635646b793091b86350402584431bba373c1fd8461265a360c0478da308514cb61288d589b4735bc1c783911062209c99683ce9b1b4cbc2e4844f1be135666a08d59267637c46c685951b45363699d8df11a8200ac6b78d8d04a6360c3068dcf0882364e6c98db5040e48fc99b4da39ade4c246e1804b0b264cbc2208ddd1b9e0fec230808d267e0f3a6c6d33b1be235646a0802b1ade4d0410393251b1a0ae46d153419ade4c246e187c90fa2209441093371b6a11046ee8dcf08c20234214533780564cdc1dd533b8c464cea975c60b0c12360c98b8dcea1d30d1497550e388020fe469c488f88c2438c874888ea67f43a4214533d9ade4b2c99dc7590e960e441c5914d0cfa0a1a99cc3910716453414353379ade4c2420683f51b854cd63459190a6671c3c98053318b62093a997c5c30b9e36d23dfc7f70f7d4cb62ec8218a657043415752c7a58e1f9446953298ba21c9c35b5327a64e224a991c52909514b363c980a69b270ac499182b905664b346c94d2da59634b26d1cda3046234b2991d3231b1a08c49658d2aa64b0e341c78391264a085a993c82107754c9600d82af0b560862991c38d071e0e44990c2a9054e16ac00d821ea6370fcc206931aa63f022c054531da59634ba98dd2cb1a654c663c18819116d4c5e1c68391262b187c050824ea6270e3c1c588cca6231834214530f8f1220aa986c57901a60702985c8590fa14c261c78391260f17bc02f821ea60b006410f5303882e0f1a980c5c9040e449487c52ff877e4b4441152fd8f921f443e688250f32226c21480a9090618aa97dc7d10f3202b297cc5db07954bde336862aa5eb01541f452f1811e18342154d75811a02b261fc36906ee30fa6b7d2f11add1aa63e7888b0d5135be6ba822f1add4bce34586b6a5e30e3c1c5833ea5df046434b82aea5db226c31452eb8006001412087f1052d4ba63e8879901512ef61b48bbca5cf49cc05652e5811602b2971c34525c3182c8c252df8f2a1f3296ec1a5216d2c7e3938312961b2c3c586836b163d0f4602583d0a5b717541e352d98d0a041c24e52d7807a4b56087813ca5a7222c3e752d18fa6081a967c68b22f14b361c7838b06714b2e1c783912593014c10b52c78c9a19ca962c375118d4b0e1c286e70f8d48ce9198bbf06d62ee2919c36f06ea30b2649c1e9246528966498a251922))) (q (q (ReplayFast.packedGroup 6 0x32caa19c153281e0c2aa18c01f027131b628a850f18d90e6e1cd92bea85f11fc561542d803a0f9aa15c10d25b950a60ef83730731199e2d585b10ccd509e0b492c0a84b0c1c182814f228d4fde2a993f6a84716cc333542182e6507e14c8360a83b07f41008304a837232438a538f8cc24e3aa0cc29f06c1505e3ac875721ea04e2a0ac0410271504e27584e702a20f9aa08c3b3075e139aa07c20107661a5c2dc540d853a0c1aa05c68b09d550261f5805d0615501e86884eca80b1a2c35e540382ea12baa00c36b0dce4ffe3508714a7fb158429d53df89da4f7c27346a59976328c3528bdaa7f714f40e584ee960f049c0928b06a7f31a843518a8ea7ef1c54917d22f03294fd6353816ca7e7054c46d53f1a04e40441f990028ffb1c1c3fe53ef82a60c2a9f6d3ef27da2c6a9f7c123024a2fba9f6c12716c94fae5bb850916cd4fa602a8470a7cf323c19f53e585320ba29f1c1c30a714f869f08cb70a1a33e29f0c5170a1e327a9d5d3ab1962145c68d53df829a12ba9eec29923264f6e0e5830aa7b3051417953d78a7614d40bc9190a7ab13f46734c6388f6318a9e9c3d50ccd4f4608a81d8a79f1c3c3859036a79b178c1e953cb82fe05dc25753c982a60c229e3ca0b08fa2f92976d2ed0f994f160e284eca787071431848c783be0ddc463486990d220323a8c16b180a48a20d8c12302c9066e3a88e21057e39320ccc1990362066a98dc74f0e8e4c6a9e0c7b1028a05929dfc2d709b2373a9decd1b160213f468653bb97ca282c2408c02a7730cd455e53b780b608729dac4ff0a162b7a9d9d10b06154eb69d68b0119f2142468d53b1957e320c2848c70a75f05fc1b24c8180be451a632cc6508f232029d6d3ad15f6141c57253ad8a2a143c67953ab8a26145465b5299a5364a629d4c013003201fa9d3c05300a20c2a402c6a3100902be87588b0815702bc00180aaa74b05cc1b053a383de069a9d0c05507cd43ce08190f2a29b1a148a652578576495a86ec5c721b94e663659398a6cf022c9b34d3585aa34d2459c5c511654cf6014933ca5ef16f497b51af8a8646ba963c64d258d0a8e02d82a2a5530784954539b899a4e6a865d1b92195434e0f590d2a70b15149c251d78b82475a986c033077d44662de9118a5830e249864cf78a8a33da94dc5152535497e0f4925e892f152424b45218a92148289ec38922794ac62e793a09c0300e4700527d8d964b0292dc371256149162b1927ca43b077c90e51d383e6474a829c1e124b5235e2b090528afb158c92243a5874a235a2b2c57d0ac94e8601c83baa73f4e7c9d0896f06d224e29d0c36b06ee249a9cfc95f13060dc44944dc38b9e13546e1539d8116215a9cdc5cb08160ef29ccc5b70b6a434401283dd09d905be0f7816ea41710cc06e8470a12300f42ea841721bd323e369920a946b1a3416d86bc85e71b1c1794a3384863a22514ca33195228a42408c8e944b28d45124e7f82ea14e2519ca33090e11f46684a33949611e45194cd999b2104c1fc8e7e99b342441fd8e94946f1bdc51b4a5180ba0f9251bc1750946158c29c4a35946e28d423e848919b128d651b8a3508f6294230bc617087928de243848508f228da9cbc05903b13a06631847d18a939f60f780d703b139ce7398e7d272e10047404e7d9ce639f473a83f91cf139ce739939727323a02739ce7d1ce54e669cb841320dd3a067409074a72f101c20683f521193a0620983fb20e139f67408e8d07e639f2740c40507de3a026b7c88f044a35ba489d2690559244648889130b714e560ef81e903ca27229c9c87310a934262b985771a114e469c893931786048c55b539382520494544539194c62c3c0938b36a197432c57e90cb09ee34229c7c65d0b714e362ad842f23d6163c0e181c70a761d3c86a50d38196122c869916c98271dc46094465819a120c3258464a7171a3435b51d18afa47429c4c1f122894e160b59384a70f07840ca538583c2065a930c1df24c1475e1f991d6a70712cc671538189ba4b629bfc2db05552d865b08b62a6eb00ec9ba47ab998633cc2408a428757147c1d587aa800300041de537d910a4584458537b86d204c29bcc3ed21bd4dde1f6807e8fab17543ea46ad898a1ab29bac05326d94cbe17b82ab00364cba9b9c03f269d4dc601a812ea6df0b64086804102794db607c807897ef4db45fb8a94a6db13ec28a8a90a6d70bdc15453698086437a446c88d0c014d7e9af8b7ca6cf063c05653658aa233b29b1c2f7042d4d863cd931ea6bf34642a28d1ca6bb029412c535b85a64d2a9a2c46126894d661df86ef8dde02b29abc461112e20948825355807a466c09e4df18d1a0b746f851db8dde0eea231d1db08c54d4e02982f704d6085a9a8c03d269f014c03f534d814a11529a5c5c322354d26346810d05ba0ab2863c2f7218d4d1602685e3079d4d0e28a8ccca30714548c1533b8c12147c212532d8142187c21e4aff8d1a0ab257cd2490e2529ae5358aff15ea154457c4aff8a8a152c57f52fd8d1a1afa3e2c0d30f8949360f0924d0b0d217e42f881aa54b1dbc32581e909064a8e8f7839ca53f1db4245916d249b477c33a52138ede0e5a8f7d1ef102148460f687710dca150c1ba92c521ff492438a4bf78a062fda750c10f095512c61d984b09d2701541f247198ec61c625b0cb690a86) (ReplayFast.packedGroup 6 0xcfc0a993d1182553de11a87d9101d50ce7c7822520d141bea19910087fb53dc83783fd20e953de20483f1211953d600b801d00fd53ce2fd93d4a9e30fc42048403211953be1128f88a7a34ef486593d1239311fc662851515a542d685a91c9099e12d47a14aef95de33caa76d4ed1f11505e01e9416a9db089482d54eb8ba60f1a3d9c7b3072953a62f384692741539e02994b0a9cb21cc40e54e3a15e06247784b8b97162e441b48b08a08342b42618f469f7f3efc820937d1e453e4683582251f2153867c2822520913e6684282251f313bc677882251e65537e7c9822520e942be75b82251dbd3eb685782251f59422e07c93ea99b3336484d908b08023a2aa6ec33115f953666fc823129b14fae92093eaa9b707dc8ad54d9a94a3814a62818904463bda719ce330462088c7d453eba53219243a787470e520a0405f875328ee09f420f85e71902527c7134c45a7d60da462254d78a0e2b72a68c5e904314f56a68948695df4f5457284f115dd4f5628493d4a9ab3dc41118e4ea3c31db48f08672a997532ca43549f85b6527aa69c6090c163eda6fdce07045237ea5d9d16717664e7271bce371f5e088c74e4e378462089471b54d1915a51ea8fbd4cb23ed533ea178acca99b17fc2fe8b00982731b48658c1327a1532e4568c1aa623023c98854c98972132c8554f3f89a2132425b8f3ea98f1344708549d802e5272719ce33044a3a62a62c2231d7d530e19f8e2683eb07d41d154c19bf608947035289a462173c01c9288a97352e419f54bf9e263c842608f18a47f48c491f92b0a97b0baca4082e2a9770baca5cc2f705d144a601580732252081aa5bc44d0e5942c62e190b09c4f52d4713822f044238d2713ce271cb952d6116823104463dfaa59c5c30b92173c84154b18bd2451aa57c5e904e6451a713c2251c4d3a5e272853c9cef39dc26c84c3206139de80684c52009386673b8e111c3213047104e779cee13642618e969cef39ec2628e76a95b0c2446654ab80825132a54ce43044a388aa53c6810d5d5296a528e6d044a38a2a52c22304623e32214c82f0851528e64f8c8d08fe3272a50c4f51949527e185833ea93b008c100949b82720ba2a4cc74f0e8e1ca498d86b3236d525ea4a9298a9130da4a444e2f845a38ba43ed48510f938be1108e2ea92b1d1c9555493a006395c2069026a9233ccc2038e1ca91f08c41118f5aa90b08c41118fa29337432c4cd53d1a90a33d24cdc9a7134213ec4cd53b584024f42196c69706592b1e01a8e1089e713cc5634c47988e4ed2a45c74f0e8e1ca498d948aa91b1d3c3a3872ca9171acc9c751ef8ede47bc8fc5225a44a49aaa44c16921c551fe9f8840507f24002a14d0b91fed4ec6376852498db4ec4636947ea76b510ca144ac7958e4ed465084f7194d4a6e0f68c6583ca245a631cf3f09823cc2627cc6318aa313c62b4c6398ca12146315299a5324a6c5658ae30a162bf2a43c76f073952168c18ae2a8ff51fc55d548389da13e29f5d3eb14e1306e3b78672982f306c23f8c16a3bf477c3384c27984e0c6457d5481821a04e2627c47f189d51fe2838ab6a8fb432c6388c6d156d51ee3b7866e99d333a427e8ae6a8f31dbc33788ad23ed519600b8023040251928dcd18323722b7e56f8ae2a8ef07140e980fe8bf317e43374c47a88607940ef8a6c9657311c1b583771655311e623836916f151d605f8456989b1b9c0b48c4ca45f1b940b5854b0a4531369178716965f31341b58377165d31365bf836918994f4e2f393d2a8a327a451147578eb21d5c30c824f28a202640ec5473940a11e450154718902313a957ca2306f228028fec74f0e8e15b49574a158aa647f24f4c9e913d60dc450a439b87364952a37d1a90b7151b635982e8967f0db41b78b3ea433157c90c49e986d60ddc4f4546b85a23cf2a34c1e503b627aaa33d0270dae40aa7e8cf11057e3f42a32c13905c1518e3249172a8c319142dc53d1a7a200928d5c74f235618fc98d91b6865b04642574327a8c20c9c510832d13a50c9e192832713c551860b68a0106662732a1ac299286a0d829e2d3c50c614f3602693cca8bf517c1ba837713cd517e4fc8373141d51760e1858e9d031d3c3a38728943f3a0450f529ba5324a6c28b850f1939516e14e8698a8b304cc0d353fb8e9e1d4c9fd542fa8b250bc5655459890a11ec56c545786da30b2a2ac29926114f463ac875702224f42a29c2490145514604e943ea8471dac1cc4c33875e508a59ccb3918660dc46424fed85723fb2a27cfdd0582417aa26c10f0271512e1b58b26a77b4ef4a26944b15f5513628a85031a0d512e27d8aeea893179c1f554478d1a0aaaa11c3b12846511606c847098471b143638c22a88707b40f081e714c55106a208409082a398aa20d049081639b29dac50f0a063262563cac5158e13d456744f389e6140428b850d19d113ce9da8ae709e62bc2a1fc619049d50f62a2854f193550ee64784f8986b179c1f142bb85763f6259dcc8916760dc461a51819ffe3c441618fd089f313e48c051ab8d6646aaa03d411280d2cc61b3837306ea2cc2a14cabb03b62ce2947c1df06e64a3ca1454238b5a508a10fc7590e9e1d5c3a3821e8127024c04881d8a873004400980e4843f465c10f4adf89f62b7aa1bca6d02522a52a1ac1cb060d4a6e94d8cf50a1a)) (q (ReplayFast.packedGroup 6 0x1f243e8882510ca109c6d685770ae61b5c28c84d1096e35849758db09bd3004c03c4555809215546db4d87884a182486c4555809235246d993790aea15dc2b986d70992146443088730aaa1c346ce485f84ae353a024cd4926f201242dd83b78aee15cc26686d7076e217c28c44278af215d46f440499a9201242134d8584a2361a213d3790b76350c2138deb09a622dc9c1881f01d621d46ad8dbb04ae37ca213c5bb26f200b48e08de50b46109c8bc8d6709b24f8a213c5790aea14a46e888b71032209421284271be6023404782559ab609546c240499a924de402453e38af215d42bb8c9b197e21fc6714dbb8aea15cc6dd4049a56220643c188230fa615e42bb88851ace4f8c0248055079a37129f1c5bb007247046f2803d2562207c43a8819104a15d42b993e31bd6134c2ab818328994f8e2d385a50b4615e42ba803d021e45e40128529010a109c6e851c189820ef48e093938aea15dc3408498a70715e42b9848f2a0a0eda9bcc403081e36da6fbc5750aee1a0425e8df72726126297cd183027137de2ba85730e1212f42aa4df580aa34ca6e4c0970049025604a80249b771c242aa4d5f8122025c86a4d499abe35241188df4884b15e42ba86090849357e6fa951f1abe21143c1951b26f236ec01f8d6b1b9237be20b807e9ad715e42bb92f89abf37d4a8f85730af212349bc8dbb007e357c6b585770cda37dca0b84171b92176c1e5882b10c617ec28c84cb089637ba9bcd51f1abe35ac2bc85770ae6133c40b881f1036218c4238519091a17ec6fa451b90c6146a6f4c08d084d37562ba8577020a126a6bdc82510e1357e6fa8d7b1b7637a46ea93e3108a15e42b98d5f1bee19b49c193790919357e6bd8dbb1bd237549f188450af215d42bb85730ba6113c9bc8d5f091e023407584271a9220c4981882725f237229f1c5790aea209421284270c1202346fb844f1abd4de66bd8dbb008a4de29c1cde91baa35ec6dd85790aea174c6fb8609084a209444b91189bd335ec6dd843f1bde35ec6dd8045075a15e42bb8573270610dc21a842f27c6264c6608cc921a212cc6f484a328de3244a8fc40f1be951be1d683c128dd4f8e6bd8dbb008a162c5e5858d0e8651349f153839bde35ec6dd80450aea15dca8f858b179616343a2944d038a37a42759382aa3f37bc6bd8dbb0af215d42bb857319fe33446768433008a12cc6f4810f22f2168c9cc90deaa3b1de489d531980960f326bdc5790aee173ca8e8d49082235ec6e4804b26320f326bdd51d1a92088c6bd805f075e07f420885790aea15cc9588819103620944288847091e03ac6af80412a3e00940428097084e3752a8fc5750aee04040878de9096a126aa8ec403007a15e42b992b11032206c3c18847091e039c03c951b8af215dc0248055079a3722a83c5790ae6541aa8cc68509410a563428294a7b315b49ec442b8c1210aaa8bc48b09062f8a91ac6332469544602f9510aa2b0b5c1608f06aa272a2c0358a02aa2317bc1f3550f80e201bc4e6550d8d9e13b2352c6a527ea2f443518ca0900705a44019254a7eb1a849fa550b8d261a3c3ad55098d961d6c34984eeaa0f4ac4246950590922072a81c6890d0e1d6a90ac1e908fa4852a80c133026a036a8e7c0d3239d518631b9460a95707a4a5554ff87aa44dca7ec1d308e953ee99b8141220953e60f4806b29574acc079549787aa4a2a3f2c5fb0ece032c89f87e52279522e1c7833f1add51fe1bb90e2a8d3193406584f0a8b317ac3ad50fda46643f2a16c45908aa505e2e990dea81b07f413c53c7a78e5034501847b140950362448483179d4f1e9e38bd6a7e307a48fb525da4ba0c2a1f2c5691795016602c83e4a7d707a418a50fd98b60d9c61d412ba1fa04aa820d04121094a962d7942c944f32346508a27193e31442fd92a4a7b3192439753c9838e073405d93a328b204d495a53b58e9e1d0c33e53b382a6323c8808c33276549363b6924c985f0ebca7c4b35966a30bc1b88c6896fb0dac5be4b3996562ce213bc27729cd4e6e6888d1d0a962dd298dc4d9251149f665a8c5506ee2d2293cd0030812409a922d3f128fe40241f790149a6b171469a48b3805e22ca151c111054548e60d294aaa197078ca3450b98d9a5032653c32127b132663299238990300b49cd4c458da64f22619c5ef1901304e0a6927c8de31bec92244638af2118a1f4c10507d113c62449278849315b437840b7816e525a0facc99291632cc2788ca6816f02dc0fa93eb0e9e1d1c3a98649255630cc20b87290e5a1acc2b093df26361d4c9f58c33082e1d3c3a386490e521acc39680770ac24f7c8fe843f288a113429f83ad255602dc03a81f5050a096407b80fd282e0b849da824918da4eb48658c13239242e456f8c44a63731b4865908b865e0cc45734c338e9e1d1c32487290d664c6c845828504b209f40ff861918661064a7cc5e70b71528688683b6a7a3409c1128f789f0708947c14f7d9efa089481940b7850a02da8c1c015003601fa674d0cb15be33a467a4adfa3062b7a05bc74f0e8e192439482db05024f449f5875327520cfc9d3807f295e02dc9ee827d287e0962a45cc990a0e528264ccc9d194213ec64c53d18c924f443328c3327d6522c07c949f83fe09629e8d3eb00ea1924a46853f061a1d3c3a3875325560a04a578729293e) (ReplayFast.packedGroup 6 0x139c0e9875308e920d60f7915a843f15d42bb8d91043e366c682421f9b2207241db80491a92087c6c3883507aa218a10fc21f10b90e66925839890bb072427581c50c621d1c2c681d309ce36446a485751b0a0f5486a885d087e219210fc5790aea1d143a98631038e087c86a8cbe843f07243a28631038a13a41d786cf0d9636440248d490aea36144cf8d78839315d42bb821f039236746c88d049b3b15dc2ba81c91b37352468186a119c5072610f81c91a92361c1ea8d85043e36463ba85670b15361e2bc85751b0e07140e384ed0ea611d465f8cd50a1e2b5a6c3c6310e8a1d1c3ba84ed29fa3612432c3b710c9345e2ba8c9b149b32b42878ac88393087c1db8d490aea0724955924103ee1d1c2c6885d1b0a11cc21f8865880636da0e4c21f1a9215d40e4858b0ef21dd442e8a4d0df6122468b46fb8df6326a0e4c21f10ca18c40e485671b2201246a485750ae221746c28a4d0912366c32c8d869b370ecca85847521aa12a425783df0862008c2dc4865843e159c6c883b7009235242ba87470ef221746c28a4d21aa12244328cee9b2335242ba81c70c621de43ba885d1b0a036452684891b0f33bc68bcd170d4234626c2c5790aea20d465f4a4d947e29343508a4e9af732a468985750ae6142c676486590ca10fc2668db6843f15cc2ba821f175332a457a850d19d9087e2b9857519da01246a485730aea15e466883c525162ea42bb8cff191e30944da83b3241635ec0e990d102a211d41e1821f083600f410591c69af7543489b87530d9611bc6bcc4310b71218e6f284c1098a218a6b0c46f08e21d4c277c1d309dd356e2b08be69aaf342c3508d0897cf11bc238874f17cd301e29a85370e9e301a6a9ce132259352e0bf92369a8f15d42b98cec9a7f15dc2b98ce4995f4e3466748358af215d441a4893a7f611ba37dca3f091233ba37bc6f70df616e243bc5cd097a1c3416994a690e7036423a48659bd6134c26b88639b6e359c430c04521bd0c8619088bf1849217664d8caf0d4232b2426c017004604e2424c013286120d666a86a119ad20c61358c328b7f09f461943b79a920edc33685bf0af215cc20786d7091a211c42688991126449c30043b79a9216fc42488311b7210141db48319092352412b8831088a21842df840f076e13246d948318b7e15e42b98455081e0edc6a78dad084e20d44188863104e211c4328d6b10ba123c26884b71b5634c40738d611b6200f402a944d00f6158c2b483c490c311144248d490b7e103c1db88651a9e36cc430887310ee063c6ce485d8af215cc42e4d3790ea155a42ec4131ab521260248d490af215cc2078d37109213246f6844d087e35746e984271062209c4238d6b091e34fc6e348499a6e103c0248d490af215cc432885d10c21e0c41288491ad6123c6e38d3f1aba110c6e9842d1b0934fe07593031a8d34de227844b0882103c0248d490af215cc69b84c91aae37342138831104e211c6b5848f1b8203ac9818d3e9a6f103c0248d490af215cc432885d10c21e0c41288491ad6123c6a5842701d636f49818d369a97352c6a94d6589a235926adc0eb091d352e21682531a9535460198427105e0eea438d50507751556018887a885b15e42ba808f0c1a10b21e2c5790aea15dc2b98cff07aa3342024cd490092174c1e285551be60fe42098dc71a8e015401f93768aab0fb42cf85750ae6103c20883f71a8637149d08555087e10bc6f58709099233c48ba8cec8aab374430485550849212e2128d7b1b7521162bc8573084a1234416c84710610f161e28d49009221c4336882d0af215cc2268443091a2114425882510c6109443284c91b99349e02a8dee90e3174c416804310e221743c18d6b1b8e08c46a380f91ab5223600d813890ef15d42b98d5090e3219426484b709a237b46f392391ad121962bb8573268120b62e985a30b7621c4432866d105a36946ae81831bda22342ba85730fa221dc6a8488d845e446c6cd82b105ae0b046b48d91021a0aac17b82251af120b6432866d0ba635746938dc71ad620b43e9888c9aa313242ab4d278ba6219433684170462351a446d35b1b4d219643881830ba616ec2bc85750ae60f042468da5109e212c3e9887510ca35746f685590aae1a9c88d48658aea15cc4328d570e121562438c5d30b76167c4388d5d0cda15e42ba8573111a12344228783104a35ac21282311aa2354c69393a129d210bc6548cab0ef219f2446c88d0462349a446c4171aa2176c6b586d70f062232438c5d30b7621942bc857310e21f243e88783109a35ac2478dc701ce03ac6a3803f1ab7105c93348718b7621942e985bb22360ac416b82c11ad221c46c848658af215cc336848d109e211c42687d31132224c896862b0c5a16643518600878b01246a48865078921c60228836878b356c01885d31be616ec2bc85750aee15cc1e083c51b0e060c6d28deb0e12156443888790f061e6c056933d015600246a180e7079a499c6e24da58aea15cc2b185691951361e6ad80311be6361c21f8dd11c2644b444282b10106359a6c3cd5b1be615e42ba8deb08b237dc6f28d87168210bc5a34d87831651346b348658092174c6f985bb1a9211342218deb1ba21c246c3485f912e43e22aac825112e45946d2451985b2020a024c555009235242eb885f1b3a36dc9bc85a326b6)))) (q (q (q (ReplayFast.packedGroup 6 0x72221cc43b00f615d42b9842f19d90ec60918bec83af114421d807b009215cc0eb85d50cfe21fc64e41d788a21bec1d8843b00f615c42b989a103ad0ec61d983b1075e224a0ebd38f195e34c437b85b9087243540eb84e30eb51bee21d807b1a8d19fe02485d526f1114621d807b1a7d10ee2288631038a071c8fd843b00f615d49c68c9a88774e342c58aed07da039c03d80490aea15c437d86590ace10ec33f4aed80f615d4955938d147d114603d85750aee4e34671425598ea0ccc575407b84aa4e34684807b0aea15dc2284453866e45da228c50f15d5095603d80490aea15dc2b98cff1a9e09542288b6d108a1adc2ea85d1085e114a422c6890d1639fa228c5770ae6342c2b885531a46114432c95030cff329435b44518aee15cc2ba8cff0e7206e40da8d071a161a6c2179201180e310434583710d6e2bb42ea934c84ab01ec2bb85731a9e342c2ba8cff00921a6c39c81b50e6a14fc422862326521c4433f868b11921ffc6ad8b6d085e112c2288d4b18820dc4626925b099e09526adc6890aea15cc2bb857d19fd211603d85770ae6353c685857519fe012434d8739037206d442285d52276341c689c53f085e158c22b8b6d014a2bb41b88c41180b05fc6a584ad1a252bb6602917c908b01246a7807b0aee15cc685857519fe1a6c39c81b9036a1cd435b868b085e158c6a58b6d18820dc44228aec9a9f15d42b9857700f633fc02485611a9d355e6ab8b6c9a9f15d42b9857719fe1bcc6a74d57824a2bb26a7c42f27ae1a2c6034d4982fe344e37f836091a3234440a83149a1301ec684807b0aea15dc9c68d0297e30ddc42248638aea15dc681407b80f6071c4318bf10c6234162ba85731a252fc643185750ae62fc42878af4994b174433e4bf180f62ea60e38630949b0e744c3cd930dbd138e3a684e3043d219644b91128b7701242ea866d0b7636da431c863085e11bc1ea938d2531218e3a9807b03a611b4276485d8b4e16dc35b48458aa62fc450a465d8baa437c00b85b8885b19841ef847487c3067c09c41c980921a2c346867f039109562ba85771b5a36c46a781070942438421341c98aea15dc6e88d8f1bca041c250885510661094216842704aa37ca03dc0490aea15cc0e488630ea601ec345885d09d60f540e286311952143457a407b8ea6504432e804927be0f541f0846900f6175486f8017185d01ee32c80490aea01ec9c785d10a7a4de42dd88451955218e0e480490ae2435423a843b07aa0f7c43193790aea293203dc5750ae6005c4c389b517524aac03d48638762175486f80171af114f66dc84cf096a35a48bc8de68393072429e443baa061a2c34381d509d50ede9f08acc83930edc0e4842f087521163368db6839301241db868b0ea6504432e8661039216e221dc0490baa10ec2dd8dad1b6e103c33688448b77100c2dd84251ba219b4a8345bb904a2064958443b809217442ea85bb1ba636e46f98405099e131c6a88d691bda48e46ae43b78ea6341442e41c98e9e07240e5842f1d2e11c20e4c7530ae644dc9c689890ae64e3428689168093072443188d7194a218c0e483b7009235242bc87450e8650446ab88651ab62f2c2c681c3038a14ec29c91a909da128c1ee8d651b0a10ec4268d669acb264421a85b89ab707242ad886290cb0724431855b10ca07244318d570ef21d0c6a485790b1a070c0fb853b1b0a32346618489146121966ab83b7009235242bc90df008a21946b38c8c999b1d1c3a294fe995f16ac2d783df1a61329643181c90af215dc652938d1999329643181c91a9215e42bb8ca51ab61a84657858b0c6215740e3853d199d32be6a48d5b0d42218c0e485790aee1dd46574d5b8af215dc65e8d5783924e344314ca590c607243a388d78ab6162a431cca50aee15cc43188d707aa2bb4684850f1ac9235e6528d490392235c6b28d8510c615dc2b9846f08e21d4c0e991371ab6355a6b2cca510c615dc2b98d871aca32942bb85731b39359665281c9009215dc2b983b31b36329443185770ae6361a46bcca510c6072402485770ae6235c6b28d87075a15dc2b98d9b99ca128c4d08d309acb329443183b711ae35246b28d9a9b3b21746724d9b8aee15cc20f8d8787aa33926b2c3ed0af215dc20b928b1b8a37949c98853104e0f2c2c085d9244635da46bcd651a9201240e48ca51b0e218c1db88d71acf13446b348d7885e0eb42bb8573008a043c46b8be707aa0f644d680250dee481a46bc04511ad35966a483b71ac9361e652886303920f5c330842f08dd359625b8de482f305e4012443b894a128c29485b90876009402284c91ac9361626684c9096e36cc2948db0994b15e42b98cc115b232462878cda91af158ca2648638ae615e44318cdb0ae615e4648850b1981218e0e480491a9215cc43183b3194a128c4328989193a4e3c69883df0b7210e486a81cd11ae32d43508cb29a634e3c23784750872074ca8685b890cb0edc0248865078e10446a14ca58aee15cc65288650aee15cc6528411076e01241e38d42975310442018d3090c715dc2b98ba9076e01246a4886319c92ea60e4885d17521d4c682c74f08d24aec2754ba9975207240e9853c975321740e484eb0e9a087c29ec42f21a9087e0e6846b0a7907262b9821f0aea07242bb8cff0af2334442e85750ae60f145d4485d89d2) (ReplayFast.packedGroup 6 0x2d4e29484ae8f630b0416982d71e0906160c282bf05a23f8a0c2cf2b05723c3a0b2c0cd0af2203c40987b10f4a07040b2818501d903be8f180ee8f7f05143df8ca6964b0da48fc4b0d82d20dc40cb47518a961d4257ccb0d16622cfc5924af5a5c60ae487587c922592b9e2bf926c95bf120c8fb434f846e0d3a0d9c271228d03d606c91fb07aa51dc20d8443288903be07781b301e91f061c381450f812b560e5836095871d940b5854b21c51f96366830906160a741a0424995ce2b545618ae915ea09ec14089d915c6122c2fd8767049229a40ee8a7f28d244fc5628adf0fca22ac3698153191e210489b83c908ca2b4a57ac1f923cd2b0e561915d15c52b0e56a824914d215443af828113b207742458ac295db1be4a0c4ae18dea45ca56ac28315c92b262cf91d4958745b492c827b14fd09261248ae69547122c8ef916c84930924533c77d22fd09265338ae303d607c41418ae509160924574875f04f629fc2fd864d24b24a7c95680c50a7e4a045704a6785022762124c1f10eee09ec1244a4d866244d23fcc20b01961934469923d01e51f6e03585fb04164a7411a87db0ff11f9628a89d9154629fc24587e48cff172433f48d99cee52fa461c329066a05b2460c32d254122ee16c8340917317ec11a4295820e0a52449c75329ce0c2243fc32d259e0b8a438d5151fd20afc79a477b880a1dea431c5cf0b8640223fac5cf0b9a170c8424797806645aa053c031040e4b7c053477ba3b602aa39ec03310e2124a39cc33127711bee580832f190d19fe0188d528bf317e427a850f15e517e6675850315d116ee1978b048afb07fca064571a2021aea2afcc8f186631122aec29b0605114694281a6887700bc0c480ac885307940f489de866749cc972432181161e02097c797025d0bce00c8de88393283445b417d88524ac203dc54711b101260be804905e601ec2ad81b989c617542c681c325e60c8203dc04902fa01ec39c85790aea06e40da8735039232fc8ae8c610d36159c2b4843b19ad0bce0be915d00f6012434d87390af215d40dc81b50e6a0bcc63081c90666335c65f856908772d545f88ad68667159c0be41c98af201ec2ba817d22ba3184024869b0e7206d439a8bcb0b162b5c5aa87790eea335466981c919ad0bce9bc817d00f601242bc83330b4a169c2e884510aba070c0e2855f0b160c843a287430a7610ec25284ed08ba0bcc6468c950a1e2b0a179c42107ba0bca2afc55b02f915760be84ef8ab61632228c07b0af205f429e8a6716b6143c5a8443b82fa138c8ae807b00921a6c39c8579037206d439a857708750cce0be853d09c6457403d80490e7215e40dc81b50e6a15dc22884ef18be0ccc5a9453d8abe2f2a199cccf197a1a6c19944ef80921a1c345868902fa13ac0e5855b0a7111460be845109c71dd42ae858a887732f462f8ccf06672fc456a43218a721d0c2c5417d8ae615e403d8ad90af215cc6488cc082f305f40bc42f38076372212ad0df008a06b20ebc3210cf906f6a72855680f701240dc87350ae601ec3a181bd04aa0bcc66681d70baa174433f83330ee61dec62a843b236a14fc2be8457169249f405290e2887710bc0de4333837a10bc0eb867f04aa01ec1798ccd0ae632c402485d10baa06f43a387430d361ce40dc81b50e6a46d486a853f0e4632742dd80d9196a15f422b87111b7210ec05288cf099e1eec0c941d780f606f40eb8333009110ee5a4843996ea12244fa42f3837a075c03d804905e60cce8f587230d6d0c863b986b685e709542bb857300f601242e885d50e6a06d40dc8739037a1d0c34d91eb085e15f429f872308ae2db468580a51a26341c3bd947f18ed09569c681bc83930ccc1bb84ef15f2508a0dec07b03921dd40eb80490d6e01ec0e4877d037a10ec2ba85770cfe09543be8ccd15920ccc62941c98ae615d421d81bd03920cc463e41c98ae615d403d843b037a07242b88ca8839315d42b9857719fe0c343a3874507aa072457a832d064106f603d85750aee15cc21c8cff037a333465441bd887210ec03d85750ae6138c0de8d150eee1dcc63e84ef1a2106f621d853d1186205445c87f5087201ec3a18575036a06f42b9857118fa0bcca11457180f615d42b9877b1a2212241408a4a89c710ec29e88c1114e10e403d80490d361cfc39c8575036a06f439a857309c617e468844e38ee61dec68a84e318f914f6024869b0e7a1cd420786de89c71d0c45c88bb11861fd445088150e260bce962837706d62ff45b78c43217e508414482f3184910e621d857700f61de42ba84391a021df463a84ef0092138c2e885fb1be510e603d87790aea14f421c8ccd195514f603d877d0876075c0248575199a10e462984e30baa1744277853d193513be024869b0e7a06d439a866d1499138e03d877503ae114635b8048887301ec3ba81d70872012221dc8631a0a075c03d80490aea1dd46668cad087319fc35b421f83ee16320ebc1d7043e15dc2ba8d0315d615dc2ba850f19c5087e03d821f03ae012434587470e8a07241ea84eb038a074c2c690d51a2e10fc9bc421f83ae0124345807b0e8e1d142ba85770ae633fc0e483d51af5075e03d80490e861d1c345842f08de087c86a41c989de11d203dc0490ae601ec21d845103ae1a2434584391ac20f546a3821f21aa196464e8cf30bfa)) (q (ReplayFast.packedGroup 6 0x3348f68169070a1e743d19247107622040a1846522da0f2426f853f12ee49d42764db989161db46dc8369125603346f788fe9b73122c3b68961019a37bc48349a791de23b41b488e6932724046f689931b72122c4d3499386a624046f681fd12f6264c49988f70906192ca7791ee91e7254c1a989011bda07fc0628dd304b2188c32489a911e625ec4c98969138223dc241864b06d64fc2479cdf711e623bc47688fd0c9611fc0f6836b23ed37de00e81fd002e122c0f58df71cfe01e47174e7f9cfe3a5c4b989830c9647842a689749d2f532c1b5864b133139fe4b0895f1cef192ca654df7891636e600e81fd002e3e2411180791cd126a61a989011bda07f447c8995137625f44b589c5090203341b58f89044608846dc49a788fe23ca4a9c27d120123c62a89242915b3e0411290388ebb51ec45692128b5f1d744da85af12651d763ae89310a8224b23aec5450a9e267a2d7c54913410d4e480827d06a50e1e0f2832f13510d960f4948686a70e1c06282010b5e1d0c0ff81fd12021d1c13c81cd06ca1df43ba8352870f08042d7874303fe07f4480874704f207341b2877d0eea463c1a9d39f040216bc3a181ff03fa24043a38279039a0d946fb877d0eea1d7413f8ded10ba23c473b8353134626444b189ab12a60e1c4d34e77925624d449c8929124e24dc49285790c96120c1c185fb1ced0d4e480827f1bda07741a989c51332260c4e3864b0906265e19885fb13510d4e4808ded0aa60d4c4cb897312fe25444af83878af2192c24185fb070e39de36386e721e1265e2a981dd03fa47e4409880d0f4a228473b8997090652148874e7783fa50043508fad1b2623d62ad896691e323e447788e711fa23d447d88ed23f2154c92494008afb08040ff835d06be07343a7857c8b5f24044788df31bda16dc011801d0b5e162c318841f0ab607140e383eb095e15f43a984ea931b01ac4844353a73e240413f897d126a27141a9896a930b156c21e48f19bda4a9413f85a703fa005c86f8df31ce62614478898d090621f26aecd5d298137de10081fd03fe1d143a3830b03a609e2392c13d0e4937ce00e801700f116b60f485ac9bdf0cbca7c4ded81c619942be4deb8c9611fc60d4de9844a3b5a432c60d02f90d4e37381690eca077c90e9489249e202c40687ff11420d4c88188652739379e0628641293d37762a58d929ba708040ff8d869ba31924062949e9b9b01e4a52493d9c860d14725493b9a9e2132480c901127a143c49d4dab82fe36aa605c42f1815197e32f82789b9317ec6e44d5b8e9a1d146ad836085430a841b2423590b2018c11a4dc983da11fc32589a8995332d45a4854b1951371e26a84c32059371632d88929b83268c4a9893b22a625d203ec03f00f936f63b290ff072d36e63b894aa9b6f133425b907a9b67132426384b320fd34562a485530a9e34526d8c371179936b676a905903163c926d5c20103fe1bfc1b24da783be07744774adf8aa21c5a4dfcccd227526c64d8837506e62da24d8cbf306ee2c524d4c76f25450fd61fa8e63080241221fac3f507e639b24cec859034d263e78e866d1e3d262e72983f31cb9247e0e2914492330e0c0b591089223188ca3a490f83ca521a18dc31b2269243614c82e08b6b070c1b145b3818a06b22d6c64b15bd16961bb8ac2852f1a1414b45118bf643c21d9c40f20e10ebe11b8258875b0eb448789a8875b16941d985110b5a0eb44c58515131d0eb61d783ad083116b61d683af08322432288c5110a26145c4df45119232144448f45a5933a16d42d285b30b5a24444d8490f8a0613d448749118a1e24424d4c9a909ee247a6cec4b9099e41121d9d4110e8a0ebc1d993c309d1366e0ef816b0329364e37287650e29363e046860d048107460e8875a8fe30b7c09e4297820e0d1414b87f12261361e0b9835c90cb43ac4324d85858a48c25dec5770aea1282598cbbd166135ee89083bc9af3079419794868e531d343944d69819607ac07841858f6206126b3c767019a120c32585fb2395359617f821c9abb08c4a624d5b838645126a9ce330e1e52926a7c1f10745352e14c82e28d4f04a435393f688ef038c23b44978dca125c3af86a110ce506a5dec37715f12cc657c8b311779351e19a8331158134fe81582c520bd34c679482d720d91c9616981848e3f1c9438f875a9a47348c28b85111529348e5ea85151515345ea8284909a273c7480484c3205d344614c83409a1705eca294d0986d64afa682c5610879340e04f843c9a0311e46014c4ba782203a307c60f0c221d6a5bec3db0da641ba59dc6470c7216e2537d3ed14de04a454b439b8ec615441cd45718e6215c2596cb3b16fa2cb41bb8c4a96fb0da45be4ceb834a2f2a667c14d0afe044c667863099af04648804cd58d1612ba669c09901361882667c74509d532f665e8f23099a3caa65ec4cf09a2412a61cc379187132be369833c995b3cd42648f30995700cc1dd409583fe01541d7803b0129329e79984d1210932961a28f6a992b4e2c1704c91806e0eea63bc3af07b6053427584a70b712ade05988488493092455b43e989720fa263ac3451bba0902630c48115b5317e0f085450b0d1c4638888a5914a19ba620c6d327dd3096294832c8ae315c48974c0786c24c525fed50b095d146e28d882a97e3175435f4b5b8d16) (ReplayFast.packedGroup 6 0xe54405914f239e26640c9842f1371064e2a489aa814f066c10081ff1b560d7c1ae86730dc21d0c0b381c302e6029c4c1895d137224e418b81df03261c443f185248e2321bc40a839d0ed6271a0c9c353014e19cc4ae820b0336260c10081ff06ba05cc49c8dab1372070c1af87430686064c12c87e106e61f8c3e083430e221ef2293c52722611f8e29f85450b1e27023f0c1fd03fe3d3c7c78711a2621724293d0eb10bd064e1a180a70ce625740ff842306a6082c0cd81fd04ae064c7a78eb510d644c20c9c0a70ce6257410081ff06ba05cc49c825708460d4c105819b130607f41b981931d5e063c3888f590f32112c3e892311ea1064e053819b130608040ff835d02e624e41b9894d068619cc4ae825708460d4c105831703fa44c4306808f0fc61e640c987111d623acc760925705be3a8a0c9c343226243ac3e487e10fe6029c339895d04ae0d4c105820103fa21ec87280311d61029e10081ff06ba05cc0e1816706be1d0c339819b06a6219c4d4820b032624a418b80a70a4e08040ff835f0e9e0d740b9819b12521d9421181cd06a624541ce880b229e473c86a892a922b07a405f88e68a4f0dd41a98dab1262082c12b8915088e149a48acdab068616dc100802303fa07fc7cf8f531eca172430589ad095e3e6a053c19b040207fc1ae817310ce19cc4d4819312520c5c1a98dab1262082c0e1816706be1d0c370834304b2029c21184450a4f163c499854310da21a490640a792520dd4491820103fa07fc0538eb11d5e3ae46498eb30c1a023c3f090eb24ae1fcc3e48ea305be3b04872887a814f24a41ba8353126208040fe81ff10d600c448a8f531eca022c8c285950c9e4534053852711a61fb44374915806207f40ff9131011a24547ac844b1ea24bec9184915933624c2435c7e30f321c4601889b283270d4c0cd820103fe0d740b988670ce626a4105835f0dc236ac1a1837706f225e42a58193122a0964435844506f207f43888c9321d61f24918844b1d6d1c461bb837906a600c432089b312fa1e6432687610fa24d2c43d8710992707f40ff8eaf22623ae24d9c35304b607f40ff8641050e039c98f80a9011a3d4a435c1ff06ee36ac4bc854b06f20d4c100835d02e619cc4d4820b068607f47ac8ebd011600c44d987c90fa243ac3cc8d8f230a4454327886b0fd2234c05449b383fa3af49a58fa8922b095c3e0c34303fa07fc7ae8fab088e3e7c89890eb0f9211349188f96832736ac0cd837712f2152c1bc8673040207fc1ae81731352188c12c87bd122a064a3decdab068616dc100802303fa07fc7a58f590b9211347a88039229a12bc7ab41938c1607fc3118259014a0d0c10081fd0b92064c7b4844d1ec648c43e490eb2262111c7b241939b56066c4bc8575040207fc1ae816706be1b841a18353135a148c43787bd0326495c06787c1121126b634290e9229926a64a883771249219e0cd83531352082c43349a9840207fc1ae817306be1b843398dab12a225544d4892490cf07f4339819b10ce0ac418883391ee126a60ef854b15861ff4927486783360d0c6d5820103fe0d740b981fd1e9e059c1a98867125224c43b28317072e204c4058809229e473c4cd88d52419266e2a3892c90cf07f40ff8f4f0686219c7c7899b1f1611142258f871f0a44c48b09230933f077c927499b9b56266a433cdab10ce266e2a9854b133d219e0cd8dab040207fc1ae862304b202940b3886712f21d94a3f4867833608040ff835d0c46096443380a502ce065c48ac0bf1b4d219e0528ac303fe08041ae81cd06be1d3c1a987b5229e219c8e7911512e6108c86a419b8502066a339c20103fa07fc1af835d0e9a4f6a0cdc353040207f40cd899b050619cc47e89c503d6122c490806b09fa1fe44d98c4112b919ce141819b133619cc4e18515123519ce6f9819b133619cc472c8fb0a2a2392452c8a5245119ce1a9876303fa07ac245925922da414c956853f0ce602946a991588ce70d4c065864d03fe0964311867311561e948f2891511fe250e0f892808ffb188c9ae472583fa07fc1118f4e8e0f01ac490419b8e0e37cc47e877d040245fc490884d00d621744d4819b12991c1e2be894305061c94229885d06a60e240fe870711f2239447d88eb0c9a1d842fd820b0d8e4a747d88d770ff91c1e1a9838903fa032c035891b123a241432687610bf6082c363913d1f6235dc3f487070e811c964a185b70b4e1ae44d6806b1206080401180170e4926b610081ff11d20dbc1bc88ed1b0e239a4a1c01d002e01e4141894306a608040fe891b123a17ec71a8e4b04160ae448284531205250e00b91770b6e080401185a703fa26b419e86b918821c940b68503128526b63be917f13532174a4e493d840207fc49e499b91ee245c0358283137a007400b89bb00f2245c0fe8353040217ec2818e35135a082c6208956932701e44804953861a0e52480c1fd294923ce10081fd1882266a2bec01d03fa005c6e64353920209fc1a9456b8ee615aa232c97b121213f44bb4353920209ec4a98353120237b4479846511f226544dd897d126a120406687710afa26a44b5864906d2527c0528c9288cb23cc4a984649103153c4ba446586a624046f6857d13264e7c324949f014a269c232897b09bf24cc1b4896888cb4e7c2b9848b03d636e44b9892912be))) (q (q (ReplayFast.packedGroup 6 0x5c0c9820d046a493c29f942c841b0d4c4be897b12f225c43268761041a17f4452423586a61d940f6846313762624408864d0bfa229ca3d419383264a6c4bd81e71211064e37387151086188c0c9897d12f625e48d7847f12e651141ea8464832707f4a5288430c460d4c12d8765249e118c29f880d08aa228420b8713288a132447989911342034c6e0411d83360a14421862306a624a449389350e221b9c326893303da47dc2c2924e80d3029c0cd835304b607fc1438de70c824e7c12c80a500d224a449c88e70eca032c0f4831510261e9412e4069814e0d4c12d819b050e379c0ff864104b202949cf86690332369c034896f11fa05a40658193023a03b4392871725e2435c316411d8336260c100879f0f461edc4088191072a0474186832305c225320c9c35300d223f406580a712de066c4c18da704b60a1c0ff864104b2029411a80ed0f3e1edc0c99260846b01a438388fc80d3066c053806911de26341a988ef0196257c6d3825b03fe0a1c3208259014a03b43cf87b70f822c32034c19b1b4e029c1a9825b050e379c0ff864104b202949cf8199243a2b0c40987a500d223b406580ed0e4a183404792f121b60902034d21d10161ffc40987a50f762b0c0cd8da707520d4c33981690dc2496c92a85510322023c97888f7020620cc06580ed00d201943c34199814e066411a874903360f949cf47498e220f9449c471187ca07f449b885d0e2224b212ec0ed00d623fa11ac0a7046a1d2412e89c106d625a212ec74903364e7c1a9825b0f6214fc3de8287257205d43f0836b04b91f864b7854312cd1ef60cd8de7273d1ec60cd939f1bce1d240cd835304b60a1c0cd939f0e2a1ec43b1c76312c51ec61b589b906d61bb4915886f102a21b4479895c8ec71424483474983361cde4bd89750a12242238ac1750ac64ae211ac199014e066c11a89831252257c4bd8715041b0d4c12d853f0a8625e40ba8de704191c560cd89830ec61b9c0fe81ff018a096431192bf119e202491589790ac621aa11ac199046a24e44e08715018a47cc40888a703da0d4c0ff82590e6e19044e2864d0c4607f44e2844528f208947c3473783fe0964311835303fa3e2c7e1857d04be0894142947b13891c5629f857d257205d412ec9b90a8226aa11ac1990eca118c40688a104ba08d406287148e2f07f43a4423583321d94231880d1142097411a871592661534496423583fe09640cc876508c62034450825d0a7e203c3ec857d257223cc0ba80e706a607f438a871704163e1c75a803108823e2411a8f850b861dea38bc9570a86255238ac32f062e2412231c31523e6319212ec7650332029c0ff84630e2e1c54311825904ba0314499425d83fe188c12c87650ae607b48f9881310161e9439b80bf014a0d4c0fe88e7019603b412e844704463e1a39bc1ff0c461386062825884bb0d4c1c481fd03fe3e2c7e1825f04ba088c3e380ed0daa23ea231c19b06a6096c37286e712ce249c0ba8de70ac6083695c82868333029c0cd835303064e7c23184e1041a06dc0b4895f12d248742a88813101620343dd914f1142066439b826904161c66479894e83331d9410081ff133e1c54311869b04b202940cc811d0f6108360cd80a703064e7c23184e103fe083440988cf243a257c4bd86e70ec6154456f862304b20d4c0fe88f312a2082c7c384471f1508360cd80a703064e7c23184e10f7608343ff880b119248740ff895f12f61b9c3b192a90ffa2b7a106c8090f76220c0cd80a703064e7c23184e106a6096c0fe871911c2257c4bd925b24aa154482992a904724e1c88a87bd005e040c4bc828712fa039c23f931f12e61e4c2178781041a3e1a38cc7bb040207fc90e880d11421f844b4855125524e1c052811d04b2188c38c869b0f630ba43d8893e8fc319cc2a8855313411386231819b014e060c9cf83530fc21f8c421862310f613844af896b03be1934a3c85fb12d921ee0fe886b9f16219e112906489c3154c4ba854b0aa605a4373862306a61d940ef921d1026202c40688110ffe2284453925b24aa1c4c435820b04be09742708867271a26da435c1fd1f0e0b042208dcf1f091386420876506a608040fe820b04be09744338959132a31042bc92c108ce26bc27092c290cf0d4c3b28389040207f460d866f009217ec961878d0d86050c185895a8fc71f840cd8183273e1f8c373853f03360d4c0fe81ff0ab6210c3118445133e3e1c7e0897d12f2097c112885f8ec22292421c35304b607fc3f9cda304b11f8e29f819b03064e7c4af896b23f2204c404911511e91f860cd8183273e0a142be47c18aa625d23dec1ff014a190412c47118d423e42370c6730a7e4af42be4673a43a2034450876502d207fc68487fd21c5118e0cd80a703064e7c4b784630a4b270449085091355118e0b484630a4a15f414281690336260c4e291f9102620249c693b1137114960c1852511fa37cc490806b135621340928e0e8a4b0d4c0cd89831332194c0ef81ff050a27143b790e3014a09644e38623066253ca231c1690336260c0ef853f0a4a257433989c10a8a26e4370899908c6120423f88fd050a2712370c42f0b0a4142339c20103fa16340e2830b0e8a162a231c35301a6194c1c4820103fa49ac2318843028620544a983028a4b066c4c181df06a607f410583171f0e) (ReplayFast.packedGroup 6 0x388a0c9c01d002e01e41a981fd03fe0d1c1058e2283230d4c10081fd03220a0c105891b0bf63daa0c8c35301960e2410087bf023b01246c540d1840207fc03491a506a60e240fe820d01a204740c88281032625a449988f706920d140ee820b019635b44de87bf122d064e0c882810332064c24588e4833313bc2b981910502066408e80d1041a08040ff8069234a0d4c1c4896b11f20d241a280cb13861efc48d419383220a040ff83530c9a16bc12c80a50326434c473924d0bf623ea0c9c19100d214fc1cd9462832306440688929040207fc03491a512f606644be83530c92096405280bf134e2204869419183fe01a4231820103fe01a48d280d109be066408e835303220da44b5864d017e269c2458193063625b20c8c20103fe01a48d280d109be066408e820d124e24d40c8834506a608040fe820b1ecd066608e80d1041a08040ff8069234a0d4c141863f050a09644d380a50332137c0cd8927068a082c18b886d101e202c3fb914f05e21cec469419b83d20d4c0658369048221b20ccc1ff00d218fc12c82830cd20474068820d04024694381835303fa25ec494895f068a0db41058f6d0c5a225c44f88250fa648c47b18443089a3d947b4854525e1047608e819b03320a0c479895083370474068820103fe01a48d289691266255c4bd836d036e25120ccc11d01a208040ff8069234a06640cd896b12b225f41b68947036f0cdc1ca419b83360664068820103fe01a48d28281036e256c28a8904836f00740fe801700f206dc476836d1c4e0cdc47441b7891607f443e4199840207f44928c4111fe24dc281892e8323122c05f89a6823b0c540ff806901a208048d283690e31034610081ff00d24694479829101a2253c492811d12a21dc40cd87730c7e096405294890a7e151439686f312a90476034892509de0d4c140828311d62564245876d24b2161c62f853f12aa1bcca3140d1852213bc106820103fe01a48d283530332249c08e80d112be0a0414188ed12d6122c3fc823121dd03461a9820b06a647cc2ce8813036e032c06880cf0f76064208ec20103fe01a48d28927052208341a981fd0e661934329825f12d62584141863f050a257c12c811d014a204c3dd88d5270a3e1c217896683330a442778573041a01a43818353071208040fe823b03323d841a58293051608e4326865104c209a48f988130382051448d863f1f1e1724317911d113e001c9684269803a005c134897d0502264a134c1fd00d21c0c141863f11c214947c74239840207f40cc8f61051608341a6834b06a608ec14884ef0ae60e2411c85e504d21fac17781c108ca0514141890885df1fac3f481c105de1d022f2c0690c9207f41a9820d01a601a438181ff04b23e3c2e4862f112e227c41287d3262248c47c384431f0908e610081fd03323d84149820d069a0d2c1a9823904760a442b983890ee247cc2ce88131016032c06887bb0f8e1b242d78f8f0b920a44277820d00d21c0c88e819111bd16be32480688b3b47cc8a882688a4b172488e44ef83da07ac0f089290502239a232c7690eda270a148c8f312ae08341a9820103fe01a48d2896904721194277823b11c61c0c00e81fd002e095c1058f611f1e0a4c148828b0a4a4db471445258b920d4c10582310056081c3e487cd0f02167444d80d1009619443648629227a1fb42f244ef86a607f41058eb488cb01a40ff80a508c7192412c419183fa08047b080690e0607fc32482591f1e029405f860b0b92064446e862f020600d444d878687371bcc2d7439580d2080449d82e0846b1514454420d841a0a0c10681ff003a005c1408235137601e41a389bd0bf6390a11ac20d040207fc03491a505020e544b588ed091608d21cac01d002e01e40fe81ff068e388c71e822512790d1e0fe81ff291d08d600e81fd03fe005c7aa822300f23902106c20d046a25ec0cd897f050a07fc034863f06a623bc06586690ae623843818389040207f43b4839512a2082c3638f4f1e963d741318347052618b42e487e90e82225c32786510b390e5610081fd188225dc2818908846b083410081ff00d246941a9823506d224cc0cd8285134e032c49b8a4d1016453c131820b062b23cc492419b833601a211ac1ff03fa3d3c1128fc4841b08040ff8069234a25a410081ff00d24694106895f06a6096c143820103fe01a48d2835311da032c49381e10c7e096405282350483204c3d280ed00d6241a11aca4d12d90836034828503371924421419984160d4a0c9c811114e204c3d2835303fe306c3fe925e823b47cc9f588f6814f01246cf406980d20664053819b023a060c9cf8193050a210c311823512be25f43b082410a3a152c10685fb12fd097641993108483039c4bc824112f615440f0839b189a3004978802f26c220e2120c1f709dd08d64218623046a25ac3398553134508d690e880d1142202c3ff81df0eca0d4c32694790bee17cc2fd896d0ce6152c1d486e724b6495438986830c1a1e2c97841938336029c08e8183273e01a41a9898303be0a1442189c50c461934a3c85fb138d047608e893907ca149208ec0a7033604749cf83e50e6e0dac3b18968823b01a405f81990846029c0cd82851086188c08e871507ca064c4af896712d21b940f687e1249d08361a9897d12f2193442f41938dce1c5414288430c46)) (q (ReplayFast.packedGroup 6 0x1b5c7fd49698bda35924b3ca1f08f2286a4b2d4b90681258e2c284c7091e54141dc4961a09e1034732495f9ffe0b5c78842a5854a1672498c93120bd25763f2833e92b7121c5e34959821a00924abc04f27d125564aa8957139a04a44e44957824a049c4f3495593b2281c09189f092a7461c98f411b839a074c08d49519a4605b24a7c09f03b114e60bc8538928f12144a3494d8dee14d24a3c479183d2516387870d215125062cd8603093e147421e493f8b4e13a249ec031266d24ee98f83210f2524e6a398a08926f44b49859380926b0d5412c493185ae3c92497c8eb055524b63f88af2925711ec23c8d1c925311ec5ab491f923e24a423d8d009253247c5f2848517c5186e30d843c924f1c3c3164925a9ee0e723d4d47114310eae37b853a86b70d6c1274131820a062c01783ab0f5204c2491c08d114904be017812f266d248623094fa886f05e421b80a2923f2f5c5e7847f17a924762a88543168d05ee0bd891b82ee009248bd22520a524560a5811a9227193c07f49099d120cb23f6c2990fd918568cf861508ad1d7e2a9875e920f036c13c405b80b6015c0ec490588fe277a0e4c02d03910b0e16190f29207007c09e44bb920612ec7a184d31e5d12ee25d84bd1e69240e6318f44920302740ec41b183be0c940d848ff83e247322bdc2d7263501762bd805c8d8315ec36047c18af61f022f3c57b0bcd183e2bd860e91fb15ec5fe471f8af61c7a47dc57b23e923e62bd950891ef15ec48940938af6024a47ac57b2a1523ce2bd950291df15ec87d48ed8af639f2475c57b24d123a62bd9294822715ec08945f38af617ca473c57b22dd23962bd919691c715ec87a475b8af61d6a0ecc57b03b11d7e3af93fe91c300ec9b648df8af601741f348dda3261ada347c5ab0d1e488c18548d58cda444a467cd0708f63322454d2e926952296896803125d122061428a0290f70924574836b155921be135825890db0cc459746bd8b561af21d5c82510a20eaa42fc4dd10864c3c96c432986520c8c559485d85ee0cf2421c4dd0b01072607581c88d5f1abc2cd91648ff327e44f9854313e915fe3fc8b4e8af715ec2bf8ce88fc31f8466047fb947e153452745118d8a1d9c288475d866217ec3ae47f9a8962cca3f8ce1f14c20dac53147ed866e356ca1a83070e86247a3f1c4fd08fe4d0a3f0c481090633ca3e0c03b0d811efe3df8a7f0a2a2e923dfc5070a122a0a3decc33191d1ec6287850919b51e7e08682dd02791e3e74482ae8e331c640a684e88f17440c88290d7222d1e1e3b686748e67152c399405d80ba4e5a239d49508e51d8e0bf86ff283d1d2607080248e6f05ac1bb91bd0e6621bc0b091be8e6705ac8de8869118d1c9661987312a211c662738c8f0d960aaa38bc27f262902c605880fe8e2b011496a45e78bce51621d6c3ad16751c4e1d694608cbb0eb432e46f7875a1bda0bcc3ad02f111461d684508e230eb49424707875a4f22370c3ad2a011b261d6923a8d8f0eb491a4673875a5262331c3ad235519461d6938e82df0eb40b7464f875a4ad2314c3ad254d17de1d686628be70eb458e45e5875a46da2dcc3ad229116be1d690ce8b4f0eb48684025875a00922cec3ad0b71163e5fb816c8b0f1014655457d844a42922aec2251e3913be2e3878e89bf523ca54406980d2115a232c2251f75118e75982251d9d07460e781d088530ddc6ee439b866237221cac4c91b6d0d4e01e87f0869b0e4c598434b819a4852150c17705410d2637993fc83db07b421443478296157218dc0491ac50c560248dae85e3012469d42ef8092377a149c0491bb10a460248d72851701246cb426980923552130c0491bc109060248dca847701246eb42398092378a106c0491b7d036e1d6825b06a6036a0dbc371189906660ed8a1483271344a64419186ce2cfa034c45d0ac610f200bc0171ba201a20c3c0d921a9034603580ec80470a0c19f401d844a3c9a00bc06901a249042be820103fe01a48d28017124e0074491836712520a041418df311ce24d447f8191126d0076068802306a6096c0c3801d050d061e00b88e7040207fc03491a5124e03441a981fd08a637cc492819911fd005e068820103fe01a48d2835303fa005c0c988ed036e23e40c38df312020db4474845311d623ec10585fb194a3d6a0c3c3530326061c0dbc2830039064e0688023a48201a200bc01701ce15f200ec06901a216dc2d3863f0046159c397833f28ca1af200bc20103fe01a48d28017003a064c011833f28c9064e073801706a6061e12d8286804701a40688775040207f431f856724ea163c0e2830a803b00744af8373127d00761b4836d1281005e0c3828300460db44a380e7003a005c03c890302da06460358192804701a410081ff234a061c0fe8023129e31044b289070a0625b2011c069040207fc8d2893f06a6008c0fe80170416258c09f812905723baa0c3c0d122ee0c340ee83530196039c10081ff00d246941c4801d03fa005c22980790322253c4b689070d8e082c035814505ea34a43fd87a50382061c076419181ce007400b80d100f2114c0ee8353040207f40b4819112b624740ccc20b00d606641a28e248323039c00e801701a201e42298191120a0a0c0358959032717ec49e419181ce06441a28192833701246c0419986a607f40ff820b00d6) (q (ReplayFast.packedGroup 6 0x2b160b685ff0bf62f5a188c311155123ce5628bd102462d0a333c66711e52b6ea67942f15b611e457d4ec1a9ce21ca75ec65110e53ae629484aa9d6f182c4a94a05a776545c502847f14113a4e0f791cc950f3a4c97a8661030d24164f0890513ad1d5e238846f2516071c0e9875691f30c7c54346778cee23e25bac03916e93ad62ff85fd190d26661c789989d63416477181891e713abea2692a09d4702dc38f4e979866106213bc96904ee1d6a695d331055d18562d485a10b62185239cc2f3280d1bee39c86fa98532bf418e8c288b7716ec6454c2d8a9e15345a74b75806200d47554b69a62a35249964985930a1172494cd2b169224a45ba4aef86ee30b20c9caef165a064c79f8f2a965748fc4bc4509942a142459547e396721f8c43d4b2996522da41b58b369d072d8c3f18a689cff17f42ff8b7a9cfb4e648d483ac96b32d644fb848116e938be32884749c4b1d343a785f09c470a644e34e1f85360c2a0dbc1db024a154c0db4df785320d843a68b1c8e031c044724df3991e13ca6f7c9730d9137b6880832d0f7937a600a919a9bcf4bcc8804de396fa33a26f0c4171059377e6ef82d105723c2a6efcfdf057e3c9a45dd1b311751b1e17b88eb0d8d3776169923e91770bcc01e80790d9222ec9d34dd9838a069a4d6c5831359072620381c891ab16f446a46a783be1a9a228c01708a11a3e34b868e8df317246da40d581aa02c214fc6f9053d375e346937e877300e41dc4c77890647c248cc69518ed239610488e482cb078c0b246a78aea24622a4c3790d4d125e2a4849696fb2df4647477b8b821dea6e9c38b2915374636993b290070dc4401416f802e05ba314d41d0c5119ce00b86729b9b1cc461946c78c76005c36385e50be1372e19a8a20995b0b441698f20854b05dc15249af898e26ba4bcc979195937266e48f1309724012258ce89096126164c2845684974bbc125940e9373005c4dc49af899a26ba6e4c4b5099e3c626e0d3a718c536fe183941d0b5d271e4e381fd0605264e25f899320fd36e6198832f1505320e198832f15b928fe51f832f066a320a6dbcc7306f22cda6d8c303061208044b946c9a83a1b226d7c3ff200125be4b78ffa854b005c15283629b5704540ec43ef9fe23fdc1f78ff2853f0a7c1af4da7a66e49cc88b4c39802e193a1ccc1e506ea1d941cc42a584960a941b04bb79b622eda0c8c1911871368e2d384ea98770da461d49b98bca26e26cfc09d049d26468d08991238a12ea6cbcb11177e0ddc5ed4d8f822623f2367c6cf0eb5362e3b9872c9b03196ca684d738d160ba26b6c70b1d213596619841c9ac70c8c198816c9ab730cc7134d55826604d40124d5387f23a0a07fc1ef017a03fa69dd2b9017a2162694d23f1cc531966328d27845e348e1168e6c8ef700cc3bd4cc9999208bc1108f8c872f45441cb4d17844a3e02688c5c7294218aa454c0311151342601e92f89a0f4bb410349a3a56e12b44d14d0184120864472c88f11c933d6022942c8c2f19f489d86168f7b1ef46204cdb84463e72537ca6f15660cc45674cd783ee03fa664cf71044a3fea654c017035606b401e87108def0f6c1ee86f68a6f05e429b4ca59cd608c48324c938396028c2d74c7d895a42d263bc359022a0aba632ce4f04623fea631c38f0b5e00940ec8115061525c64b881d898bf15445a14c4d8b824c9c3004c1f91c604e260dc41f2875300647986b687fb0fdc207901487670ff4a7883f7076523e647c950d0b392dde4618b7706460cac55f4b7796ee05b25fec03f1a4d2fb62d394072a1a1b2c3634be59ee608948044b7f84423ec25bbc33506622a225b9c65b29cd2dc61c681d8923b1dcc33e874f296d1d66654891d287a2d3a3a5c74b0eb219f259fc54116e52cc6a498b310826101c8044b3b8e8a4d1a598ce51080a397258ec3091a220c2a586c2fd067d2c1e471941495e716bc19f4ae79bd23ad256fc59f0b561ada561c09f02f210f255dcd1722d52ab619a832f167902e605c802494eb0b7c96e4a739f02405c530902094df0cd41978c5894c318340478461267e4d1252ec55f19d1293600b8024905b323c674449188c244144168490947f537455d4a31813a009250dcc412a22323a50ac7f114e527ce47988eb05d1271e4b98306938b0114a0b49c388ba27062ad932c937b14545f649a7934e300a4ddc973061526e6310859c936f4e6463b8c1293672c1c52e812914e926be4bc8f44935b4d7c2a8854316e126ae66b88be93531d343108972934f2bec0918b7493471bfc9d749a18be216724b8c01912e110ce21990d4933f4fb45378ae49337016c10b499992e61d6a4cac1fb067e0bf40ec4719a20e1c624c9c4d50975264625d84d92341184630886f90b391b3e57386cf0b3926362a38c7c8ff71fec2a08543148d2626518847f1481260e36b8ece92ff25fc26a84d7201925fe80384d9206d134e2698f1a92fb33d467e855116cd25ee5bf854d16ed25e626784d1099642024bbc5e707cd25d672b9027080240424b9c6d10d9a167237bc6f702f214ea4b8c01f02a925ae4b586dd0db641aa4b7c4051fe104c60988ed492db25b4736896f1cd125b64b6904f07f6416a4b6c96f12d904c682c90511e4a04c482b496f87f2104c73249619ff6393c2098ff687eb0fd44b0903e92db1004826496b9ffe) (ReplayFast.packedGroup 6 0x20407b80fd03b24f94142827d23064ea431192992556087c92083e50e8e06042968531220242d40c38a8710f60ecc37146c78d8e2ca46188c728dc732346508c9f18a2192c3ae467b86ea0dcc5a7463f98b631542a18c528bef100c85e4295a46643f45ed419398a2328c1bb8b4282df064c142816f052a0cfc1a082db0bee094c20c803f0c7d17de0b7819306820b6c19f82850bee096401d863f80f22cec9d345f78ba218fc33c867b18010d4e4e18456832705bc2fb833f0682266412980f701f203f403a835305b60ac403b80e70d360a541f6830d04fa2c346208c070b0630f4955821f24821d143a1853f03260d8422886e3187e114459786c709ea143c49646e398d650cc2de8b8b0cda124c42388990c561b8c3164b8b97164142635cb2d0bf62cba61fcb6720d130f600b8b69014221cc3a98dc0980f378420c4b0d81fa03dc17f8b0d032607624ccc5f701f2266412c4b8b92463b524ccc16f1716005c1a082db067e17dc03b80f701f209f4955821f13321d142228c9306152e2e2fb80f904b20a542fb80f701fa01d403b833f02de005c5c5827d0ba219243bf86670d6d26662e8807513312e2e4398753295e482c6314999a95e488c2d485ab13321ada371c6e31b792d9e82a89231dad28f67ee82bf1e4917de0b78295002e0bcc143833f147a09b41358419007e17542fb8af30fc928f600b82f31bd20a1c1a082db067e106401f807915e6036c029925c917718dc4cc416f82de0d022bec57d1f491f8e169946a82df0a549f3816e8d8f30fc5944633947a27642818a4482df1f8c0b782950c661b1c45d841919d229663bc844d0b1522ee19f8419167600fc03c805305e6005c2d78b1d04b250fc33e877919d11b1e13f87e28c671f8c0b782950cf619e419f80170c6618ec4b988bb0d8e0ba23f1c29502de0a1c19f8de905e6005c3f1803f00f216bc06d80530fca0f042fb4a3b947642b425c8f46947712dc2688f40934312b417445f78bee09e412389731341198e31f86630cf928c659c8b2d091627a24e0ca59138229542418cdc938311fc2458a3a932700f40d1819f0d81220e84f82251f41219e26584c91e79175e685802488a311442eb84f50a0609222ebcabf09ee31c2228cc791572143c635416f82de0d020c9c1cb061609ac895922282df05bc00b807700ea03f407b85d7004a02740ec8193067e054c1f28ce8832703f407b816f00ee01d4228416f81f2096407c819302de112c3f1c2950831064e129819288a3005c19f83411462175ca4d4193802e01dc03a80fd01ee0a5419f83410bae00940c9815322023abc46d832d05d1064e32482950326087c2258418832703dc14a807700ea005c07e83410bae009419f813905d20be40ec809f08e2236c25682992976188c07c830d08a2064a284cef3044a3cea0c9c0f9050a14240c98f9129da3cfc741871f0b0a33dc676471f90ce3bd2284c285165a2ce4623947d290e204c4088883114e37ac38f8f3f0a12153c7d6471f96722ca43f19053198d114600b84450ade05e405181d9004a16bc2eb833886a701dc22888e306a51c4e1128f968baf238c08882e8852b2ff402a833f0e261c7c14a80f901ee03f403b827d255630cc3a28457002e3d4c12c42958e3e1c4c6038055050e01e401d8259048e090c6c88bfd067e0d04143826b1326015403c803b236237a4a5982b105da0fb422b845d07ca270475c83d70bae0b6c5ba923f0f921fbc14a94e31ea9175e2eb82e9053a467a14acfdb052a411238fc71306820ac419f8bfd00aa0fb412b8253002e1c7c07b80fd00ee09f41f292ab043e30cc3a2877518c651543238639088a21245be8c930fca0c2c35b8c7d16cd21ee5c58b2d165230f443d864d0bf6076c28193d518d52d9e91f8de729c11c7e00b825304ae1c4c6038341067e2ff402a828723622d9c31b87750c8a3d444b9858b0bee1c7a5b3c25b002e0d04158833f07da191c31c83e512e62d9c5be8f4f04f207340e381d31bee16343f2830b088a4ca463e923f197a379ea718b2896cf0f94323801706820ac419f83ed0bde52ec1d68de722f61a2c2b88445247e2d9c7aa8eab9da63b740c68eaa9eab2854594850f1e632cbc59e4ed3831e06247984b67a08a411c7918ed30966062c5b34cbd997a4a247df904a9ea702846314b7596ea081a7a8c29d28d91c4e7a880550e2603e407b80fd00ee09f419f801704b228c47974713980e2ff47a8871306820cfc02a828700f200ec12c824719d2264e620899316f92666390871b13313d466038713067e191c31c8de29e9f1994a24471386820cfc02a937518660bdc41885ef043609f48d8825903fa1c4c3bf89f307591c4ea36871294630be40888a3103b12b5614c8ad516393d2e79c90951f9a4df48514b6796be2d9c2818a68980f0154142807900760d0419f8bfd04fe1904619845716764ed47a582db061609640e58c069e972ff402a828500f200ec320845704fe46c41a0833f05d2096414c93149e870f5c218859c9e5f1ef46744dd983963762630c9050916318278cd2ab19d1347616892308ae315c461949a98ea626a247cc8f902d9296652c8d1d090233826d5c025022304446d5499385b6175a4c8c6570be112ee4c884bb09ae264a47cc33511f13c3e78e82bf1fad3c2ea23868d16e304540888b710551)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc085835c97732ee45df8369162138e617b8184997311c423780e129610eae8ca8ea10b560eaa61dceb91876102420a8e7498773ae483a840b1d190d6617c82fb06b207440ec4aef997238e22bfc57f18762bbc1a183710afd38e61698e099d3e088c7d84cb985a62c9e11882251c712be69449048869b08947044191964e2be41a68190992f32e465a847f192d2ede82d82311cd12c9e1a68bb715f124164828ad909062bea3a4cb050aa229c206ec0dd0e9112c696986aa86cf0d9c59343ad8962442a023c047075a10847758ef522ba4a6277ac5d125e63bd2781c6c70a161b8a77ac421067e3bce88084f29dd70eb421080470e4e1c842c5929893df11fc4f74ee785020d0276ec75509d5280e501848b17a935ce6b9944e9d731044201840f1cf13abe13d83409c33068c0cf81d89ba3374434991009bf70b441698f34944f13d45fd49038026240a023c047073e0e845138631253137ce71582251cf136ce7c982231ce9316e0cf81351796076259bcb65166e07a4a654a47943a291c1bb89f09797028c2d346a98b9a1aa41034b4386d636f2023ca271686011c19f84f325323104880855b06592d0e0238a27067e11143928df28983386411884c0944f0eb421046e18e0e1b8414346958d2a4a4a1acc1d906b20ab2380c5af061519165b2848913e112ee0c48ee6808f37ec5e5804684271c048a340479bf6232c1a084bb1bf60eb4129825704260b6402388cb067e316c17b829b0eea1cac8f4874f1b65084e1298dfb0c8a232c25d83ad061a0cfc109821f0d8e51042108a27271a2d0a322c35f06ba1d0ca2e42139196005c12986450eea1cac8f485b904260a1a6d9c907050d316e16c8eaf067d2d0e6528ca31686152c64d44bb9bf6232c25d43959b660e5225dc4bb04a63ae46d98c5b1db93ae61ca8eb918b71a4c550c7f10a1e1b8a508caa100d6284261dcc3b18b512ee6fd87750e561bcc775832d0a3212ea775cdfb0eea1cac32280170b72094c775833e88ef11dc1434eeb842647a41434ee984f20a1a76ec4c70992412a769c33f1da3440467446939d120cb43494395872a420425a90aa9d73419c26690468d270d7c1ae8693279519c62fd86709a3317ec89f4c8589163462621c36b0a8e310a4c6c98d19092de65bc854716dd246699289189d5f4f94a5d86c729493a0e6e88ce89bd737ac1964dfb875a2a926f5ce892215246610c899b123223926f3d15d02dd0eb60b7915d0759378e40383809bc308947754d7385a63fb24facb5913ea120c5ab47558e9a1d4c3aa86ce96e32dc415543ad875a320a65ec33702dd0eb60b783ad04f6191c31c8e971bc511de07186bb08ed320e8ee816e875b05bc1d691dc9213242497743ad82de0a041d691b100aa10621d6c27b07420e2c20c833d19d20f6c00b8639075a4f4c4f94b81865a35cc25749318bf641f23f1c7e312612c3e1988a70946f320c6338335197923e647c862a898341048e18f4109823cca48bcb4909022d02378c6db0dba3ba2167c6f1146e167215bcbc7179a2c3c5e0891717010ad615a82cf056e3c1215acf2b056a3f8a6e6c05d03b202640124901813224026cbc5670c7930c614e8c3092b7256c5004d45a79e40f4386903493d7182c696497fa8be4abc4f5461b8c36365a269c97f1e26134c7904c938c1635123d4c7a918a923e688683ba8cc7005c3b986628c270c14181897303a6184c64942d583a6324a15ec2bd05aa3c0a188c31111f1372e80482311ca1370613f8c329b6f030405986c89b5f3ecc7fa8f711fee29847f94d2d8b9234b41034ceda116092419a8c70998f331c1978dca998f274c19889e2997b320c55a42b3859a0acc7264b2f85c64cac175497992f236bc7284ab18b92444a54ac16d0a0e143c54a4a1596721fc428a86e28fe31fc450a8ac106d22ac2371cb2f0dc5016e00d805a991b407c36b902298e7395c0af8f16845754441154c6b8ef2487a62bc5d525e501861ee806098a737f461fc2311d9d294691f900887c725cc184422b988a0f8c52885eb0611038e33280e304f1089e1158dfb0466089c75f4c3d89d633a202dc0190302016a446c011111930c64b98304980f17042e3903897b72b342fd8ace84573b3c6fe822b1d652e2e2b8841e969f04441574b3f80d6078c6b34b298dee45e2552c42125311ac618f8aa48d571ac42cb86aa961b3734897498393063b42543d0270462395a4e1c2d31fed26be28382489333152c525498ba2021aec27384e90bda4eda4bcc40b13150cae2af8217186608640a8950c855b0444156431191860cac188492da9c6538245dc65108dd21ee5968c6b0bf61b8a3aecd150a9a2cfa371cf31186e0dc4645467b936236dc5e1461b8cf6316c1bc8b3282df05bc1c7833e8a670afc7ed4531935e25e222ac15325420764257852d0a661152297c45d08ae14bc30d427798b217ec62b416f868214c416d833f02de020413e80f9275221ec3ae82590dc616a43688adf049e4e9c3ba93dd0dea09da3aec08104fa53d42e8875d0ba21adc2d586e3a4461b8a43dc16f25311d7605b88ba8a630d0419f816f0a620b649a886e3988213ca298c34105d20d0419f816f061a0be49f2808104fa03e49d48531007e0f1ca0b85a124e114c604093e504fa03e49d4853104b24c54a1f824f030e16a49d08df28a63) (ReplayFast.packedGroup 6 0x28c423b47fb835a28f418888828e3f383c377c2311e4d15063f8806b0d310a5e14393390d6e45ec979801715be25343bf8c0104e6529443d829688ef154c38f43e18dde32aa14bc6c7165a2ce434c83e11545087664a82ea842b23d412b8253002e07b42e886490c82258c225844107862b7c35b92f327161a1c17084a9042a09ec10c8e271186467210ad38b05c20f0c00b86b70d0e12a48bd92f315be253415888cd08ee0a5c10a83e50439085614383910efe10cc4e08c0104e633247be87fb0a8208524b1c64903da174447a938b14960b824accdd31801241e543822d045e3a320f6c64103d923d63208649062607b208dc2790236241a1ebc3d71c5d23664af89bc918743141f28c3c8fc30f94550475d8c920c4a39bccc5148a120c67c45418a82153464246e1808a52f233bc40312c510462a5841087c3160c3ae410b82160f82308c0e1153109d602b82748b6b02ec749458f840225622a7c5a3136d14462bb85108823079439b4399864a0e62188cb610eba2de20f6c0170c72191c12b825303da011c08483c308820e2c8ae827b074233a44fa867727a651bc47a8edc83db0c44129825703da005c17582e3021a10441e1844116b20f9479b44118dc20c46129831106820cf48ae827b1ba233a2188c3110786104404183e5179510464af841122ba26f2208c95f03da16cc18884410786094c12b86470c92005c1438b7704b627cc5e58411032216344fa91a90c2216d2188c25703da0fb40238a4b0b66257c5958a8f162a230c50b92891d5507b60f6915d08961114129827b008e1b8418893890e864a4c4de895f14ba486a188ca4707da257c2c7855f152a0c442a741ed88961114324828704a6011c12d81ed07ca1b840418b7711b227ca0f6c445050e1cc4225804703da1f84370ca4b05d507b622282870e62188c6748c6d03da1b846b147e187da2ddc523854f92be28142a741ed83da1eae51c8a41086507b69d681ed0c962b4c3d88add0a0e2b62219c7ab0fc226221ecc3d908652b4e5698cc10a2a33121d5c3ab0b4646525e5c9bd12be43b485d4aa195421b1a1ecc3d91e612d661e194bc93eb072c0e98bca93df2d644fa848b13dd310e50b818f031a3a9a4f7cb5913de27d23f0c48b0fc10a5e7dc901b1fee409414b8fd4985f380c1188ee48dc3111408480c505d6068c00b8253050e1b841c88c5a947b28f47584a95a3fe0f540e3846f0e8e451250bcf111ff2062c76244a985aa0c1a0b1c16102c6385a154c32d095212bc62082710225045615582a9022a46324deca95137a2a3a4e1c5ab0d9a50924afca17195a257a3aac7450ea91bbe01986ee859b270c1668d3e966f35947134a4b8832108402a91b08db71b6ca33421da33a08724e1c9c31a7d1b6e36d86dd214d291e09b8420944f18441b14a1785960b141668f2a91b3064433d869311b10876446821d1c4d27ce7888fb31ffe4df47fa49e982da0ad615a9180931b1aec7134867a1764c240c8857b92d605b22a7cf17205615ec8014027807e009c74a82251c6104e667493d309cd042602382530212112c09c854e8d3351444f48a1706d227e22a7c58d0b16071c3a3834129723ba209cc0470896110409c825719e910460b680830cf6347c5138f410aa60ddc9c88f4482730d0402384410212094c12b80170ba6112c31c83c30b1a162c0e181c70e8a1d1c05190d5082226dc09c4411853e0a1c13c912f083d04c620784111cd90426023810904a6095c2e9862321be11042258649008a16cc186828704b61cc451281310d26153a098cf4b147a219c0988a4716ca2d443258b36842b310c4c641d587ae198423741098682042402386390ba607541748017053e107c617829d067d07560848257008e18e4324825305d20f0c3bf80170ba60a7c20f8ce90eaa0f6c09c940f13e6075476e41398b3a0f6c525410986820b6402383c30c723a84324844104a6095c00b85d302721d4c3a7810902664314861829f02e2107c73e8c2f07561a6209cc215008e0f0c750844104a6095c00b81390266431486190d502e228e473e91b8853f32f419f4139808e0f0c31c86490213174c3bf8017027251340848edd19d1085616c8047078618e475086490882094c00b85d31ea2153c14f835f06ba4c242ce810b004a08541434f518786094c12b81331e6f431486181711cfa33a20b8c1710145153e50a90591ea2153a750c44b008d28261c782fb0c1d280e5048a0317ad135e75084d7097a3cda098c7e302613d4e029807c9ea3416c36b905e99731cc46198cb89e9f194486a4f3993da2d2c2418b409b5b12e42689062947b28f46d644c59d4242642628f389e8313d458b4ea19e7a427425f90a287573a840ba83aa84eb09d410b497b8462429a3fdc7fb12f53c0e781857e9e7f140c58b4f3181ba11d2601cf2305ae412a504ca091416121c6014a09891212145044f09871a0a9a424c849289a368a219c02501ba10ca0f6d3ad03da31b2782cf2d1e76103470b4d1f82da4fd451349db89ea276a525d1a927be501c0e98151086d2906283850f120928f60c6818f1d5907b60f694ca92fb28f416882b91e1125ee5208a550a8e292a2a7c97d12f6153c2a98d1e937b26f40b6494983e615a44a44ca195f232842fd8c9e9deb386444640c1816603040124eeb85ee4c8275cc041216e)) (q (ReplayFast.packedGroup 6 0x7f40888301129e0092069c98f1e2d01ee140830d01f203f407b807500ee4c4c4668b7700f608240bb80d304260cd411a8a3704fa2e4c9118c33239e17b43f58629003e093463c814705aa2cf415e830595be1b6a16ac1db284d084e14286fb01a62afc2fd82ef0ece242c03b807501ee03f403d8177070a082400b8b77119a4c4c186827d129a29ec9118c330c9a167c2ec85ed07ae18a451b824d239e2ae48a787e90d8a228c3a0866f0dce1bac374852481a701dc03a80f701fa03e403d801716ee2334989830d06620cbc0698a710e2207642d783010512084c21b8af6851309ac15e922315be0b8a109c51d00ee03f407b807506620cbc0698a71050a03e403d8177068609f415e8ca9042615a43bf423581ee01d403d94af0b7e11d2069c331065e01dc03a80f701fa0c3498988cd050a1bec5bb801700f605dc1828af10aee1dbc1c28b251026202c40480d3004a16bc31491d10d861d143688af724461bb43e3864b15ba1cc42118631046a28fa069c2850df601dc03a80f701fa03e403d8177164a204c404880b06d2077c0b48331065e0c3498988cd16ee005c1828af10aee1dbc1a1838505122bdc46d8143038210dc135883101421d5c54180d3146d0a263ff8577070a233437690cd245a0a2411b830705aa108c2908cec860f2334989830d03b20c1c04f86c319721f1c3258a36860b1b4c45f81530c520a240ec88db02ce1c4457b8a710dda0da4592880106a109369f988c082ef005c5bb88cd2626093414c8305004a238c089817712290c165bb9455119901ee00b8b77119a0c3403a8077068e0094a2a807b049b09341978335186d09365578331155501ee18688cd188a01ec198845080f709342dd827d119a0c3462284511b720a1437d864d06d60cbc3b08077061a23345bb834700ea005c01280f901fa03dc676807b164a47cc5388a3f0ad232a203dcc4515e215dc3738813101620243ff92c300f61b0c57b8305086e0a241a7424d802e2ddc466830d049a16c42d18c30849b1924126845b81f20962126c077061a23345bb834700ea009405b80f90142116c129824d08ae2ff462d85f10b3a1ad4a5e4c5ba63a25ca4a6c29d13851b6e17182eb297a0c044a68ca885ff1d343a288e505fd0bee3a282fb0db51ab634086ac816307140e980b0987b12247464c399f9630f461c822f1f9530f61188e3e9873246c7db4c35997a4662481c9031ede08947f74c2780a634ca551c11b0101289e13d816e92073fbc481822f1fb1240e7f782311c9a014c64183ed02de0a048d88079030a00fc91f8fe88fbf1904023479591fe05ba205cc831236046a056c08b0fbe1e5444d92e1015a0dc46da436586ca3a7c2048e7a86cb102c20a9084857b031415e40ef81de0d9215ec64907b215b422e42bb857a0aec79045b3920646b222dc56d0b660314324856d0e5e0b7412c926f0d6a1acc099813507b2289c13e931508b5289e3248259291a49d46a780170c7a0a1c122826b048e00942ce85f100aa389a422ca270049037606e91fe8acb30ec53743d98c92031455193d90baa005c02280c50ada47f486f9275218643143cf926f08b2096430f931504d609ec1858c1d2122159499683d902660ce471345658baa011486f856d0aca2114a37927e983b11d42f8932d108a467a459ce171c063a444598e8e982f094477447298e8a1ca2601cd2f13252f2e2748ce8977307a40764ba99bf6300a5bcc28306812dc63b9867c96c308ac95048f59efa08bc47a4b5da3220e521acc35916e12d662d1859f265d2d16336840511f12cae5958b44969b0a140404b4587aa33345d4847496570f5457cc7470ea64f1242fcdcf1fa63dcc8009005248a217a4a3d40719d1246e140816e86330a1456d8c4f0632246c4a38c1692370a1456d8319184e246c60c4ad9a192401c25a902c95a7044c5ad4aa38ada06b2072c04f01c916b65a589ed168216b459942ff85fe0862550c5fd1a412a660f781ab026604d44a64a9587fe10548444a87889e113439740bd817a2672523c709194526760f7899c948b174c023447988f2332a520c285251a145456d44d789ae104c6a944d7a1260fec74f44019d22429c200908e898b135c2624a3588023b82518cb4d168a140c5324a27849a09624a6cc391c31187621b856e86cf186c8c98bb9129a0dcc1b3435b8a9a11fc5ae41d1845e08b473c409d813a074430e835a941339fc5a685fb1695230646088be940b173c84349ff83fa017c01249f59d1e08c485249f38baa21824e0c017144d26de8038dc71e3526261a193488d7b167c35e41158d1a04524b8cddf15f1258e1689288929b515c599492f84423e5213ccd3904f2038c61a48f591ea3df248dc47b183909de75a827691eb08847d44137932604da2f5c5eb07d5230e509820b13fd1c66647871891072824a0747fb87aa22ea36dcf09125d024604880e488ef4e54531438b897e4012152c01f054a093a14bd101281108560f492b301d907b61ae9309123502661278d9f013225c209cc6db059a05b208dc62304a6095c10a86490c8218e43238047089611041e181ed25e61adc343811b071609ec1d088cb0272300208dc31305be4bcc51a8287052e162c0b787471716046a14bc2870e620c4c16f81ad0d6e45ec979801715be253414b8cbd23321fec21989c113de) (ReplayFast.packedGroup 6 0x38820b8c1711e920f5c79a83690b8e3d1c01c8b45247e0894117860b1df23c84780805304d638e410b43858a3a10aa0b8c171069e0e120b8ce21086e0f5c1f5804682834c440a08170872319b42309119072222621ebcf4708b6388401f82251df2014c03f841707ad116e1188f46886f08b479043eb9e8e0fac1188e2087d73d1c1178f2107b70a0c0b743d7844a107c77c8075007e468a1c8c5db104e1e1442383cb0c0213ec246438d81d624821c2cf47045e320c7904369880a3d1a13cce03146a3b92071c93908fa121c5f140599a72038c02c827886b326b49cd43518aa226620e7d02914e63ef20d5c14f0605068e8ce819f833e03e40d1419f833e020408d84e0833f094c128819f06b211720d1c19f06b211740cf90c5007a01d49a781ef23164d2418181ab039e0d6414088cd06a1067e00b819f03460da4601807523064ea46b785f286d30a1404082f313260e441c6811b057a09646c1824e86b300f44f9807500f2014402783591c32112c3a58d2e86b300f44f9807505e642441ac811b07ca005c59d894686b300f44f9807500f2013c0288de9236617548488d2f069e11641ac8287057a09641378c1d0e8a30021acc0172712353c0f889430e8e1adc0ec8f310b62340a1a8c34f218a00f48c1807f01024d3c02a88ed02e605d49a492cf027a2b64158885e869f01d408d43479a8a3ffc7fc87091ff90c868048fd702ee3fea183c03326b10a26236841884bf445c04692e682f308bc5f2415585ca27a2069ce610582391203ac91b00e9028e475835880f705e4257407580f601d405180d317fa089480a40d381a601ec07c80e707da055476790092562208c3cd817104a63eea0bbc2b9247d05c6018931e82ab0894051c07501a605dc03d80f901ce0fb47598f7517fa094c03b407581a6028c0bb807b01f2039c03a8eb31efe3d7c1298f711e9a0ae404588a880ef3d340458f7f0b8605c203ac17700f603e423180a300f601d41128fd680eb034c129807b08ca05dc664808b009a0e9c0bb807b01ce0fb41a2815500ea2f940198b830b2a254a03ac07701f2034c0518177002e174c309862300f601d40318017050a09f414081ed0512097c5c48a79170a0794625890e84bf082c12f8c0d153a07949ea85fb18210a265c6820b181d034e0bb807b01a622b20aac08b005e040c0c483212599034e0698bfd014605dc03d80f901fa03dc03a807707da0554126cfd7044a3d7a0aac46327a2039c0f083a702aa022c1268f7f0cda16f42ed88a9006204441478eb6849b022c1d3804d0062229449d828d1d6d078680a82251ee905560738155111e3dfc7a6866d03fe12447bb80a1004a238c0898eed1ef60afc25c893682ab039c1128d991f7607fc0aa82b111f63c3a0aacd99114a44b404287c9004a1e0c0898843205d034e0bb807b01f2034c23141118c16447c88940d380f6028c0bb80fd01ee01d403b80e707da04440ff815500060214046802503c2301c1dd88230f3602ac14488e3049a50a40c480d2849b03f407b811103fe05540428025011a0a24471800301ce301c1dd88230f3602ac40e889b247e22b4126862c860b407c1128f7685134c5c6ca424d86f23f420f0c17700f62f920aac0e705aa2f92088c0e702220b54801900b1fa63ed480488d5112e43ac9718ff082230a2c14280e7000602140468089010e022c6bf8fb91f763d346be8c391f6a3ef42e085dd07761dec3368b4510361cf455d86030c0e181400b878503c2117c56180250c02076491387690286169c6118886814705dc03d80f901fa03dc03a807701ce0fb4100824d17fa028c0aa83050512021401281111a9a022c6bf42d5980e2e0a144d4b308c605c65c18be482ab03e41268bfd08ae028e126820102ee01ec07c80fd01ee01d403b815504fa0a041298d6f0222009468581710146072c16a818708e61d4c3a3874f11262d3c153868d05123a8c39542898c3a0a2216ac2d5188a17ac18442d5969e4bbc2d5869109d60faa0aac0fd01ee03e403d824d00ee01d41828d6f04020444012809f03b211142c6817704fa0a04323864919520a244e083db14ba0552144d3d1199223d42c28b38849b09340bb807b00ea01dc1f6828927a203dc07e80f901ce0b52182c201262e02846d542d5840235bc2318111004a021405088ad006202a43c9879b0f06227c16a8f7f202a4d1480f42d5844a44647bb428984a609360bb807b01f201d403b83ed08b6118c12693d101fa03dc6b782010222009404280e700620a247bf8f750bb602a4454879305621e0c38c84ad1ef613741e5846108823dda144c2251f7640545308441203d09365f280f701fa03e40738d6f022208040128463010a00cc50692b0846b257c0b642138cda345a0bbc27d1866106403b807501ee03f407c92cb04fa4b2491185ab046a05dc10985ed049905de0fe811102ee175c156424d84b207f422084a8846b084c07c825900ee03f413e92230bda01d49648629003e4b2c3248304842703f413e922325924b2c07b807500ee44ac0ec830104260b841448c1e8427084c07e827d259201dc07b92cb00ea488c89581d902a618c4674421381fa09f496481fd00ee03dc9658075244644ac0ec85af06020a04109877515920f94433421381fa09f4964807701ee4b2c03a9223225607640a98ce882ef))) (q (q (ReplayFast.packedGroup 6 0x1d5c5d2841113fa07a43b587bf17421de453f839d00d6204c3d28503173a2cac5cd8bbb22fe033429f8b0901da36442ad8ba7173e0ddc08247698eb617641988ba48eb72e8c53f875b0f7e2e823adcba50eae1d6c5cd8b2b0a062e723adc41113fa2cfc5d24757974a2e5428b8a7e882309f43ad8ba104fa2e9410f875704fa29fc28b8503172a2e7403a924125562e9c3a280bf07ca156ca3b8b09173e13ac24a84108eb709f43df43b195c60ec45b14539804a129429c4757850209f45c8429fa04e0a7c74645f193e22d442408b62895349d42f884a88e97196460547418e7a4f4238fc71f08c505e65f28179125d1cf6110822f1f451cae110822f1f5d1c7e110822f1d7d1c469d3833c83c3374c0f042fd9ba60bf2254cdd30951169e6e985a68ddf374c5a746ed9ba6307a375cdd31531028e6e980a28dd3374c56946db9ba62c1a09bcdd3026d02666e980988da3374c77a46cf9ba638621fecdd307f90ab66e982ac8d9b374c4c9405b9ba6016a333cdd30ccd1b166e98d8e8d87374c4ca46c19ba625da35ccdd313351ad66e988de80bb374c02e46b39ba61f022f3cdd30bcd1abe6e98cce8d5b374c47e46a79ba623da049cdd301251a666e988ee8227374c08945f39ba617ca348cdd311cd1a3e6e9875a83b3374c0ec467b82360962337c27329cd08ae11589748cc319844b387a88cc31ea42438a1e8cb7374c0ce8d5503420172323c41f26d1190e6778cfb18de16945b2463b85ba20da188c31119ee34549b28cf08c530b2c799461d9ba62404127406d83c601b2309cc33296221ca307ce73186621f22f5c6b30d6a16722eecf431e9d148e26684cf02e10dfe168803506fd127615c911a88533c9c38f801d1e4600fc24e822523463bba00ec4291e523c9479385231d52157440e889b11aa3bfc41187d30cda1bbc707801d00a644b4316822f056209ac3818f11228e4b242cf85ab05ee1ae40c245239e4e10a47948f250cda10142e392b1103a226c88982511dfd007600e8eee893b1c7c48d8f27045e3c42214c71f08523c8c793822f044a3c44777891b02363d4a214cf251e4e170c12b8ea904a63bfc04584051706039c55144138826046a1b9c197072605b4287867a832f2a6c1bb8a5e829305240cb8bb106ee2ed20cbc37906e630520a4cb2116160dd45914105a43a2034450881310121eec3b281df1c2a1b946cd920f245e10a4881802f0752023488b8681020a369c44b882510a2441424e80cd0d4e05243c0412f8a961b940b581df102620343dd88091142366c0cb920d0a464624082812e8bb30a0c5c845d780ea51da0f6c01704a2030c0f64587935627fa23bc4f71a1d076e0ed90cb08ed0a364a9828d127515762e085868427182c20041fd8e3a1c8c472410b83fa179432d89c31b0101de07c80e717ca4f44231810b080a084c129822500ed084e20285c10066039c456821315761cf422f85830091042e07c84631ade01d48c193a929ea03dc07e80e70bb2094c22e84570aba00f4085455d97ca35bc2ae93bf2076175c5698d131b9d176643193d117ca3eec04584031705175e2ae82d1199115762ae8eec8b7730cc76045b780a64d4403a91b0875b1c641d645a782de0e7c36045959d022dc225dc609011a4594939843a831b12ec0c6818b1dad12ee25d9064834f07c40d3455183be36322a7c70b0b8a1aba1c8c5bd072114961f68c82886f01d403c4413850a011a039cf0529223c142098436801303ac01487910f3601cc004912289c343ac3f784e08a430d1429344fb880e22da270c68318e913763ee823e85fb0bf44cd410b821617ca26bc41328f112a62ce85b90c1e1cb2248c88b1d3511f617b8dd688f317241034473800a081a1f4c7cf11161f4401a82d70d020fa435643f98b620fe2236c6cd28b50bee03a842081eb01d407a41b38ea60bea02bc057036503fe03a80fe81ab01d406a438f8c762912154c38f0551115642688488803171c47c43fd83fe37321fdc01717d90fe62db854e87cf2f545e7891f090222020edc1db03ba077c4e942d589ae1002115c22b202a0fec72e422b87f2104c729415592d605520facc43142e3b340c48f1a83c3190c2dc86ce838311b464b404980ea02fc0fa8c8301fa03dc13e918300920e3c0a98c4504562d849a7868f007e1152024c075050a0a046278adb065e320c1f383fd07ce09f49648075050a0a046278adb065e53d49d48c83017e07d426d80e708e6203c40587f7229e012401f828515b6501c3618a4127562e5c8998c188093313c19784731016453c40981e5070601242318be508fa00cc45682d503c245ac0438089011620640e08783028a16041318b8687cf09f49648075050a0a046278adb065e460c64180bf01ce2ff402a83e700fe16ac231803d08f211f422e947516a63724a51447d97ca192464b8cc906ea0ddc3bd8a5088f3100c5f241f580ea0a140fa4473921e44d465841f595b607d428088cf090a11e2236c92b19c2121466e41b183ca0dcc3d981b088cb113c023445b81e61e9c3c344379c3a1014708442b805600d470b4415959627542458acc87bf390420a8fce86d30da43b4876b18a90da6659877118b1075633090d5038e11bc1ef818703aa1cc41b484f887d7170c2e7907487af1a6459c84870afd0da62c8915d050d05c679e817108b6) (ReplayFast.packedGroup 6 0x8ee11d824114c90a7e75088ca8527428438590a28523120451b428b8cf219ca138c71d0e461a3a134d357223109867c1903a848304940948a8a847704940938b1083f317ec33480e70236020432481f904820a1c12b82531c8639b411d830d14de2ddc19883351a8e2334713827104c23a7c17582e31a961c3418087f10d9e3a62130c5d109fe2ae49c588be8477039c08d80810cd2381c0188e5d02120d0416f829f1c0a08ec972424183f219a4073811b0c4617ec3b3806b00de29bc55981e927aa521c39d880f102222f445386df0ce21a6c075810904ae260a0fcc0e70cd20904035806f03f2046c311876704f629f411192c683f3046c20a88cb0efa07e475091448483039c08d80810bf6095c1298e071c8639b4018808b04824b949b381dd1d32359c222844b1d1a3a1c73c848910c90906746823b8f36208c3c988250906122498892b11d0e110473c4239a25e017c29c4233808a1a3431d82dd0ada2fc2114c04f00a21b42106c2d30b9a1a0443b851f115e22d442887d308e6127a0dfcdc11c4d06f61f69298836b0cac713419b80562b1a0c5c7f906a2293c2a28a54827b0314a4040e381c60f9a08ed10d0df1041e48b89ec820323948a340dd802e1792000c0010f85029e000878c811b0004444400f8b1e36fa005c00b196a2d242a98c9c801730b462f8ca2800b0a546c3861a80031ecc000805511c2003a000c20d000202340028d3d04623792002c08d000a0f2473983bf0f062064005800f04720bbc17880a7074a08cc18d84c70516043c53a8292814f023400584cf07fe12dc6a1408d85de0234000823904760c6c053828b045216dc14840a785be4b5a046c00b099e12dc1f8800f077220643c187a726ea35da005c315000b001406e8238800b003c1f682ef1ad6113c221882904c210941204001800212cc25c831b014e146c046400180020c5400288551066003c22682930af2113c221800b04c1029e42a88330002003c2bc8315089e113413082930886002e99d8240800b15d42bb8dd50a36126c080800f04720c6c020813d05ba0472000c5790aea15dc25a83f10002126c24c8005001500062bc857710a61e24413881f07960f342c98000811b003c11c811d05260b74a15400b8016165c6bd83cc801f09a400781bf04c208e40c5831b0066023408e810d05ba0c4c38182ef037a083405390dd044a182c14888310335029e2068bf905e1023613481bf04c206d411c800f0b8e029c080810704762d6c120808d1aa1029e13481bf04c206d411c818b0636029c00785c7093a05dc3e4808d10a20ea497f823a875315d42bb9518837f06fc1d4823a837f06fc0da43a9831606d40538239063637c408e800f0aea15dc08386850942216c3e98b1f05be361414541b5814e06d4149800f04d215d42b9818f0fba155a0dac293098e003a0c5c269001e00cc2ba8573031609840da829309aa1e0446241b5801e062c13085c7047206d411d868b04d215e42ba82ef037a083426784090ef609045ad93230a5245541ea8c9a837b09a4007803307e61e420c5c2ef036a08ec00782690aea15cc2e081bf052613540c581bd261906fe11c85d10e4e4bca0dac00f098637543c487c6801f08e400783ed062a037617792db0f5102361208579220a209444b88390f361cfc0da81bf0e6a172449e84f1222d0196168934a801f15641348315063603740078293031608e42ea85790aea15dc2b98065078602345ab893316de2db421786f717cd023614982390baa15e42bb8d9125e608ec25f8b5116562d7a032c5790aea15cc5a08b49271a2d1a007c31b005e08e42bc843f0896090413083a9011a109c41c879b0fa60f1496d82f1225a35d4a7d811f00ca003a1e2c31b0af215cc1e285c516ae062405345c5887e08e42ea85c507aa11bc6b080170d1619422e2c31b0aee15cc6ab8ce4878b15d42bb855b078a2cac6718b6b024a2baa1e2c5790aea2d5465f812515ad03760d682390baa15e42ba85770ae6369421f85630ad20f0c4da8cd119fe0f1406e8c130ff5156613482390ab20c5484887b28ab3083418a82ef1ad620ac414887510661e1c2138261048210fc14980a70aea15cc0c7870f0ab10efe6b583bf1a85146e3428107177910964198424896f0fcc3b491d687ff15dc2b9815f07fe146c1dfc5790aee4c6211cc239077e134418d85cb04d20efc3ad8239096e48e411d43bf8eb6172c13483bf089a0c521dfc75b04721d5c13085c50b9609a401c83bf10322094212844704811d6e11c875704c20a4c3ad87c1062a36ec3eec8750f8f207c94847c185261d6c3ab82610472172c1348443109609023adc4c90471172e3ab823904c2172c14984c91b761f0443c45cb84721d5c13087dd062a133401985c5077e208c3e980a50b9609043e3823b225a0b043ad47dd8af210fc1208609220a209444b9165014d1f1e25b939310b61f063e98555014d1ece17787a984620bc23d3c5790aee4f32366c6cd23391e463b4916a8f0f110421382408b9709a418a85cb099a1dea3c0c81f031634da3bdc427105e4c323b4d1211ad51d5e11c82570ead1d6e612811c87d317341f4475784a609a40cd80a7006215543e487d1104a1e6421393670482111414945d9a2ba45fc3bc8286825736b42144105806a04ac10340ed8eb617643b4875b0cd2)) (q (ReplayFast.packedGroup 6 0x2dda0a6c22b04ba15fc14c861a81ab511414286b903ee24a418c8c4f03820ddc12e40b980ea02e418d40bd87860fe4a3740b980ea104c06a86490882127c05c838f017e0a0405e844b02aa259403a8859288a094c14281510299055620983c300ea0a0405f8649093e005c05c81f706820cfc489829b05d105360a694a482a30d8c71289c0829b1b1c59c8b2d10fa53641ad8e3281ab0a042df8200817301d420f80b90c6e005c38d87210bce17ac77340b988261744979844100ea2e2c1408200803f42ec4de401581724a64279821f0ad2156c06a929925561d0c3a2821f0b121df42798017002a007c35784551b46073406c832d06c2286c1748f030676055206ac27d017e4aac3a2821f0b12156c3be856901aa0cb425785ab0b461a541e3828507e234243de82b505d22334562845b0641035688084e709d64c1ca3b816f119a2ff403b40b9802e0a1456f8313056202e410f856925561df42ad8589017e09f41f184f30d2a4b6c1f891831a12157c66a88cd08b637240c98ca0817333a494c82fb038a05340a885d701aa02e217dc2fb0d0e502a17dcd8328de0bea34ad2ab0e8a2164a6d94770d6a13b21f1c07507c60802348c22f045a381a32dc10d24f517763738b428577177471742b585760ad2080c05b020117ce4d980ec83e30cc42fd8997073a1cec4c341a983e205d44a18093035100966f482f3007e014c01243f1874205ba1d5d21d10d2483a1a4caa11975080603a94c3017e175c13e82010f7a0c2c3a28f188403080403a80bf0502175c21083c307560d041a492ab03ee1d1470f8912869302fc2eb807505021f941d5834104fa216414283f10e8a1dfc9ee830b0c92096414d931519d20d24257910087e309f479780bf0bae01d414083ab068210841e183c10536193c674910116fa46a4030888310890f8e2df841e816337bc05883e2875701d418dc41f0b7e389a0d2c50f01d9025e18d905e812733ac00b81a5033a068434885f3012e024c1d584e507e21a522f9c0410d224b540878ceb002e06740d0865b0be61a5620f92988d2333ac94c8695034206741f880170d22107a34acceb1da20cf2348cab70cb51a164d487008d031c2c1c046799de20b44a70425d9fee393c7fa8fb31ff609747f94673891635a2338c7671a3101860a8806085fb072c17e42bb858e0aea1fcc6cb07f10ffe3b783fe833700e40cd46518baa50121f7c3ef1b5d18d63f68df683c318d40f045c18b822d121c8c40f07210c9639588ac83630c940d8463b8dd64e8a114c0cd198501e603a803d00f208a44a5919c89b309842e584d902f117961178f3a84c309841178b7e8b970bc411782211ded17160c5875909120d622d3d4cd17b5165ea8795128b2748741bb9287033105ce3488436819305cc14c8a9e80cf019c06494aa89d31a84274458f808a1bb22c3d0150dae40622bcc4cf05e115de17882d11ff9007616582c50039127e225849e83e707cc2b4918a8aeb077c0f489e68ae70f0420c44c98992291a2b6c2951991157600b8e2e8ab321cc02445578baa1a3406e4539807227aa29bc1e909d114d66228587280d13fe4b0811712dd13a63b288d11b2513561748340896f257c1758a0287f70bcc4a34117822e135211ac2eb046906be10e8312822f379c27f81af096e105c03a803f0a52006400d805100a6013ca7685a719d213a4276939923f612bc08b852d111a21ac21482e909961754979843307f649d2294c03f086d146e029843689ff06bc65e84b7082e00fc00b8ce900ea37a417985a7273224fc9e582ae835f12dc20b8de7035e13c638c8ce8835f12dc03a9355007e12dc03a84f10baa06bc388807889e3379c0c289bc89ab12dc03a803f00f2014c664423592d608d2262c9ef024a103225fc431117512de01f934f1906332225ac229086d12ce21482cb1fa110de21b807e82c7058c63944a184f6093c33d449f8236095c3ef801700ea11041e1885904fa4ae4446944d043e14dc1888075078a107a24dd283196d126604182f1047708ec479447381064e44178445ba4f2100c2079008885f020c178417186264fd40b842c98e8a1d343a992930d4d0b1e16482c702e1109e2cd86a8875f188c1d7442590da2cd2206cc6112090e2e4db8dc707150ffe3b587651a410fce08682d924f50fc607c86b287c3110c29a4117822e500a155c97b1d210a9e153869505550ea685084c520b24264851868107510f2e1188e6e878b30cc71943bf85a20b4c0b843a99d3622d43e99169110a386a1d2c03505a24cca1a8c7750e4e162a199d44d13410c6e82e870920b10c560f5845a86030ddc47842f58666444a178cf171e3a0bd470682f11e2600fc1128eed00a60c5403f42f584623c72178c2f51e3e0bc4706825304ae3bf40e48ea685eb0bd43368f1c85eb0c0477e82f504a23a9a180c0390b9e0bd475382571e3e182c5a28f1c8393022c2e781c885eb3c7401984050aba207444d82f505e23c7c46a83011dfa3c448888401223218b40b886031e2a1c0c050826b2592488c127890d15910c5617a803f00ea468c180c2251dd90bd61188e0c85e30bc41778f1285e3095c75382531dfa022c78e85c31e220bc41f092b1247e07d440c836d088a43ac8988f1485e33c742028f1685df0d3ca75425d9a4a118412e88288483082c469873b05e9) (ReplayFast.packedGroup 6 0x1c2c2508d831f4d0b0e01f851a844308847e39075058608c411794df1cea400c13592c9106216dc65e82f7083225f456243e985ba0c4a161d075058641d4141822f02de400a116c6c9119908861109077001608b2110c22104590ebe34190e909c2498a110c3e91cea0ebc110809307390fa61189074844341d411082c3846239d2110cf2d044200d42e4904305a2081c3e490eb25c23b6c305823d04b60b0a1f1c055086d0b0ea6f8e97184d08b6208900284430d0c205841305860884116907305d6442a116d0791ab23cb2110c3e31db601041619003045a088473a851b1f250b0e20583e31db64dbc209907908160d0c796888508361f243f782c31b6632f488583e920e5106e44287cf11164bbc8398d352085104e20583430d1a104480182db26d6537a208c22f20e9102e7f2834520850f8e11b87fc85870bb417b82c31fc90f7e81d82311cc10f162e9811b10c10b1e3488c5282570f1451d86dd02da0b1c09543c585e212e42689030873b00f444684368733148c83c84d11e590e562918870871f066c103438b812642da1c4c8b31d150dd630f865e8697276c4f14315a5e61adc34384ea853f13dc2878a4884ab00640098436837f06fc20d4229865633a210ac64d0196122c18a4127a86e04940938b1883f33b2c0c48ff683c3172468341df87160bc20ddc1e903be27da0bdc64b02f506c6066864b2296485a0cac40d066a28e20bdc7670ce905964c48e44828f094471d414396ba0e54087853082430fb45a64109a24a081a07fd38d17b9031e0659138802b005407f80c718dd03fe07f915d19e503fe2c193ac811b051412040478106267c17840158502005467d9241275900566378ae5065e31bc3b2810919de2b940f280e7073a204c40687bb101222840238b6507ca31bc38180e715ca0424677876503ca0e7440987bb10122034450804716ca00545f783751016453c40a86e508220e244d28cf3277a150c90885130732440c34f8c9f01ea330c32981430119005600b870701fe0052023c6e50eca07940b583770a960eac2d28047024206520a1c7c5239e178408841098212156c9d64109843e4eb2063cae5148601ac19781e9072608a4197839307ca2d940638109053e1e8c40888c6821302941978a4303d20e4c14f876506ee231c409880d10122284084814319864e3467783ab0a961b943c5804682870cbc463806b070605940a18145028e308467386d303f104261bb81e90c46046c0238c9f19de0d2c9c68cc2818f0cbc06387a31022154467c40c794860424035818303d20e4c00b80d1177203b406381bb019a06c4661873117de199410a8c9f0a02339c0bd8431085a1dd42b385eb03c21cba10aca4300d62ee40668cc302122cac673850319f10426035832f19e604243b8821501960334076825519850a7e521806b18de0cbc67d81e91b2208a66798109226a204c3d28229050e0956a4b93bc8453290c6618433221d07e600b834b193e13ac24a873319de156c251845908ba10d4a37417b98de190c5dc938d0451034606580d0821333cc2898c9e808f0eac917851f1c29009e0bd83628017192408485d10c82011c97984410236112c4f98465004e020400588cb06820cfc0d682db2202162c2c687450e861d1c0e181c5038e0c2c1b090d51a7207e4781896c83f3020431181f90afe16b4214815f1bf10426320800b004e0a7c084418f85ee2462005c11b031e19040058027061a119402382531ea60954143810904b6112c4f981ad147a10ac5db86230c9211043928cb9071e49f45a58b331682510c73b438f84f20e3c6ba879321d622c41ef438f952a3a1212ac18f073e09ec61982ff03830bf4a41418f8816002c43e418d8462425a070c39f03f5002e08d800a80fb024c041400b871e009c3ef86490c82113c220844b144a1cc465c807d17fa0f146ae94a5031e095400586450872153424389f880fb289465c847117ce038486185c500fa38ca013c0b9050205bc14280470896119442c92b90c92009c129818d050205bc42c887d176e07041ae835985ee0cfa0e0cb390afe144c3f8418d81720a04013816f050a011c225846510b24ae43248441071e094c140816f04fa21641428861038214ec3a7818701ae24a4214818d046237e20e0c28501ce0704535875906b217f4038847b1d0e381c0a08e4283830a141e28ca5288a035e627892906ee0702013c3e301720a040b7828508ca09f4023838f04a6335c92091e90c7211041a0833f039a074c06b8743002e1c1c1b1853b082635744dd94a505b60a6c196857f0fe2193c0388026882702e41408285008e451c56f89c512c90f8e1428ea082e31c0c0b8435b81062554178433b8cd61c1404641f9959e27540fc8acc8643126c517431b81f200ec39c4319961e298a051c16f07e20e7c05142fb888611ba090c1212206369a12ec16b0b2508062878ca28327004400c82110d91058e2928e7282ab16dc3a0411b8172046a0a8c151090e122457d415193c212144ef407b83b2044c03d414d8b9242c206ac25701aa0534225821f089634ec2e980b910c2058c51e8a6514da1414534414d8ba602e41e340d58ba602e41e3828104ae389ca3b88590ba602e4129827d0c72192422584411a76511406a89c7029a05440aa896d14dd0556142857f084a11ec59641518532)))) (q (q (q (ReplayFast.packedGroup 6 0xb32173c011076a21f45db8c3305a20b361d9923e85570944090c1210021058e00881210c82058c9ba920882c719042be4121824209fc1da82ab120e21f40c68c3302c648fc1688bb68557048448382cd076a04841738c3b0b9e1904155887d13ea431c3cb88230fa62edc24e8feb04623922166c3b5024209fc3078ddd176d04861ed812104fe0044320923f0e820ac4166866f24462dc456443898c1630cc1d9840086332ab418c41e1a37607843e7859b09210b9e0088c2f02ee0b9c7718ed50d9a0e22173ced50022131c6e78c2f058a0b9c76543899d5a0b44267928908123b921b9c17701010d9e1f6926707650bf601e84b485cf00447728409076a320c76a807514963ab4267896283eb0bf404e81d883ab14fc330874b0c7d06ee373875e830f19240c3415182a210520c3c11b0882002c4e281870376289431c84b70d1a075432e41bb8236174c4e281872716046c4e282790ba6046c4e2818725fa046c2e983c7138a112c005895f0375061e320844b030e046c005838905ce0d9c1da81f5140600420fac2ef0236061c005838905ce0d9c1da80110377232c22781ad0882002c31193c70e6207d40dd8a0b1402279c4bf89fb0aea37e432684d6837706b4311848918122f2458d81bb271a1d941bb8df917fe03ac3a841f5835a2c4430d8d2703e9061e08d844f0882002c1c482e706ce094c0bb8395123e51140c3828108961d3c0bb81ad06be06442df8b7706e50e56225821e8713002c170875c86e713fc2b6436780160f141a2c4b3058a0b44178432985c627cc17040698c2a01a20a6c5cd02990be617c834504620ca21a2c523298e39ea17cc2f90a6242d419491d90cde014c4b483450bde455c61a839502da17fc2fd8dc117ae01d41f8868f0a5637a435643458832320a194c523194d0be610485231f3208942688f3283c31c2c0f041f9988a12b49139190831f00fc0b9417782ee08c415183eb044205dc03180bf05023b94a4289070b7e39cc45b923f10460ac43e9905b067212740c741c18016241a0bbc01102ee0ed417c80f919060a043a083eb0b6e16fc0e083b303f20ca491f41f99922208c3cd80e71d9607e40554177876a39a4140890710fa16fc1d98177247e392415890c085f301d420f85bf10f90ade1f6923e85470ed4008429785f23c2a093c08305e2049c1d84295800a186c14a82a311d10a4e1588e9d1c0e248c743427980160baa0fec2bd07d1075e049917683530a5c20f4155821e2ca48c840fb928a0a4a008c011044201360aa8045002e01345fe816f073e0e848ae843700a2013c00c8c8300ea467436883fb19d206a43a986c5127d01365db815507e6055443e800b009a27cc16f8715083e2e2c418844304b101361558d730016075c7468e8f1c92170c02680fb1c8101361558e490d06002c0268e8f1d1a35cc1288e030aaa00c43e686a9113617ec31641d7855635cc43e800b0462376c8528feb005645a438586830f921f3435487831136075c010826b10624234128804b185e481488885990c0a181c3048511212e0f4c22f8b6883af182c270415582aa241a026ce8f1ada39a2008c221009a00fc28d8011009a289c3a041c18bca0bc2026c90708560044110804d0319063e17b8fea809b21f4135825b0099063670b82311e750136010800b13ea182c2e4887d009a0634748818f040e1f248758bb7047a0d141a18e4905ee35020c7c2d11cd1063600589f504620634168905a831b172410391630f9230bc87588b108860632026c8850f9a226c3059165176d0096268854e80433f3c1188e4080230884012804d10fa20c420f89070016005c43e8bb7106200842cf85a10b46175402b9147043209443f194bb0022006400d82f70382093c0c78287276a0d84005859727960e220c7c0e70b6a216466b89f506ce0d848c982790e9e0dcc4918f31056d0086483887d0042094486f8011228e4d8c2d4897d049e063c17481c126c613520e0c28105062b142cb8e8c831f00449b194b10016070421f818f07422b844ac41c18022451c2d5800b08b207f435b418f8022451c2d594b116d2184c0eb8286809b00944838025009a088207dc60b075d0136005887d009a0bdc9b18219003616ac23e82af0f1e044c12c80fb0e864a4c1b181c3017e1134543828724a6242418883a881f7044c17b94d10016063c33e80fb050d044e17b839f07422462026c87d18662edc005841f009a4ed41af8283050a002c12c891d067e50ec2ec8f02809b21f400587f31866107c17f839f22ba0702012c01704422ff401f8025009a03940058529003201441f88259022613b449f874d195e0ba42ea94b725e5044e0b7915d19d1039628d8740809b005c072804d0a12044c01f8bfd02de10dc641915d0032006c0278ce9073e4e6449f86930ddd044e08b8bfd197a323c168816d02de45745fb40e585861d02012c221004a0b0c39e40258442045c01282d112fa0bc4284804d85ee4b22012c017009a0a1401283db0e81013608b8bfd0586142401a840b0e823e8c846800b009a178c85285c9040e1f243e78783100e320c1f68075079e210c2c0828705e6117c84d84db04a20e4c1cf80e502264cd477290a703121a02205c0350b8608947bc82070f9e201c641800b1f4a045c03a828705e609441c98ebb03120dec1c083430e06) (ReplayFast.packedGroup 6 0x4ec20c80a306a617c42198669184a047c688894120c1028e2358469014504ee004802d010104ae82d8009022e41240058ffb0bee002c91f81158256007207bd05b0012045c2fb40938126002408b819f2091024e1288009022e00b417390490072024c7fd800b20d245ac40c8783247e0ac421484cf12e203dc8278419075a309c83088431f1903de004803b07c5024e0048117209200b4173801d247d002600490690057002c6324009a94a03dc31180091cda00ac82d802d18ca024c21481151dae03ac09d906504b200b413582870226377c21f8b6682771724311813b04b21e6413587d1050e081c0898dde822b024c63280f70b9239b4015905b04a23f1408a82070f9243ac41281412622110c82a411588520ac46ef82d705ee2d64835811525f9024e31180928283110c82a88b108c2096c619904e81ef1724736905b2092510445b882318ca52943e9923102c603dc7e281c91dae217403e8dde81ef5104824905b1cda52940b185c9116e208c3e992310f363194004802d04a209ac76b828701d602ac08981830106377a004ce6d0056416c334864120d2172407b9049288222dc40c882310362074a528783108e226c20091130b323f1412888311dae413c075800907a213f424940f78c8241a42e493b51cda00ac82d80f7028209fc32090690cd200b41288ed701d6369c82a8717087e2da49d28d4920ca362ca8e818a828303dc32090690cd239b40158fc513d6024c6ef40f78506348c7fd8359294903b6320818680974efc214402d805a02fc76b402d81ee3f1401681df20d2172408b8e6d01ce368463294a5044620c4135904f12da012c0a0842902fa22948969129010e02243e8815702b600043cc87e90156098c09280ec82fb0ac46ef8113218105060168117012503de01681df20d2045c736802920b6039c045860b1d6e2ecc4528c65294a0d0c12d82b118663bac8278fdf074e012c146402d805a3e3407b82231cd903de016891b199100b682d80e701ee4154016824b02fa39b407c8ed708ae094c0a08fc482fb416c07b9055005a092c8248407122241a41298fc50c1a023c0be424b88be1184a88904e81ef03dc016c075005a39b207bd04920b60a5476b80f720d2094c2228fc520ca092c0e48e6c8497002c7fd85b7085200746e140f7852a4124311824b08ba39b42db80f701fa246c2148ffb277e00748358dcf0dd2130c830429581f21124736824b20d100b6824802d20b6101c03180b9083a41a48b588230f3602fc82d8ed722ce20c47e2424ba092171c82d84fb10461e6c0318295049620c48328fc5088e459c76b4295a882416c8248e6d005a45ac40d884710321e0c073904f009613bca52829508be123c27e83cc852b39b4824905b288200b48b588230f36188c05f8ed708ae459c7e2826b18ca2da414081632181092ea88905b209239b401680e708be19da0efc00b022e31920e1c2e30af5067e1da85b71992246c0c6ca4b190504ae2db8cc8823b30cc4b640af823a2312049ce6d294a3194834905b0126011409580af186620c4835825b1f8a494416f8bb30e2a2e2c2218ed6812739b4015906920b65104824916b10461e6c0b180830306024c99e8ed682c70ac491f40af9cda00aca528c6520d2416c0958c331062455c12d8fc51fbe2ecc1608ed708f2110c3e480af20a904ae736802b20b6413c0959069089a10fc76b838d20a904ae08b8c65001641a44b68045194a107c928872f099241aa013c017007609440134095812a01e414282bd26aa0c4c46c4121980e324204ac095050a19042db827f26ea0bcc1709223259209642d48299049d02561428017169a37a4179827f012a00f40cf8d5505c6014402a8121002e157ca8683f9127e0abc34985730495048603c8ce8812b0af417580950baa06ba04ac095012e0c246db8dd8812b190459d82eb05c21a341428de9055e0bcc5a680790c824ed420c9293012a3764674913700d1025e3208b3a80f32d3403c82830ef2190404b803b086e01444668dc50cf9025e1418121012e01e41429221233a0bcc6f48641130a115c6c8845d0b4216c45a986b7119a33b45bb82e5220231f203cc2850c820bcc6f4809702421de433e866f0256058c03c82f10ef2190433e8af90caa0fb41419221130a365c0c684470c2e070c4d186c7199106361f7803505a206320e1c4d3266a077a0c6c6410cd2073ca698d2c82c71de4320867d0caa0a1417980970242015421b803b130904ae3208097024209441a9412185061de41428641244236445a683c1082e16445dd88d718d619f40e1844d15f203742288de905e646742558121287e045c57681af025626c2090c2850cf5025e3bc807f8c8244ea009c373012e0204029807f0026309c07b80fd295e0a0413e85bf08ea451c1d985590b5249044c2825305d60a5411a4097812e020207dc8cd00ed025e14080972532087c2ad832d216a33b403b409782f20ad426c8dce8043190401082ab04b2416c04b82b1058a0b4415c90271e763fac02080e5812620da04bc2ab0c8200848528fcf0cd214e4008404d81f6025a010c27f02420b34072818d01ca0aac0b186690022008443e804d00720e22072c0c3050605bc07242e780760d9a166c011044a0b9c1ca82d11a3a0b343e88df510420fb440b4395a6ea3e22166c011076a)) (q (ReplayFast.packedGroup 6 0x4c05d807c8027004c13e8081011601f405c8075050a07fc11b8b77003e03640498c4722be020c239804707860f041789487057617cc40585b10c9a453c1328209041602c40a494d4803f01f4045808116ee02e403a8285003e01a4093807f008d007e1898075003d01a600981ef133a16cc32d8068817702e412c40b7a03e19b48104093802602ec41a408b811602045bb408b80fa020403a8ce9057a0a140238075024e03d403f4081817e006203fc17708fe47243d894d680fb4a6403ac0bf03ee163403a80130b7e107c03a8013050216fc00c8b77045615a424c40498bf22c1423b8cfc805718cc14f834b13b100760098080800f001c128802b001239a4003801d04a639bc3368dff00fe0edc4b68831294900ae632830d005600247348007003a094c7378237276a0a0c13f82511bfe01fca528225106239944b682691cce4c5421f80491cd62eec2c281d5172e32d451580cb0eca0e5c131402b850a00247348007003a094c737866d04a209f46ff807f294a04741db401d80fa39a47318009044a38a43368623000e08bc63282511bfe007422e4007801239a471e80071cc6510401c802b1cde19b41094007800e01f60158e6e800f38f400485c31cd219b4305862b294a225c44f90eb0fa6001c63280091cd201f4732808b072237fc2218e6680fb00242e18c3322ae024c12d8e471bfe439c03e8207057e10a2003c0090b8638f4734866d294a182c315889711321e147388007016e176c73287ef18ca024c35d91571bfe0bb472380e321ee27aa05bc0091cd219b40988600800f170c305862b113e1f4c44284290db2393c1f980b71c8e27ac34185f5000e0442050c0390b81022e04583a70bb60282071c0431ce20ac416082d71c8e039421440d78016096406ac26b05fe0a1c19b839f074209d4a6881f480ff045c03f8231294a024c20f40b78562045c16b82c10852196c72340a18cda08c401885c30c1623544f58111112e0ac4875823f25c2096c1a1828f1dd6391a049cc331062096c71e808b0c16137446a407f80fe045c1e5407f817203b203ecc6505be01f2039c4031955017e02f86411239017e039805f00760f8c20c407380be09fc3318b79166d017e31e8567012618f43b982850142006c226807f0042198c17383b301c64b7402f94a505a201ca050c0930c7a1dcc320844d00fe4ed436083b281270af431e853f014a1dcc142856100fe00843318a29020e0f9c141816b0cc229bc1b4928e80af19042ca40498c821bd46c5403d84fe37b200cc01328ee216431d82b104fa012401e800b04b2024c2df80b70142167c2d080570432451c17b8019049e0d843a784750a5d028600985bf0016005c75e841d04b20a142df828102ee03541a984570c2a117406b80a11a0903561d98013001208c469440b7807a09f404985bf00160964024828101aa0cfc00982ff00160bdc05b8965083e218205bc01310b2237435b9315016e09c422c40d5812600f4009827d050251dc42c863b0b3e17548a3888d12c9024e01e809300160964009827d050251dc42c833f0c6a4c54009800b02ee0a1471b80d50cda4eb206ac0131aba002c71b817701ce0ac4149867f19b5024e0058259002609f4140947710b218ec14282b103ee38dc6ae94a5067e18d430e8603248221ec6c18e090e16481201ec0131c4e004ca3b885904fa00f42cf85a90126096407481f70bd216fc43985ed0c76319420f828102ee0a1406a80d681d3187471186b881ab004ca3b92412905024e01e801304fa0a04a3b88590c7602e412980750b7e17a406a83b318ca1924439817700260a14049857f03ee0d7414c86b88127035c63240778dc20baa01ec01304fa00f403a85bf00ae335c60d40758026389a01ec01300790126009885915da16c42d5827d050251dc024800b04b2093c00c914712b9012600985ab04fa253401ec2191c4d004e03a80931236012403b83b300aa10dc01e801280ef01d448d804923ba29bc13e80e9259201da074c04900ea246c04980130b6e3114074404980ea03f40bb8bfd031e072c02485590ea6520a024c049087e087a024c0fd031e059c03a891b17fa035401f843726e6460c12a91dd01f2024c0bb828512ae116402492410ad2156c1ce8181126a06ac17282b5061e011c23982f1047611ec5f48bdd151a164c589409382ee01d404980492482087c9558745230603a42ad8adf19aa504a074c07509e5024e03a827d0b764774049891b01d2157c07d40e980ea03a497a80f724822b7a07bc07509f103a603a80fd10e61d1c31884f8812701d496d404b8d160552016c2310011007600482310a7e00cc1da80a50412002400e8259046e20c41358e6507ea176c3cb84011a52313440e86070562226c773862d231239a420e88c9145a2e648a780e904c5007629f8033076a082400494410f2e1004694881d0b32182c30386051136313471e862d0d464624418826b1b7a232420e8283229e09945c740098012045c82480f7247e007408a8ffa803b002408b802d031a024c00e8009022e412407b923f056200b40258ddf0f2a41ac6f48afe814709b412182ac803b002408b9049012600b4095845d01ee48fc15881370012045c824905b012600e42e7812b08ba115c07b83bb1032214491f82b120d20964050802d085200746ef8ffb099e) (ReplayFast.packedGroup 6 0x2ff4024901c816f11345fe82ef051a1d143a6872d062102be5f38294809340cc1c89012806700cc5fe82ef003a0b0c294825500a2013c01f80a122ba04ac9458375087a10fc6c880bd03720d1c02440a199d247ec14a403397fa00cc01f852912ae0a5417784590a52013c02885d50da236440d740338b92161c15d8c8d08c219fc402803280cb00bc00182ef00ca2ff405080af016e407c8078ec90b92103c2ed83050c02225444887d311364d2c889862d05623edc381826b022e488c2aa85ab17e2408a057c0af007f025c03c8bfd007e09540aa8ce8815f02bc1618529027610fc1f2888d03fe0bc426588f4815f2ff4945812b22ba0074294825500a210c405e8ce88143110c5fe8065203e103c2e482ef016e403c2ed86011122226c1288ab11f6d019603285c9022e0b0c231867f0062384c24e855505a2093401987d505e101965fe8065072208949ba8f7480cb09445fe90151f760fdc53093751efd00ce81d826917fa4062017c00305de0b0c19240039cae028473080331ca203b472f80651caa18240178e5b000e1c3c1d282d322ca0bc41069301112e396400188250e2a0e1443f40a1806639440768e5f00ca39540178e5b000e02841d282f0814300cc72880ed005e019422c8e5f1cba16f472a8e5b000e1c3c1288e3b0a4205942934065800e00bc72d80331ca203b472f806505e201142218dfd1cba16f43368927113e1f4c0508e610f3e127472240a1806639440768e5f005e396c3368927113e1f4c2aa40659cba001c0178e5b006639440768e5f0cda110c6fe8927113e1f4c032402f806639440768e5f089a37f472e85bd0cda0284178802f000e062412f81468143001c0198e51014210fc72a82331c8a11346fe80ed1cbe0ae433f40a18066394422680a10066394402280af056243b406940af9bfa00cc72880ed1cbe19fc0a340a185e239840198e51014202bc0a3c43f1ca902be6fe80331ca203b472f84bb000d0286019844d1ca100ce01982b1247e0ed459840338066001472f4033876a00cc0508e5b0072001c3878163015e051a0b1c0a1098e396a050c3b5006639442238e571cba0944a6980a0806700cc713412985a6001a019c0331cba19b472b40339bfa39440198e3b1062001c094862d22221c0c730897902c504a6728889d104225e495840338066171c17a8c9313d6060c1588129085d09061188f9483931e843ce87f7229e0902084ca8905e607245e48109167e05b2179c16d05e62a2428a8bc685e72f040b682f315122cac2818bc485e705b45df8517151107260e492211b22020c9c88bcd02e22f0a0e4cbc703922efc01081090902122c5e082ab179107260e4802085cf133ca7040998c3202620adc08302b50b3e32089b883770dc40dd41678b42059a159c64118d50a1e320921e84fb190433e42758c824ed202cc0590569094e1588004825f0ddc09740d38566034a106c4bd0419070e369827c82cf16c413a415b82ce10a209cc15b050d01660059176800b046c02c800522ba2542002c0050c8204aa02cc00b0eba0b3c85d40058236007408d875d02721fd400582cf0c8209ec12982571c0242ec0e18ac5040e1f4441080590c92001202cc3651ce6016445f830f2012320472e41398eba04e2172c35105690b3e08d82e5059e441c4c584f285cb002c08d801d1c4d0b3e08d82531bd63bca166d17716ed04e600580ed027109e609c82790583241c9a8874085771bc44c142b582364a62157caed0dfa03ea130c08302ce05c2013c2830c824ed4713841907ba09840138a1519910986320866907da332419281790e3e1e5c40e889b222209840b1c16306250ab66e0841885571904a8e89bf19d10a7e3208b3b0cb2357c0218a4d02620a6c6e0830a849f370418440d7a91a093a06ac2b91e0d00b601a802c8027004c06b404b8026035200bc017009503b600980ec8347004c0d141518026054214cc01309890a5600987aa8527004c190419580260652147c0130b2d0a3600b831a81c3004c070428780260d6a142c0170d0902f600b80bc80f7005c03d4281802615d213ec0170a6909d600b84be84e3004c250409180260242060c017018108e600b823884db004c33d426380261762127c0170951076e00981da8497005c4dd423f80260f5a115c013182d087e00b87008433004c2a042138026230a0ffc0130e6d07ee0098a4a83ef004c79c41f5802610320f7c0131421077e00b875483ab005c16741c98026256a0d5c013234d00ae009802a833f004c663418f802637a20c6c0130865062e00b8c62830f005c579417d80261b0a0bbc01712e5059e009895482b7004c1934157802650e20aac017280d052600993548283004c512413b802628e209bc0170b7104c600b85ae8257004c1434127802607ea08fc01313b1047600989e0822b004c50341118026283a084c0131401041e00989cc81fb004c4e840fb802e167207cc01313ad03de00989e481eb004c52940e980262862073c013145503960098a4881c7004c50e40d98026282a05fc013139502ee00989de8173004c4e740b18026278a049c01314b5022e00989c88103004c509407f8026295a03ec01313a501d60098a2080d3004c511404793ba004e05f8012805b042437c4019805a001a009c013050200641a0401f846240ea009c281017e))) (q (q (ReplayFast.packedGroup 6 0x601b83ed0b8e0ef440d88470f0a208c3cd87af076a018c6ba8307015600340448087025a05740ac80a700021e7441f80f30cda170420c85990c0a0f2430084670a2a12320c8c191032b0fb40118063251200ba0c8c2b10291008e031802f00461334263819105fa40da0c8c0630346008a0c6c0910172085453b418b866a1ac20c0c05d063a02ba040c0b1063a0202085c11b000a002c0c082e50215060615a83e5000a002c0c085d10382342410e4181801609e2085c2c105d50286050810a828f058c2ff814681bf037c01c417d848e197a0b1cad1040232ea0a9c50f002903d6244848501e902860a9816305e1003e00780a08027003c009404b801e012a0b2c00f076d0546007815082c7003c14c415f801e0a520aac00f0525054e0078194802b003c00a4147801e0d220a0c00f07fd04ee00789a68273003c1154137801e2822095c00f04ed049e00781f68243003c0fa411d801e169a08cc00f0ccd042e007818c820b003c9d64101801e4ef207dc00f27550386007814081bb003c09d40d9801e047206bc00f189102de0078cde815f003c5804099801e036204bc00f152d02560078c868123003c553407f801e2eb203dc00f00fd01e60078d0c80c3003c68d405d801e30aa02dc00f1579015e0078b7a8083003c581403f801e322201ec00f1a4100e6007812a8057518c3bb868901ad00a63858008804f04dc31080fa8043003c37d401b8572240a007c01b001e0a0c2b5828b0681006e030800f0ad6006c3b98287166e0f0401085570216389a010c057001d006e320801b07b601840078063005e301c2b58b730e060fb433480390776207444d862d0649006e030800f0506364402e400f8506018413a803d00420fb43208669004e160c3bc82b304fa195c32a803f00f22cdc1da83c101f6003c57c8041005e016c015802901d6072c0e2813909260abc929801b129a213c4238099087e1e6c44c81cf29a64c7c97b8fba808323344a68b7680570184013877904fa195c32a803f056601e459b83c101f609d401e802101d604e485c8d012969003e01f8061004e0acc03c8b37076a025c010800f186616440e28091005e010401580eb044d010601380610b22071c0e2803f056601e459b8bbb087e0f041e180970ef209f432a803d001e02f418a84551a160bac020403f80c205bc2108061004e0cfc1a0877904fa195432b8275007a0f0c1e080fb053a00fc236944d05d100fe030802706820cfc3bc827d0cae19541e080fb053a05bc15592f301ba018404b82ab171606a2013c061007e009c0b78420804f00fc01e806119d20ab4013405d816e008201fc03d00ba15bc01f8e8900f500fe01e805d0ade10fc01f8c0500f7285408b8018807f00f4030805d0ade0f0c01f9101191e054c29684a3094a20c41fe80e103f100fe19f803f020101760308021055602bc674809500ba2ff4647405d812a054c0308097083e093c04a8061083e01841ee815323524404007864108b20f041e18275007a0aac093807b18821ef402e823907f20aa204ac095067e0406030898d083d02561da8063067e00ba01ec27f007a025491081b519d100f6141806102de04041e09221083e3b4c674833f09ca46a40ea803c82030184320800f08ae0aac22e8563265a096204fc09f1c6d0376007864104fe2da412c406180c24a62069c01d051e000a04fc70b01372c9c7044091861a52b2030c4f31776156c00e915d0ef20acc13e8ded1b02530a02fc07100f9017604d809f02f9016e0078c3e804715e4017400f801e00740078023012a01e415583ed26ea0a0c01080af00b60e74178405b801e018c01786410242208c3e98d1d199101060c883130469008e1ed800e803748843bc92530ab60402007c283001e016c128802305ee006c61d82750842017c1af80410566098c2bf801880b7003c14183410046006c13a80970842017c56a827f0082098c78194a480832a9400dc0c5089a2eec05a82830046010c128827500421134221800f00be024400d80d3008214ec1f081cd282a0d0462b896500b60184199405b847e5292020c01b01c204c413a809700b6060410f805d13220d044ae82d905b60b3c1e08b810081034e0218023016a04c4141825104ea025c007835f05ee2c72048c2830046003c048865905f60a7c1a0409184ea008c0218251016a2934150800f01c209fc14180970042017c048818b1b82107c11f80188047008c0074041a94a38cc2bf86c705aa12f466c400f8506003c020804301a6008404b8443016a02bc65c822c81a7296402040b7855602ba020c00f0506389c6e08041083a29ba020ce271b820eca007c04104fe389c04b80c5111a003a020c27f1ab6010417880030c8e057c2ea83df12be0bac2688a8e808309fc713832b037e13ca007c041042e02d400740af833e0a4451f407b8c82046434b940f149a0374669807a80cb062421d800d020900be001802f003a0d3c431900b02f24dd4763845d08ae01947da826b1fe24c5491192c905fa0d0c2cf85ab121a0bc40c4837f0e061c2c35f900c80cb00c411090090cda218c55882f513d6225c87592e106da3fc2019c1df02a900be001802f002200cc03240498daa0cea019c0330886113401f8049015e45742c6858b0586071c3a3822a815f11342218bfd015e46e406280b68093) (ReplayFast.packedGroup 6 0xa41978003067e0bb4017800b03ca36440a0803904b60ac44928e9d0412019c026803d0082024a033c50101ca010403c404d80163a7462082db000e1c2c74f404183ca0cbc4928489070e019c07785df225a1f2c107402987da007408e8047187a02ba010c3ed003a06f42ff80411d3e0084001800b1d3a145c0148d910a162ba2010c1bd07da00741868d91004101061f6801d037a3644020830d004345dc00380150042351c1bb8318808317fc01782b107da0074001800b05be0b6c74e8e1d1c96172401a8103040e1f443d6850b0a2e4dc2017c3ed003a06f46c8804900de00bc2ff8129015500be017806f07da007403880030682001c0de8d91000a0124020803d028e024c244827b175e032c8f2879d229e45c416982d1057208dc74f8e1d1c9609649a481d71d7101061f6801d000e01241bc836f008217f409b894901ad01061f68d91000a007474e870b015500be03783ed003a001c0de80050b06047474e802f009a1c2c03e402f87da0474037801d009206f46c8802f012a0102017c3ed037a0074037807100060d04003811d1b22011c02480b304f62a14017820906262bba059c095009102ae1898e9e812b1a8c03ec07d1d3d01c60de830d059901be0378071008d01d607d80ae80d707446e54021804201ac537819f09120a8c035801d0ac901ae00a83230092233403a8133026a01ac0ce80b30342030409880df03b101ae00a8323009201d409a811b19da2334035830d012a431486190b9007221bc181817d0f3e36c41e08142812b0054191804900ea233401c81350266036c3678131048a09b203ac0c5035a15a400a8323009233a4035c30d119a22fc14d8c450236323c2af83dd018221ba02fc2b508b9016e0a5814f0182376200ac01518d900fe28a8046805f193445c87d711a5005600a802f007e03a40358ab2807f01bc02f4015805e00fc62c801500ea122409580b8807f00bc01f802f0a2e02aa01fcab30a16092200ac015005e0594286805a805f00bc00a802f00b6143c04a402f805e2cac228402f87ca00fc3b083ed017600bc63f807518ce2cf437281dd090605ac0088c710a9248fa05dc03f0ec202fc05d80e3007e1d8428780bb008d02fe62e850f156902ee2fd811b07ca120c066801102f606c41da88ab0846115c3d280a503b603c201fcd911916364456080bb165600fa034c2f9011500fe01f8069167e31a205dcac10a0631ea05cc01d1d1902c643780388157143c62840a785c642ec024406181ea0184243807a81330b2c214409781da0a8a047c2e1068a0122045c95f05d6012203ecd91062501365828d9115f9011e0268047014e03da023c0b100fa023c04b804701160264097921c8133023c045807d06ee025c02380b103b613a404b8047011e022c2a2854b0176364407b4097811e022c05380f7012e01241bc815a812f025c026d15d0099025e05380f7011e022c04b807d243a202c8a7809901fa3a243b182370155026605380f7011e022c03e921d013202c2055c0b901b202fc326820b04c9029e6c8804c812f025c07b86f30ac2518c03e80d91b2202c405d9203073603e204bc0970176023c045855b119601f490e80b1013228cc07e4099901a2284047808b0376047a04bc583012e480c0904097811e022c180827b00f9023e047804d809a047a047c0c5023e023c03e8d9103e6474c07b80fd008e151c05886a1033e1772047c0b1023e299c28380ba809b02ec28380b0809326f405380d300920a8c4de8d91062603cc0698049073226f46c883130132034c02480970216204c0558bf3162a26c4026853f0ab6450c5f580a5011e0eaa079c0ab0105025e0698d79012d034e04b815302d9025e0b6809701fe034c04c81e9137a3644024810717f62cac0798be8820f01244de8d91062602ac04c8a5f032e2a3c9fc85530a6e428c2ad8a9281ff13d454740f38c96265a069cd6301a60e4c1a04099937a02643be8d91022245fc1308114813304240b689bd1b2204440558281022a4fd40848099137a36440888761009207c2055c3e51379023e21184568047008c00140898006008c00e404982da012408a850f020d01264de80a707ca023c9c680891b2201240558a93032e297c5488497153502ae27a8b1717f609745fa40499b2201245f940a7a2ba0422047c08909062f7c2818a8c8113120c0448bdd0a1e2a32044cd9109122cac0b1938d17a602240848a67010608ec0b88bd0811312246c8816307260f9430d8b110a961a9429b4049890612241f2828101fe02240248b111626297c5958f3e81132f4c5f08a931656140c5fa4049a43a20541bb876f0706152c70a80490a6d021e0e98296806f09ec19f402f805e30dc01b81690a7a2cf201bc075157e00bc2718095271a319c01b8c77107a1edc63883e5010e322a01bc03700ea2afc2718c8b271a319c0178c370a3a260404a842324322cf43718c71019a120c32581e30dce1d842a98125036e4fdc0cc88030c4a189c34e87b50f72023c41d88a717b219d2043cb3d0dc6066201bc74311ad00be0bf86ff0ab614ec211836300ea025411b8243172645c43f5884118ee4e3463340238322046c01185770329008e01b8063005e0fb401183b910461f4c0c882f11a3a002201bc023002a19b4031802f07da008c1dc88230fa606441788d1d1fed)) (q (ReplayFast.packedGroup 6 0x243435d864680270014021813d0115000e10c800280130ac400080250726016400482d905b6004c859814d040e006400f80411aba1f3c0c48de28013009413d800500121a342ea803307b21ada019c2dd0002389c61980050baa1a348bb800127160e8c48381c70aba0282004c00500020b1c018802504f6389c619801922ee016412c83930562022c0a6810d040e1f3c403807703060dec1a1882d00110096000803305b242cc15882db0016053410387cd11361f3c44580b10032026c00f80251c6d00ce01c80050002389c04b886e803b032c06780a880132cbc69585ab2609000e003886d000500160048005003a09ec019401980020062019c04900160074000833905ee52941688aef003e04349a4838b252d007e0008032801300140048037003900260008005001652cc15882d9071e1f44410819b05ee38dc027802122d5001600e827b005600240868005003e4d241218259007a42da00fc049002a0004191800318ca0b4c00f402b801e0ac4011c021247d0076011801d007600e40898049005601340fe8518809f013c1118240809f00046f9404d80022bba01dc01d0072044c0118049000200ac168803380de08c41a6402b80025292011c01d00160ac416d82d9004200e41c9833702260004502838f0f9e201c445819b294a38dc020809b06fa0d0c97784c12512078435594a71261007601c917700022cdc0da84f880130004024800905e20b44632400f800201aa004c2c5013100060118063003a046c00083b5082e004408b8009002a00e40b7928b01120964121832f024236443f04009803a00048ae8529009e01441da800f0021000600081fb00390006000801d00460024175802b0076017c011801d02360004158803b001200cc175816f072628145ba87cf100e4214496868100b900ce0348f9929c23bc402e86d70e1612c444240098076008c00082b1003a046c12a800929c205e449690af00ba05bc89683930f9e201c1c0837b0e060d0c6c182708013007408d94b30076008c00082b100c62dd43e887990066002479990831dbe0134044816100c9013616d804b1fce2bd47e44033800200740118063006500ee00082b1056e0072019c22f011200ae025826c80030124000802b006605245d44033829200ac02483bf022d00ae0008049003a063c031802b0a520b0c93d801100a2013c019816f22ba003a019c0890596172a015c14900020124031802b011208bc314402b800201240c7867908fa00ac16885328057035421440018092080c102801d031e008c03183b500020b1416882b9011205bc1f8839f02920efc01580330366021c57f826d003a0d5c1aa868f03b20a24137815702e500ce6f08dde80570fc400e811b07da063c12a866f00a625a423e868f1d4a3c343cb881d015a3bec135809d24ca488c8c98ac8800305241da8049003a046c0118063005610a416582d7057e02240b7839f007645740048225009a01544188ae728660b9c6b88f611f1219b4000868d0276048c051803280ab106400e404d830a4d4c7c8403b8306069c47f8175076a012400e811b031e002401d8ed900d234c46d48000807700241da811b15fe33547618d891fc23674000402b803a09b4011c063009a0074011803b02de0fc4470937504f6015403884190016110c1e086110056046435b405f822e538201dc8e100aa013c0268063003a008c0b7839f007603148ae805f00921a64278818480bf0134031801d004605bc06288e1009e0e7c12886db00c6008c65e816f22ba238402a805105d224245e5405d8e26420a026c22f061a018c4709375009e01748bb805f009a09ec03c807d18520854040405f861a2384027937500ba45dc12a803b038633a202ec30d002a00e409c8331065e0c5c3a98193155100ce0198047091601e402e87eb0f4a19cc05282a30066011c245807900da1db492c916d0a7e160c02f405d8066011c03c80cb0b060ad48b8913d046e096401f803900ba00cc023848b00f201b43b6925922da14fc2c182b5155201845708e8280c303143a4405d866e2aa2019c0330b060402019c079007e0244036803300f6031c3d087f70f3a453c02e883b0b06323c1e48c99016e0f5403a405d80f60134046805c806700fc2c180dd00c205541ea920b00650246057803f8b060414048848b007d024603680790c9a265c28a89ae80ff107c67483d502bd01e603f87bf00f22eaa03fc0790f7e0694540407d83160cd418f818c80670f5420c81670ae60f0c0194079a2ba00e2038c44d083101be77b82231c3901b60f581e7008d019e19f8177043d015e1bb8d9102c501360c08335063e0242020c09f294900f612880c1054e0b240c9402f857a020a014c26b1c4d008603781bd005245dc014827b07da00740148007007a002c74e802f066e06f40108d910082024c109870f1c6a3a646198013089a0eca020c3ed003a00a401e802f037a008461e807b015e078c13d917708a601fc186805d028a082c0e48e3501a20294009403d8052008401782b107da00740de85fd023a09ec8bb805900fe01ec229830d0196078c02e814504160724068806d014a101400988cb1c5638dc21f867f1c5900a6010802f07da00740de8d9100720054014832f00060cfc01e85fd028e001c1bb836b00ae032406b403d87da00740108015037a) (q (ReplayFast.packedGroup 5 0x6001800b012e000412b800f058e173c91887d1104201cc48340038006000400683ed000e030c002808f014e389c00482b1247e003c22684430782191c00b8570800b003400280010841001600380c3016a0944006800300020ed422684430782191c00c8011000a004c13d833f030e0a142f7821b13fe2e2c58684a7021e02f40138d832975004e000803922ba01fa002c049000a49dc189868928c60d02003c00704b200047138029007245dc1144007801a0fb400382b1247e0964025804f000e0964025800d000600041e183c11aba004c13d8245048e019a009c2b10002012c71b912d0f9a226c3e788070fa21e64a52803907260e7c1d080150082004c0c18380802b0ac40124013800238dc2e494a50562000c17480410b1e0df431781d30686180c30e40078026012400681fb000d004e024800d00020f0c1e0825900320b44002865124ee0c4c35e91410d120f641a0827b28c60a9421f813f1716007a006c003001a023c05389f300560022006c00d00260ac41868021247e005413d833700f205948ae801102aa054401f80e70fb6306200ac2b1004248fc00c80c50006005401c833f0036013c10881ed0afe364494c401b88860044398812700ae0382009c00d009203140418006801b000c006801305620ca4011800e80270024006c2590042004c00682b1247e012c027400d84b2004c025802100060004006827b048a091c00c8d5d067e310400d82df0baa007c125818900b628c200dc00300020ba4020804502c61ca410f400d80960ac40b28237061a000403c80390c9a0e4c1d083370032357471b8031225a1f443e787cd0f32201c44d801d04ce1f9c8a787d90fee228c00d800d004b0b7c2ea801f08760624042837b07020d0c381943f12b1003600c807902ca00040068041007e22e40b1820b1b22306200dc165044606ac0f78671253a03ac02340139d5e000c19e87bd09e5001e0018ddf0462001a006c0011c6e026c020842722c9002600180492176023c0178312800f000c000800705a20ae4705400580060b4c00d4003800a1a340018008800b000c002865b000601241df8018801349dc0024003800a00040048003001a0b6c2ea827b1c4e30cc323400d800a000c00682d90012113c0a682b10002094413d8113003e38dc020802d09bd003600980088007000c16d82d90012094401c825b002a001422782b100322594000809b003e38dc26f84d1006a221430587c90fa243ac3d68857047a00349bd40038012031400280090026175434680390002389c1398251089e110c00180270bde191a001c009000a000400985d505ba389c00c80150006) (ReplayFast.packedGroup 0 0x82530005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30513 : (runProg 6 (evenMask 217) (s30513,get4 s30513 0) p30513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h116 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7643,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4815,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R Z5579 u124 124),Z1828,Z1828⟩,⟨Z2668,Z6721,Z2668,Z2668⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3761,Z7765,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4962 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2039,Z5747,Z2039,Z2039⟩,⟨(R u49 Z2920 49),(R Z6853 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,(R Z4062 u76 76),Z406,Z406⟩,⟨Z1381,(R (R Z5054 u76 76) u124 124),Z1381,Z1381⟩,⟨(R u44 Z2251 44),Z5854,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨Z669,(R Z4547 u124 124),Z669,Z669⟩,⟨(R Z1526 u22 22),Z5420,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6323 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7341,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z7665,(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4857 u124 124),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5635 u106 106),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2750,Z6747,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7828 u104 104),(R u65 Z239 65)⟩,⟨Z1273,(R Z4981 u76 76),Z1273,Z1273⟩,⟨Z2109,(R (R Z5772 u106 106) u124 124),Z2109,Z2109⟩,⟨Z2977,Z6883,Z2977,Z2977⟩⟩,⟨⟨Z470,(R Z4118 u76 76),Z470,Z470⟩,⟨Z1404,Z5116,Z1404,Z1404⟩,⟨Z2317,(R Z5872 u124 124),Z2317,Z2317⟩,⟨Z3214,Z7117,Z3214,Z3214⟩⟩,⟨⟨Z708,(R Z4658 u106 106),Z708,Z708⟩,⟨(R u88 Z1650 88),(R Z5490 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),(R (R Z6521 u94 94) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R Z7379 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7689 u94 94),(R u65 Z66 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4885 u106 106),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u102 Z1956 102),Z5694,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6786 u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u86 Z290 86),Z3862,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u18 Z1297 18),(R Z5011 u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2144,(R Z5819 u106 106),Z2144,Z2144⟩,⟨(R (R Z3017 u106 106) u124 124),Z6931,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4378,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5149,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2349,(R Z6018 u116 116),Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z7160 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4718,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1750 102),Z5534,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2544 49),Z6587,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z7436 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3727,(R (R Z7720 u94 94) u116 116),Z139⟩,⟨Z1145,(R Z4909 u76 76),Z1145,Z1145⟩,⟨Z1978,Z5727,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6828,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3931,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5037 u76 76) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2209,Z5836,Z2209,Z2209⟩,⟨Z3124,(R Z7002 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u44 Z581 44),Z4482,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1496 u94 94),(R Z5173 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u102 Z2382 102),Z6131,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),(R Z7321 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4748 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5561,Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z6647 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3522,(R Z7586 u94 94),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R Z7649 u116 116),(R u1 Z8 1)⟩,⟨Z917,Z4822,Z917,Z917⟩,⟨(R u44 Z1832 44),Z5585,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2706 49),Z6732,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3773,(R Z7773 u116 116),(R u1 Z199 1)⟩,⟨Z1235,(R Z4968 u76 76),Z1235,Z1235⟩,⟨Z2049,Z5751,Z2049,Z2049⟩,⟨(R u113 Z2943 113),Z6862,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4078 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z5095 u106 106),Z1392,Z1392⟩,⟨(R u44 Z2255 44),(R Z5858 u124 124),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3194,(R Z7100 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z688,Z4574,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5443,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2496,(R Z6405 u94 94),Z2496,Z2496⟩,⟨Z3324,(R (R Z7346 u94 94) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7671 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z979 20),Z4863,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1894 u38 38),(R Z5648 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2775 u22 22),(R Z6768 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3830,(R Z7832 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1283,(R (R Z4989 u76 76) u124 124),Z1283,Z1283⟩,⟨(R Z2130 u106 106),Z5779,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2987,(R Z6890 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,⟨(R u20 Z1408 20),(R Z5131 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2326,Z5967,Z2326,Z2326⟩,⟨(R Z3225 u94 94),(R Z7126 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4668 u106 106) u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5499,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6529 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z7392 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R (R Z7694 u94 94) u116 116),Z88⟩,⟨(R u86 Z1057 86),(R Z4892 u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z1960 102),(R Z5705 u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6811 u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3873,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1301,(R Z5016 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2148 44),Z5824,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3036 63),Z6974,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4414 u124 124),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1455,Z5153,Z1455,Z1455⟩,⟨Z2355,Z6027,Z2355,Z2355⟩,⟨(R u127 Z3251 127),Z7172,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4733 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5539,Z1765,Z1765⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6599,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3488,(R Z7450 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3735,(R (R Z7730 u94 94) u116 116),(R u20 Z153 20)⟩,⟨(R Z1154 u24 24),(R (R Z4914 u76 76) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2015,Z5731,Z2015,Z2015⟩,⟨Z2859,(R (R Z6832 u94 94) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z357,Z3994,Z357,Z357⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5041 u76 76) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2237 u108 108),(R (R Z5841 u106 106) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),(R Z7035 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4498,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5177 u106 106),Z1503,Z1503⟩,⟨(R u102 Z2389 102),Z6163,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3270 63),Z7328,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4756,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,Z5565,Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z6671,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,Z7596,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7653 u104 104),(R u65 Z19 65)⟩,⟨Z960,Z4828,Z960,Z960⟩,⟨(R u44 Z1836 44),(R Z5596 u124 124),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2731 113),Z6738,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R Z7784 u116 116),(R u65 Z221 65)⟩,⟨Z1247,(R Z4973 u76 76),Z1247,Z1247⟩,⟨(R Z2053 u38 38),Z5764,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6868 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1396 20),Z5105,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u44 Z2259 44),Z5863,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3198,(R Z7107 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z692,(R Z4622 u106 106),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6443,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3359,(R Z7352 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3663,Z7677,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u20 (R u18 Z986 18) 20),(R Z4876 u106 106),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u102 Z1900 102),(R Z5656 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6773,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3847,(R Z7852 u116 116),(R u102 Z277 102)⟩,⟨Z1288,(R Z5001 u76 76),Z1288,Z1288⟩,⟨Z2135,Z5783,Z2135,Z2135⟩,⟨Z2991,Z6919,Z2991,Z2991⟩⟩,⟨⟨Z484,Z4170,Z484,Z484⟩,⟨(R u20 Z1412 20),Z5137,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2330,Z5991,Z2330,Z2330⟩,⟨(R Z3229 u94 94),Z7133,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4688 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6547,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z7396 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R (R Z7705 u94 94) u104 104),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4898,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u102 Z1970 102),(R Z5710 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2824 63),Z6819,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3879,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1305 18),(R Z5020 u76 76),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2152 44),Z5828,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3062 127),Z6981,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4426,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1470,(R Z5165 u106 106),Z1470,Z1470⟩,⟨Z2364,Z6067,Z2364,Z2364⟩,⟨(R u127 Z3256 127),Z7297,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4739 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5544 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2572 113),(R Z6619 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3495,(R Z7567 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3742,(R Z7738 u116 116),(R u20 Z161 20)⟩,⟨(R u88 Z1161 88),(R (R Z4919 u76 76) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2025 u104 104),(R (R Z5736 u106 106) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2882 u24 24),(R Z6838 u94 94),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z4010,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1363,(R (R Z5045 u76 76) u124 124),Z1363,Z1363⟩,⟨(R u44 Z2243 44),(R Z5846 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3152 127),Z7058,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4514,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z5184,Z1510,Z1510⟩,⟨Z2401,(R Z6249 u94 94),Z2401,Z2401⟩,⟨(R u63 Z3274 63),(R Z7332 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4761 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z1820 44),(R (R Z5570 u106 106) u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2645 u116 116),(R Z6702 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3557,(R Z7633 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7659,(R u65 Z24 65)⟩,⟨(R Z965 u84 84),Z4849,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5613,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2739 113),Z6742,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R Z7819 u104 104),(R u65 Z232 65)⟩,⟨Z1262,(R (R Z4977 u76 76) u124 124),Z1262,Z1262⟩,⟨Z2104,(R Z5768 u106 106),Z2104,Z2104⟩,⟨Z2961,(R Z6878 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5111,Z1400,Z1400⟩,⟨(R u44 Z2263 44),Z5867,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3203,Z7112,Z3203,Z3203⟩⟩,⟨⟨Z696,Z4646,Z696,Z696⟩,⟨Z1629,Z5470,Z1629,Z1629⟩,⟨(R u49 Z2514 49),(R Z6482 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z7361,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3670,(R Z7685 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1037,(R Z4881 u124 124),Z1037,Z1037⟩,⟨Z1911,Z5662,Z1911,Z1911⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6778,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3858,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u18 Z1293 18),(R Z5006 u76 76),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2140 44),Z5787,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3013 u124 124),Z6924,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4186,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5144,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2344,(R Z6002 u104 104),Z2344,Z2344⟩,⟨(R u63 Z3239 63),(R Z7154 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4706,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1734 u38 38),Z5522,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2540 113),Z6563,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R Z7427 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R (R Z7714 u94 94) u104 104),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4902,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5715 u124 124),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6823,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,(R Z5032 u76 76),Z1317,Z1317⟩,⟨Z2156,Z5832,Z2156,Z2156⟩,⟨Z3086,(R Z6991 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u44 Z569 44),Z4458,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1492,Z5169,Z1492,Z1492⟩,⟨(R Z2372 u38 38),(R Z6090 u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3261 127),Z7303,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4744 u76 76) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R Z5549 u124 124),Z1798,Z1798⟩,⟨Z2594,(R Z6639 u104 104),Z2594,Z2594⟩,⟨Z3510,Z7577,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3749,(R Z7753 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1181,(R Z4954 u76 76),Z1181,Z1181⟩,⟨Z2035,(R Z5741 u124 124),Z2035,Z2035⟩,⟨(R u88 Z2889 88),(R Z6845 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z391 88),Z4038,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,(R Z5050 u76 76),Z1370,Z1370⟩,⟨(R u44 Z2247 44),(R (R Z5850 u106 106) u124 124),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3163 127),Z7067,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4534,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6287,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7336 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4767,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1824,(R Z5575 u124 124),Z1824,Z1824⟩,⟨Z2664,Z6713,Z2664,Z2664⟩,⟨Z3577,(R Z7639 u94 94),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7645 u104 104),(R u1 Z4 1)⟩,⟨(R u20 (R u18 Z878 18) 20),Z4816,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u44 Z1829 44),Z5581,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2700,(R Z6724 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3762,(R Z7766 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4964 u76 76) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2040,(R Z5748 u124 124),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z6855,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4066 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,(R Z5055 u76 76),Z1388,Z1388⟩,⟨(R u44 Z2252 44),(R Z5855 u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,Z7095,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5429 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,(R Z6338 u116 116),Z2454,Z2454⟩,⟨Z3318,Z7342,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7666,(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4858,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨Z2753,Z6764,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3826,(R Z7829 u104 104),Z244⟩,⟨Z1274,(R (R Z4984 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2121,(R Z5773 u106 106),Z2121,Z2121⟩,⟨Z2978,Z6885,Z2978,Z2978⟩⟩,⟨⟨Z471,Z4134,Z471,Z471⟩,⟨(R u20 Z1405 20),Z5126,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2318,Z5939,Z2318,Z2318⟩,⟨Z3215,(R Z7118 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z710,(R Z4662 u106 106),Z710,Z710⟩,⟨(R Z1655 u94 94),(R Z5491 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2527 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7380 u104 104) u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R (R Z7690 u94 94) u104 104),(R u65 Z68 65)⟩,⟨(R u86 Z1051 86),(R Z4886 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 Z1957 102),Z5698,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2796 102),(R Z6790 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3864,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1298,(R Z5013 u76 76),Z1298,Z1298⟩,⟨Z2145,(R Z5820 u106 106),Z2145,Z2145⟩,⟨Z3018,(R Z6960 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4398,Z512,Z512⟩,⟨Z1447,(R Z5150 u106 106),Z1447,Z1447⟩,⟨Z2351,(R Z6019 u116 116),Z2351,Z2351⟩,⟨(R u127 Z3248 127),Z7162,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4722 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1751 102),(R Z5535 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6590 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3464,(R Z7440 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3729,(R Z7722 u94 94),Z141⟩,⟨(R Z1150 u24 24),(R Z4910 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2001,Z5728,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R Z6829 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3959,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5038 u76 76) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2229,(R Z5838 u106 106),Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z7018 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4486 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1497 u94 94),(R Z5174 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2383 102),(R Z6143 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),Z7322,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4749 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,Z5562,Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R Z6651 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7587 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,Z7650,(R u1 Z9 1)⟩,⟨(R u20 Z922 20),Z4823,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u44 Z1833 44),(R Z5586 u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2707 49),Z6735,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3792,(R Z7776 u104 104),(R u1 Z200 1)⟩,⟨Z1236,(R Z4969 u76 76),Z1236,Z1236⟩,⟨Z2050,(R Z5752 u124 124),Z2050,Z2050⟩,⟨(R u113 Z2946 113),(R Z6863 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4079 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,Z5102,Z1393,Z1393⟩,⟨(R u44 Z2256 44),Z5859,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3195,(R Z7104 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z689,Z4576,Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5447 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6423 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3326,(R Z7349 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3647,(R Z7672 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u20 Z980 20),Z4864,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1896 u38 38),(R Z5650 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6769,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3831,Z7839,(R (R Z271 u22 22) u38 38)⟩,⟨Z1285,(R Z4991 u76 76),Z1285,Z1285⟩,⟨(R Z2131 u106 106),Z5780,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2988,Z6891,Z2988,Z2988⟩⟩,⟨⟨Z480,Z4158,Z480,Z480⟩,⟨(R u20 Z1409 20),Z5134,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2327,Z5978,Z2327,Z2327⟩,⟨(R Z3226 u94 94),(R Z7127 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4670 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5504 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6535,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z7393,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3692,(R Z7696 u94 94),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),Z4894,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z1967 102),Z5706,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2814 63),(R Z6815 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1302 18),(R Z5017 u76 76),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u44 Z2149 44),Z5825,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3056 127),(R Z6975 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4416 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,Z5154,Z1464,Z1464⟩,⟨Z2358,Z6043,Z2358,Z2358⟩,⟨(R u127 Z3252 127),Z7294,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4736 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,(R Z5540 u124 124),Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R Z6603 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z7465 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3738,(R (R Z7731 u94 94) u116 116),(R u20 Z158 20)⟩,⟨(R u88 Z1156 88),(R Z4916 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2016,(R Z5732 u106 106),Z2016,Z2016⟩,⟨Z2862,(R Z6835 u94 94),Z2862,Z2862⟩⟩,⟨⟨Z366,Z3998,Z366,Z366⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5042 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2238 u108 108),(R Z5842 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3139 63),Z7055,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4502,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5178,Z1504,Z1504⟩,⟨Z2390,Z6167,Z2390,Z2390⟩,⟨(R u63 Z3271 63),(R Z7329 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4757,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R Z5567 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6691 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R (R Z7615 u104 104) u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7656,(R u65 Z20 65)⟩,⟨Z961,(R Z4836 u124 124),Z961,Z961⟩,⟨Z1837,(R Z5606 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2732 113),Z6739,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R Z7795 u116 116),(R u65 Z225 65)⟩,⟨Z1248,(R Z4974 u76 76),Z1248,Z1248⟩,⟨(R Z2056 u38 38),Z5765,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2955 113),Z6870,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1397,Z5107,Z1397,Z1397⟩,⟨(R u44 Z2260 44),(R Z5864 u124 124),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3199,Z7108,Z3199,Z3199⟩⟩,⟨⟨Z693,Z4634,Z693,Z693⟩,⟨Z1606,(R Z5462 u124 124),Z1606,Z1606⟩,⟨(R u49 Z2509 49),(R Z6450 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R Z7355 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R Z7682 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4878,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1901 102),Z5659,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u86 Z2783 86),Z6775,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3848,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u18 Z1290 18),(R Z5002 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2137 44),(R Z5784 u124 124),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2998,Z6920,Z2998,Z2998⟩⟩,⟨⟨Z491,Z4174,Z491,Z491⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2339,Z5994,Z2339,Z2339⟩,⟨(R u63 Z3234 63),(R Z7134 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4690,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5519 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6555,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R Z7423 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R Z7708 u94 94),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4899 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5712,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6820,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1306 18),(R (R Z5029 u76 76) u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2153,Z5829,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z6982 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4442 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨Z2367,Z6071,Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z7299,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4740 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1791,Z5546,Z1791,Z1791⟩,⟨(R u113 Z2573 113),Z6623,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,Z7568,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z163,Z3745,(R Z7748 u104 104),Z163⟩,⟨(R u88 Z1162 88),(R Z4920 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2027 u104 104),(R Z5737 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2883 u24 24),Z6839,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z4018,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1364,(R Z5046 u76 76),Z1364,Z1364⟩,⟨(R u44 Z2244 44),(R Z5847 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 Z3153 127),(R Z7061 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4522,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,Z5186,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6267 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7333,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4763,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,(R Z5571 u106 106),Z1821,Z1821⟩,⟨(R u20 Z2654 20),(R Z6703 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3559,(R Z7634 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7660 u104 104),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4851,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5614,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2743 113),Z6744,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R (R Z7820 u104 104) u116 116),(R u65 Z233 65)⟩,⟨Z1264,(R Z4978 u76 76),Z1264,Z1264⟩,⟨Z2105,(R Z5769 u106 106),Z2105,Z2105⟩,⟨Z2965,Z6880,Z2965,Z2965⟩⟩,⟨⟨Z455,(R Z4110 u76 76),Z455,Z455⟩,⟨Z1401,Z5112,Z1401,Z1401⟩,⟨(R u44 Z2264 44),(R Z5869 u124 124),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3208,Z7114,Z3208,Z3208⟩⟩,⟨⟨Z697,(R Z4650 u106 106),Z697,Z697⟩,⟨(R Z1630 u24 24),(R Z5481 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),Z6487,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z7371,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z7686 u116 116),(R u65 Z62 65)⟩,⟨Z1038,Z4882,Z1038,Z1038⟩,⟨Z1917,Z5671,Z1917,Z1917⟩,⟨(R u86 Z2792 86),Z6781,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3859,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1294,(R Z5008 u76 76),Z1294,Z1294⟩,⟨Z2141,(R Z5788 u124 124),Z2141,Z2141⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6925 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4342 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5145,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2345,(R Z6003 u104 104),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R (R Z7155 u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4710,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u38 38),(R Z5530 u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2541,Z6567,Z2541,Z2541⟩,⟨Z3456,(R Z7431 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R (R (R Z7715 u94 94) u104 104) u116 116),(R u65 Z128 65)⟩,⟨Z1129,(R Z4903 u124 124),Z1129,Z1129⟩,⟨(R u102 Z1975 102),Z5716,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2841 127),Z6825,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,(R Z5033 u76 76),Z1318,Z1318⟩,⟨Z2189,(R Z5833 u124 124),Z2189,Z2189⟩,⟨(R u44 Z3087 44),(R Z6994 u104 104),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z576,(R Z4462 u124 124),Z576,Z576⟩,⟨Z1493,(R Z5170 u124 124),Z1493,Z1493⟩,⟨(R u102 Z2376 102),(R Z6091 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3263 127),(R Z7304 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4745 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u49 Z2597 49),(R (R Z6641 u104 104) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3512,(R Z7578 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3756,Z7755,(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4955 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2036,Z5742,Z2036,Z2036⟩,⟨(R u88 Z2900 88),Z6847,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4042 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1371,(R Z5051 u76 76),Z1371,Z1371⟩,⟨(R u44 Z2248 44),(R Z5851 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z7069,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4538,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1521 u22 22),(R Z5190 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6291,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),Z7337,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4799,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1825,Z5576,Z1825,Z1825⟩,⟨(R u20 Z2665 20),Z6715,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3578,(R (R Z7640 u94 94) u116 116),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,Z7646,(R u1 Z5 1)⟩,⟨(R u20 (R u18 Z879 18) 20),Z4818,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨Z1830,(R Z5582 u124 124),Z1830,Z1830⟩,⟨(R u49 Z2701 49),Z6727,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z194,Z3763,(R Z7767 u116 116),Z194⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4965 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2047,Z5749,Z2047,Z2047⟩,⟨(R u49 Z2932 49),(R Z6856 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4070 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,(R (R Z5056 u76 76) u124 124),Z1389,Z1389⟩,⟨(R u44 Z2253 44),Z5856,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3182,(R Z7096 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z676,Z4558,Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5431,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),(R Z6339 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3320,(R Z7343 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7667 u104 104),(R u65 Z34 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4860,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z1892 u38 38),Z5643,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z6766,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3827,(R (R Z7830 u104 104) u116 116),Z247⟩,⟨Z1280,(R Z4987 u76 76),Z1280,Z1280⟩,⟨Z2122,Z5775,Z2122,Z2122⟩,⟨Z2981,Z6888,Z2981,Z2981⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨Z1406,Z5127,Z1406,Z1406⟩,⟨Z2319,Z5954,Z2319,Z2319⟩,⟨Z3217,(R (R Z7121 u94 94) u104 104),Z3217,Z3217⟩⟩,⟨⟨Z715,(R Z4663 u106 106),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5492 u106 106) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R (R Z6523 u94 94) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z7381 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R Z7691 u94 94),(R u65 Z70 65)⟩,⟨(R u86 Z1052 86),(R (R Z4887 u106 106) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z1958 102),(R Z5703 u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u86 Z2797 86),Z6806,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3866,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u18 Z1299 18),(R (R Z5014 u76 76) u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2146,(R (R Z5821 u106 106) u124 124),Z2146,Z2146⟩,⟨(R u63 Z3024 63),(R Z6971 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4406,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z5151,Z1452,Z1452⟩,⟨Z2352,Z6022,Z2352,Z2352⟩,⟨(R u127 Z3249 127),Z7169,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4726,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1757 102),Z5536,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2546 49),(R Z6591 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R (R Z7441 u94 94) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3730,(R (R Z7727 u94 94) u116 116),(R u20 Z147 20)⟩,⟨(R Z1151 u24 24),(R Z4911 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2002,Z5729,Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R Z6830 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z349,(R Z3974 u76 76),Z349,Z349⟩,⟨(R Z1337 u94 94),(R (R Z5039 u76 76) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2230,(R Z5839 u106 106),Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z586,Z4490,Z586,Z586⟩,⟨Z1499,(R Z5175 u106 106),Z1499,Z1499⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨(R u63 Z3268 63),Z7324,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4750 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,Z5563,Z1813,Z1813⟩,⟨Z2619,(R Z6663 u116 116),Z2619,Z2619⟩,⟨Z3536,(R Z7590 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7651,(R u1 Z12 1)⟩,⟨(R u20 Z923 20),(R Z4824 u124 124),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1834,Z5587,Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6736,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R (R Z7779 u104 104) u116 116),(R u1 Z201 1)⟩,⟨Z1241,(R Z4971 u76 76),Z1241,Z1241⟩,⟨(R Z2051 u38 38),(R Z5761 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2947 113),(R (R Z6866 u104 104) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4084 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨(R u44 Z2257 44),(R Z5860 u124 124),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3196,Z7105,Z3196,Z3196⟩⟩,⟨⟨Z690,Z4578,Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5451,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6438 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3327,(R (R Z7350 u94 94) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7674,(R u1 Z39 1)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4865,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1897,Z5653,Z1897,Z1897⟩,⟨(R (R Z2777 u22 22) u38 38),Z6771,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3832,(R Z7841 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1286,(R (R Z4995 u76 76) u106 106),Z1286,Z1286⟩,⟨(R Z2133 u106 106),(R Z5781 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2989,(R Z6894 u104 104),Z2989,Z2989⟩⟩,⟨⟨Z481,(R Z4162 u106 106),Z481,Z481⟩,⟨Z1410,Z5135,Z1410,Z1410⟩,⟨Z2328,(R Z5986 u94 94),Z2328,Z2328⟩,⟨(R Z3227 u94 94),(R Z7130 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),Z4678,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6539,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z7394,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R (R Z7698 u94 94) u104 104),(R u1 Z104 1)⟩,⟨(R u86 Z1059 86),(R Z4896 u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u102 Z1968 102),(R Z5707 u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1303 18),(R Z5018 u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u44 Z2150 44),(R Z5826 u124 124),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3057 127),Z6978,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4418,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R Z5155 u124 124),Z1465,Z1465⟩,⟨Z2360,Z6054,Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z7295,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4737 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z5541,Z1787,Z1787⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6615,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3491,(R Z7470 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R Z7732 u94 94),Z159⟩,⟨(R u88 Z1158 88),(R Z4917 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2022,(R Z5734 u106 106),Z2022,Z2022⟩,⟨Z2871,(R (R Z6836 u94 94) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R Z374 u24 24),Z4002,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5043 u76 76),Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R Z5843 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z7056,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4506 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5179,Z1506,Z1506⟩,⟨(R u102 Z2394 102),Z6243,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3272 63),Z7330,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4758,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1818,(R Z5568 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2635 113),Z6695,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,(R Z7617 u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7657 u116 116),(R u65 Z21 65)⟩,⟨Z962,Z4838,Z962,Z962⟩,⟨(R u44 Z1838 44),Z5607,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2733 113),Z6740,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R Z7799 u104 104),(R u65 Z226 65)⟩,⟨(R Z1259 u17 17),(R Z4975 u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2083,(R Z5766 u124 124),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6871 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4102 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R Z5108 u106 106),Z1398,Z1398⟩,⟨(R u44 Z2261 44),Z5865,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3200,Z7110,Z3200,Z3200⟩⟩,⟨⟨Z694,Z4638,Z694,Z694⟩,⟨(R Z1627 u24 24),(R Z5466 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),Z6462,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z7359 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3666,Z7683,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u20 Z995 20) u24 24),Z4879,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 Z1905 102),Z5660,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R Z6776 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3849,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1291,(R Z5004 u76 76),Z1291,Z1291⟩,⟨(R u44 Z2138 44),Z5785,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3009,(R Z6921 u94 94),Z3009,Z3009⟩⟩,⟨⟨Z502,Z4178,Z502,Z502⟩,⟨(R u20 Z1414 20),Z5140,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2342,Z5998,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z7136,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4694,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z5520,Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R Z6558 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7424,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,(R (R Z7709 u94 94) u116 116),(R u65 Z118 65)⟩,⟨(R u86 Z1112 86),Z4900,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5713,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6821,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,(R Z5030 u76 76),Z1307,Z1307⟩,⟨Z2154,(R Z5830 u124 124),Z2154,Z2154⟩,⟨(R u44 Z3074 44),(R (R Z6985 u94 94) u104 104),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4450,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,Z5167,Z1490,Z1490⟩,⟨(R Z2369 u38 38),(R Z6075 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R Z7300 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4741 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,Z5547,Z1796,Z1796⟩,⟨(R u113 Z2575 113),Z6627,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z7571 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,Z3746,(R (R Z7751 u104 104) u116 116),Z174⟩,⟨Z1167,(R Z4952 u76 76),Z1167,Z1167⟩,⟨(R Z2028 u104 104),Z5738,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),(R Z6841 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4022 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1366,(R Z5047 u76 76),Z1366,Z1366⟩,⟨(R u44 Z2245 44),(R (R Z5848 u106 106) u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3154 127),Z7064,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4526 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,Z5187,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6282 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7334,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4764,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1822,Z5572,Z1822,Z1822⟩,⟨(R u20 Z2656 20),(R Z6707 u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3572,(R Z7635 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,Z7663,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z4852 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5628,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6745 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R Z7822 u104 104),(R u65 Z237 65)⟩,⟨Z1265,(R Z4979 u76 76),Z1265,Z1265⟩,⟨Z2107,(R Z5770 u106 106),Z2107,Z2107⟩,⟨Z2971,(R Z6881 u116 116),Z2971,Z2971⟩⟩,⟨⟨Z459,(R (R Z4114 u76 76) u124 124),Z459,Z459⟩,⟨(R u20 Z1402 20),(R Z5113 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨Z3209,(R Z7115 u116 116),Z3209,Z3209⟩⟩,⟨⟨Z702,(R Z4652 u106 106),Z702,Z702⟩,⟨(R Z1631 u24 24),(R Z5488 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6495 u94 94),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3392,(R Z7374 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,Z7687,(R u65 Z63 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4883 u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1923,(R (R Z5691 u106 106) u124 124),Z1923,Z1923⟩,⟨(R u102 Z2793 102),(R Z6782 u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3860,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1295,(R Z5009 u76 76),Z1295,Z1295⟩,⟨Z2142,(R Z5817 u106 106),Z2142,Z2142⟩,⟨(R (R Z3015 u106 106) u124 124),Z6928,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4362 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5146 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2347,Z6007,Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z7157 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4714 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨(R u49 Z2542 49),Z6571,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z7432,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R (R Z7716 u94 94) u104 104),(R u65 Z129 65)⟩,⟨Z1141,(R Z4906 u76 76),Z1141,Z1141⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5725 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6826 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3895,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5034 u76 76) u124 124),Z1324,Z1324⟩,⟨(R u44 Z2191 44),Z5834,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3091 44),Z6997,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u44 Z578 44),Z4466,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1494 u94 94),Z5171,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2377,Z6095,Z2377,Z2377⟩,⟨Z3264,Z7305,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z760 15),(R Z4746 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,(R Z5559 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2598 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R (R Z7581 u94 94) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3758,(R Z7756 u116 116),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4956 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2037,Z5743,Z2037,Z2037⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6849 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u88 Z396 88),Z4046,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1375,(R (R Z5052 u76 76) u124 124),Z1375,Z1375⟩,⟨(R u44 Z2249 44),(R (R Z5852 u106 106) u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),Z7070,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4542,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1522 u22 22),Z5191,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6301,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),Z7339,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1826 44),Z5577,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u20 Z2666 20),Z6719,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3579,(R Z7641 u94 94),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,Z7648,(R u1 Z7 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4819 u106 106),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1831,(R Z5584 u124 124),Z1831,Z1831⟩,⟨(R u49 Z2705 49),(R Z6728 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7768,(R u1 Z195 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4966 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2048,(R Z5750 u124 124),Z2048,Z2048⟩,⟨(R u113 Z2940 113),(R Z6860 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4074 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5088,Z1390,Z1390⟩,⟨(R u44 Z2254 44),Z5857,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3184,Z7097,Z3184,Z3184⟩⟩,⟨⟨Z679,Z4570,Z679,Z679⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5433,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,Z6343,Z2478,Z2478⟩,⟨Z3321,(R Z7345 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R (R Z7670 u104 104) u116 116),Z35⟩,⟨(R u20 Z978 20),(R Z4861 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1893 u38 38),Z5647,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z6767,Z2764,Z2764⟩⟩,⟨⟨(R Z268 u22 22),Z3829,(R (R Z7831 u104 104) u116 116),(R Z268 u22 22)⟩,⟨Z1282,(R Z4988 u76 76),Z1282,Z1282⟩,⟨Z2125,(R Z5777 u124 124),Z2125,Z2125⟩,⟨Z2984,Z6889,Z2984,Z2984⟩⟩,⟨⟨Z475,Z4142,Z475,Z475⟩,⟨Z1407,Z5128,Z1407,Z1407⟩,⟨Z2321,Z5955,Z2321,Z2321⟩,⟨Z3220,(R (R Z7125 u94 94) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4666 u106 106) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6527 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z7382 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3690,(R Z7693 u94 94),(R Z87 u82 82)⟩,⟨(R u86 Z1053 86),(R Z4888 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z1959 102),Z5704,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6807 u94 94),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1300,(R Z5015 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2147 44),(R Z5822 u106 106),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3025 63),Z6972,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4410,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1454,Z5152,Z1454,Z1454⟩,⟨Z2354,Z6023,Z2354,Z2354⟩,⟨(R u127 Z3250 127),(R Z7171 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4730 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),Z5538,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),Z6595,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R Z7446 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z148,Z3733,(R Z7729 u94 94),Z148⟩,⟨(R Z1153 u24 24),(R Z4913 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2003,(R Z5730 u124 124),Z2003,Z2003⟩,⟨Z2855,(R Z6831 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z353,Z3978,Z353,Z353⟩,⟨(R Z1338 u82 82),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2236 u108 108),(R Z5840 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7031 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨Z1501,(R (R Z5176 u106 106) u124 124),Z1501,Z1501⟩,⟨(R u102 Z2388 102),(R Z6159 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3269 63),(R Z7325 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4754,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,(R Z5564 u124 124),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z7594 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3616,Z7652,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z943 u17 17),Z4825,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u44 Z1835 44),Z5595,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2727 113),(R Z6737 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7781 u104 104),(R u1 Z213 1)⟩,⟨Z1242,(R (R Z4972 u76 76) u106 106),Z1242,Z1242⟩,⟨(R Z2052 u38 38),Z5763,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2952 113),(R Z6867 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4096 u76 76) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨(R u44 Z2258 44),(R Z5862 u124 124),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3197,Z7106,Z3197,Z3197⟩⟩,⟨⟨Z691,(R Z4584 u124 124),Z691,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5454,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u104 104),(R Z6439 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3352,(R Z7351 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R Z7675 u116 116),(R u1 Z40 1)⟩,⟨(R u20 (R u18 Z985 18) 20),(R Z4866 u124 124),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u102 Z1899 102),Z5655,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6772 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3842,(R Z7850 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5000 u76 76) u124 124),Z1287,Z1287⟩,⟨(R Z2134 u106 106),Z5782,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2990,Z6917,Z2990,Z2990⟩⟩,⟨⟨Z483,Z4166,Z483,Z483⟩,⟨(R u20 Z1411 20),(R Z5136 u124 124),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2329,Z5990,Z2329,Z2329⟩,⟨(R Z3228 u94 94),Z7131,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),Z4682,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6543 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z7395 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R (R Z7702 u94 94) u116 116),(R u65 Z115 65)⟩,⟨Z1075,Z4897,Z1075,Z1075⟩,⟨(R u102 Z1969 102),Z5709,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2821 63),(R Z6818 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3878,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1304,(R (R Z5019 u76 76) u124 124),Z1304,Z1304⟩,⟨(R u44 Z2151 44),Z5827,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3061 127),(R Z6979 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1469,Z5156,Z1469,Z1469⟩,⟨Z2361,Z6063,Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z7296 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4738 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z5543,Z1788,Z1788⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6618 u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3493,(R (R Z7471 u104 104) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3741,(R Z7734 u104 104),(R u20 Z160 20)⟩,⟨(R u88 Z1159 88),(R Z4918 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2024 u104 104),(R Z5735 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6837 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z376 u24 24),Z4006,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1357,(R Z5044 u76 76),Z1357,Z1357⟩,⟨Z2241,(R Z5844 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z7057 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4510,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z5183,Z1507,Z1507⟩,⟨(R Z2397 u106 106),Z6246,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),Z7331,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4760,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1819,(R Z5569 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2636 113),Z6699,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R Z7631 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7658,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z4848,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5609,Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R Z6741 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R (R Z7800 u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R Z1260 u17 17),(R Z4976 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2084,Z5767,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6873,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4106 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),Z5109,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u44 Z2262 44),(R Z5866 u124 124),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3201,(R Z7111 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z695,(R Z4642 u124 124),Z695,Z695⟩,⟨(R Z1628 u24 24),Z5469,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),(R Z6467 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,Z7360,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7684,(R u1 Z44 1)⟩,⟨Z1023,Z4880,Z1023,Z1023⟩,⟨(R u102 Z1906 102),(R Z5661 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2788 86),Z6777,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3854,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1292,(R (R Z5005 u76 76) u106 106),Z1292,Z1292⟩,⟨(R u44 Z2139 44),(R Z5786 u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6922,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4182 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1421,(R Z5141 u106 106),Z1421,Z1421⟩,⟨Z2343,Z5999,Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7152 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4698,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u38 38),Z5521,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2538 113),(R Z6559 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7426,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R (R Z7712 u94 94) u104 104),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4901 u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5714,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6822 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1308 18),(R Z5031 u76 76),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2155,Z5831,Z2155,Z2155⟩,⟨(R u44 Z3085 44),(R (R Z6989 u94 94) u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z567,Z4454,Z567,Z567⟩,⟨Z1491,Z5168,Z1491,Z1491⟩,⟨(R Z2370 u38 38),Z6087,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3260 127),Z7301,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4743 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,Z5548,Z1797,Z1797⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6631 u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3508,(R Z7575 u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z180,Z3747,(R Z7752 u104 104),Z180⟩,⟨Z1168,(R Z4953 u76 76),Z1168,Z1168⟩,⟨Z2029,Z5739,Z2029,Z2029⟩,⟨(R Z2885 u24 24),Z6842,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u88 Z385 88),Z4034,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1369,(R (R Z5049 u76 76) u124 124),Z1369,Z1369⟩,⟨(R u44 Z2246 44),(R Z5849 u106 106),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3162 127),(R Z7065 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4530,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1516,(R Z5188 u124 124),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6283 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7335,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4765,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z1823 44),Z5573,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u20 Z2660 20),Z6711,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3575,(R (R Z7636 u94 94) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7664 u116 116),(R u65 Z28 65)⟩,⟨Z969,Z4855,Z969,Z969⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5629,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),Z6746,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R (R Z7827 u104 104) u116 116),(R u65 Z238 65)⟩,⟨Z1268,(R Z4980 u76 76),Z1268,Z1268⟩,⟨Z2108,(R Z5771 u106 106),Z2108,Z2108⟩,⟨Z2972,(R Z6882 u116 116),Z2972,Z2972⟩⟩,⟨⟨Z465,(R (R Z4116 u76 76) u124 124),Z465,Z465⟩,⟨(R u20 Z1403 20),Z5114,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2300,(R Z5871 u124 124),Z2300,Z2300⟩,⟨Z3211,Z7116,Z3211,Z3211⟩⟩,⟨⟨Z704,(R Z4654 u106 106),Z704,Z704⟩,⟨(R u88 Z1649 88),(R Z5489 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),(R (R Z6507 u94 94) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z7375,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R Z7688 u94 94),(R u65 Z65 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4884 u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u102 Z1955 102),(R Z5692 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u86 Z2794 86),Z6785,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3861,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u18 Z1296 18),(R (R Z5010 u76 76) u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2143,(R Z5818 u106 106),Z2143,Z2143⟩,⟨(R Z3016 u106 106),(R Z6929 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z510 u106 106),Z4374,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5147,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2348,Z6015,Z2348,Z2348⟩,⟨(R u63 Z3244 63),Z7159,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4716 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),Z5532,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2543 49),(R Z6575 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R Z7434 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R (R Z7717 u94 94) u104 104),(R u65 Z130 65)⟩,⟨Z1142,(R Z4907 u76 76),Z1142,Z1142⟩,⟨Z1977,Z5726,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6827,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3903,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,(R (R Z5036 u76 76) u106 106),Z1330,Z1330⟩,⟨(R u44 Z2198 44),(R Z5835 u124 124),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3093,(R Z6998 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u44 Z580 44),Z4470,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1495 u94 94),(R Z5172 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2378,Z6099,Z2378,Z2378⟩,⟨(R u63 Z3265 63),Z7320,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4747 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5560,Z1808,Z1808⟩,⟨(R u49 Z2607 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3521,(R (R Z7585 u94 94) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3759,Z7758,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4959 u76 76) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2038,(R Z5745 u124 124),Z2038,Z2038⟩,⟨Z2912,Z6850,Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),(R Z4050 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1376,(R Z5053 u76 76),Z1376,Z1376⟩,⟨(R u44 Z2250 44),Z5853,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3166 127),(R Z7071 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4546 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u22 22),(R Z5192 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6302,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3316 u124 124),(R Z7340 u116 116),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4811 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z1827 44),Z5578,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u20 Z2667 20),(R Z6720 u94 94),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3589,(R Z7642 u94 94),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30513 ok30513)
