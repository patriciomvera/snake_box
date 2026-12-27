import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s30750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 990910671452045392) (lf 57349)) (node (lf 101716168319113) (lf 6862900447727854010392) (lf 101716168319113) (lf 101716168319113)) (node (lf 102762974726248130400632852) (lf 8412616119798322495546) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250155) (lf 693635711844433940) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1134993975837704220) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 9372081019704308629600) (lf 136904298930389) (lf 136904298930389)) (node (lf 958547) (lf 10335158298) (lf 958547) (lf 958547))) (node (node (lf 1269787) (lf 878297595452440606) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 1135033558256893980) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371950412022486253726) (lf 16577839214) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599003) (lf 765702101975515172) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293657) (lf 1080971125838446656) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 8855301938875533361192) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214782563847118569510) (lf 74775381278728) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260675) (lf 1044943972181000240) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3359035) (lf 990910673867997272) (lf 1105927)) (node (lf 12550758563) (lf 7084360455804573614104) (lf 12550758563) (lf 12550758563)) (node (lf 52232641470535) (lf 9150620990736868098106) (lf 52232641470535) (lf 52232641470535)) (node (lf 1648379043718676526) (lf 9932505108) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 83418980840616371656237060) (lf 3424633) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466967) (lf 954858784151683100) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 98415820800014) (lf 14832853147) (lf 14832853147)) (node (lf 2007157) (lf 10335813658) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521691) (lf 954870334661230632) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311925) (lf 8486313008707584557086) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 6051225685288554807304) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852565098911132447113276) (lf 11006902308) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 1080980471888609364) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 8486511172588747358248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 84671925010446) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260687) (lf 120958896275516) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 34637904994347) (lf 9371810764144247308312) (lf 34637904994347) (lf 34637904994347)) (node (lf 1777753) (lf 9372062987713613070400) (lf 1777753) (lf 1777753)) (node (lf 9372026984762366017710) (lf 129752305074196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642899) (lf 878288798956634136) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 900822184887795740) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 806237802793877540) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549813) (lf 90170691190816) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121423) (lf 1035935128356700206) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592303) (lf 8412724190796216795166) (lf 4362592303) (lf 4362592303)) (node (lf 123709958062240) (lf 8707601867903835865096) (lf 123709958062240) (lf 123709958062240)) (node (lf 1148555360443678942) (lf 130853293113386) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12148056227) (lf 1035953271707844708) (lf 12148056227) (lf 12148056227)) (node (lf 118760746303624) (lf 7084387489496965791790) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789404901) (lf 738668412804562958) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277083) (lf 13288603718) (lf 3277083) (lf 3277083)))) (node (node (node (lf 148437157003279) (lf 3162463) (lf 148437157003279) (lf 148437157003279)) (node (lf 35737416622121) (lf 8486529178191163850776) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 9372081006510169096264) (lf 66526963769417) (lf 66526963769417)) (node (lf 62129722695761) (lf 8707863083279293595668) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954929301) (lf 107213658325020) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 1080973869248479260) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 13289021510) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926621024313) (lf 127554087092256) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 122606218043535) (lf 878307492936286266) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426148) (lf 8707709954294892953608) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889590881) (lf 999892584355315754) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 15503581351) (lf 756688302966538264) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 9372026949020989390894) (lf 13893165199) (lf 13893165199)) (node (lf 132506789159081) (lf 127552879132686) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457315) (lf 129757136912476) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 1071975465952673872) (lf 286727)) (node (lf 1044936279962468516) (lf 8486213926217247342616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311307530389) (lf 8486457139288823463994) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175177963) (lf 720657309608706068) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944596496403) (lf 3162479) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 864783491727163420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136904298930377) (lf 9298276032309361573990) (lf 136904298930377) (lf 136904298930377)) (node (lf 811091) (lf 103364428267546) (lf 811091) (lf 811091))) (node (node (lf 1270031589472165906) (lf 954870333990141982) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9224227824150620029098) (lf 8264898036627138740254) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 70925010329693) (lf 1062968266563715123) (lf 70925010329693) (lf 70925010329693)) (node (lf 17114816699) (lf 999889283538354212) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516225560) (lf 954873085252239432) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 8265042157312772997160) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 8707854069482969071624) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 127550328799280) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3178813) (lf 1071977666184069212) (lf 4764803079)) (node (lf 1400997) (lf 8486313005409049673752) (lf 1400997) (lf 1400997)) (node (lf 103367511432038939215052822) (lf 9371846814931498893376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735787) (lf 1044916484390125588) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087250813074) (lf 3539321) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564857) (lf 1080959575597105180) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 98416223453204) (lf 14698569883) (lf 14698569883)) (node (lf 8121131061) (lf 990876586591518746) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477269) (lf 1035935127954047016) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696767516) (lf 7822257243650597011486) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010280481) (lf 693629114774667272) (lf 70925010280481) (lf 70925010280481)) (node (lf 139104664527069) (lf 972867688056160292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11208532131) (lf 1008923977362178134) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 8486529186987256873000) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500754985) (lf 8117261024846317568014) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195157) (lf 130854501072956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205143286557491204) (lf 3293521) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 9371846792941266337816) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106603545) (lf 9150548940839411433544) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372022478413690945710) (lf 8560181044298291658772) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 878304192119652376) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 1026922976333217820) (lf 3825639465) (lf 3825639465)) (node (lf 138553499295962) (lf 1062947929356861476) (lf 138553499295962) (lf 138553499295962)) (node (lf 9298276040562678857908) (lf 10737811488) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550798358) (lf 1144021519413788718) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 9298167906335885885470) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 8117333079141820743688) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 972870983906623530) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682362613922) (lf 1144039662764933220) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1695939) (lf 8486340039101441851438) (lf 1695939) (lf 1695939)) (node (lf 136905372803303) (lf 8191120058735328051214) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 15570108496) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13892837519) (lf 3293535) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381430824) (lf 9298194924635115274264) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 103972048137830297584074776) (lf 9150593983432754987092) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 62129722499121) (lf 87971265249306) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715631349909) (lf 107215269134364) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416524441) (lf 1026938369496236060) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 14496981080) (lf 140202833862815) (lf 140202833862815)) (node (lf 113643491687329514818043960) (lf 972865486348484640) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8191210140627843104918) (lf 1008913531397734458) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862583841) (lf 8855247895680004816936) (lf 70922862583841) (lf 70922862583841)) (node (lf 134706081112293) (lf 120955406614536) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 1062952873400696880) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 26940786663461) (lf 864774695634042904) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998018190) (lf 8264979113515059462196) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855486620552901755048) (lf 8117459183229922230286) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260709) (lf 129757271130206) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 120954869743696) (lf 1597575)) (node (lf 1400875) (lf 6862945483724127797272) (lf 1400875) (lf 1400875)) (node (lf 134705007206549) (lf 8412724206189379584058) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980517101) (lf 8191093040436098662420) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 3309935) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 1026913080728420380) (lf 134702591025301) (lf 134702591025301)) (node (lf 8265118743802991411352) (lf 9372081032898448162936) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2007267) (lf 108861986488346) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820755) (lf 1116999920575774750) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 9297915704756752678942) (lf 1548349) (lf 1548349)) (node (lf 53332690018337) (lf 6936615357632695353352) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 123705863954585) (lf 1080973874818842696) (lf 123705863954585) (lf 123705863954585)) (node (lf 56630687899719) (lf 9150485872852442087464) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 6051198666989325418510) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211529) (lf 1044956066809086000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 1941675) (lf 7822257240352062128152) (lf 1941675) (lf 1941675)) (node (lf 122610110881943) (lf 9150593972437638709312) (lf 122610110881943) (lf 122610110881943)) (node (lf 140203907735759) (lf 8560136008302017871892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 963869282075574300) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 846761400327438362) (lf 68725987057749) (lf 68725987057749)) (node (lf 7852564533) (lf 84670985928730) (lf 7852564533) (lf 7852564533))) (node (node (lf 10478020867438799962132) (lf 1144021519011135528) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12685107381) (lf 9150422816960100646942) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212121) (lf 87970057289736) (lf 123710025212121) (lf 123710025212121)) (node (lf 1139548161054703836) (lf 103365502009386) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15235113123) (lf 1117010368419266646) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 9150620980841263448104) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227497) (lf 7969714093854136991758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375385) (lf 8560280145480326545468) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170948) (lf 3359063) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384971407) (lf 8265105198911463276568) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882121) (lf 8486529204579442917448) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129856946225) (lf 1044916484390387732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48930482233365) (lf 1008913529116033048) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543129) (lf 900825483422728220) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 93466474971178) (lf 69825498701911) (lf 69825498701911)) (node (lf 974935) (lf 8191201133424225517600) (lf 974935) (lf 974935))) (node (node (lf 122606352326811) (lf 954870335466537012) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 9150620975343705309214) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 74772159791112) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841345) (lf 1062942977796210730) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912532515) (lf 1144040762276560998) (lf 6912532515) (lf 6912532515)) (node (lf 1925315) (lf 8855301942174068244526) (lf 1925315) (lf 1925315)) (node (lf 128108608430249) (lf 1062927584633159694) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 120960775323736) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10805698697) (lf 3490145) (lf 10805698697) (lf 10805698697)) (node (lf 1369155863667154984) (lf 837756396002066460) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 119311441764505) (lf 9150621006130030886998) (lf 119311441764505) (lf 119311441764505)) (node (lf 70926083956785) (lf 7305649328194964455450) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 119309428007061) (lf 123158389325852) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 1035951066443415580) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 15570722920) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531563521933528) (lf 1071944679627030560) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 70922862567457) (lf 7896044225443127574568) (lf 70922862567457) (lf 70922862567457)) (node (lf 1062977070778040484) (lf 130851011411976) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926084087873) (lf 14764703792) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 57727649128485) (lf 1008889885857382424) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698586323) (lf 9297996781644673400884) (lf 14698586323) (lf 14698586323)) (node (lf 16040960235) (lf 999877188910710798) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 130857453863016) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 106663500726406) (lf 3424567) (lf 1062977062656868432) (lf 106663500726406)) (node (lf 163831125229611) (lf 8855193843688383250456) (lf 163831125229611) (lf 163831125229611)) (node (lf 1098999269653364884) (lf 9298167921729048674362) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826572574823) (lf 8117333085738890510356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 1134999473395925020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9150593986187708924056) (lf 16577003528) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2056419) (lf 122056126218266) (lf 2056419) (lf 2056419))) (node (node (lf 119859250946194) (lf 878300894658461736) (lf 119859250946194) (lf 119859250946194)) (node (lf 33539064504349) (lf 7379508364282998194206) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555800657) (lf 8190993954647226564616) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926889492541) (lf 122056797306916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100813465) (lf 963886881576763476) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093634) (lf 8855392010868080934952) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1908841) (lf 8191020979543525720078) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 1071984262045827120) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 13355835527) (lf 13355835527)) (node (lf 1941693) (lf 8486340027006813945880) (lf 1941693) (lf 1941693)) (node (lf 9076798002144061571270) (lf 9150666030031676768320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203773452495) (lf 118757188632596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1080962874132037660) (lf 1564823) (lf 1564823)) (node (lf 8389369941) (lf 135800021450778) (lf 8389369941) (lf 8389369941)) (node (lf 16712114389) (lf 990876589007536154) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 9371846796239801221150) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709958095064) (lf 90169080578056) (lf 123709958095064) (lf 123709958095064)) (node (lf 1139544861982818492) (lf 120957688315946) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10773132748219717271556) (lf 1080987068958376032) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 119310502125705) (lf 6862999539014284247086) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642313) (lf 738668409583337486) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 122059079008326) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652502150) (lf 3490135) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071961176664260774) (lf 8412724187497681911832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526963769429) (lf 9150620998433449492552) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084202577) (lf 8117540251321749930004) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 84626873552489231146975240) (lf 1116999920173121560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 1080969471201902620) (lf 8120639513) (lf 8120639513)) (node (lf 1576329145255452758) (lf 12013142064) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2023639) (lf 10738073632) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 1080971125033140276) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 6862972514117985091624) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777378) (lf 1062924286098276360) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023743073) (lf 8707836073776157229098) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 11342766215) (lf 1135043458626453624) (lf 11342766215) (lf 11342766215)) (node (lf 893009) (lf 8486529190285791756334) (lf 893009) (lf 893009)) (node (lf 136904835899593) (lf 9530114062) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244321) (lf 130856380121176) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 1008893184392282140) (lf 1482931) (lf 1482931)) (node (lf 136903762043081) (lf 9298240000213807661152) (lf 136903762043081) (lf 136903762043081)) (node (lf 16175186152) (lf 7305676349792728727578) (lf 16175186152) (lf 16175186152))) (node (node (lf 7969714099905612644488) (lf 136352529055772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665770) (lf 1080989262411497500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8265145767599913156766) (lf 15839158380) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2056315) (lf 972865489032904736) (lf 2056315) (lf 2056315))) (node (node (lf 53328528793625) (lf 963877535526600768) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241696) (lf 9150422822457658785832) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 999873890375827464) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 15972810800) (lf 3162371) (lf 3162371))) (node (node (lf 89464347826474012186542088) (lf 1116976278524887064) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8043744303020015894674) (lf 9298167918430513791028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943843) (lf 990869991937769486) (lf 16040943843) (lf 16040943843)) (node (lf 3309867) (lf 15972958318) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 999917870841004112) (lf 155653)) (node (lf 128104447385737) (lf 7895918115857467949080) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544308436063486623764) (lf 8486403096093294919738) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224444023324234498218) (lf 8117261028144852451348) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161240211) (lf 3457383) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 783718697226534940) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622493337) (lf 9150621013826612281444) (lf 123709622493337) (lf 123709622493337)) (node (lf 1007715) (lf 891797393312710682) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 878300893987373086) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 1135043453861691420) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 108863664291910) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 11006246948) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625612834976808796184) (lf 1116999922857476160) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115624304800) (lf 9150449844055423057960) (lf 106115624304800) (lf 106115624304800)) (node (lf 131407277777123) (lf 8707836055084459556872) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293443) (lf 118753162035248) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 999917873122754648) (lf 1006706695)) (node (lf 15772115115) (lf 7896017195049270280216) (lf 15772115115) (lf 15772115115)) (node (lf 47834326425623) (lf 9298194943326812946490) (lf 47834326425623) (lf 47834326425623)) (node (lf 1648386740367253550) (lf 81369229557780) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 319511) (lf 963865983540641820) (lf 319511) (lf 319511)) (node (lf 14967070931) (lf 135799216144398) (lf 14967070931) (lf 14967070931)) (node (lf 8389599349) (lf 891797393983979546) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 963877533915988008) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 9150395795362336374814) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 6936669400828223897608) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067180253) (lf 972867685371740196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2885984291) (lf 1117009268907638868) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8855446054063609479208) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 7305604285601620901902) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293455) (lf 122058407919676) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666164743) (lf 3211601) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941189349391) (lf 7896107267041817853976) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332287348821) (lf 9372081002112122585152) (lf 53332287348821) (lf 53332287348821)) (node (lf 8855513644349823500462) (lf 130851816718356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 878294296514854936) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 954865381221548060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218709) (lf 12013830180) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547861) (lf 738678305187987488) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165839) (lf 1080971124630487086) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 8486511167091189219358) (lf 4362592287) (lf 4362592287)) (node (lf 123709823844512) (lf 6936741458422261956616) (lf 123709823844512) (lf 123709823844512)) (node (lf 1148555360443678910) (lf 11409555498) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12148088997) (lf 1080989267981631588) (lf 12148088997) (lf 12148088997)) (node (lf 127556839325832) (lf 7822257252446690033710) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835916005) (lf 93468018163726) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293467) (lf 14496235600) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1215997190170861574) (lf 3211615) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 62125695688745) (lf 9150611964845915668504) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332287234073) (lf 8265105231896812109908) (lf 53332287234073) (lf 53332287234073)) (node (lf 62129722695729) (lf 8781650059574266019860) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84122774184073) (lf 107214061027356) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526441) (lf 1144024264971190300) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 16577511494) (lf 123710025162911) (lf 123710025162911)) (node (lf 113643749955258445950943320) (lf 129753110380576) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122608365592719) (lf 900827140340645946) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 7379508369780556333096) (lf 1581121) (lf 1581121)) (node (lf 13134604257418583777316) (lf 108860778528776) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70926889590849) (lf 1044928580629102634) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503515783) (lf 783709901133414424) (lf 15503515783) (lf 15503515783)) (node (lf 16040845519) (lf 7379535397975390371892) (lf 16040845519) (lf 16040845519)) (node (lf 136904835670185) (lf 129751902421006) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178789) (lf 130856648556636) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 118755846455376) (lf 286739)) (node (lf 1044928033423917192) (lf 9150296712871999160344) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510330785941) (lf 8265105217603160948794) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980484331) (lf 8707583860102396117012) (lf 16980484331) (lf 16980484331))) (node (node (lf 29138736029715) (lf 3211631) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568025198314593337364) (lf 900812289282998300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622395033) (lf 9298276037806919712880) (lf 123709622395033) (lf 123709622395033)) (node (lf 111830139851395718072385586) (lf 8117414153830718210074) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270046982769180699) (lf 1008913529518686238) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9224227824150620029082) (lf 8412471989217083588638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 1062968267302076504) (lf 53332690051105) (lf 53332690051105)) (node (lf 16846250171) (lf 1062939679261065252) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756967207516209176) (lf 1008916280780783688) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 8412616109902717845544) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 8560289124092278980616) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 129749620490288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3195197) (lf 1071978765695696990) (lf 1543626759)) (node (lf 15906201765) (lf 9150395792063801491480) (lf 15906201765) (lf 15906201765)) (node (lf 122610110882003) (lf 8265096213702441074752) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192090799) (lf 1062930883168043028) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116560313360530) (lf 3187075) (lf 116560313360530) (lf 116560313360530)) (node (lf 1515687) (lf 1135002771930857500) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 135799618797588) (lf 16846119067) (lf 16846119067)) (node (lf 8389566565) (lf 999883785980477466) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521685) (lf 1080971124227833896) (lf 51129505521685) (lf 51129505521685)) (node (lf 11658900736126696718364) (lf 8264979101420431556638) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010214945) (lf 8559982879317617229832) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527037) (lf 8707854084876131860516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476967587) (lf 1026938375871692886) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 8855464068462118993960) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273269289) (lf 8707556835206096961550) (lf 57731273269289) (lf 57731273269289)) (node (lf 3227925) (lf 12617515068) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 7896161310237346398232) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348809) (lf 9371909869724328706120) (lf 53332287348809) (lf 53332287348809)) (node (lf 1974385) (lf 8707754996888236507156) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 878307490654584856) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 1035930175722176540) (lf 3825639449) (lf 3825639449)) (node (lf 138553297944788) (lf 846775147645337642) (lf 138553297944788) (lf 138553297944788)) (node (lf 991351) (lf 87966299324448) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550765582) (lf 878304193998700596) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 9371954882630858309662) (lf 4228243487) (lf 4228243487)) (node (lf 15369789603) (lf 8560054936911655288840) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 990885382684540970) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368103) (lf 1080990367493259366) (lf 1368103) (lf 1368103)) (node (lf 1794255) (lf 9150422825756193669166) (lf 1794255) (lf 1794255)) (node (lf 132506789404873) (lf 9529851918) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490077) (lf 15838576720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 927837191354310790) (lf 3318163) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1369155862660497448) (lf 756691601501437980) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926084153425) (lf 720660608143589402) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 119307817394325) (lf 109964249595932) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622825) (lf 1035945568885194780) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 16577658968) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641238745) (lf 990879885126402080) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191210140627843104910) (lf 1035935129162006586) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222010417) (lf 9150395800859894513704) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307766132901) (lf 122054918258696) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926621089889) (lf 13288128560) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 26940786663433) (lf 900803493189877784) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513271053890756680) (lf 8412553066105004310580) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9150634525732254580904) (lf 8560181040999756775438) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309861) (lf 130856782774366) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1044957166320730192) (lf 1335443)) (node (lf 32438747488291) (lf 8264898033328603856920) (lf 32438747488291) (lf 32438747488291)) (node (lf 1098999269854716114) (lf 8486511182484352008250) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16980484325) (lf 738671711339446292) (lf 16980484325) (lf 16980484325))) (node (node (lf 29138736029701) (lf 3342703) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702859460757) (lf 1035920280117379100) (lf 134702859460757) (lf 134702859460757)) (node (lf 9150593986187843240088) (lf 806237800914829320) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2007251) (lf 10335420442) (lf 2007251) (lf 2007251))) (node (node (lf 102265185853586) (lf 1135014319085289502) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738222026805) (lf 7895990176750040891422) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 78074452492296) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889607277) (lf 11006509092) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 12953329823) (lf 1117002671837872200) (lf 12953329823) (lf 12953329823)) (node (lf 56630687883271) (lf 9298059825442386935848) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266394278) (lf 81373390077966) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227913) (lf 1062970465587003440) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (node (lf 1548453) (lf 7896044216647034552344) (lf 1548453) (lf 1548453)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203907735727) (lf 8707709960891962720276) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5838675991) (lf 3441021) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1008905279020367900) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 12013748250) (lf 53332555767837) (lf 53332555767837)) (node (lf 7852433461) (lf 8117540254620284813338) (lf 7852433461) (lf 7852433461))) (node (node (lf 85837127663781805736280084) (lf 878300895061114926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 9297996769550045495326) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 6272631650169745866760) (lf 123710025212065) (lf 123710025212065)) (node (lf 1139548161054703804) (lf 108863060230186) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8338730055520019054755) (lf 1135024766928781398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 9150666016837537234984) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 738668407435853838) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408153) (lf 13288210502) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11342651529) (lf 3408215) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 8412679151501408124952) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106505241) (lf 8855464086054305038408) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926084202601) (lf 1062930883168305172) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 31337759285257) (lf 1026927927625547800) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120705081) (lf 954868679756480540) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 135801095192618) (lf 53332690001951) (lf 53332690001951)) (node (lf 2040055) (lf 8560136014899087638560) (lf 2040055) (lf 2040055))) (node (node (lf 88521357582479) (lf 1008913530995081268) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 9298194927933650157598) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 990866690986606600) (lf 1876069) (lf 1876069)) (node (lf 70927023808625) (lf 1071950177185169450) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6912598055) (lf 1117024662070427760) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 8855337970971087274030) (lf 1925339) (lf 1925339)) (node (lf 136905372803301) (lf 103363622961166) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 122060286967896) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1319049) (lf 3514795) (lf 1319049) (lf 1319049)) (node (lf 434227) (lf 864777994168942620) (lf 434227) (lf 434227)) (node (lf 123709622509769) (lf 9150612004428334268512) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507192107241) (lf 738675006653104154) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 119307817394313) (lf 125357412614172) (lf 119307817394313) (lf 119307817394313)) (node (lf 33539064422427) (lf 1080987063388209180) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 15570231400) (lf 140202699579551) (lf 140202699579551)) (node (lf 1121531563521933496) (lf 87969520812064) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022470681) (lf 1144021520219095098) (lf 18144022470681) (lf 18144022470681)) (node (lf 35737953509409) (lf 8264979106917989695528) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099005867797004452) (lf 9127854088) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 116061638510497148659695680) (lf 14898937904) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 57727112224777) (lf 1026904284635299864) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 7822284277342989189172) (lf 14295916691) (lf 14295916691)) (node (lf 15906726115) (lf 8191327224318187470862) (lf 15906726115) (lf 15906726115)) (node (lf 3195179) (lf 15570305128) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1409359877) (lf 3473719) (lf 1071984262045827152) (lf 1409359877)) (node (lf 163831125205026) (lf 9150341748868272947224) (lf 163831125205026) (lf 163831125205026)) (node (lf 1098999269854716052) (lf 8486529196882861523002) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856897071) (lf 8191120062033862934548) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 810743593928343580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 98415418146824) (lf 14967087323) (lf 14967087323)) (node (lf 2056403) (lf 127553684439066) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952621714) (lf 878304193193394216) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 7896017198347805163550) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010313305) (lf 81372987424776) (lf 70925010313305) (lf 70925010313305)) (node (lf 70926889361469) (lf 127554355527716) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 7896134315035445444742) (lf 9298113868637915480104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 8707529813608332689422) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162383) (lf 108864268189756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 13355901063) (lf 13355901063)) (node (lf 129754989936804) (lf 9150422813661565763608) (lf 129754989936804) (lf 129754989936804)) (node (lf 9076798002144061571222) (lf 9298239982621621616704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203773452463) (lf 120956211920916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671562903) (lf 3277185) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1116991671687872540) (lf 2023615) (lf 2023615)) (node (lf 68725718556701) (lf 806237802525442080) (lf 68725718556701) (lf 68725718556701)) (node (lf 16712114357) (lf 8560289133987883630618) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 963877534318641198) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123837) (lf 8265096195010743402526) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714764448) (lf 738665111048454152) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2089087) (lf 122057199960106) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927599102173218) (lf 1117015865977405536) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128106595147913) (lf 7084360467899201519662) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 7969732108252646506510) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162395) (lf 127556637229126) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1171471) (lf 3539287) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 8486511163792654336024) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287332377) (lf 9371981927318366765128) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084202545) (lf 8707836061681529323540) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 84628054252200188107210772) (lf 1135014318682636312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953526453) (lf 1116998268757737500) (lf 12953526453) (lf 12953526453)) (node (lf 1576312652513853470) (lf 16576544816) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 2039929) (lf 118757993938976) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 1116999922052169780) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 8264925063722461151272) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280612) (lf 1071931485487235080) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023743041) (lf 972870986591043626) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 893021) (lf 9150620984139798331438) (lf 893021) (lf 893021)) (node (lf 136904835899561) (lf 118756785979406) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277089) (lf 14496563288) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134659219) (lf 3539301) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 1026907583170199580) (lf 1532083) (lf 1532083)) (node (lf 119311441666201) (lf 9372026976508780085344) (lf 119311441666201) (lf 119311441666201)) (node (lf 16175169768) (lf 765696604417376282) (lf 16175169768) (lf 16175169768))) (node (node (lf 7969822190145161576596) (lf 138551552344092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 1117018059967332380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161194654) (lf 15838666860) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8389615675) (lf 8191345248612301635616) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293663) (lf 1008913531800387648) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 9297996775047603634216) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616135) (lf 1044909887320621064) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195139) (lf 1048624) (lf 3195139) (lf 3195139))) (node (node (lf 89464347826477860678582280) (lf 1134990677302804504) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1744981) (lf 9150620987438333214772) (lf 1744981) (lf 1744981)) (node (lf 16846282987) (lf 6272586620770541846548) (lf 16846282987) (lf 16846282987)) (node (lf 3326251) (lf 972886377069412422) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 1044953867785797712) (lf 286725)) (node (lf 128105521160329) (lf 8264852997332330070040) (lf 128105521160329) (lf 128105521160329)) (node (lf 12544308438262711230484) (lf 9150485882748046737466) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1941613) (lf 8707556838504631844884) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3539303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 810740295393411100) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762026697) (lf 9150666049822886068324) (lf 136903762026697) (lf 136903762026697)) (node (lf 1007699) (lf 84667764441114) (lf 1007699) (lf 1007699))) (node (node (lf 32437673615379) (lf 878304192522305566) (lf 32437673615379) (lf 32437673615379)) (node (lf 138001260044443) (lf 6641584558137745408030) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332690051161) (lf 1112519963132674118) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114816747) (lf 90165322580004) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756950164884652056) (lf 1135014321366990912) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115624272032) (lf 9371810772940340330536) (lf 106115624272032) (lf 106115624272032)) (node (lf 128108608643271) (lf 972852294893371400) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 120952453726256) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 999920072146010204) (lf 1543577607)) (node (lf 129205167055019) (lf 8264952076524132401176) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151126) (lf 9298276008120105762874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13503584177088541540398) (lf 990873288056373268) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 98966248267922) (lf 3473785) (lf 98966248267922) (lf 98966248267922)) (node (lf 93696104730989123072213014) (lf 1008901980485435420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 12013699092) (lf 16846151899) (lf 16846151899)) (node (lf 8121131109) (lf 8560181047596826542106) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 1008913530189774888) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810909) (lf 9297969747952281223198) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010280529) (lf 84671522357256) (lf 70925010280529) (lf 70925010280529)) (node (lf 139105067180221) (lf 999889283538616356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6644080675) (lf 1135023667417153620) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852103) (lf 9150593959243499175976) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243881) (lf 693632413309550606) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326223) (lf 127555966140476) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926082057) (lf 3244369) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060971) (lf 8265042148516679974936) (lf 61026184060971) (lf 61026184060971)) (node (lf 48934106603593) (lf 9371900862525073948744) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372026984762365821102) (lf 9933160468) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708439) (lf 878297595049787416) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 963872580610506780) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 16577232932) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16443547829) (lf 93469226123296) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 8855446048566051340318) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 93467615510536) (lf 6913040483) (lf 6913040483)) (node (lf 1148555360443547838) (lf 8117459198623085019178) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15369314469) (lf 1117018065000661092) (lf 15369314469) (lf 15369314469)) (node (lf 1044953874296258696) (lf 8264979110216524578862) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108608659657) (lf 765690007347609614) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326235) (lf 14764703824) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10671480967) (lf 3244383) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446959) (lf 9298185917435860516888) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769369) (lf 9150548947436481200212) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926084186193) (lf 8781713109969049321492) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119307817394327) (lf 107214463729692) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953526425) (lf 1135023662652096540) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 1466448) (lf 140202833862863) (lf 140202833862863)) (node (lf 113643749955258445950943288) (lf 130852622024736) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7010483411371519295630) (lf 954870335869190202) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738356162593) (lf 8264952085320225423400) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132963) (lf 9127460872) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889525345) (lf 1071950178393374762) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8486285992611741450374) (lf 810731499300290584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972559) (lf 7822257255745224917044) (lf 14966972559) (lf 14966972559)) (node (lf 9150666052579048063176) (lf 130851414065166) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195173) (lf 14764998748) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1161947396767268868) (lf 3424565) (lf 999920069864292432) (lf 1161947396767268868)) (node (lf 1044936279962468488) (lf 9297870665461944008728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007239381) (lf 8486466146488078221370) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104396091621) (lf 90169885884436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801122323) (lf 3260783) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568007182266614972436) (lf 954855485616750620) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 136904298930329) (lf 9372063014101892137072) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023669) (lf 8560136011600552755226) (lf 2023669) (lf 2023669))) (node (node (lf 1270046982634954770) (lf 1035935127282958366) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9224218816401005428890) (lf 8486258965512056012830) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 135805658988654) (lf 53332690018385) (lf 53332690018385)) (node (lf 16846119099) (lf 1071946878650023972) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805829785) (lf 1026930679290298440) (lf 10805829785) (lf 10805829785)) (node (lf 1859779) (lf 8486403086197690269736) (lf 1859779) (lf 1859779)) (node (lf 127008828350631) (lf 8707908112678497615880) (lf 127008828350631) (lf 127008828350631)) (node (lf 3383707) (lf 130849266335792) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764852231) (lf 3277117) (lf 8781713156148537688168) (lf 4764852231)) (node (lf 1548459) (lf 9297969744653746339864) (lf 1548459) (lf 1548459)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203907735783) (lf 103364025614356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116560313385109) (lf 3219847) (lf 116560313385109) (lf 116560313385109)) (node (lf 1515671) (lf 837768490630152220) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 806232304564568090) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566549) (lf 1044919782925271066) (lf 8389566549) (lf 8389566549))) (node (node (lf 51131384602653) (lf 1116999921246863400) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953559227) (lf 8412553054010376405022) (lf 12953559227) (lf 12953559227)) (node (lf 106389051217826615441096736) (lf 8707556831907562078216) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 139104664395965) (lf 11408900138) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15235063971) (lf 1035945575126450262) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 9150611973642008690728) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 87970459942926) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 8560181066288524214332) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810447) (lf 8265096191712208519192) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526963769431) (lf 9150593976835685220424) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926084202605) (lf 972858889278717972) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18143619768329) (lf 900827138058944536) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639541) (lf 1116994970222805020) (lf 8120639541) (lf 8120639541)) (node (lf 138553499295956) (lf 12013879338) (lf 138553499295956) (lf 138553499295956)) (node (lf 1040503) (lf 1062937480237809696) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 878307492533633076) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 8486529181489698734110) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 765686712033951752) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 999892582073499690) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3154452519) (lf 1117019164512288870) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 8265006131814288850990) (lf 1925327) (lf 1925327)) (node (lf 132506789404841) (lf 891790796242944014) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359007) (lf 15972810832) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171593) (lf 3342687) (lf 1171593) (lf 1171593)) (node (lf 1369155863667154990) (lf 783713199668314140) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311441764553) (lf 8855446079352376918102) (lf 119311441764553) (lf 119311441764553)) (node (lf 70926084153393) (lf 7969714100451206758426) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 101715094446217) (lf 116561319460892) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 1135024762163740700) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 14899634270) (lf 122610245099679) (lf 122610245099679)) (node (lf 136905641107641) (lf 999887084515360800) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8191210140627843072142) (lf 1080971125435793466) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221944865) (lf 7084387486198430908456) (lf 35738221944865) (lf 35738221944865)) (node (lf 134705812644005) (lf 127552476479496) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089857) (lf 655408) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 31339370061861) (lf 954846689523630104) (lf 31339370061861) (lf 31339370061861)) (node (lf 5839167571) (lf 8486340042399976734772) (lf 5839167571) (lf 5839167571)) (node (lf 9150666052579047833768) (lf 972855590743834638) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375401) (lf 14899216478) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597587) (lf 3359031) (lf 1062971565098647632) (lf 1597587)) (node (lf 1342104577880973346) (lf 8412471985918548705304) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 990910679573217428) (lf 8855446063959214129210) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1135039063399416036) (lf 93468420816916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 1080956277062172700) (lf 134702322458773) (lf 134702322458773)) (node (lf 9150562459341049888920) (lf 9127223304) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2007219) (lf 118757591285786) (lf 2007219) (lf 2007219))) (node (node (lf 119857371898002) (lf 1144021518340046878) (lf 119857371898002) (lf 119857371898002)) (node (lf 35738222026781) (lf 8264925058224903012382) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332689952801) (lf 639585919246123016) (lf 53332689952801) (lf 53332689952801)) (node (lf 68727731888189) (lf 118758262374436) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 15100813471) (lf 1135017070347386952) (lf 15100813471) (lf 15100813471)) (node (lf 1468220762355195910) (lf 9371846801737359360040) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9076843046387410583718) (lf 666610815545278478) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260681) (lf 1071978764487606320) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 15906349221) (lf 8264979098121896673304) (lf 15906349221) (lf 15906349221)) (node (lf 122609976631495) (lf 9371954901322555981888) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773485287) (lf 108861583835156) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2080563207) (lf 3473789) (lf 2080563207) (lf 2080563207)) (node (lf 1466519) (lf 1026919677798285340) (lf 1466519) (lf 1466519)) (node (lf 8389402717) (lf 16577151002) (lf 8389402717) (lf 8389402717)) (node (lf 16980582645) (lf 8191327230915257237530) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478164998020239958042) (lf 878304193596047406) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091067) (lf 8265006123018195828766) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179297) (lf 738665108900970504) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054572732) (lf 11409162282) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351717) (lf 1026943873429831776) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 9298275998224501112872) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738601) (lf 6936714440123032567822) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473689) (lf 118760544075846) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526426882073) (lf 9150611991234194735176) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856913489) (lf 1071938082557263892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945329673) (lf 1035935126880305176) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825541145) (lf 1008911876090232860) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 1466416) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089207) (lf 8707709967489032486944) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 1026927929504596020) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 9298275992726942973982) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 999873890375565320) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808609) (lf 93467078950954) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 11342766243) (lf 1135039060579942512) (lf 11342766243) (lf 11342766243)) (node (lf 128657491869890) (lf 9371846805035894243374) (lf 128657491869890) (lf 128657491869890)) (node (lf 132506789388489) (lf 8707709957593427836942) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178785) (lf 127557845188696) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10738581640) (lf 3375461) (lf 10738581640) (lf 10738581640)) (node (lf 483379) (lf 954849988058529820) (lf 483379) (lf 483379)) (node (lf 136904298930391) (lf 9150621011627589025888) (lf 136904298930391) (lf 136904298930391)) (node (lf 132507124990184) (lf 8707601877799440515098) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119309428072601) (lf 126456924258332) (lf 119309428072601) (lf 119309428072601)) (node (lf 34638576050203) (lf 1135030259721961500) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699514015) (lf 16577790056) (lf 140202699514015) (lf 140202699514015)) (node (lf 1121531563521802424) (lf 8117540257918819696672) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53328528793629) (lf 900827140743299136) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862469153) (lf 8412553059507934543912) (lf 70922862469153) (lf 70922862469153)) (node (lf 1099008066820260004) (lf 972852292208951304) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 116061638510497148122693696) (lf 15570108464) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 31339370061833) (lf 1035911484024258584) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698602707) (lf 9371846808334429126708) (lf 14698602707) (lf 14698602707)) (node (lf 16846266603) (lf 8707836058382994440206) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 130857722298476) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 2483101701) (lf 3506487) (lf 1071986461069115472) (lf 2483101701)) (node (lf 1342104577880973346) (lf 6862972505321892069400) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1761367) (lf 9150611983537613340730) (lf 1761367) (lf 1761367)) (node (lf 69826572574767) (lf 8707628896098669903892) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840616371656237074) (lf 3375481) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857884217955877012) (lf 837765192095219740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 135798813491208) (lf 14832853203) (lf 14832853203)) (node (lf 1859795) (lf 129752707727386) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 878307491728326696) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860061) (lf 8264952079822667284510) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800609) (lf 8707529810309797806088) (lf 53332555800609) (lf 53332555800609)) (node (lf 68726792364093) (lf 129753378816036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15101075617) (lf 1026937276360065108) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 8265105207707556298792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 6272586617472006963214) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 12617121852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 9297996766251510611992) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 9372026958916594040896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 131407143362735) (lf 122055723565076) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14429659287) (lf 3309953) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 1135006070465789980) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 12013797408) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549861) (lf 8781650062872800903194) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 1008913530592428078) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980091061) (lf 8265105202209998159902) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714764448) (lf 8117306057544056471560) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 70927023726687) (lf 127554758180906) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10773348921001831055364) (lf 1135030264486920288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906121) (lf 8486313017503677579310) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129453998121) (lf 8191093037137563779086) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195163) (lf 129755660517446) (lf 3195163) (lf 3195163)))) (node (node (node (lf 148436083138566) (lf 3227993) (lf 148436083138566) (lf 148436083138566)) (node (lf 1071961176664260750) (lf 8855446045267516456984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426865737) (lf 9150666034429723279432) (lf 66526426865737) (lf 66526426865737)) (node (lf 62129856716849) (lf 8191345242015231868948) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84628054252196339615170568) (lf 1144021517937393688) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416622761) (lf 1135012667535654940) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145255452702) (lf 12617932860) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70926621122665) (lf 120957017227296) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 122606218076303) (lf 1135014320561684532) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 9150368779262130241576) (lf 12819226783) (lf 12819226783)) (node (lf 13134568226422340206628) (lf 103363220307976) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70927023611969) (lf 8707854088174666743850) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 14966972615) (lf 9298194936729743179822) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803273) (lf 120955809267726) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293473) (lf 122060555403356) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 1035914782559158300) (lf 1466531) (lf 1466531)) (node (lf 136903762043033) (lf 9298276029010826690656) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007733) (lf 8117333089037425393690) (lf 1007733) (lf 1007733))) (node (node (lf 7969822190145161576584) (lf 139651063988252) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124557991190806554) (lf 1135032458745249820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9371954918371161129118) (lf 16577822828) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114833147) (lf 999887086797176864) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342732825) (lf 1026927930309902400) (lf 35736342732825) (lf 35736342732825)) (node (lf 869299194305118368) (lf 7379562412976084877352) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214782563847118798886) (lf 1062924286098538504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3219847) (lf 990900775847247920) (lf 3219847) (lf 3219847))) (node (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 51133264076821) (lf 9298276004821570879540) (lf 51133264076821) (lf 51133264076821)) (node (lf 16040943787) (lf 693635709696950292) (lf 16040943787) (lf 16040943787)) (node (lf 3178801) (lf 1062958370958999622) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 1062968266563715152) (lf 155655)) (node (lf 828755251310133384) (lf 8412426949922274918424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510599237843) (lf 8412670162993851039802) (lf 121510599237843) (lf 121510599237843)) (node (lf 1639378441600868452) (lf 87970862596116) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 837761893560287260) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762026649) (lf 9298276031209849946212) (lf 136903762026649) (lf 136903762026649)) (node (lf 1007667) (lf 990876586591256602) (lf 1007667) (lf 1007667))) (node (node (lf 10404224882845128286226) (lf 878307491057238046) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7010609527555859234970) (lf 6862945487022662680606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332690051153) (lf 122057803939920) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816731) (lf 990882084149395492) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516225564) (lf 1144021520621748288) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115490054304) (lf 7896107275837910876200) (lf 106115490054304) (lf 106115490054304)) (node (lf 131407277777095) (lf 8560280116893024223240) (lf 131407277777095) (lf 131407277777095)) (node (lf 3416479) (lf 122052099571760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1044956068419797084) (lf 2617319431)) (node (lf 1053944579064422562) (lf 8412526029114077249560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511405016791359471638) (lf 8855337980866691924032) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192090855) (lf 999880487445331988) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 116558434312338) (lf 3506553) (lf 116558434312338) (lf 116558434312338)) (node (lf 1515699) (lf 1035923578652311580) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 16577101844) (lf 14967070875) (lf 14967070875)) (node (lf 8121131093) (lf 972862187813601306) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569883) (lf 1026927928699289640) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658630518499585720348) (lf 7379535385880762466334) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332287299617) (lf 7305604282303086018568) (lf 53332287299617) (lf 53332287299617)) (node (lf 139105067049149) (lf 90168544067620) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87650737709102135901454371) (lf 1144030866671910996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 57729796874311) (lf 9298167911833444024360) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 7969687072256372719630) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 129754989428796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098481635332) (lf 3260753) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637904994319) (lf 9150485864056349065240) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526426882133) (lf 8265105225299742343240) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372026984762097385646) (lf 891794095449096212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7895918115861830975622) (lf 878300893584719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 1008908577555300380) (lf 4362543157) (lf 4362543157)) (node (lf 123160135155924) (lf 135800692539428) (lf 123160135155924) (lf 123160135155924)) (node (lf 16443416757) (lf 765699902952259616) (lf 16443416757) (lf 16443416757))) (node (node (lf 86440483642843358226989070) (lf 1135014320159031342) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 9150593953745941037086) (lf 4228341791) (lf 4228341791)) (node (lf 6913024035) (lf 765686708812726280) (lf 6913024035) (lf 6913024035)) (node (lf 1148553160883421374) (lf 8560181056392919564330) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15369412773) (lf 1135032463510175844) (lf 15369412773) (lf 15369412773)) (node (lf 127557845983368) (lf 8412553062806469427246) (lf 127557845983368) (lf 127557845983368)) (node (lf 128108608659625) (lf 7969759129850410778638) (lf 128108608659625) (lf 128108608659625)) (node (lf 3375389) (lf 14898937936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11745353871) (lf 3277151) (lf 11745353871) (lf 11745353871)) (node (lf 62126769446953) (lf 9150620972045170425880) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426767385) (lf 8855446078252865290324) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926084186161) (lf 1071938083765469204) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 119307280507017) (lf 107214866432028) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711688377) (lf 1008923970718318620) (lf 16711688377) (lf 16711688377)) (node (lf 123710025097375) (lf 2023504) (lf 123710025097375) (lf 123710025097375)) (node (lf 113643749955258445950812216) (lf 10738466848) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191075032088930599054) (lf 963877535123947578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862583857) (lf 8486313014205142695976) (lf 70922862583857) (lf 70922862583857)) (node (lf 128108474425509) (lf 118756383326216) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889525313) (lf 12616958000) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1384489) (lf 837753097467166744) (lf 1384489) (lf 1384489)) (node (lf 16040714383) (lf 7896044232040197341236) (lf 16040714383) (lf 16040714383)) (node (lf 9150666052579048063144) (lf 9530507278) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227941) (lf 127558247841886) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1071977664975962192) (lf 1204359)) (node (lf 1044936279962452104) (lf 6641584554839210524696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121510599237781) (lf 9150548933142830039098) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177957) (lf 738671708118220820) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 1008898681950502940) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903761928345) (lf 9372081028500401651824) (lf 136903761928345) (lf 136903761928345)) (node (lf 2056437) (lf 8781496940485470027802) (lf 2056437) (lf 2056437))) (node (node (lf 1270046982769172498) (lf 1080971123556745246) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 9224227823600260169882) (lf 9150341752166807830558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010329689) (lf 6051171642093026263048) (lf 70925010329689) (lf 70925010329689)) (node (lf 9372081034554964132026) (lf 103365099356196) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677910169) (lf 1035937878545055816) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 8855337967672552390696) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 5682263785514463297550) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178761) (lf 1062968266563715120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 10134560903) (lf 10134560903)) (node (lf 15906349227) (lf 7379535382582227583000) (lf 15906349227) (lf 15906349227)) (node (lf 122610110881991) (lf 8855446067257749012544) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192058031) (lf 8117414150532183326740) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 864790088797028380) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 846775146571595802) (lf 1810525) (lf 1810525)) (node (lf 8389566517) (lf 1071941381092147226) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 1135014319756378152) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 8486340030305348829214) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537184) (lf 6051252706886319079432) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104127525053) (lf 93463857463338) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15235080355) (lf 1080981571400237142) (lf 15235080355) (lf 15235080355)) (node (lf 57730333810761) (lf 9298185926231953539112) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227529) (lf 720654011073822734) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293461) (lf 8707836083671761879100) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205152083657170950) (lf 3490133) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458746027) (lf 9150539907251877609496) (lf 131404458746027) (lf 131404458746027)) (node (lf 53332287348761) (lf 9371954905720602493000) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856946257) (lf 999880487445594132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 18143619751945) (lf 954870333587488792) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543145) (lf 1135009369000722460) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 98417699848234) (lf 1826911) (lf 1826911)) (node (lf 974951) (lf 103364830920736) (lf 974951) (lf 974951))) (node (node (lf 105014166282395) (lf 900827139937992756) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 9150611968144450551838) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 9127198728) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 1044928579018293290) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6912548903) (lf 1135033563021803622) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 8412580084404233699374) (lf 1794243) (lf 1794243)) (node (lf 136904835915945) (lf 78070694674446) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 1048656) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1319055) (lf 3440993) (lf 1319055) (lf 1319055)) (node (lf 11216124835161333678120) (lf 810734797835190300) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136903762043093) (lf 9150593984532266614870) (lf 136903762043093) (lf 136903762043093)) (node (lf 62129454063665) (lf 90170288537626) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119307280490633) (lf 117660831105052) (lf 119307280490633) (lf 119307280490633)) (node (lf 9150449853405299277976) (lf 1026943867054456860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 16577708126) (lf 140202699612319) (lf 140202699612319)) (node (lf 136904835801273) (lf 1044923081460154400) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140077751713934) (lf 1116999922454822970) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567473) (lf 7379535391378320605224) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611234) (lf 129751499767816) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 14496235568) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 26940786647049) (lf 963853888912588824) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 9150422829054728552500) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052578913616040) (lf 990869989521752078) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457321) (lf 129757942218856) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597603) (lf 3408183) (lf 122054381387856) (lf 1597603)) (node (lf 163830319898658) (lf 8486258962213521129496) (lf 163830319898658) (lf 163830319898658)) (node (lf 1098997070630109332) (lf 9150593969139103825978) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1957999) (lf 765693305882492948) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1116985074618007580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9150593986187843141784) (lf 12013600776) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056439) (lf 120956614574106) (lf 2056439) (lf 2056439))) (node (node (lf 119859250970779) (lf 878297596123529256) (lf 119859250970779) (lf 119859250970779)) (node (lf 68723839311931) (lf 6862999530218191224862) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 7969633025762309292040) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492573) (lf 120957285662756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953329817) (lf 1144024269602144328) (lf 12953329817) (lf 12953329817)) (node (lf 1468229558448218118) (lf 8265096200508301541416) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 9076870067985174806694) (lf 8117234003248553295886) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293449) (lf 1062977062656868400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 11208351879) (lf 11208351879)) (node (lf 1941669) (lf 8412553050711841521688) (lf 1941669) (lf 1941669)) (node (lf 122609976533143) (lf 8855464081656258527296) (lf 122609976533143) (lf 122609976533143)) (node (lf 131407411994799) (lf 9932767252) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 1035926877187244060) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 98416626106394) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114405) (lf 8707836064980064206874) (lf 16712114405) (lf 16712114405))) (node (node (lf 10478164998020239958036) (lf 878307492130979886) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12953559221) (lf 8855301933377975222302) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961569) (lf 6936714436824497684488) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548160517701820) (lf 118758665027626) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 55528894308389) (lf 1035951072684589152) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906183) (lf 9372080988917983051816) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731139051561) (lf 90169483231246) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490073) (lf 120959567364166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13490266249) (lf 3473751) (lf 13490266249) (lf 13490266249)) (node (lf 855780147877691534) (lf 9298122867041077215256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287332425) (lf 9371972920119112007752) (lf 53332287332425) (lf 53332287332425)) (node (lf 62129856913457) (lf 81372451045396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48930482233353) (lf 1080971123154092056) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120639529) (lf 1026926274868150300) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 2023472) (lf 69825364418591) (lf 69825364418591)) (node (lf 2023655) (lf 108862389141536) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326799) (lf 1035935128759353396) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 6641611585233067819048) (lf 12819325103) (lf 12819325103)) (node (lf 64328477483045) (lf 1044909887320358920) (lf 64328477483045) (lf 64328477483045)) (node (lf 70927023808577) (lf 8560262121186212380714) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11745435815) (lf 1144046259834699888) (lf 11745435815) (lf 11745435815)) (node (lf 761937) (lf 8486511175887282241582) (lf 761937) (lf 761937)) (node (lf 132506789388457) (lf 108861181181966) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211553) (lf 129756868477016) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 417827) (lf 963857187447488540) (lf 417827) (lf 417827)) (node (lf 123709622509721) (lf 9150666047623862812768) (lf 123709622509721) (lf 123709622509721)) (node (lf 16175186156) (lf 93468823470106) (lf 16175186156) (lf 16175186156))) (node (node (lf 119309428007049) (lf 131954482479132) (lf 119309428007049) (lf 119309428007049)) (node (lf 67623924883483) (lf 1035953265466703900) (lf 67623924883483) (lf 67623924883483)) (node (lf 9371954918371161194702) (lf 15838576691) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1121531562716496056) (lf 8191327234213792120864) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 35736342749209) (lf 954870336271843392) (lf 35736342749209) (lf 35736342749209)) (node (lf 96716463925156082222497824) (lf 8486340035802906968104) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1099008067021611172) (lf 990866690986868744) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 116061638501487749844697152) (lf 15838576688) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 57727649128457) (lf 1080947480969052184) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 8855446060660679245876) (lf 14430134419) (lf 14430134419)) (node (lf 15906726059) (lf 8707854072781503954958) (lf 15906726059) (lf 15906726059)) (node (lf 3260715) (lf 15838740588) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 2483200005) (lf 3522871) (lf 8191345279398627213400) (lf 2483200005)) (node (lf 12550791339) (lf 6862999526919656341528) (lf 12550791339) (lf 12550791339)) (node (lf 52232775721031) (lf 9298185936127558189114) (lf 52232775721031) (lf 52232775721031)) (node (lf 69826438291503) (lf 765693309103718420) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466983) (lf 864786790262095900) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 12013649934) (lf 16846135515) (lf 16846135515)) (node (lf 9224480056518695862450) (lf 130852219371546) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477275) (lf 900827139132686376) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977629) (lf 8412526032412612132894) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 666607520231620616) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658288700) (lf 130852890460196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1008911880453079192) (lf 1035944475614822484) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486466154191170060422) (lf 8855401018067335692328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498697) (lf 6936669404126758780942) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244303) (lf 118759872987196) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 7822284261949826400280) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 9298276011418640646208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372026984762366017742) (lf 127553281785876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 107212584484888) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 864793387331960860) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 16577200160) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549845) (lf 1044919784536080410) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022421519) (lf 1026927929101942830) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135012671898730676) (lf 9298122870339612098590) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123709958095008) (lf 8191093033839028895752) (lf 123709958095008) (lf 123709958095008)) (node (lf 140204578824415) (lf 129753781469226) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773348927599102173188) (lf 1144037463741677664) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127557845983430) (lf 8855247898978539700270) (lf 127557845983430) (lf 127557845983430)) (node (lf 66527500509225) (lf 8781388847497343172622) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244315) (lf 130855172161606) (lf 3244315) (lf 3244315)))) (node (node (node (lf 148437156880390) (lf 3195229) (lf 148437156880390) (lf 148437156880390)) (node (lf 1071961176664227982) (lf 9150593950447406153752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526426865689) (lf 9372026963314640552008) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926084186217) (lf 8560280123490093989908) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 84628054252200188107210760) (lf 107212987154460) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 1144019866924613660) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 16577429564) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926621024345) (lf 122056528871456) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 122608365592731) (lf 1144021519816441908) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 6862999535715749363752) (lf 17114325167) (lf 17114325167)) (node (lf 13134604255219359170596) (lf 8560136001704948105224) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 70926889590897) (lf 990885385100558378) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 11745419399) (lf 711652306021744664) (lf 11745419399) (lf 11745419399)) (node (lf 16040714439) (lf 9298239972726016966702) (lf 16040714439) (lf 16040714439)) (node (lf 136905372803241) (lf 122055320911886) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326241) (lf 127558113624156) (lf 3326241) (lf 3326241)))) (node (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 1116979577059786780) (lf 1466515) (lf 1466515)) (node (lf 123709622493385) (lf 9372063005305799114848) (lf 123709622493385) (lf 123709622493385)) (node (lf 958563) (lf 8707628899397204787226) (lf 958563) (lf 958563))) (node (node (lf 7969822190145161560200) (lf 878294296917508126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916399583387) (lf 1117019159478976540) (lf 103916399583387) (lf 103916399583387)) (node (lf 9371954918370892693662) (lf 15973376110) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599019) (lf 93469494558756) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528777241) (lf 1035935129564659776) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624304824) (lf 8265006128515753967656) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214755541699262988326) (lf 1071931485487497224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227907) (lf 999907975236206640) (lf 3227907) (lf 3227907))) (node (node (lf 128104447402121) (lf 6641539518842936737816) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308438262711230546) (lf 8265042167208377647162) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 15772442795) (lf 84672327663636) (lf 15772442795) (lf 15772442795)) (node (lf 3211569) (lf 8560289158177139441734) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p30750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a40fc2a5106a207a3dec8ad0f791f6e8a187da9cd73aa4093812d1cd53aa6775811f1d5117fe171837c836317fc0d85161838a082a8afc38b07a9457606b83ab0091456e7d087171f550c2e13d830aa2b325ec4c3875513052ede3838306976b2ed45d38755176d451626484c70e061afc8a2515781ae012221ec6d907de11b421e51558db210f28a9c69f226e0e341ea515183ee09c28a7c36d04d91806300869e9103228c44048079062201a8a6c531081e131a8a5c1f720d9226644c868aa29301f405547d390e61f4a8a3d041105145162058309227e1a7a700c11f025238028a1c88f0f29450600883d48f531e44028c8ad0f51013e0288001009d1e4e3c9889b10011eae44d87aa90df228443748559146215289fc38d0bfe0f5289ec6010bfe1a7a89dc1830f771eec45587d4a20f126c88347df90621f7a89cc3d5226f17ec2fc869ea12b0db40c3484da12a213289ac01507a944ce06480a6836306c4113513191be064c474512f8e060c22896c3d522570e3434f51298bfa0f52415c8ad1055449e172837ca24b0b8c1bf482d911e20b2891c88f0fb51fc63f888ab0ff9217e456885ea24317f4113801707a9447e24d84fca23b14cc24d84fd098e132439f911b8d7e1cca88cc07d0e71445e2fe8226a22b01f4889c4a702294446138910f8a0a2122806c6d90daa140277dc6d90daa13da3e0c88f0f81201613f827d003117de33a81f7171d054e0a990348a3317dc28c85271df517de80f85211ded14164358804840b0814282850d0a324092282c2052022141480b42058a1e149428d900c81db0814076805882ab17dc1ea415382a60554161510d839e40ba27fc2e901f913ee27f83cb09f5442e1e683d309f14236318862907a91d16060843a86631b541ad908c860f1b543a24297866a1c0c39941c184f60cc414c8297060e070403e80188f371e6c455878ea2130ab4154816ea20f14cc26450bb85ce42ea882c89b0f251bde36982e70bba1bda881c6d30ded221e4568886a0a31b4c828510185da414287fc497092243f635c90fb8bbe43d217dc27502060bea87cc27505f543de15682a902c943d636982eb0de543ce0a28108a1e30ae41c2441b8bc6106a877c83b11361e7a7afc05d000e04226fccdf904863d7a406c8a3101943b604a828a904322e441050eb86ba095a874c5cd03b7076c2ca50e78986202e35f84188f0f1e1c405828aa1cb159434f50e38152438604a8e3ea1bf02dc1f68426a1bb429c14550db811e436684b828aa1af39a40a28edea1ab19c4333865b203942263699088902709d41a381030d960b640588812a1a7101c34f50d18d7a183439850a98d960b3485450cf8da60bac35a85df0de543362ef909aa19709e416e86c103860a5a864c35f0c8542ae35e90aaa18f0b8c85dc35506fd40de19d838290a31b2c353903b0dd242ec428481382920a9481b87d08f171e2c409428b84e60a2a862c6d50dfa1d02861c89f218322c442650bf824a39a285ec27906720b6c3608298902b0a943748815217722e444e50ad85ae1b2c85647ef912a1fba85cc27b0e120c3a85bc0970966040c70148a19146228285ac0df21671e24453429d84f20a72858c5d50cf542be319825aa15b07ec37487ef112a2292855c60d0e6542a63748289214f423c44f50a586c205920b5c40f0155059e0b382b902d5428e3608734a14308d433d509f86aa0e1284ec33705b60dfa42bc8571107225444150918da61adc84882ab0de5426e36986bb05c21bca84cc0951c19425e84980daa12b22c43d948978f62036a3c6c78d112e1a2a849d08f0f6542462a48594a11f22c4405508d8e121d12845c78d102a0a9243ec8b910f9411e15290470f61422635a86f28f6b0b540fd80df0fde22543da47b7877a03cc02c47898f121eda843c27b0daa1c2434f508584f20a5a14dc2790535420e7bb87171ee142060778058a0ff1bec17cc27505f141f61c88d62991b22e4428425d8dfa1d0a12dc25b056e09723d6c88f0f592d861f784168e73128408a47378e721a3c39b457795122d8418c8b6c8ae309ec381830c870f09ec18340ff8ae21a442bb40f981fe0ab407c4383870e0aa41c14b83970a2dfc3aa8b82991730e46458751191941ee217839aa0f30adc1bf44298da210a2839c2e70ded40de4518818873b0e241ce4a4f8da6106e17586f6882b1054349841a841f0ba405e80fc81730ba413f80b9206d082e10582ab041d110e8398a4f14aa110c52f50778146105a83ac2ed0ded41ce8388a51088e2932838c44d08b2292a837c6b70de141b61d69054a0d722ac3f847f384861df63be87f3042d41a609d9067805a01723fcc01d03e6012a3c2c7850ff141962f883d48fd721ac3f5506389461a7a830d03d042d417e45687f2a0bb00b482dc24900bd416602f903da07a1fca82bc4a707a94156014804aa0a7091410b50518d6a1bd2827c2e5070941364588898906f22ac41b504b8fca22b43c85049854a2024823c8b910294116016805ea0730d8437e9038a08722ac3cd504191561eea81fc7bd207b22b43ce47e791361f9a438c87310e140ee1f68424a0731b542748744a06f1b5c0ed82c286170d6c384830aa06b0f9c035463b8daa18ec0f0859688f711ec05e843aa0671b3c3688c70a06300ec1d0502f8a8a15f2371c6cb0dc5) (ReplayFast.packedGroup 6 0x494e37e8306a4a3126c1f183d4a49f15f43448424a49b0f34925d10b09ee0d843a152498fde203a8f8d1f121d1491e1ac8830a463126c91852458942131a921c3d3098d46c600d91b0a4830bc407ac4a10231039607a80e5058545f68be878ea47f0544874523d8da6179a91dc1a30ef548e63d2884aa2ef01e48bb52378f32212a91ac1a3037948ce40e8844a4630f9427c522f87b23e72916c26b00c248ae82187fca453050c03052278486410c835905b0012085a89cc389227116262c482c2a44b0f741ce5223a07a40ea910c00f00b1487e253816ca43b17f482b51dda3ba0f5290dc5f10c89476e26586ff0e661af436091db015548660ae9114a42f0f2c03490e8a4131b1490452158fea1f9c0de5213847a0862908c3090e160f52907d04b037941361d5904ca41b207c454514d89364532905c7a5238148260e39084a40f136c20e839aa2730f7c89c520584920182901c243042d4806019838907722262830c1a3048641848c251ff859a1b928fec79d0f7a04228fdc49b085e47ec1ea854d074147ee21791f50b260e828fcc4c9098e1afc37f869ea3ef0edc45c4635893610bc29883a10c6a13da8fac389076e226201bc079006d47ce384835b0e8547c61ac8118a3df09348f6d059221947ae014801b075a44048bf91b0a3d304ec03091838c4222443d1400da30600328f3d1c900c145de016813b0ef645da07bc5310989039e07b80e7058544b624d8531098e132420684070e46467c89651e585be0a62129c25304aa0b0a8f1c40b233d05860b08163058547861fb9154a2d701f408c504da09a00a420f916aa3bf0f941ea51dd82321c2c18451db8936004c03f81c9052a467c8ed84ca87f301fc21a83f8a3b71bfc39951d980ee042201bc13d021100d601a80370585475e1f684250802214e8608852a3ab0d6c3848308a3a704ec08491d18f7606128e7d13720ad473632285c10c9146fe1fe91bea3970934886903d00c146a61c491a8a393448c3d051c7807a0b0a8e2c13b00b9470e03c809aa383050c02e51bf81a2026a8dec07d2377103c07780a6a37310ac1fc51b7849a01828dac7290822132a8d9c5f120ad41b60f9906ca363033c02451af83ae096245cc3df117146b6121805ea357068c0dc808b0efd46a62f89168a34f16241cf51a58d760b8437a51a3828a01828d0c0a50d8e029a8cfc5f50be61a7a8cec0a5014e466e3639084a3330e5c11e85790c85465e20f8394a21b068c8865193a32606e28cad1430d3e17d41ea50a98be20f7c33990a8a3270a04056519189521a7a8c7c61522bf1ca4391914322be1a7a8c6c5690aca450c26484c70e46434a8c5c14500b9462632586148e930d6c3848748a1cb15a487251878a92164a8c2c2432089205e4418816a3071f04084483d89b60a3c41e51818d7e1cd28bfc8370f1d02fe05f80c3003145f6821805ca2f71f043d0805ca2f301e408451778f3a01728bac14f02320c24418869b0d1e13242658537082d45ce0d18216a2e3161c1cc505787c6415a8b7c033003145b62178398a2d71e3c41b8394a2cf090c82c903aa23b0f8c88e51458f12037a897c02320b5159e0d68566a21b093410b41a983520062880c57b072d43a603e8114a1bf0f7c854c5870c8541ee011805ca0ef0f7c1cd45678ace160c2a8507187c200e4035503b84860862817c14521e622f6003805c917714cc24d83e309f922e62c3839c9163002403148af80660e248b348ad84f64512409c173102522ae35490a890a3111c42848a38da2437a44dc6cf221922661ee907a912b1b1c83b488f88ca41c2439c6cf205d15fe367857e8b031b3c2c0457d8d9e15f217ec27505f910963688424906b1b4481d46e78d961b9a372c6cb0dc91ba636586e8884f1b44213428984e60a22146c273051920c613d912e8f7320d43dc47e191461f823fdc8310ff51f1641887c48f4b20c43d2477b915a1dea3f2c8ad0fc921664398858909f21cc42747cb90e61f2a0d3c895034d21e644a8878911322c444c4877916222ba435c8b110ed208e45888228f9322c43e447cd91721f32430c86b117920be435882e90bb223c45d477f91361dfa41dc89b10b9207644d883a8ef322ac3bc481b9156222240cc8ab10c10a9640e82a4902f206c15247e190320a923c0c8170549069e3f081a6801b1e04006477b8ef600323c1c78300191dfe3bf800c8ef31de400650918da6440220dc6d30835076e36b81daa0eb1b5c874474587ee1d1212ec6d504b9170e2e19090a0e71b4c83a506f8da641ba819c6d320e50e861c483a087330e241cc5031871240c23a0c6d50e810c3e13d830e861b09ec18647498daa1d223a1c6d50e850c2613d830887f30e2c1fc46f38da61bca378c6d30de11d1e36a8746810b09fc04246f58da61bd214cc2790531165636b85948b2f1b5c2cb45918dae16422c9c6d70b250e7e1c4839e87370e241cd4551871a15420d9c27d036511ee36c847a88731b6421c443f8db210fa21dc6d90875219e3659032851f223c43342218026088408c40e9858603a414780a4a2d30f7c1ea5143893e450a8b3c1ab003145961e584c6912321ac44840318e7a188a017c02f00620b0a8b1c01b01aa01223ccc8310f31457606b851d03154136014915c8d170a94345904d102d450e24e869e9dd744dc31f4ea98f0a)) (q (ReplayFast.packedGroup 6 0x49445db83d49b0700b482188372332017a6bec36d04e1358693a802d241620fa68ec3ab0052107c41e83949a1704840844d099032410c28591c1028600849034c51906e410c016927300ba107493f439780520e5a616c3750a52062a615c46b08752fce29383b101ae2b4e95983ea82ab126c0aa4a21859631424f4c0b71069101625886ad08090e0616686e6821b00f48d340e18076471a065c0e101964a7c36087290d7e1cb47bb8fa706de3e9c388838113d23c7411484c71e7e128474e807905e60ca48a3810c93d30e047d38287065620a42638aaf093612841c1806f18dd0e061c08fa689af22a437443818246491474e420f89360f7427b40e1841e032c94f86c10e521afc39686b50d26131c24d8fcb1fd2144c72080ad01c2065c0758fa71eee10ec7eb836f186230ac2238c2c841f032c94f86c10e521afc3968381098e126c25084d7041d1a561f6840089af3e9c7718fe91d3a4ad41b88517027a2b5453c8353224d1306924828c870302b4263820f9c1638cc1b8849b094239847028517023e04f456a8a7906a605a4156838081974a7c36087290d7e1cb410780cb098202b472044c18706034c26b84c106de3b3226bced506ea3da2069d2a10d2a024406944c182520dc495040cb80e61afc360820f015a1304281929f0e521cb435a87110d4228840ce85370a66135c430806f019521867eb8d6f07623f2a065c0cb1ac23e747d78dd51ed2008c33891630eeb48dc1f540cb819635f47c5900706de035434a40cb8196360c6ac836f0ce21a541f5884910c21ddc22f8ad301a7023c5f940cb8196034c34a80d51f1e0d3633883ea81a70dbc7c780d507d61db44fc831f1455032e422910501960dbc7c78dd10046458a065c845220a2104821884910c2006c34a80d3019603546848d0b1bea3e3c011867100961ddc3ba81f70dd2227483d81eb069a422a34ac69513d1135e7198d1d1ca6396c73083b100de366c715802306de19c41f588491082218482188370eea44bc83d805f09ae399412183951c3a392c818c5fd147f0e248b44a21815a28847208ee3147e3e9c1b8838313d128fe0678d6e944302b434648158b6a07ac40a46959442025c51f468d9f4e3b8c142c1291c81083e94f86c10e521afc35e872d0d6a1c4435084af03324a9c8188fa71ade0dc4107868d08823f2c1c192ab0d2a2b445578adb15ae0a1c14283b324ba4aa42b1469595a22abc56d8ad307660b3492e90c308091a367d38fd701f24ab495a912715b62b4c22e8ad0841f4a7c35a872d0d7a1ca436084c10d421c4435f92a7033240c47d383710d2a1a3424580f9255a15041e083c7224e0e241ee820f256a2abc5448ad7036e0f548ed8f1ca56b047c8a48e9c8d17073c2a2868aa56748dc02752b180720f841cd517187be45c2957c0bd22a94ab615c82a901f940c60cc8ee289ff00a48cb420f8ba213fc1079030a54f066477192a71f4e4aae08f81291d3a452472052a780aa014c0cc80c90a063e9c1b8818b0fae20ac953838315114a9e953838315ad4a9e953832b05920e0c5688adb15a616fc22e85630dd24aa6435889ea54f06dc1955135a26a0462952c01303914a8e2f0820aa54327a4557809515a54a7e3948ff6a53b051483d529b89861afc3985299891a424294bc4e906c21d1a221c4410876110a8bec02322fa012a94ac14505e62c9a0b5c27904fe05aa949c3b107563eca948cfb5251f0ea47e1528d84e60c64455528b89a6475a942c0b710a1290e0518a42a5070f6467c502fa5064a146b24c6f9bc63fa474e8c4da082410c81748478f82211a624c1f1050e06fa623c7e70f7d295602b820a911f223c72080791d39291e2c583a0948b198c3378fca94871b1c14d444b8896290c52a8a45089a291a52ac455089e3132521c44b188e290c2328c488897112c6378a5108c22952637c46708c631ba225c44b08a2114c52f52898aaa2e2a943c66f1529018e0168062a50b0eb47d95283874e0ecc6b14afd95fa2ad418d8ac88b773f1c0a28dd88b7316e42dd4d4183ee07c46a051ff8d5247fa940c78b116d40fe1e983cb190b1b5c36a863e98d30074632c0230095223e4478e9c98c70f3c15a803f1009317672083d91c6d315674e8c5387b23a4a447ce411f4e3fa44478de297672a04537831b14e1223e09191a30b7b40fc8794443888616f4447844f089231a2447cc6508b631ba2dec45f111e115463145b98b722ecc2de85af17592ece2dc8bb30b6e32122dcc5b90b7e16cc5d5402f805e01622ddd2810b76314c2da8c5c8b7716c42dd8c54a5032e3c5c885ad171549fe09c84f8a4fb00e444c527b805a0e5a458c24304da1ffc3fe905f208622c410b51e9849247a293cc303060a1d0a923c119248e045293bc73d09b949d620f9273805a0e528bad175022949c60148394a4df003c25083d502321ce4264835904460cd4418526d851a424c06e526b8c5e07842c9468181660b2c06d87b10f66323484784250d020a2a934c4a7022d499e1f7847122a91c06058817901bd1bfe37f870107a949962ce8872a4c7091410c5261877600cc45c525f8dfa1cc292ec6a90dd1496e35682d1064243b292cc35f0c66097292bc62d0e8d49561a1837898b302c422f8c51812a036a5c6cc5117222e342ce8b8a98a331642da85a918a1316662c85a118a9) (ReplayFast.packedGroup 6 0x1cc7718c6f0942032c09c81430e723fa400a808101060f8c82b908d0cf617e48fc850124c214c48aa40cb9f961e1c0128d6f18de12840398ee32332378c0bd8f770c9633e467e87f31f4e0db48d3823d18a23c7411d85fd0442089c181830522d204fc1f19251227e0e2c34f80cb0992132c28184110d1a061a09fcee31fd2145409f5169a332378c0bd80251ade3ddc32587dd0faa14148218d7d00ba07c40168fef24c23ef209fcee3030e0624346813f019201f48ce82ad02d91fce8cc8de31eee08cc8b4822d1e3a1e7479f81a30fe531be0128d6f00e63b8c8cc8de31eee192c74e813b18de3e9c1168f3f048645b48d34c6fa38e00946b78fcb0f0e01cc77191991bc63a7409d817b1eee192c1b6811f234e090c79f85fd11be49447f48c6f0a2a1f5484a51c7804a35bc3c380731dc646646f18e9d027605ec7bb864b02ce0f8c24d916d234e08f462882431e7e44a48908389002a0bc41ac8fbd02ca00b411682ad017601747d3837d119646743468e410f3a1ef441583270116041a8d3c061245609b28b6c3751fed45a60308243045a3cfa0bdcfcb1fea19d48b680251ade0eec0bd80731dc505ee7bb80251ade01b46f182490066192c0bd90431036018431081430af248947f4417b804a35bc7bb806d1bc6092432587fd22d200cc119822d1e3a3cfc886878520be222c0bd516d9fea00946b78f770c963ef48cc8de3005a092402f879d0f46417c28280731dc645b478e914f1f4e08b48d3516d804a35bc0398ee3005a3ddc124805f0f4614148b651a7a21a3cfa8ccc02522f301b46b751518346414a89cc72d0d3d2d862378b6099ef128467b4cfb83de09c267bc2ff022d01260d1821a804b0104012804900e931461218adb84523cfa568d12f04922052024c0251bc6008c7bb864b1f962b4402491ad1e7e08a478e81ef003a31443ba804a80932b440248fe91f96192c821884107d6144c7fb4ad5862a0c4c04f4ad19f96010467c8cfd10c20ea47de8ad107ae3f8429b84c9098e1afc20391390ced2b465688e9d0942394a024cfcb15a23a740208151094e0454007801500920e8c43083a911323ef2024cad11d3a054493480251bc63ddc32580491f4e0bfc79f8243234e08cc78e404995a23a742538151022a00540128de300463ddc1888049225e46b47fa921d1e7d01265688e9d094e05448748e41003649a40128de300463ddc325879f20864414420804b00920fac0f780c90a060f5c78e819f1fc208a41a78831220d0906091813b06da033c1204ad18f0e0094020807515a200946f180231eee2b54897805d15af3fd409c8145223a3fa256acad11f4e3ddc0128de30c961e8c2828ad71e3a08a479f824315aa09b256bc7a30a0a3ddc32581ef04e22b561b78ff695a300946f180231eee192c1198f1d03de08b479f88ad848646b440ad22b04d509060c191c920f507d6121826a804b00940adc06f1dc5009645685031eee192c67d8cf702e21e1c012822904663cfc7d38fcb06da2b541f58849109614143ef91991afa454411e8241048a3fbc7fa83e707062b442e585d50bba07d40ad868c83eb07d40c58ad715b6033406b86a51029056e1f38fa702e2047c09f8e9d094205740ad807d02324774198903187a21922568cfa702e22b444ba811f0d1a04fc74e84a11f1f056c03e91dc95ab3f2c1d183a920623ef2456c7871f1e01a40378ee31f96009467e82331f4e2b548bc811f1d3a12840ad807d115a04628bcd1791dc52b567718f7704663e9c1b6868d1fee0e0c2958ad49f1f00947c78fe100de3b8c7e58233027e45e61b99178827f3e9c771811f027e1a328bccee31eee3e9c1b6838315a90d961c4927c86530dbc194402580de3b8c3c38f1d003a3ddc0f7864b1f9600947de80290752012c3c8878f220a1ef441b884524e20fac20e85030a4e14547eb8fe9229a48c41b28e40804b0094818c677117219ea3c3cf8f1fc1009678e83a3004a3f2c62887871bc531467bb8503003a07bc011917d00960f5c3c78fe1208620dc89791ad1fea3cfc2fe8c511fd2134c0a292731d3a3ef4250903098a3126c1f1925118a20e247de478780de3b8c1b9c52b1fed0d9609c815d1d3a009e08e9178804b3c741d1801d1eee07bc3258cfb19ee3f2c1f58845220a012c0118de300de3b8c00e81ef07d6210c42488450fca141488282711afa012c027837306ca00240128027019e06e40de87810d621e1a8d3c1ef0ef946667bb916d8c9608cc8b4d14f1f4d1df60d1826b0efa1ffa312c0390c49451e1ee916c9dab3b5402f5135885e083a861c2f3043541b603c80510f7a20ac04c810702ee0c9a09fd1191d3900ae015813f00b93ebe1aa83e50e8d3e3e1eb8fca9f1712348394f6980fa43a425487392342104c0534ed58f4622443114ecd803a41b2732c6210ff71fec4494e6180660e7272dc86d0f4a0172026c04d0f520262194c71b065105ee3d1884900c201cc7718f77028619747f4862104da15e40bd83eb07464892729c3d71fc1392e09d91e7030d0536040814d022938ce0969094917300e445c462587c2212442088911032137426c8139083a01ac1d0823d0af21892715c19500d53876166828c9c1709d41a3881e8aff073c2a2857e9c0b0cec39b4df587ce00e42c5839c9bab19bc1f54dd189560c0489a4d9b8be2))) (q (q (ReplayFast.packedGroup 6 0x4ea61ed8fc4a74f0f6c7e853a587b638ea9d1c3db1ad1497692e8d648f8b1f1401b4e5387b2394a9d0c3d900494e7e1ec8fc88f8b4c1c3e2886c9ccb39948b94af9a2e615ec7324ab995f22a540db8ab88133007c094828701314e263f287d690cb144420f813d260e047c43188650f7a20749c481089d533aa4083539d8f7a218c26e539b8176467295ec7230e52182c95e53998bea1d0a89cc72f26c9138e271843a8e4f1c9c89c50258a4240929cbced11f394e561e591652236132207dc2e501f54e4e205807f014d4e462cd927aa71f487c08c4d0b89364d9a45ec13b117a342a9c6c81b00614e2e15e82ab01f54e260039196a70f1ad439a4ed19f5614ac2898ed0a70b1f940dc50c38346430a968c49b25a14e0e08a8119029e0c2441885f50c294e061e984ca87370eec1cd537f8286419a9bec2ed091a03ea9a0c57926814dee8d286f50d6e07229bcc3550c894dde81e8218a6eb414437a86b909954dce388832aa6e30bcc10d800b020d4dbe13d827d044d4db6019839ea6d7117c37453698daa19029a6c0eb081e4d340e840e98942053425090e900fa03a217fc15105fe49a29b3c42f07ba13e2869c40d21a54d9625084c88c03089c0d88600a32700248c9531f8a224c7a77bc2f31ded4bae25392ea83a314dc20784cc834f07440d3536381d614dc266819f067202b29b0c07b087d4d7e075840f014d406e328866320354d7628b837503114b6e33392daa6b714ac1f553598dde125a04dc0d5024a026a9abc2f324c5055e1f2815700d54ca61f09328906b02cc41a41ab8356089a9aac27f04f202929a9c1d704114d461a8837ea69f1b4c249534da38e02b299cc36f1de5060e09e81828f77047c99c87bb1f314d2e328932ca693414c3f8932ca26701dc899513b827a44ec01b53478252026a0c1c11f03054d16282932ca61703449855343a246200a8dcc3550e8d102620491b8a68308f4320533f8e160c3299ec58f07414cee08f933985e64b928dcc07f2371023604681b8a6634cc41e341ad835a154231ac3890c694cde1b6932ca66b0914981533385e6047c55f5331885e0e82997c58707414cb6122826c8c6b18d4928488391062292995c4e30a814ca61db839ca64f222443f889aa64b21f4991c89d0dd14c861ba852b0311038e071807b014d080633892da83fb08040fe82c2a4db1abc9365081877a420298fc41f260d4c761de80e6a05b02ac02992a49f3304f498c46618cc2193c7cc45898cba19bc81645198a2a1462076c3bb01da16241ce531b8a4e0faa98cc11f21294c5e0b1825520e14ba61f092e8a577091431147f3a29212843f992baa60b4c143035315881e08cc95d5313801e019439c5311881e4aea040c0bb01021ce2987c3750a2e061a986c5310936131a985c129031548560d1921522e54c2608f82f324c63aa49725307827a136a982c271110e1ffa981c36d05e609b477b87fca603208c3c052ff80fa029a97ec4a1022d4b8625392e0a5f747e41ea52f9848a188297bc35306f94bd61ba8270a5e74bc4263872d22854bc626484cd081a450a0d4c4a103514bbe250916aa5db0f2c265847f09914bae0ae9035001e046a974c6d70db200e41d043ef88de0fbc2094efd8a0e147c77e52e78dae0e82615c3ef18554b9609e810aa5c709fc13d8118a04b14542959024a323140c2634f8f895646420d4cf8f223103a60a781a901d14b8603e811aa5271a3c34c8572a47b1b5c91e47798ef21e3a948c72f220d4a3e05d80fa9893007c624526d859649b28e9c12123a531661658c58a2cf00b48b3463587ba18d2853c2cd214d499e9499290a4bb0eac9474c638566318a0d3c277034d22ae13988aa8aff16842bf4e1d8d523872523c3df148d476e166925ca373128c8dc489b8b42226a19cc33923b5290e16f8a42817b02f493345678bf2159a3a2c6d90e894b7e3bc878f00954b762508a3ea5b70dd413652d98e5e4b3296bc13902354b563bf879ea4ef142493b52d3a342104a44cc38911314326864863ea5a314cc26352cf819e02621cbc3a9072d03de24d80f6a59b128426552cb82a2444a073c0e700b1020e0778082a59303440c252c78a4e3752962c3dd07a94b0e3f387f4a2e310bc1db9170a3ef00e48fb52c18046470295fc03923e94af61ea912b871644aa95dc07d094243a48a48119014e132c360835910620b7c1149084806f047401b51c3823a470a95cc6b90de1360e6c1878ea47f129c91f52b7819e2782825d04b03714ad60f78023003a4aae954804a8197050c28580caa5531e3c8f3d043235944061d391008c8f0cd410f83571061190632383cd0c81429e8f390a723fd4a9e03e811283530e2401e81a8a5431ac414540a38d8e028c8f24299881e0a620b7c0c502dd4a7e0ce8382a4ff03ac0cf527d8166036a93ac04503f548961ab82568f071fac3c1520b8d5e0a2a903c5df149d479e3548288a3b70b6c8e3c6c121094666173905087031aa41c0516d86be1d1a8b4c3570c8944fe0908e4a9def41ac10c4eb58dce396e38f8877113d37ce0a18eb48f6b01143da4db1a08e037a637c2e10531314617086bb21091fce19e84ca8d1b1a346d8813d1be51a360a2813b1ded05ee1c4838b255d04fe82e802d21de4402065ce5b09b5020e91091ba804b46646f1878702f600946b78cf919fa) (ReplayFast.packedGroup 6 0x3eaaa06cd2905e6351aa05d3291f914f0e9e1915b1f4d4f0e38d87191fc14efe6b68fbb07523f225d6c353022516c656085a71595044e08981648b5b154c2d685b0971b2e345d6859f0b6e16cc5d84bada77e169c2d58baca77f2ea42df8c82a71f2bfc2d08a9682274e3c08945ad8b6a16b449545b1925a274c2d889c4a6db12ec25b899a8c9f07647bc864f1ed9076633486511f9907560ec81d48137006c1fe809a8f07068c3c19234a6cf047409d8c4d277d4d662fd83d482b305647ce527d883a15e49b6415987b23e9a072c42f11324d9c0ac80e4a0df103c96846f1a192494a086c6f120de1ad430a40e5821a03840729358a14b050c902506588aa49f20eac1d5003139b60c587d710be12f26f9c319011e4a826d3c7050e81083e1f39064807714c424d842f11324d9c107803b21491a363468e6d1be6369a0dfc01d008d06ee0df800503753c1e6c38f07278634f26c3d40b1f2207bc6c3540b83e207cc6a94063a7be018a3e1d33b0f861e1486154099e7a0bcc74d454b9e1e39bc1798efe8367152c0d9469d8d3a1a6425654079cd20bcc7624f638d1e3d8a6cec143027a367275dc14302763aeaa02cee30aaa3b027b1c6990ae93afe7d58ebf05e63d8a2a7c1dd0a9e06caa01c1b71e35500615b82a9040d4ffe8d68bc10f3a1f9482f81b906260852908c14522f9057e25390e922d6057c119822924214ff611c8c510159126684d8498a46748cc1f553fb881a03da1f9c25520690fc61f983f102314fe616e91c6853346941708298a4d7172493553e984f20b7416153d3868e41fa9a3c1c318a1323e06793468a0f133c1028506991730ec6458c8f18794b7e01483a925bd415600e81ef20a94d8e9b193c583de4f0e0fb8f1aa6c7357c0f88d36a3a304f48e852b383ee4aca61dc73b187549563ab93e885a30b4492a5329a7864f1280dc669203549be20793628b1319a42c446618cd2198228cc1710a313bf62908efca3e30044937502385ce4f4a359c07d23e1151e359902287f3128c1fc41a78a8e069a8f0c03926510fbe35c83ee818303048f051fb87ba47ea836c12920d9013600d804ca3f30f4c8fc53f78e0a0f528c1d12f0492460a27fc3ab09fd45ce1219172907b0514286883ca7eb19ac1f551d1806e145408e80cf23a103b601980eca5c3057c18192e0a7e700740f7804aa79315949e44c6983de31a2907c01d241e3192959c66f0766035c959931a995f195c65753f18b0e46a49f7c63f21922eda97ac3751f55198e33692f48cbf197c7f78ff70cda3dda32fc6631eea197c7bd46638cce198c7f953ed9d023dcc0a28dcaa7d718cc1af87429923323c6458c3f991e324261dcc3f1916323c61d4c3f8ea61d6c3a68c3e99231d9c6484c8f8eda1d5c6474c3b8ea61d2c61d4c8f8ec6323a9f4c74b0eaa30ca9f3c2e326a1205640a805e9783090c5e091aca5931444964517f875600a427f917f22c5153631b81e10a994f961b691a6a7c70e946b053e187c619ec32152c587124b129efd03d04394f76282826ca7b7054439c53d986ea22c241ec41f107a49ca9ebc0b108ce382c26b53d5851604cc3e58810a7a7174c3794e1d811e3872993c48d234949560bb9254a4930a2492481f8a0470b2c04a828ca0171b3c2a293268a130ff47d045078a124084283900a8a1314242899000a03f081481190030a3e407a9e8c5f30aa14f3e32e905b25c748e41f544e589ca137c1ea43f787ee030404252b78d721bd2955c2b119c94a0e1a7870ea2830f641be510f80720f841ce4cf981d6327e20780ac86fb33e466a837d056201cc0378c97046e327c6618023048633b695b91ac999307bc6644ccb87ce450481a4cc980464aaa65dc5f124a132be82982450fe31fc41354cada21e0faa5e0d22b04d12eee01191ac957f1cbc24d84ca8aef2564189896c85630ac4941837d84623332158ccbd06fa0ac411b8cc286fb33542bb82b100da33241198cf919ba327c334836d048633b48d342b199aa15dc941821104fa0acc1588ce100da327c12b8243208a1e8c2828239197a0ac4153827906fa33741b68269177606dc55f480588fe104a2bbcc9719aa4f3c03a806519860a9c1598207056207bc941823904620df45e08805195e32b41b6857697830ac4153837d1976332c1b68bc0900b33549e78cc303de0a9c159820705620df466e827b04f20bcc2bb8a87063e2d7a032c27b04fe044c9718065079e20129e7c23725054ade81e917299930f646644cc182564ada649c3a923612f3e915914e9783330415982a7040e324c0f7857784f609e42bb4abf84f609e45e08bcf1776184c18c8abe81fb03f4052521f85620ad413d827f0226487c9714ced84f609fc09c813b028632cc9e78ceca2df325c1d48ce084fb09f413f838922dd4f3e253811a957f2b7418d8abea79b128497153cb814e0b7c05553c98ad246529e3c3b122ad4f166b383af1ad94f0e1d983b11fa94f061ce847b07414efe3ea8184a77b0bcc79a4c2b818a10ea2c9c4c91856132a2a6c54d0b254eee1ec8ee2a7730e946b353b78796132a9dac3d71db94ece1eb8d68a7630f5c71d53af8ef6068c798404983460122925c15d00d510ae1e685310856492a9cec13d273a00da9d6c3e502a91dfe295865907d5136614784d8809301e4179877f0fea01229d5c00b0439)) (q (ReplayFast.packedGroup 6 0x289e3b083251f55289650d8a269153073c1a386290c2e49a41f184cf06aa0dfc16281712176427436a91410422089c0d89121002644742759063014a19ec70285990ee622a450d8a23144a28ac4f28a2d089a040c18e902e94370d1c13a86cf0162207c152888510b61f4c2be81490d12040c5588ab3141f113c21248a9868e09d43678a0f0162207c15287e1110a22a43e988250afa0524341810305f20c6c57a8b0315da11348ed4a0f868e09d43678a0f016e207c15287e1110a1f4c412857d02921a0c08182f9063627ea507ca5114a627bc36190b714951dce0e786cf1136221470580b1016e288c44d887f10d615142d081b70d62157a0acc34704ea1b3c507877302b22a5c5ae8a1b03a602c48248df282b30d1c13a86cf0b3a05644f08a83151e02c423281d328ed056618c81031d1a19cc0ac4a0f950a283c5b58b1116ad1dce3258a991f563d9c1388803169a217454b8ba514361dcc08184b728e12d365858a8f14262d6c588c1d310252a6618c831b153242ac5484b0b8c963eac7b3876104e21ffc44386071f4e18443078bae94d72d345358b0f160a2c244fe83191f562ef43b0859d162242ac5854b4d94c22d345ec8b4714162d3c53f808f21560c645aa84b719072f6c9054bd98d5216a45ec8a791682281418c860f2156023c7d58fa716920a2c38b8bdb90221f2c09b4bd997b229ec8558bb395022ecca074bd986323eac3b08bbd140e42ac5064bbd8d5211940478ba9a1ba476a5a6cb23163a2c7c53790ab161b50445924a618b42226c43f887d211e227453089ff16462c7435284650dd1298635881b705120c6453c8a7f13be11948ed4a178e8618b41839269099e4fac4868a1716a228245868b43164229f45a685b508ca06dc9464a1794c22e845498b671762285c5d48465011e37cc058909694c328a45de8c8314c22f64a3a8af6977b0d1c13a8bbd17b62bfc53381cd0632040c6f980b1196241225dec1b70b6a2ef452d89f506323eac45585251f392ef6365834704ea02c45de8af1154e11940e69477a41a476a5dec319102622ac0e6846517ad28a65de8bfb156e28a4a3ac1cd102524364868bed147230845658b77182602c423286a9011e514c06d87610f66308c84786fd21560a340db8c1aa2271c24198830b0e86444c2538015211924364868b2f0e120cc48ea830b243a1d0aa39c4e1217d51c604786af064a4f5297bc5d5077d43de87b92f6a69317c4339863ea2a7102c20891528ac70dbc9a4455d8aba19fc2b152fb9eea090c79e52f3848609247a052f1a792083a63cd1b5270131de63b8c790ec630ba640d2f125e6101c393477d84861df263fd14325f5039629b849b01c930d663f8c810ec630d2a37c2ad055205b2a36c09705154f2624e83cb279151ae1a78351222d51a616d82e3039150de92385708e5708dc1188c5123aa50dc4c147258e4a1cac89545ffa80217faa33c1ef003a516288dc6ff223530ae2768c2aa8cb025413980b305b21b2c0e682a5103e422c3c488a9101203748ed81f30a8d47d61a390f902921f4c41351f186a605b201dc531007647d41ee91f0813701e404d5463847a1cec322545783de515aa30c3f509d612b2a2fc6fb05f542be03390aea3fb4a740a2807923f9478e3de810aa36b0f4c8da91e2807b00f42c7839ca8bb15eca2dc2451cc91fc63f89150a8b3008c632879b20b5515e3288ad0a7eb147c9fa545584e60d0c824944aa8a7119404780db21660e0222cc4b7064a116404b943c9d6b0b6423286a31d69316616986a702ee316484990eca8a30b9c379544f86aa2eda9ccccbb27321392a26cb11064a29aaa25c6af06420a22a24c4852571511e24092b8890f1ae417684870de91a1635c846f0de913de25284f6880319f43428400a86b0bb4a1a4c6f8d7631baa22c6bb05c20a6aa21c6a508ce1ba2a20c6b909021bd210fc21f061d50fe22d80b102f2288206ec0b3089203725b0c6b916c1130635881b7098207e2a1ec6ad051620443c5884f116e1004342871ea8771814a1cc37d19c9474e2618412a20301e48e94d0384fa340a648d0432539310e61d8c9118852ed6016910097072e0c5da87510ec61da463f54378e96261aa1ac48d0de950ce308874b130950c61b7826ca28345046724cd9a2823362a17c249102950b60168814a85707c440a52dba08a48ac96d542980462052a13c5a7138950961ec8ce4a84713cc1b080c5060e1a6c21f5421869602c484545238a3e148c76c541f89d62eda7bec6430e853d1660b8103168d37a67be8de911623d12a0cc38b099210629dfcaab154212c48104ae5a8321a8c57250c186a20e1285fc355060d418e3839062a05f02dc26981490fa21f3c42a8823084a1a1417d4ba7974e42fc7034ba7824204ac6ff4b9ba05e4efa5cbc8a5113e21e4860855f0d120ffa546cb9b172e12dc2588a8c97372e6c5d384b315312e5e5cb8a8ea83b0f3c00c42fb868e0bea371c4590dc621be437852ea83723cc00c538fa8364e3c57d541ba8362a442ce8a92a83716a42da8af6a0630f2481854198d4e1ab458154179f3a35741d48f9aa82b0f647e25413a82a504c76e811f1d2d50567d08e8902423b3aa09c12d024e39a25cbcb9709762e9aa08c31d281d408622c87612041407e1268a9c8a0f141c80f533d807a0f7c99e540f8ec2) (ReplayFast.packedGroup 6 0x10e1aa909d0c960d8c1c1837f2176431c0b8819d032e064c15582c52226056438386fd022e118c36780b504be1f4c0218be9158e2dcc51a8c1904e6023c0e785a901620c94507920b1ece119c40494211f3a32b413640438d9e192c2ad8aad159e279c54382730d521d8423280b1039e16a47bd86e51f56283c44e88a50126022c14394210fde07e454e826d008618cc12c87ff0422069c3bd455b8ab6289c50f47d391522c1a2adc465016214945af8bf10b521a8c3b086e91f56229c3c480db02463a82292c465011e514c50787610b522dea12fcbef1476305c5668c25011e12dc1928c82816b118c0ac86fd0e0a1c1c347869b06aa42748638383032e064c889837f058a0ab40ce90bb016a097c8dc863107aa28fc2648015137610fc05285072832124a12fc7070dfa1be40b884cf0e7e1b3c08b86770cf2181430785990992097c54b8a7f15f62aec4fc81cf036e15143588a6710f6156a12fc52504be2d1c7a28a5f0dc702c48fa4525863a0c645fe425f9f563e74531851f02062d3c5918a0b16aa1ac46f992810e4102d62318355218e42741bf82ab02b21a643838705142e1bf437c868f0d360e0c0cb8193058a0ab40ce90bb06c614948dc84cf2226045c0b884c90dc613c41f286770cf2097c30785990bd60e8c3e989f114d63eac7b380b5140a1d8450640b59f3a040c8fa8e8f1b3e298c05a93ce94d70c7418c8a2c94c73eac7ce851f1d1527c64f089f313de27ec4f889e5036e113418d88aa8fa709d436787d314c611945d98347016229a4845889d0dd2476c3528ab494d3073c0e98a8294cf02c47054a638d9e2a945738a791566074ca108455113a476a3e9c7d31026298c58e8b3d0632023c22a868094c72c3418c8bbc94a72c14a268bbc8fa70a8c0e781d316b62d5c232808f141d1b8e26786cf02e213e41ea8389002a45540528441283219dc33c860f0b321f4c3718a63039e24bc4708a5312311b8e46988db117e233c352876126da1b8a531c90d122644c45298902921b02c44098e0b15ca135a3e9c90b124a23c446881cf1025149637e87050e0e1a3c34d86330c621cfc1ea8a3f0992005421f80a52832124c22185250a0e254c48588d1127a26a44cd834728c914964978925151a4084490446386aa431c84e837f0556056434c87070e0a285c37e8383032e064c88982c5033a05c485d8463121a149431883d5139a24a44e085b514c514961aa909d2176431c1c18171033a065c0c9837f058a444c15581590d321c1c3828a17121a1bf48dc84cf0cf2166453183d509e20f9412f8a290fa629a47d58f9d18ea2bfc5338c710a4a023c3404a29964228a45b34a698fa63eac5358a5b0ec229a2535c7d314ca1d845de8b0094cb2d0c5d08bd728ea2bc2531c8f5139a26dc4e788d512ae294e18e8bbc942f18b492b92c50b2d118e1aa909d218e0e0c0cb819322260dfc16282ab033a05c485d8463121a18b42e0918688c7183c0ac86fd0e0e0d541c181932226067485d8677022e18b484684c911ea27344e7831d14c505661aa909d218e0e0c0cb819322260dfc162819d02e242ec1b1830727d61d0c26792690c5a05644868a170aa6183c855910708c6294c63a8bfb15fe299c5a88c89096e1f4c3578103011e4f52529ca5314c60c7418d8ab694c73eac7d387170ec23a2c5a1810315e1294e5808b5317ba51d453447d386320c6c580446397422d9c5d88a99161505661aa909d218e0e0c0cb819322264fac3a1830706fe0b140ce817121761b3c0ac87d30c1e42ac858846316de2c1c5088b7916be2d642d38a4b83a6292a231c6cf039e22a45298c0517de28ec60b8bcb008a118c13980b1069636c2529c1cf0d9e16a45298be3143e2fc4233804501621a8c85a86e894a7292c51a89e7144f289c51e4a4b84e602c4525846523b6283c44e808f14a3508454e4a4b958e2ffc0478a2b88ce283e8ed90b301b522a658b8b31165629c45008b330b520c945de47d38c2e22a43e98b1716622cb45388a01113606dc43f908f1c391f4e3e981cf0d9e185c5078c1d17de28ec5e5889b04e602c45254a0f8c2e283c5f48a1f17d6119444d86a52649283e0e786cf0c2e09cc51580b1141e30445e2889b14970d2c40b4a2b839e1b3c30b8a37143a232444d834b211a2214275881f144b02dc5194a0f84e6073c367846523b6227443e942111362f1a454c6cf160e28445b98b7916ea2d7c5ac86a908ca167413981d328424c8a3e9c5a90b4230720acc355213a431c1c181970326444c9f587430c5218b430b830724d2133c1bf82c5055a06740b890bb0daa1cec8a0836314d6056445486730c22183c8838a0f2256423427590630fa606b40398f06941f0c1c88987430c22441c30781710c2e29ac26786c9046e01cc339862d0c2e3c1c3e9941f211a46a421e8b9b171a253ca01898c8fa7073c3b987d3271e16a464384b718e51f4e1a382750d9e289451580b1103e0a94442885b0fa615f40a4868902062ba45078aee91530d8c39d8355213a42ec863838302e206740cb837f058a4fac3a18307099e064c88992690c2e29ac0ac86d5228222a411d911d0cf638142b38a4b211a005c895856d28d1292e2cc81b5039e0d1c13a86cf099e1b5427590630ee61a842b68a25145602c48458809051a0a240478afc945729944f98a5914c6)))) (q (q (q (ReplayFast.packedGroup 6 0x10c19d832d06220d5484e808b01b6037c5f7896f16622b3461282730596023c9058809034e1c1c38281d517960564610862d03bb08e433b41d5808618cc8dc8677045e477c12d41a7a7d61d0c5e5862d18420566367846281bf036c1aa817900860cec1968311213a0b9c84f8171033a056406f86a10d1e1ae435b830727d61d0c26680ad099e185c0d380b103aa2ab45f88be917d62f9425b809108b6475c72c8be70dd611e472f859f17c5075605882e7213e0674021832d062207740ea81e31012204443e878910e6074c5e2943f1785078e165828b21da023c56141d585ce427c0b88043065a16640ea84412065077616582730d9e301c5e390ed03a607720eac3110b42167c0f181f903a9069e35c86a1162e2cac5388b3316520b2c25b808f17b643b206fc2e7213e06740ac9451204643ec2cc85dd01be0a8c15080b1162e2c1c5388b27165a023c02284c081bf0b9c37a844128a217742cc90fb2046427c0ce817106aa069c5af8aad17e22fa45f18beb05aa12dc02286ab01be1ec43d9887d10ee226c30b87430df21c843028676834f078c0ea81a70d621abc60f41d585962b040ea8c0083c70b2c5438b7503ab023c84b92a0834f0b2c0e7804501be49243d981b7211e2b2460f808f24150566173835502b2514481190fb0dea17742e48b770882300c5f68b2f1596308c60d8045036e023c058926c82b31a8434786b90e8618b46098bed165e302416590ed212650fa06dc08b06aa05e4021832d1476036c51c862d0b921d0c347945081b7010c196835502f2022c51d82e7213e067451a909d143e28044f3833b147a1abc25b80db145e07541888159099e134c85f8a330d1e1a1487d8a31034e28420eac44108ae1bd435c8a3082b3010c196835502f2427450f8a01011628ec4f3833b147a1abc173909f033a28d425b80db145e0c4436a81d50d0a28940ac41d5947a279c51a84b71192287c8a084cd015a28c404b8e591cba1244934843107ee0b0c0d381d51421069e04b86af059251b4408884f0809056617386b90d0a408c87d8a33146e28441c8857f10ae10a206dc6f7088211e42428a33146202dc269809723ad022e1aa817900860cec1968311213a022c18393eb0e86133c30b862d01b605c40ce81a7143e279c51e8a1d147228d41668761096e074c1a58a2f03f228440ac85a903c50d2e2d3846110de47fa0d3c6cb06220b641a581f9034e16c45568acb14e2292c54e41a785b2069c232815701622c5c5978b270b4e2ef20d3c2d917d22cac6098bff011e02c42d38a2a82af0b6412f8bf117d21a8c3b084b710de1b9a06dc35502f2022c3a186290c5a4fac183804306760cb4188909d070a0b141718381069651cc0ab81a712ce241422a80da86971b2c22c8b5f162e2ab45f88bb917da2fa405886a3039a0d2c2d481590ec21a1c90686e488b31b2c1398459159e2b2c5388ac7150e2a7453485a90ec2508444e91fe88b31aa413986cb011e0a2c404845916ee2c1c5ac846383a6508222cc6a9011e0a2c40482730d9611645978bc9039a508222cc6a9011e0a2c40482730d961b6c3e981cf0b5250845de8bc4870318b430b8a1f1192279c51e8a1d147228440e685a9034e28d40ac876103c71a0c8ff88830af9069e31484e482f3065c827408b80860cb41aa909d01160b3416c8a1e81171c14383869900860cec196831106aa4274045819d070a0aac1718a1702ae05e45088a1f147223242d481a70882150c2a093990e7e19da0d3c8c90e0e22ac0db8a370c1e423433b41798e0a05e406d8b17160e2cbc354808f0b522ea206dc1730162097c5af8bf10d46036c5f685a90f72135a06dc94b01b6037c048804517ca2f8c23f84e50a8105e622084550a861504270873f12ce4e6433b4157955a279c5658a71150e073c2d48157088211542a084e11589055e35482730d961ba4455889d036e50845648a9d0c1e18cc33b408b8e0a1c1c37c869900860cec196831106aa42740ab838505560b8c50b808b02b2279c5658a7102f2069a0acc1e3140228e40ba815883c705fc231408b86aa010c19687050d321c1c0ab83850556285c1718ac7165628d460981730115055e0218311065a0cec1aa909d02e2055c0f18be9158e2cac51a80b104be119c5ff81f980ae178485092a283c705c437c831103c62b3c4f38761096a3ad20f1c6f90d1e1a6c2318a1f147a1aa43b084b708b21c7c51888b3101a22849058381010e110420b415782e21c1438386990d96010c19d832d06220d5484e81a702ae304c5f48ac7165628d450b82730d52023c0e581e105162f140eed4211011055e0b887050e0e1be434c868f0d360c4436a914103f2118c51c8a3d0c5a495c50b8761096e07840ee81e31ef619dc0ab8a1d0c024a446fc446388ca02d45998bf10162097e35490da83f31c1438386990d962ab456789e7159629c4139876108ca285c1c081cb03c2294444e41a78df21b6c021833b065a0c441aa909d0fa6022c0ac8aad159e279c54386a90ec2119405885a91ef61b9485388a703de45120acc1591422287c51e85a90d521d8425b8e5b0dc90566058852517e202d63b084b71d69022e38287070d96010c19d832d06220d5484e8be9158e2dcc4b48a35183209cc04781cf0b5202c4507920b08aa20246059421178a18cc8dc84f107a9) (ReplayFast.packedGroup 6 0x110c17c44df8d9e1b445754457859602c41a3859904ea0be45808af10df61abc11f93d315fe20942ef84570fc10be6058834704ea074c5338781110a208c2be868305f1135e13a8a7713be29f45378a6d15021b4405982cb03a60d14980907e89a7040c26984d71c2e04947a544d789ae04947078e231b2a418472344d79f0a22c46f744d389a60f5c1ec8d891e563e4c26b8df689a70f5c1ec8f5c81c303841d044c18982134c6938e711d06368c73c84d783de008c45644d389a60f5c73e44d389ae134c1ec8e7489af0f5c74344d387b234b46d5802903de22b2260ce731d0a3a8c6d290611cf512d636882a510b210a2233c3550daa450401a86311f5d119608184b728be209c3e58134816b27fc05a8b2488c327fc2308a2c88c71bec8fa44618df6116608191f4806b00d4035444385b20b5455d8a850dd6481a218c43105b20b5455d90fb150910c636781d314ce22142be88730cfe2ad411f9023157508fe1a382750d9611943b086e91ef622744109421047e0be2150c6cf04ea27ec4f189df13f24f4c1a281d3059a4c02125c0b1068a09d441087cd02b20be40a58aeb04961b44a1041dd8086044c19d8355213a0c44196808b01b60a8484681dc87030b2c90542a1822e06741aa817906c6005405284c9054246e43a1868f0df250641c088d1121623c44de899b0122040c9b68e028703133c2648015014a045c0b8834b070212cc20289131182240c357809108b60b2c90588110f1621c445b852d07b21c82202c4b3216e040c46380911c050e0648488cf02061b8a1a5c8bf2262239447d88ed059650fc04a909324150a862648015014a00441e4811704ea185c3168633224240d4150834b070223d445f913111ca238c36781d3068e02c41659047287d0e062598381012e024446343819c06365c70c8e250206090c480434b85420054052834b1226237c46089090df6506405a86b912210d2e00a80a5069623d445f88e511c623b436781d30596506453386b90d86221447c926511e50d2e2648015014a040c1a5838111b6231425b8da91cfa090c7434381811e25744a886fb283202d435c895a8697380c6fe8dfb1b1e12dc1218946854309d446889b71216254c47889bd127a02c436781d3068e0b2c0478157a092482a089c0db008608e4119822d0cee18cc314811302ae28fc6658273a742097e6ec8f351f663db40ead0611e25055e26f944e8227010c11c8355213a0cb419d808b01b608cc33d86770c6218a4319862d0c2e0e1417382e3058a0ab40bc8311022617540ea8273079e513c25184a724a2133c0ab807500d6003c052825f004a078ca0a834b07b23b647b682a11e250d2e7228e211c1a148c0f78a8e854307bc660425fa74600920abc59900820ef412f82a10696055c0ba8443169d0d2e232844d13e205d450142a1854210141a58773173a284c22a8ba4869731cc52c845518d5097e1a584150826021c35083810542101412f8773039e31cc52c881315dd097e5478b9d14262e945b280b702e6097a202cb4114c22c221c0c4310702110c374889f211e4a84537840513fd10c60ba815713e21ba485987008697219c1a5843102ea055c4f893bf121a074c22bc1cd152505d608181751cd110c61c084430862282453089fc88872c3c5308b5088631a94374889d191a101453b883514e910165298bbd14c228a21c0ca7b163e2d3c5de8a06869702b443382a106960e045308b408703073c3b98c73121a29621a5ca8d151e3acc77a811d1cb10a8663a8a6514b509ce31886290c660d541c282e705c60aac15681790daa450408b84f90992423466590bf002a00441c580750d1e029498e84170a0e110c346890a83ab18a4319941f211a28fc665838b22aa0ef403a41138cee18a43198355070a0b8c0bc8113283e4234665801100b201d2089c67b06aa0e1417382e30cee18b42f5862902f2112c24b8113079e513c92893a70049044e31884f91ec642fa06fc8e111ca06dc47940db80860cb41aa8193070a0ab406d80df022647c400a84ef2119037e06d86330c5a064c1aa838505ce0b8c16282ad011605e4021833b065a427406f830709de13a427992eb10ce0754319862d04ea42342648015014a078c47a88e111de22fc47188f114d223942d4844f01660d14a3b41e3974e38ec76e811d1d2d07561aa909d008605e40c98385055a036c06f830709e613a427784cf05ce0c44846895b11b223e44dd89b1011e07520abcaff152e2bec5348abb0d6206dc92440df8c6218a439f8dd102d1036e0ee80428117037c045819306aa0e1417182c5055a05e4021833b065a0c4484e81570e0a036c0b6816900d2374206dc3550116064c1c282ab0d321c1c3828a1701be0b8c162817900860cb4188909d09d21cfc06d891b12d225ac464894b03c6239a0abc3070e8613bc27484f302ae23248464157899e09cc5568be917ce11940bf80b302ad09ce31686a904e60a84047817f05162dcc6098c0b211e16a422a889f23b509ce31682730543239c84642738d52023c14588110f1241946058b71181a078e2d48bbc81bf0d540458193070a0b9c0bc8043065a0c4484e8bef14762b3404780df060e133c27484f3182e303c0eac17f034f113c34040df80860d540458193070a0b9c196896f0e0e423406dc7050e0e46e427a83d48117)) (q (ReplayFast.packedGroup 6 0x8c433783d1079e0f2400a836d12ea23a408f812d1d7240a48138119248e475430a85c526910a261e883c905110a861508fcf07b208dc7fb42a19ef60e247e08fcf1e4201bc0398de71ae60ea400e8cc91e860f641188ff68517068c0f792de85133214686424b906e13fa11fc8e912c20c744c2421f87ca12949ac4213855a43c2103c033073507ee28084fd08d645520f5c4a123510776016814300ba072e8e49094836319ac7bd418fa65235940c0c3b51f85055e7bc814ba5e637920a4ca3f0785051e37e86b50e6504ce171909e8227065c8934105928e1d8c4a240e18d4e4daa06ec3ed01ba213420140d98596023c357832521b1031635d8bf50d7231145248095020a1ad463086a10d26044c614925b10122044646884f01c2031406c40e182e206040bb8c4f028e2ce2062c2eb172a0ab435d8bf50d72311435a8c6124b620444388789101221f408286b718ae1a4c09b8c4b08764554267838f0afe316c0708b39018a313c22d84b10ed214ba070c6bb17ea1ae462286b518c2496c847883306420b2c348834305a20ddc3b3826118be49ac5ea40d9822630a45248105220604cc0708b3902ee0362070c6bb17ea1ae462286b518c2496c408884f1012323404a81050d421a4c0708181189e051e0628c4b08920fb405984250d2a133c257853c81c31aec5fa86b9188a1ad4630925b10221e240828693026e312c0628c4f08b6038477c4137889202cc51040c5818a138a099c10522061aec35c8a490d6a044c614868f02e2036459c817117ea31145248c611852496c847883310221f2c19082cb012a2b8c05684bb0266040409b833f1c5e065426640d98d762fd435c8c450d6a318492d908f106620443c483210596025408286b718ae02c41a182d101b20ddc3b38c5f240e17245ca8c5b036e07ac3679454826f05c46148359043e2f541a083790ed2065462741138d762fd435c86b518c20b9c0a3811316720d4c0c98384822729245fa8c45012a0e0440887cb15c612ec0b98136820b1aec5fa86b9188a1ad463081050226051e1928ae2820b1ae462286bb17ea051c59c86b518c21bac7c58c4f0962110423e8c4b0d420414945809715c5051e376814718520d4c0c78384828f1ae462281470d6a318435d8bf50d420b1c190946d15c5051e23e8c4b07da1ad463086eb1f16313c25884410d42204442783fe82271bac22086bb17ea31843568a49012a0b2c14588110f16213c45b811308ea313c2588401287a1c843b286050cf6317a089c4410d5a312c25c8694820b02c405b8a4908fa312a070c76920a2318206dc33d219502d608181470fa21f3c4068823051619f417d40938d6e408a045c2cf0a8a06dc3588289101e21e42af404389361322006c355213a010c188817901b6044c0b8819d03ba513c27584cf001a021c05a808b14f229dc4ef81a714dd022e02181dd289e13ac1aa87070e8618b405a84df02f2427400680ad010e4fac267811306f606740b8808b04ea0cec188834701c227ec4f289e313ea27bc04981d3016e055a070c0e10df604145598a9b1562113c0a482d905aa2aec54292b7090a43fa0a4c0b10496225a082c6fb05960e04404824b154a069c55140e195ea2af40d38aec816b0d540bc909d00860034056808703ba513c267833b0226441c1bd819d02e2036c045832d0622072c05a8347020602c40a487cf0f9204c205ad44f099e13ac1aa909d016a2d2459281a7167d02d68a086d506aa0f2ca2784eb0e0e1d0c31680e127d6119c267909d0c960d8c37d810502962c8458d80b5096e2c8c95b84850d722c648318391036237a2082d44f099e13ac13a82cb020a0e041a2880903f62d0c59e86cf03a602cc84541fb870220443e584b7026d072e1aa8179213a010c00680ad010e0774a2784cf09d6044c0ce817101b6022c19d8311039607ec5028a0d096e320c16682c9141643f44fe41fb801a021c0ee944f099e13ac089817101160d540bc804306760c441a3810302621f1c41087cd28be052405b8a5683f300b45e0400d822601cc00641cb944627fc05b846082972c745fc81030162118a082cb15034e2c4a049c35502f2010c84e89e503ba513c2758113033a0b3416481fb13f2278481981f921fd00368a086d506aa010c089837b03ba0f2ca2784eb0e0e1d0c31680e10c2e036c9f58467099e0cec88384a707a606740b8808b04ea05e4188909d0c960d8c11c8233045a4f8426084d3040e0bd40828a7914ee277c53e8a6f14da113c05981d30596084c34084b500f2024c1c9800c820b0bdc17a84df0b3204140e5814b156e2c0457889f505961abc125823f10122bfc14485d30bbe2bdc0db8a928297166413a81d3029627944f780b703f6207c442858110e60e444f990b113d507ee16682c913f2177c4f0414b83a616640a58abd156610c42218a1a829702c40e9821304ea0b2c0ac8a670fc21fb4404888510b61f442c0857d10e6052c33f8689005a090c145828901261e0c3bd81fb24ea20e406a84250729072e26f8a9b154a278c5538aa30596113c05881cb14ce221442d924e840f137c13a84d7068e0a8454d89e315562a9c16580b127a620943f081cb8396081c53442a189ae137c2cc82f913f627944fa89ef27a6074c05b8825054222042e9887313e50be62cc8457157a2acc55b86fb0862) (ReplayFast.packedGroup 6 0x15e406280a300220f2431680f70e9e08bc49292fb1c563782104c38d0712165415b82ab0af203147ba80a31f4a0dfc10443bf8af203147ba8cf119ea028c39283bf1f4a08261b780dc818b082430880c488cf18b42c843bf871a0e2436b85950e4a04de155907881ef0e341c489d103b624c206ec38d071225fc0ed891c818b031410480f70b32028c1c68389026e03742c885950c5a0efc23385b5138e1d2c4e44467856e0aac05189d913b61d443a789831376118e0ce8384877f183c10440dd8b32028c1c489cd0886273c37086df0dba16d42df874b0ec227044c789d1136e4bdc1aa848b078611fc23988d50082267c4d6819d01ba0e1404a82db12ad04de062820901ee16640518137139a110c4e789290e961d8417189d1136e0c860ce909e826f0e341c48591071a0e240ed862d125a24bc3a58930818b08242cc80a3071a0e2409b859103b61654935862d0b860aac15b90890de6440c062832104720dfa190c985123a25f44c385b70e9e25d4244897a818b166484d80170392028c17a80c5138e251c1308f03036e2572062c59901461da43a889bf13923e2c24485b701890bd6497875112610b2e1b783211e06271c0db892e826f08243088599213603dc4ab80a3002a0e244e786af026e27443a8874f12fe26dc8198f8b288e122423a844111aa02a44cf898f135a0b2c04a8e35075a037209bc0f7139e08242cc8137001a25fa09bd09b12ae1abc051838b002a0e241638769064226dc7c5944711aa02a44cf90ed012a2044710878906ea04dc4d682b388ea138421c420981460824051859908c603dc1c683891396076c2ca82b305560adc22b85ad077e26041c2837f0e4a06741cd40f781ee1314271847901460bd4104c66d0cd63db20e2c1c504110bd62cc80f7098a138c17a85791386274c4c082e30c26028c1e883c913aa07143a592930412275c15b81d71ef9118e1e883c9190a119a17ac2f508c6274a271c59908ae12d417389810b4a2472262c0f70b32028c1e884c5021a12d427184eb0b4a1d9c4938613125d13ae27189c31256184c2d589d513221da424489b889c7166c2d0892a898b03dc1df84798b3a166c4e943bf86c6028c1df8478896b0bac22b447987fe184c4e243bf86c6028c36d876d07fe184c4e142c98daa0af637e912a8387260c2ce897c81ef03dc164860f0af216640518611046a070c2ce89c70ec619e4258897c83870b2430785990386137c15e41c388f20b2407b81c3046a184430780a30712481c1df89c712aa1da419089b51f363e7424483a713190efe2cc82c921ea1a8423c80f7038618440da860f0c0a167c2a2856110f61e2c26f83bf129e0b1ca2544798af20b2407b82350b3219e425881c3036a183c4c1897d0b3e151423c44b1a7ce431c81844798c0a0f441e490f5240e1a8435c856110f61e2c23c90bb27ce192223cc94d12ea25dc2a3848f11950efe4e3859f132903de2cc82c90416183c07b8057057904ce1e883c902660b8c8608648857b0af4a13898c857b167c25a40f78592183c2cc82eb04120adc15e9353240e43d435c868f219e426c10585790146005433c9031060e03dc23c84b1098a255427180a7077e234a271c0f301de4df420089b4898b167c4a784c5119a03cc077937d0802262a262c0150192029c1df44b19312167c4ce44798b3229521dfc095276238da164c60f0b320e2430884b10b4216a42d589c7138a263484d944912aa267416486af077e0f0c2208479091e01044d584e311a512c62cc8389124e167c2ce891f125a512484d8919077e248449783cf002a122424784c5124a029c46184b1012a38ea271c09501b9137e1c480570785135e4c989950e96265a269c105126d113e227892e89831adc2b944b58b3a264a233c389071a16446718cf51a0215ec32989ca88c716a449544619fe23cf41268de088af0f4484486f30d6e1852221c443139d113e48e87631259110e4e6876312fd10ee1c88fba886325d44c987631329109605190a318a21bf41bb44018a463f142958edc87ff0d144ea89d30ec626021cdc39b137626f43af89b8876b23ec47b875f11f10e6e1cd89d50ed627621cdc7650ec2274a1cac98b132a1d944c84393a4ce358c6b383a51ac90e061bb89d70eae274a1bdc9530eba257a1bbc3770eb61db44ed437986f21d6c3b389dc86f3275c3a889d486ef261c3a98982868f011446d4345868a26143af8982868b1db43b389d886871ef482f9370868300448398a4f00b10c7640b857c85f323d41c888ee85eb168c2d2892c85432584474823f0632432c4a64289879e00544748325286e2612051cfcf1ef60a84773828905420bd411c8fab07060db47d582a1079e005411b8611130a23a408f812d02520c947508fe51c8a25343f9811509924c4462880a326563f6c4c188cb08aa25e216ac6d705760afc36a82d184ae1922144c28905ea0b4411c82d485ef005447b817302fa243c4c0832d04262eb217ac3d91fed0b561508fab07060db44c042898cd20b441448ff685a30a847734289854208e41c18fab05120db44748fab023e04b40948e4507123f047508fe5074a4c447ed42898cba0a24334866f05420ac41e883cf071a0f247738ff31ff23fdc11c8fab07060db44ba823105a2463c95e85c5047e47549a442d18542197411c83831f56))) (q (q (ReplayFast.packedGroup 6 0x18444eb42d980e2014c0518011079203dc150815700d60abc15b89d90ede1d5c4de929713b90ade05181c50ec61d4494b89da855f028c4c289830e961d844c3929712f507e6038805301460e240fc80f705420ffc26985e102ae10c4036806f282e052c13d42a187a2177c2ed861484f7261411f82890e5625320abc15704f64bcc1268f2c84f7370c1228dca84df0f3c00a811484a73dc479c82431bb907e6051805300e208dc1c6801107920e24129827b23aa20c438182bb06b25004895806b00e61ad41bb81f90296260449b89870ce641d40ab861f12fd07e61c48f671f363cc47678dd306ea07e2129c2370146014c038825327f2028c1e8838d07921844309826f0542052c1b78cd519ae457c7b882af0ee215da157c3cf002a06549c188f1024e3a02137c0a31ece3cc4157826f13010abe05183751d9e0abc4a1824300de374a157c0a304df19c47ce4253879e00441e48015023601ac30882531ece3cc46e98e89048624d4480810311c5094e00883c900d600541e7811b07a20a841b782531e5a3a042e782f30c8625ac49a896d0c36055a129c36f1e5a3a04179896f0eda25b2106cf2d1b963de4740824d03c30bcc49a415982963d9c0a9c3751d9d052e1b783711d9101c603882e304720dfc1c1823700e6500207bc3d1079219cc32185c70c2901c60388611029624c407b80a307a2005c00883c912561d64492846306a20d4c1a7921b122e01ac113861d02ad052e07b807106aa0cec1bf40f780e2014c05182af054e0aa41738725125a0e0c07b892b0ed60efa07bc67304ba24c43aa83be80e3014c06280a3071a0e2449780710ce603dc496874b0ec224c449283550e861d1c94b86f90e12133c27088ff1236248c13a80b702960aac16282e505b6165c46189191252115418d91db113a20840ac93d3122e084412c414b86aa427c1bf81710622116447040f780a6028c0388673125e031430285c90ba60b9c49489270a8a1aac2ac8879116a03dc1bf93512176052c48b89310c3e3de207bc2e706220cb4470891b0df61c8425b84bb124a51044904071925e24ac3af874d0eca24b4498892505ce0c82029c0a300a601c407b815306c60b9c17180c7818e0784497415381460ffc25a892b123a1d9c49740f780e2014c07b80c51eea33c467a80a307a20e341e4801522be1c947d2836f018e196c7f8863f0dfa428c8c08153123a25344bb82e921c6232a0a9c01505c60b9448c892121c6230a063c92b05c62602038c61100e2014c16282ad01ee03147ba860501460e2430780c705d60b74174844302a627644c289c712ba236c354836f0a8a156443d886b0f16227c87691db2886269422a8431087a26ca0a9c05300e2183c06382eb0146054c0e2898303af1d844bd41c58ec61da44dd4153814601c4029860f018e0bac17481d705ba03147ba81c502a5075e46c8763119507161b7894d064a23a20a9c0a300e203dc029860f018e0bac22182dd0c9603147ba86051f4a08d41178f1b1e7a1df46f0815312fa15144a68983058a0ab41c486af0ab221ec435878b113e43b48ed944312ee1154218843d12f1054e0628f75014600441e483750ec61d4477089db1c5604ce3198678818f014c16280f7018a3dd430280a31252113c48e892f124e426c176836f0ed215143558919118624942ac944710f624843c590ec80e3014c05182e705c624b4308892f0e960034498405381ee014c30880a3018a3dd46788cf50e4a3e941b78071130219c47e44071818a3e947ba80a307a20f3c00b83c9002a4d441bf864306a60d3c7f882270236196ca04896c80a703dc0628f7501460f4402984570c2a0e6c1ff8463056e07140a5405381ee031432581530cf2014c2588133018e075c106807108c1031e1b183891f763dd402b8de1005a08bc79e92fb235a48ac137405780220f240c9806a80a7054c33c80c51eea028c02b863300a63b84129836f1f4a031c4a38235045e082c97d80711bc1031e0a9867900ae18cc0628f7500a63b8412983891f76192c0518769018e0b646f0802d25f6205216cc01107920e240388e2b09be2e6c4c54253818a0e244c28937018e4bec6f0807109be2e6c4ba40c7818a028c1e88017002a089c117830b06623e949ed871b1fbd014e7e48cf307123eec05183750a56261406e893712f6074c26f897517360e941c880531faa25e4465846b08ea1384a11897713060cc448386ad05b24f5c4b04057818a054c33c8fc90c9603dc7ba8cf119ea028c00880152062075c106846100e2094c77083750a56261c4c2897b0e96014c02b806713060d0423a80c688c308f41c48fbb1eea50b46f04209928e25243a5894482a703dc0628f75014600441e4892f041211e4227891d0de60bd43b4836f0d1e4fac4928fa5045e245c0a98e2b08c111e610480f7018a3dd4051814b06fe19e40a9863312621d3c1dfc19d1249054e6788cf5002e004448b81e502a6378411792fa829724a41e8801700220f241a8835506a60d3c48b8931206201ac113861f0295082607b80c51eea028c00883c91dc20dd448e8383070a427c8608353045e40c448b806b08c103de051838d071215e42c881db0b2a0aac15b83bf125e082431680f705ea0e1406e4209814624ac22b81e18ebe24b207bc209071a0e240ed83bf125e16540f089170b22) (ReplayFast.packedGroup 6 0x8ac13c86c1067a097489586fd06c60c6a12eccd706de337a115c05303ce028c07b825d045601cc151872519aa0dd465e42a399ae0dd465f422b84561c9466b8c9903de331212ec05303ce03dc051842904ba054c7b3837500e63b3a132c0110f6d097602981e701ee01c405183d1071a0f240a5836f19ae3c0c8af80f303f23884143895b0ede1d5c3b6895312be256429a8673218907e600a80eb014903ce1c580f303f21afc20941f9802a02aa079cf6f1ee210540fc8e2080e3014c0f380a307a20e341c583c9002a1b4c35a807120a2469484882a701ee1c948af8413015203cc1b78f711ede388478181f987fa0a1c4a840f38d6a0e2c20986d303ce00447cf82d902a63d9c284805904ce17744d040718da601c413c8725046e3142038c6b50da6014c0f386050146005403880f701e6122424783bd015250e4392912b02a61bf41b7837b1c420a1c78140f380a6079c07b807101461b4c1328011002a03cc94c80a900b207e40a987250457335464b81ef198507e61b78f6d1a9e388478183a9050e253a0a9cf671aba07bc78740f7802e15ac0e440f38d6a1b4c02981e70c0a028c00894390e4a44ac0fc86fd06f608ac4b480f7062601647b380f302a508ae3b8875d05d101c635a86d300a6079c30280a300220e242408487090a0164a1c8725225607e437e837b01ee1d744b98071132d03de1c4898b12d201c6189941680a7181405183c900a603dc115825d00e21b4c35a82a3087a0d7c240846f090a50e4392912b03f21bf41bd84f707020d1449243818792177c2e7934907023ea47b38fa30cb61cf44eb435f887a1b4c132835f1242177c2f185cf134226244cf87710722266c23a8998887b1ad436982790e4a44ac37e9347126218443ad892a86bf1b4c13286b507920d7c2ef85e30b9e191c21e842922561bf49a4844f1f523d9c32d89d71322272c3ae8391137211d44d7444f86de3db47bc86590aed10a666a836f19b909961c48ce10e4a09921c0c311062609944b1896b0722259a1afc6d3002a24641a289252532230c054809505b20dbc71043458ee21d74495925912610b667168ca50e490a8e11580710d6a1b4c12e83d1071a0e2c1e4801520a2469484882a705d6230c392915f123207e4209891b124202a4150c313012a38b2038c25d045603dc02980c50c0a028c1c6838b07120a8403892590c760d7c2f385e524a6191c06d84cf05460b4c3b7876d137240e4270890f135e02dc42889a10d7e130c40242a3871627144e989cd12de256c3b88545058e0c4c35889bb0ab221ec3c592a1010e0a8c87389a2854751b447c407184ba08ac038831b01450a8612e822b00e2028c30683810456014c302838b0daa1bf4a1c90e484bb01c448e822b00a6028c1e483890c22260412e8377130e178c17585cf0eb225d4828934912fe25ec30c84751f7e0a7e1c8897884bb01c4115891d01b62534309897d0d6218444c080f7018a1814051838d07121b5431d835f0dfa25fc12e92530a8a185c2ac887510d621f444f857d053e0a8c15089830d6a50e489542a1899e0e2c3b591db12f61104270897910a225dc35f91d2845703dc0388053018a1814051838d071208ac15083ff0ce6175c2f090750862110c16c8983064225f44c282af22da1aac2a28761120e133c2ac897b10ea13846468979072202dc228842885b3028c038805304560a841a282d906820efe4ed875113b10b6607b822b00a6028c03882a107fe19cc1af8231235d09961c48f6b06de3e6a115c0f700e2014c062860501460e341c4891d125e113c17a87670ed218ec4958925125219cc2ee93eb0ba64a5c8b6891f0d1e249c47f84cf09c250d435585451246230c2ac8391016e114c43a8c8d085103de0388053014600441e480f7123a245c1158265125e0bd43b3876912562494339929705b10996051805300e203dc48e822b077e1b4c48b86b50c2224ac3ad82651262335415e43bf922e247400883c9089e24b43b787570eda2494498892b207219cc16cc06b02ad08ae05183d1002e4dbc113822f045618440fc892b0eda24b2115c0a3125e0bd43b3830b125619cc93c41f98da60f441c683c90e06457c9c340f780a60f441c68017079207e49b78227045e03dc36985df0bb60a848c78703270d03de0fc822f07a2005c113822b00e2014c06280a3071a0e2c16c898306420c2c198908724f2133c33980f713024fe435f876b129a25dc4bd82cd20721384483928512f10c864c18377130e50cc4c042d980a601c40fc82d901460c841bb834113b6274c3a8861113b10d063b1875705d22772190c22f07a2005c113822b018a028c1c6838b07920c2c198908724f2133c339864301ee17449fc86bf064225644e9899113421dbc22e89b923b640e4270889d121e26bc64689e886430f3c3b6877104ca256c4dd8f671e0640e414390e91c410b6611783d1002e089c05183c9126e0d044a4830b24f219cc1df41f980e2014c05181f905b224dc19082a109a50c8605183410642252221ed1410e490efe4a186430eda173c4a243418eb61d5c4a185df12890b660fc807100a6028c1e883c905b20c841a086d30bbe1c943228cd5199a091467f4341871a0e241bb831b1302261c8a0867320ea1c944bf861f1a010c8630286d528721c9218dc37705d21d5c30889d285d3)) (q (ReplayFast.packedGroup 6 0x252424487591279021e038833b026e014c0f38613247a031430280a307a20e3400b83c90712179c054859724360d449a8909d054e0b14172946922be098c04389c913861d4c4e24087871606dc358855d1e2e21ec435878b113e0a3404381e1101607e2131c95912b61d4c4af41f9934626843a989a683c302541fe86e911b102a602981e70c2648f4038833b01e60f441c683c9002a0e241aa86fd0c7642741bf80f7054e0b948af9181015207e413189c312b2235c0f089a083f30054054893f1266231449c81e1836e4262038c23900e1022e0368d3880e303cc038805301460f441c68389046e08c40f0898104c624dc47481f9129a09bc30a898507fe1adc2b9808b064a0acc7cd426f879e00543098647248e25f44b08267836e152a0fcc0a307a20e341e4827918a20ffc1bb8613084a1b548c741e180e2014c05181f903c22532132cf9d277a3a4a0fcc60f12fa18441188237036e09ec78741e180e218444c2860f12fa1aac11b8053018a028c1c48c510e56260c19089610ec209d437d897b03c20d8427482af2846495c30b867312f225fc8058fbb08423f9a0f0c961079e0054483811b047e23a40e7c1031d1103ce0388053018a028c1e88f75039e03cc30a8673041a06d40f0898512fa06dc4a682391ece314415782310e5609bc79682cf12c1078611c80c51eea0f440e780f30c2a19cc1e780151ece0e0c1188f2d03f20d441a9834f00de046c0f041f9839e03cc0628f7507a21854106838300a608c4339909d06fe0aac12c806f02ae24fc0db893281e7073c66b8cd500e2014c1e8838d0792457c39280f312fa18444c081f9041b08dc78141f9836a06dc212894c81e7184466a8cd70e4a0e0c7b383c9071a0f448af81cf018a3dd4038805303ce03cc1bf8355069e0832079cf710e220e247b5801705ce0b6ca3485e71e0615e4079826503f2353c7108f6d072e04bc143883910560caa106cf6707a20f3c00b8011079200541bf935106a6089c322806b023608320f0c15703c23a020e7c61319aa03147ba8cd7071643941c48f6b00e2014c0518267054a261415985d30b823db44c1844307520e9435181cf21590ace4c280a307160e241ff89810b861d943a6897f12f6261c1c882b312f10a9602981e7018a3dd416583a307123dac1e883cf00223db41d48d4f00b20b940bc909f2505099e30780a300e203147ba808b054a099c1ca42a5818a3dd405185d90baa0e6c133c19d029708e41c1408b92ea0a942ec83fe80e3014c0f380c501460d8c038808b1eea052c13382cb054a0adc1ff87670bb22652165cf6d07123dac1d483a51a9e09947b742b7854a0ffc2ec8990854b17542e9843084cf08dc04580a300e20f4430a864b018a3dd433982391ece014c0f383cf002a0b2c13382b718a20a944ec89bd06824a5c1188f2d23aa25c408d82cf85e63a02152c0a30ec60c5c1df82a512dd0ade051895d0ea20c5c4af894b054b475493c830a84cf1da41158c5112b9052e04580a3029604ce11c8f6681670d1c4ca408b8146022c1ba836f04723b3a045c13300a6099c03880c50c0a028c045837906820efc2ee85c90ba602cc11ac1c513ba1d744de41c58ed21d444df40b3832a0d9c1ba82cf03ce00441c480b313ba26544e7891303321b340e788db00b201140588c951aca358c15283a5228902ce1b382cf03ce00443a8899713a2272448a81990d9e073c355854511ba01642ac8045016221ac64a8780811704cc029826700e20d8c0f380a307a20f3c1c6838b00220054045861507fe27542b485d90ed2421c4c889b912da06540cc88f7022a243c46b805902060114692408b8266014c051836f04c201c41b181e7018a0e2433981c50bba17242e980b30a061da44a38995139e271c9f5808b0d1e25748d282e104ca505c1178235215e49fc14d40b380e204cc0298673038a1774051836f04c20d8c0598947137a45b40ca8535234a0ada059c13300a601c433981c50ba61724051836706de098416780c50c0a0e2c1c480b3127a26dc4da93eb0d9e073c35585450df21c242ac896910ea09d443e882121161e342bf907f015e108c10889a9215e455423e890b01622342059c0710266014c33981c50ba617242ee91410daa028c1b3836f04c20b3c1b1838d07164a5c15b86bb234a4c9c895908708ea14d424086f922da24d44628939128224fc49d827501661ab41f686cf0d150ade0f380f703ce0f3c00880150332045402c8153045e0cfc1ad90b8838b028c1ba836f04c20d8c1c6838909a618ec9f5916d08861be438484cf039e08ac12e81c50ec60adc270896f122226c405b845911f109764ec8971137a06540cc88fb1226204c46d422b8ed21dbc4ec41338146014c130807106c6097411584d302660ffa151c1c513b21dbc4de422b84ba028c062836f1f4a014c130807121360b64115876905450b661e8838d0c2a08d426042a3a1360b64151813312650b667c582ed127a1bcc34793ea8547426c02981e7018a00441519449288e01644c588d1008a35b2151c0c5002a02a471f82a3026624e2151c095012e22fa12ec0c501460dbc7d2805304ce01c400a837906820efc84d822b0ed21d444af89bf288e3e2c05489a721c22372115c95d0c1e08d4a0189c680e30314051807119ea33c47ba872506de3e92038c0a300e2) (ReplayFast.packedGroup 6 0x2549d28e40818f0a0403388f900ae0034474805301460e341c587110ece1d449e188f711fa0cfc01290870e2e1ae471d809511d902d603388f900ae003447480530146005c7c59299286a23ec35b876711ee00942ef87170392037c78b406780ae003447480530146005c008801505a61d8c3b787570eda23ec47888fd11ee1cdc92f90390dfa434418886bf0d82237ca0d88ed11ca316445f80670a7e150c26784e1091623bc47580b70b662142033c19911e1015e00688e901460f3c1c6838b00220f2400a805700ce23e43b787570eda23c447e88f709861b5492c90390dfa4504476806b022a237c393912b06161b0447388e506263a246e98c59027622fc0cc8ece80cf0034474805700a6028c1c6838b0da6019c478875d11fa02c68a08727028d019e00688e900ae1ad4369838d071600542619299014e23b445f80670a6e4aac393912b18de1c0c47282a111cd019e00688e900ae4a6445f84c311da005405383cf07160e249ba91a5055a23948aa809511de112471c405781460f3c1c58015099223ec265876311f2120424391a50d72029420b400d80ae067405880c700ae003402980a3079e00540c9819721d2029c05291a104f20b6c05a8067137223dc4b6890f02063a7465a8e8922561c644ea87370dfa0a644eb875513a5019e02b80b1002a065c03380a4816b0d3c1bf406785b6014c0518067018e003405a837e8163031c02b8171001a014c05183d1079e0f2400a80d90e6e42f426386bf0e661be437e87030232064c0cb911f0162019c322823d00de223c33286671ed902c64dc88f712b2275c4b6890f11ae0c6408180b109aa47d206cc0a3001a0e6c0cd80c718de015c0b88193032e03dc4dc88f713aa25644d0890f11ae116c06c40f7814600341cd82e7018e014c1e883c921764d443228066818f015c006836300a6028c1e78015062203dc19b832d067604640638193032e06741cd84c9033607e40f08971137a244c20289a483c3420c9b686671fc1066e1e786b92831052e652872681ef015c1888171001a0cb419d88f712da27540c9819d121e11944dc40c78146005405280ab0336121c1cd40b587a20f241a8937880cf019c332864d1f99019e7e586591fe9015e006836300a6028c1e7801507060cdc196833b0232015c1c282e705c60b941da80c7014a08cc03380b50cce3b8c74e811d1c8102d600a80a511ae25640478e0d1c0e07bc17b808780da346a033cec91d020474710405787a2005c00883c906a20d541a982270c8a01ac0ab894312921d344a3400d81ee084c1c1814b2282015c02980a307a20f3c1c6838b00220f241c48337065a0cec1168233001a021c387867700ce43041c28649239a0aec1a990750b9644ac1f986c900ea07ec02c84830a81019e19d800d010e005419683cf02320cdc18883d100220f241c482ab05520b1417182e5014a019c32491cd0b96135c02c826300ea037c03581e302d214c49338d311a4a047468d406784ae016c033820903c21d2c4b8891312ba236c47d83490162023c0b980b483c300541e7811911f225bc48881e111b1082600a83cf023225cc47e88dd122a078608181731cd1052e07b82e72182015c2e48053213e40c433b40f780ae03dc2e482e700a60f441e48389001a01bc33b864926a208b4119827281ef01bc0298677029603dc39b819d004a0f3c1c68017002a064c0cb800d098e045445d86bf052e01cc0f0857504760ce4a3580a5224a314c91783d91e2638dc09180de83c3014c33b805707160e2411481e105720d4421f90310b96125c2258f371fa6359c74a8ddb1f3e499c94a41e1826e0f4400b83c906fe095c8e6946881ef028c0ce80f68297028c0ce833b01ef003404340f389d20cc2062c015014a120c0554093871a0e24233405780a60e2402b83830cbe19ec03983c317362642038c0530cf5015e029865f00e2014c32f801506760cdc0498057018a19ec4ea895901e6029446b808f0466383472080ff0aaa270a079c0a31f1605e44e983550e96275a062c015079e0cb408c833b066e028c26481e3014a02ac243817906aa021a049c05301460e240ce833b00e619ec1e18b9b072901c633d88f680af014c9cf8fee80a701c40a580c500ae03cc02980731ada08dc9e240578472015a043c087012626fc3a589bc81271d543b089dc810f27644ed874f1375015e0f08093010e19cc03880a307a2005c1c180f705b60dfc9a88355069e015c1138157041103de043860f01ed098e1c48f111e260ea469c40f780a6079c07b80870ce60e341c48071026e165c1c181e1012603cc05185eb074608c4131805704b30d4412c42638712096c0ab893f1266251c4a281b70ec23c447898f1f1b6e00b49e741e18c22021a054c3d71e2d024e043861100e2052c03882e700a6079c00b808722821b4c054912b0dd64dec35d80930ce60f441e7801504720dfc9a88353069e015c113811b02ae24fc4998267126902a6043807107a20f3c0f0832d001a1c3a043c60528720f4404386150ad202a403886d3225608e40f041f9869623c20f0c2e707a20f3c85d928306fd02a604380a881b302c406c40a980e208e4051929f0735021e038805303ce028c1e8838d002e0f241c4861306760e0c09b808723320b9c85d837f26a20d3c02b8645044e165c0ab85e91286))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ac4d180971c59052e02b800d00a6028c00a8169033605cc131870304de4a6c05582731346256c04b831f0426052c7164173814600340b4819b00a600544c189870e962614381826f25362534055828902e5066e0cd915882d30034051838d0716421c0b481e10546260c0eb898483c3014c1e786bf098e05ce19a873682d303cc1858335020b0784070c00d014603840828983130a1d2c3b0898712f603cc15e8057001a041405180e1130a260c3b0897b0e96261c079805307fe009438b87130e320f441e78017026a241c15784e90c6624dc1138173099605a4917417380220f241298e2b0a7d05a602b800d01c20cfc08289850146260c3a5898700a60ffc01287190e261c5c3b0897b01e604d4483836109d20c1c34782af0c5a25fc1c4942312f205cc23f816908620e44063417389d206542a04169881e14dc0b48233058904d64b083cf0716040c17d8e891d2e209c19f84cb0f9604d40b988cb09062252082c0530146003407083ff004a015c1e8801700220e24151826301e619dc31982bd044e08ac119810506c20fcc12f422b85720a8a082c0a301c2098c15180f3057a00341ff80530cee18cc082822b079e0cfc119825d0d1e1cfc14981950a7e15040b484cb081e0b16156829a85270f4400b822707fe009400883c9071201ac12fc3d904bd097602b800d067e028c1ff80530cee18cc1e88017044e18b422181d301e61b540129141079e00441e4912b060e1b1c14984cf09d2132c0f1806b04a61c5c12e42bd86b61c24185822d061d0ae615c819502b10ae6152876312de073c48842a592e2073c48940f3879e005408c80f30229098e1df87630eae2772070c59900ae014c05183cf002a098c05e82790d8209bc08c82c902f603843ab819b12e609e436082c9067a073c0ac81951229038613c86c10592003402980a3130e1d544bd80db067a247439b829d23ca0b5c25784c3036a071c465897712fa117c07086a7172d05ee029826f00ae0034051817b03230cf439b417b84f21b041648377002a0f3c08c817b130e25844c08755004a25ec26180a7067a0b7c842822907b209920bdc2790d820b2400a83cf02321d5c0cd89730986029c19e81cf0322245205ec00d014600541c4817b0156029435f80bd01be103c26182a503360ade36a86fd228244aa152c97912f611343aa8ce919d60af44c340df802a02ac35f800d00a6028c1c584130e62031437e819b01be25ea0bdc057001a014c1c58273129a0b3435482890e6e0c440bd889f211e51b4405897682f70b348ed8441082a25dc0708447119605ec4bc42898146014c006805722820e341c482a5130e0ddc3aa898112f6130c4bb8097029638b418c89610c8e0a2438190ab12fa08a433b8e0d206206dc83a891c854b1bf436a83cf071a0e2c00a872722561afc4bb84c7012e40e4716811506320c2c4b0427381460e341c5875704e61afc20b84190986066c36a86fd2282434a139c05700a60f3c00a82730e6e0a9413382b3066a04640f142b380ae014c1e78015024a04649658330824b08b4119806f056e0acc7f081251d390ade79c81251ced0ace1c483db1f6e3c5c7b890611bb90a96029873700ae0e2471a8e3b054a2e9c116823300de38547068e2120c2364a152c0530e6e0f3c00a833502310a8671d83891c6a2e9c116806f1c2a38848b38d9284e7015c05183cf098e09cc1508e2d06e20c7c18a8e0712be252c299833085430f3c00a826720720454185828d039e252c04b8964839f0c540e7428d9206025c4844273871a0e2c0a582670daa45043934267934e025c4af414b871a0e2c653814a84c7015c00680a3071a0e2c00a898303f6098c26189a30122256c055831f012e329c652827a8123028c02b800d130607ec26189a300a60e341c5827904de25bc18a826704e623640488ca704f71c9c71642738d820b7c8f282330535099e00a8267014d09be360870306661cca133c1fb079e005408c896f062a0cf47448103122206460c8815884c7028c02b800d130607ec029838b0e6e098c35f841308320cf4062426380a61cdc0518057001a260c0fd82130e060cf4104c9a3002a256c05580970411084e4d180530e6e028c02b800d130607ec00a87310d82256c0558097066a082671d83cf002a04644b78dff174e040c0ca891083f70f3c00a819b13761b5437e914122561afc36084c70156268c4ad84b303f3025c71d41e1801a014c06c80a283b70e3435b85d30add051e0a387710eb626fa0cdc19b137e1d5c4dd419b8ede1d744ed414793ae1d744dc40f7a5561c9a058c6b50da60e341c587272256051c381837b036e3c3c18989690eba25ca033c38d07161b4c03389b50eba02c44e440df8eaa261a06cc67b07fd031e1c48fbd0e2e3eda05ac3711ecd025635c89a5071a0e2404a86eb091e11f40ed89951366273c2cf843a812b0bac1c5838922064abc20d85cf136626544e7844507223ed2033c38d0d6e15d202bc00d00a6028c474805700ce23e404a87690eba23ec47e86b524bd025603388f900ae0034474805301460e24478809511ca426c8d2848908ea23ac05a88fb0ece23dc01285c90e2e0be47db40b5812a239403388f911e24c9c00a82e12882029c19e8c6e812b23c403388f900ae014c1c58015050202d445f80a5018e23ec35a841911da) (ReplayFast.packedGroup 6 0x70e34984ac838319bc9fa836f222106de12281ef0fe1069e42e880283371b1c16e829a82db0cf48e340c38cd64d6a05fc4a10177003403e916b022a1acc0b6946f017602fc06191a1014a08840e040a181ea0ccc9b2409d890603e2001c0a1000602720c8c00d094201f492386b322324774264921709ce0654a37939b02d905fe95390e9095602f20bec00d23e632ec198417b801a2edc9fb830682eb0ea482a4173876637520b4c3d71fc5052e9e28f74828f0f6ca0a413587b23db2098c3d71e7104961eb8fdc820b0f5c7b8410187ae3f4207bc3d71f6d03ce1d480e987b235ba070c3d71fbd037e95a8f4c81bb39ac7ce40d985e6459a069c6d9269d031e381834f065e0c22062c0c51f12406c80c40c58b1219847cb40bd869e0c22059c65d0c9e3dda058c0b1049209146e240b19b9e093479740af8036323a038c49d00e1029e1e9924c80cf1d6c03340a38a62342a04ac3f5185500f61ef803c81271f9c8d5408f8c6a47ea038c69b0855019e3258c3e80af04ac8df405380364b3a00bd3cd01d1005608e913a80230514734400d8146014c006805700e202bc0088093002a036403380a706f2009400b89dd0e2e38ec13384810829005e0298071014602bc00a80a706f2076c02b809301b20044006875112ba271c163831f002e236c0be808f1c5a4a8419f881105e21f2c15081010261005e0298071014602bc00a80a706f2076c4e3801112ba0034033809300ae005c1768487286a12344d2809526f6025c17a81b71c19029e02b8071002a024c06c8011015e003402980a3130e26144a6874d1302009438b8e3b011e025c465848712ed019e11a8987130a1d3c4bd40158126004405780710da6015c006805301460f441e7838d002e0e2c35a80a7002a131c05e848716c2450489587270e0602cc86781db039208ec11380c500ce02c41a240c5930e25844a688cb12f20c640bf808f09a2069a059c147130e1d644c04015814e01c4369838d071602cc07b80b3014e130c03892990d6a024c0088057001a014c05183cf002a1ccc3818119018a38b46ff811f1c0d03160ac80d2817b029c049801100e21b4c02b800d079e0e341c584c712f6254c243831f11a24504047827a8167029c03886b5012600443698057001a014c1e7838d07164a642618537032a4dd4153912b0e4e1c0c62e8015079e0454069828d039e252c04788c8814f01c435a809300ae014c1e883c90e6e1cc46e881e3024a3172049c01100e2005406e401180a600440c8801100e21aec13c86d3079e0e341c580150e4e31bc14c80a7264e131a008c093014602bc05e807106f2433417a909b0b9217748d28011071227744ca89cf0eba26f4993847500b202cc83e89b28127028c05780bd0126071205ec0af001a028c4c389850e9e024c4bd40af80e2015c006805301460f3c1c6838b002a0e2405e80af130a031435d909b210e04644b0809312f613243b284b7018e3a5c4c081030bba1724483897512fe508c14f40c580e2005406280dd8156121c05240c5801a02f4057894d130a01c402b805301460e341c580d927860cfc84386b912ee12ec0fc40bd80e21ad415b40af80e2015c02980a3079e005405780bd090e132c05580dd0ece03140128fe10976268206ec057015e005403880bd090e02ac1e784cb001a25744d2831f012e38b471d833f09660bc44de80f3054102f605e805700e202bc00a80a501b2014c0518767018a00947208959011e235a06cc3cf0716132426586b90902105a062c0a30e2e015c19180531c76456c1598edd06ea420a05ec057015e0054052800d11b625740be808f063e38b4703833f05e20cc49659107054102be03891a5002a015c1e7838b071a1aec84381190126426c05180bd0b92177406284c900a6024405380d907de31449e182a5045202ba062c057079e1324038805301460e24243847d018a26cc4d28995137a273c1c884b31f6d036602b822d00e2024484d80a3002a0f3c1c5838d0d76421c04980bd0b9213248d2800d00a6029c1f78485015e067c0628015079e04644b889bd02ea244a05ec0bd13aa1dc44de40bd8ece1da44dc40af86c2015c1e78071012613248d284412136166417082790da6014c0518017002243342e490af03ca0b0c05780bd018b1da406389a913160e444db40bd91b62654497894702fa073413087b4812701c41708015264e51040538091a88a08cc6374071801a014c05180e101b2024c02b814b017a25bc18a8071002a0f3c08c80a303f605a481c8911020632cc16480910d82031205ec09300e2041406f827304f21b04164409380e2005402b83cf02960464070800d00a6028c1c68389130625843658275017a0ffc4c2823f004a024c35187130e2e1d84221897b026a241c1578361284613a430b863312f20c1c269868f03a615bc4be81c30a8a21cc7dd8fe710fe108444440bd801a260c03880e122820b2435e86c112fa02f42da859d01b9037e03880a3002a05ec06f80bd01561b7c35f840f19d20b22038c0e1014600341bb817300e226020b9c0a3001a0ddc070805302e61d5c33d89d682e7028c131800d0336015c0a5896f062a45040b48091067a03161c582090d7e106406284128123015c1c6838b002a0244261872712b602ac4d18097194d05a602b8053002a1cdc04884c312b6)) (q (ReplayFast.packedGroup 6 0x1b419f4347846208e420787f3229a0ccc1908dd31b86377c17a8dca868b0ea40148041081e45340e482b100ea0d147f787f3047208c47f38515060d0d168a683331fd23ddc1a0c51505723fda19fcd8d1a56362c11c82310a2a357c6a587bb1aad0cee15883399e360cd678e8db7198a0712199c5f10ce607141f38c8485cb0f6417243219b4201b469242e584260724172831b1fea3c747bb865d049241743ce87a320be14148a8914f061f0c3c79f431b84260b940e4831b064200b41998239066a149c1d293cf23de0cde1188f2c866b3dbc7cf865d05790cce7818f150cba4174196d23905ad0c860e48f1f1fb23de429393e31fd608e424d8fa906da0c8472180d1050e04a498587d70faa0144415904301320c9c834906700ee0bc496b8e9e86433de411c8fa906da016c118815703223a7c08f8e4a86370b940e4831b039208c4190802d00b6096c0ab90450f46224411c832d0a5619640188383016a2f3429891ef1e750cbe6a791511a890cb68f78f4286433de4118805b02ae41143d1850504023fe218dcf1f1e0608e432e824920ba2f3c787431780820c4e02d8074861745e46f142e58086072478e8de322f23ddc7fa83a900520c2c172830f845a3e9a172d3f30f260b92185cff51eee3cfc05981b6808708c4021408b86da4c2a038c3a90eea0b82021c0710086022a183cf751fce3cf47d287bb1d350bd628a87ba85cb19740f78d7c80870724021806d05c902d616580b51ef50b966ed83a51b96379432e931b1086417c8a88dc28087010c11c8d711ae635146ae8d4f0cb2068c2b14043839208e401483a90086007401483a905ca06441858527209a0c1c17a8f7286173f4c79b8fd91f3e3dbc9848e94808708e402082b105ca01d417d860b2702010c8da85031a020bd466b43079ff20ae47bc42e39e2a3c7c7818f190cba086a045c2e301150bee24d83e504690bb63058c7885c701c40e483a905c6010424d82fb05da08d217dc2390c123c7c1c18f21078219640ac8c2685db0f946db4071846201c2170c029075205d48d88e2880e301c417042eb9bc20ba60368d6c80e301c40e482e905d60bb46a782f980da372a176c65d05da35cc0368de685db0be4176905f111601b46ef815700610be66b58d45048a454417bc7fb00610bb68a88d4500da370a175cde500da35c2174c3a900520bac176852b0a2a3dec1748f6085db0ea401482eb05da3dec17ad3f30cba1dd2176c3a900520bac3bf82b910861ef411c8f6705ca3dcc796819126763a02175cf7905d63fe415cc2b927e50bae2958515205501c60e482eb0a620b7c158838300e20f9412d81571bce05642958bcc85d71ca49fd40718a62126c77d823500e2467a174c65d036d0b961728f7b1c423de48d892370efd0b96174852b1e860b940db8ff885d34fcc882884507d60d34172c01d1ef63eac32e81ef27e63d94733879103460a1c9c242e183920b8404583a905c73c7c77f8f211e321dfc39e884911223c0c32e92ba85c314c416f849b229a010c308860b046a0f946df8d911b6636d46e0865d025214ac579408b811636da16fc72f00850b6e82f93568237419c8228139047a046c00991168427084c72942d980da378a16bc3a52635097e03e86b304bd0af682e8249179d0ace1ec8fe084270f5c10942a59b4221946ef4213854a084c0e482b31fa20e942938f7104723e840368ddd057a3584a0982991fb90ace15981c885a7007482642cf83de2fca166c58327a10b2e1b692f48427084c15242c9825604b471842b9a46e0d32109c1c905720f5c10942c78ce23912162cde705870e0c3388ad8842701b47b88ddd0586084c71d82391f4204a415e42139bba3dc411c8213057a3e82161c52b1fc9084e78b82391bba17c4a098231047e084c79c82531fba0bc40d1814300c50af60ee8fdd05323a5c834813b03950ae61eb82b2856f153c00c42b39ad23dc478b81750f2e141415982391f410ace0f78d7d0ce23f92152c2a507ae3f8c7b88f1700da377482e82a38f3a417c8a882a2855f01b46ee42a587ae3dc478b8fe31ad219740db82a384623ce2150d2ff22920b7c8e3421f824639a2006c00d043d0a7e0068c7e8537003488d415f801a057a107c00d041d0a6600691b2852700349d6428d801a1392144c00d197509ee006919482ab00340aa4273801a366a137c00d2251099e006921c84c7003437f4261801a494212fc00d23b9023e006808e84bb00348e7423f801a415a11ac00d07a900660068018835300b44564069801a06a40349118845719541268af8844f16f48c5410f8486043a0e4c1c91d91086e1d2850d2466465a0e6c66f2855043e179814523461e743de905f2756043a0e4ced7277607341188ec520c20722109c07d01de4a9ca37919c8413210c420905f2086414c004905a839b07346d641fba2f6042a0fccea904350796386830c839b07340368d30838b00342f8820f0ce60f9c65d81c52792160c30a86f12691078e36b936883c3048c8fe41618052410c41b805f26820e5a01ac161006907360e693ba83b70dbc99641cd839a3b220ebc36f04e1074e1b78b80839b07343388ee6839b3b5c9da81c902ea441442283a907d605d43c8905f039a3b948a881cf84623b120e6c00d19763b7c2898ee6839308dc76041c5801a17c41f392f1231d) (ReplayFast.packedGroup 6 0x6843f29043106e06ec8229271072e0a0c12386d1016e0c72163ce9d1e7e3c74116801d03de519c56b917c839b0f640e680890615092e2828515109237520e6c3d901120e3c163918504861e743de824b039207341198fa71d3a042e09d82f3023e042a0e6c02d071e084c0e68f1c8497022412542c781120b1c56d8f1c858f00b404482b3071e06d412581c9042619bc0f882a51fd24534163822d1f4e35f43fe850520862124834931b1d6d0b1e73f8f59065a41a2152d1c10a2a410c4208dd4849701cc6b7422b8a660b1a044c23701123c0c15982e301123dd41158d4f04723d9c1188237032200a43fc879120be3cb48618e8084570acc11c8f67046208dc0c8838f00e601b40e482131e06372c7968e81045641a47bc879d05121ef499d8f7281130b8c1598231046e08e40c8838f04960724109808900824f1410583211d9a0f0c73782a51e1d0c863378797220a14144228d7d01863eaa044c2b3046e0e3c125821303920b8c044806d1a7208dc1058231047206441c781f1078634946ae82a5823e2a2a044c2b3046e08c411c819101120cd46db91850486152c9bb408984960acc11b838f042619bc0e48231047206441aa838128ba0c846f2828901120a946ed4321a29a022419082f51bbd0e061188dc286ab0acc11b838f0496084c0f8866f039208c411c8191005a20541218f31070a39da125c2e3056608c411b823903220e3c039806f04160b4c1e28381278a0d543378b8f0c22441c1c6824b1e2a0e446db43559e7a3c6c95a8de0866b08dc1188efe85c70acc1188237047206441c78599042601cc03782d3071600a41718dcb1e063cb47408f6f23de20f47bc82891ee50b8e1598239046208dc0c8838f0b32084c039806f071600a416983c1066a096c0ab83550cba0d7c5e982e30c22441a19ac60506fa0a241c6824b066a3c541c8ce6f107a3c62125d2b502ea376c6ef824b0f1d0e366e18e771e6e20f479d438b9a9e0e066898d251aba03646a242d3a0de49bc884934c8567394c1eb8f7107160e3c1c08ddd00de072411c8fa1056619bc0f88d7d1002441476682d287030e04729438983e235f21c0c38107ae0e241c5c2371e2d0e267b8866f005a016c0f888150462094a1c2cd7d245641a21c0c3d705670acc7ef437f878635bc07f928885670e3c2cc82c100e60aca1bdd0a301590ace1eb837b056608dc118837f1aa634f48308d4886ff0dfc3c782371ee205d478b437f8462016c821825320890dee1c78599058201bc1bcc3d71bb90dde39a82e987c60ba21b3c4a504690d8e8f78f2c86bf519c1adc1b71b850d560148f411e3e3794954817486a30f9492542d7839208dc16b434f87b2378a1a2c3a91a250b5e1a7834b045202ce1ec82331e7e3e9c6b78ff5068a091401480b310024c0c16b91051d3a3f5c64993151c810d3e114834686773e9c7eb833b1c810d1e119834706970f647bb4347909214141a343499ade390474e91d11fd10d1e1ec83459f4e0db479f8ff501664cb21a0c65d0ce23fe219fcf3b266a3a6219dc52701150c1e8c28ada85d312942fd823485cb141499b42c18582084a169c06d1ad10b0611b8e5282cb0b0415d816520190b161438bf68427084c17281ff87b20c1c0ff81c9058a0b4c29393e31fd208e47b98fa305d238f404587d52086461419cc2311e750ba61b6805b017e08c474c8f3b023e090c72542d380b63f4c7eb851502864dfc3d0912304723dbc7cf90951f3204a474a80bf1c710b1618381ff03920ac419c82b106760b146f08fe705a60ba2162c2b106760ac419f82d306160e9415883330ce6372c11c8dd3054a0db405f82c5010d0cfe6778ddf038a3fa219dcfd71bb60ccc7ea430787b20cec13085fd05120c1c79f90611eed0cee1ec81ff060e072419d828906160e94293828900520cfc15c8f76867f0a247fb433b85123f5a183c2891e390b1e1f1849b1df609842fd9153248507fe1ec8070810f021c6c940db9c423a048e88f728113374c0368d5c80e30724158807101b602247208f1d03fe3fa49bf87a30f4214148918f77058e3fda0eec12903b90b1e0a1930f040204a4121830e83ff33f400f849b04c20f8c298826f0bf217ec79f90d3034649148bb8e9c811300b414481ff058e02247f342c7805a0c1c044d37f0f3a1e8c3d085052246050c28a82c7003e08e405a8187031204a40448231275d0b1e7108e45058e08e471682312862090c70a42c7858e3882183c673051238f411c8f731f4604a41b68f7305863fb20ffcf191c1a050c9bf87a122463c8411c8f031e1e038e094930e81b701c402d81c9081e453418b83071ade03bc8dd80e31fde33f40128c9f2726003c1de9081087e07fc06d93e9092a4e049db85cf21910c1e20787f3229a08e4118807501de038c9c993fd087e124c24a8503077a0c1a175c43f092101c619d833f00e20c2c0e482eb05620ccc3398d931b9608e46e9836d058b04a4162407180520ea40e4833b067e01c46f18f771c824fcc3c7883724e210749f987952246033c17083411fd10b86298923102724c847fb407180520ea40e482b1068a3784170878f106e0e5c2bc82890be20f9c1078fe709421454038864b0c7e1cec74d939d1c7d0d1614483331bbe372c28a82b91bcd0cfe0e482b1068a0cfc1a3830a867f103c3f9914d1bc2))) (q (q (ReplayFast.packedGroup 6 0x9c11b838f042608c425082991e86144c1f58841208620dc02e805f24f604e411e8579022e0cc432086110ce6132429b8f568377144c1f541a99ad64fcc78c41759ae64fcc7904161805a05848c2879f103a465c79492b51b0905867ad917f1a9904fe7098d1f256a387a05bc3d91eee02dc09f83d904663e9c1c7807303920db40b086711fed058611483071e7e05363d1824327b904fe05b838f00e6072410983d91eee00b4013813f054a3fd43378f1d03e206a47f482671e7d02de05b816104520f647bb866f1ade053479f4161816e0f640ca8f76816f0f647bb805b016e0f6403a8d6f04663e9c114816100b6096c7fa802502ae3cfc32e912f15524ddc3d1831526890586159823301b20c1c7f49043108206ec7fb40b781060f647208f771ade02dc7fa94671e3902de1c78213004e0acc05b81cd1fd245fc7eb40b780360acc01384a1071e084c29b84c7081a101c9e68f1d004a33f40f792b502ea44dc8be8f3f0f1e08d409c822d02c2045408b8fa70c72421c00980b70aa61542060d3db0a66054493480c123aa13ea0e6d3db04c214cc0a880c1221505360fb81a8823714546ea404b860a046a013c0271d020f6402540db8bf2320206cd2d107c60a6c883404b804e3ddc025802701b6036411c8f67023e07340418e2100f20be4834814d0f3e3dcc40e8289176a3de206dc04b039a009c7bb8083004e388406c8d4f23d6036c1448f78839b009c7bb804b02e20e3c11b82128097012c01382371eed012e1c781c9004e07347b3804b040608b40138f7701b2009c9488f73005a01e48c5879d1e5a074478141cd871e072402581cd0407009c0378dca839b073401382311eed073606c8073004e3cb418881cd1ab2089c78541cd85e6048c03c814d005a016c18881cd044e3c2488382890ae2096c80f8f0c839b34d46aa91ef0512356a025c0831c42009e1ec8026806f16641058d3903e20dfa013c0370466009c02582371f4e080c0e68e9c8407009c01b823701b208cc014804100960e3c0e480831c820d240678c930f1e1e5441b912324e20cec20e82e0839b0e3c0e481cd0482378a0e6c0831c8100de0138041071e012c109819500820e3c10981f70b32082c1e1838f039208e405a838316f9009e01b8027046e3a7201bc0271a4a3a74025838f0426072406c803700da368201bc02d027e0a9474c82891d3d009e02580d9004e073401b8203046e45e2101c2371bc500de1c781c90426080c13b803704ba01b40ca425d80da0a4c6b540378a2a097401b4277840608c46f14203871e084c0e48277061608e4141838f04260724036866f1aba080c69c428380da351213bcdc3061619bc11c8db71ba6080e0f882ae839b009c0418086804f012c1c781c920d204ec3ce87bd004e0e3c02581c920d21e743de80d90106073410982331c5a042c11480831c2907360168083027e0a947218e3d05123902025c3d900963a74118806f039a08dc0258da11cee4ad473741cd809601cc69241958cde16641c7820b1a820a0a0a9c02d230a080c69c404b809608cc11b822900de3e9c6f182771e7d012e037804b032a01cc0a982111ade378c78e801b28ce0ae40e642478bfa09820a9cd6f1e7e091c6f1404b80de08c40ca807900e6012c6e1828b1b6d012e160819500f20364039802d058e090c8c2879d0f3e417c882881d24e6074469c8f1f0036012c32e9357279e3b540a9850309a20b7c78c42c79dfe3d046a2865d06bd0b060ca80d900e60b046e18db700f201cc145c01f0516344a160c28905823bfc8c290431e3221040dd8f20858300b403c801f0112007c79d82b91a8906560418195046e39020cac06f0106364c0ca80830462390215cc1ef2421065603980831c2a46143cf910503290abe00f8d7d050e0bcc83687fe84bb211c6ea42218036068c1104227803600a403c828b00923d9a06cc3d7010638ec74b838f01b20724160825d1ad20abc83490431082089a12ec02919264414422822781863f9206cc3d907ae3f841eb8e971ee208c479c823900de3e8406c8ddc844307bc0ba82872095080e3ce81d1803e48ea0e6cd6f004a3c747fa8fe91e7e31a41f185fd1b05065670681751a3505360168226811346140d192d481070acc04483a3074a0ea41d3838f029a084c1ec82371fae35bc7f78203010505360398d670a6e41bc20780eb26be12449c99360814301bc88c87f300fa1284039814d031a065405284c90142491c114822123360064155803e834b33e40e8833d05a502261ec81a501123dda0d2c3d9056606943f9840b0822103c9e684a101120e3c67e8fd7039a35bc014825d039201d49599217042608d489b82d684bb1fcc2078fd7223204e4037923f1bc63fa483390ef232d07363f9840f1fae33f42058411279a0e3c039806d039202fc6f1852704ba00b49e78ff4834b0f640e6804101120acc1c781a5039201d415c823304523e9c74e8f3f023e0bcc17a8fe9229a0bec1e0933f15810ae61c781a5039a010404482130b3219bc0fb820b050700941e18b8e834b0694044806f1bc506961ec8089034a08cc7d38adb04ef46143ce905f1d3a0bcc81d41a5839a02240d28247a56a3c720ddc513069906960e680410566016c03a8089058d02dea3380b68343144c15c40b7803a31a40f7920f0f221e3c8be8277034a) (ReplayFast.packedGroup 6 0x8c476c8e9304ca047c972428b851639ca06fc23101bd0a9611c802d00b6009c16982311aca3c4c79a8e3705270074049428b821e3c02008c14300210a160138fc685070eac1d6900484ef0f0c29b8cf901d6103c24c4263995632a434f425d80fa4672049c1ef235a4aa4049879e844f08e47ce408d811a009c7b6825d004e08c4113425d846e0902049c093008d089e8308f34811b009c7e28027046e023411082271bb2009c120801f1aca3a4c7b6802900f207bc12e8791008e033c0378ed884bb07440ed408d846e009c1108227011a01bc6ec408d804e376414c80b70ce617c401383e7041e321425484ab048235947b68ce51f8e00a40f790e50462185479a87111db2068c00f812b019e142c023879110be1f9425e808d03a109060138f12844f009c71b4221804e086e0368dd8842701b46ca4203804e3f120ffc02d004e47048348eaa816f02dc0138f6c8377007c0dd41d5828638ca05bc237016e08c401381d51e69076e1188f34829b05348d640b78c0a02da0ebd2930d3a12b43498572838701fc03e84ac834f01f400c41758cda0dbc38d851b0dbe05d40d38776837707c401691ad04861e743cf87e5103a48d440a85af272106a632190c904ad02f68ab87db22b902de05e80b6834318540cfc26303861cd20cac50b0f7502f605e80271f9505d633681d682a34d8c7b340f381e63e7209fd181054103ce05a93391d9503a60138f1b1f1235ec7a78e511dde3ab40f7801f0052068c06780790ef206fa05ec3e7004e0e3c11c80f3046e01b41e18b9b1f92082c6b280bd01d2184c13187350d6a16e2079c239004e0e3c11b806d07862e6c30880c101d3082c5c9806f04163e741c18a8b06462df2060cd65017b4f147c481f31e0902de0138dd8816719c481340838ce23fca038d105229501762fa8366809719ac0dd40378956012a013c037004e0e3c1d383a91a9e01cc1098043846e0d2a01bc027074e020c1c78037008601cc0e4821304660f640368229046e096c0ab8ff5004a02f432e8aa88087009c1d48043046e03a2021c027075200dc6b8865d071e0e9c69c821307b235bc6b9804300de0d12021c38f049241743ce87a320be14141979431045e505a01bc027074e0e3c01b8073042608dc0418027074e00dc1c780730392084c11983d9017a3e9c1b6802505863fda01bc027074e0ea41598083071e4ee464c8d6d22de346c01b86050be20a24339823700e235ac6b98d390a6e19c4289918d0c2a08e43949417053a0b1201bc0f3004f017401b82f9004e00dc041838f008608dc059806f0392084c7108d4f23d63de2059c05d006e372a013c03700ba0acc01384a10086083c6e54043869600de02e82b3071e054401b8073016608dc02140b3806e01b409f403782a20acc1c78037046e08a405b80b3039102f61428fa681670d1c05940b7806e08dc02e806f069d00de0a8805d004e0e3c01b80b7042616641058679071e16641e1866f171e07c49e28d38816f0acc2508083071e01bc11880bd07d208d40be85370472364c0608175016d05f6250860b099100de0a8838f027e01bc10985990cde00dc10583c30bed05460a8806d02f905460a88237032a0acc01384a102fa0f9c11a85f90bf60e3c03781c902a208dc11993cd01060f646b78fa719fa00a406791b106da04a43ca91230676062c8699190832b020c1ec8e4082fb054402e8237069d054602e82b3004e0e3c0a8807300da07240ff834f053208e46ef82cb0cde14541f588490a0a09c40f88db682a30acc01384a1071e0544037820f03fe0f640ca4175a2fe344a0a8c027027e0a6402e8d131b6e00a46f381a11bbd04fe02e834e822f022c7d340c19b7a36646e48d1904423e8a05bcd171b8e36ec1108f9e80bb0e3c05b8605046e01740ba805b00ea0e3c1598027016e08c409f8f7b03523dcc05ec4a10a66441c968929102a20304391811702fa02f427d8471033d06a602e813f0a2606a41f581cd8cb23de20d4c02d00b62104821815700bd017609f8027016e0a647b980b7046e0e3c02e80730426072409f802d0362470428a92e280bb016c03a80b7004e0acc14c813f046e00b4250838f1ef606a42cc866b04160f0c0e68841208620dc02e805f24f604e411e8579022e0cc432086110c1e13242659447171906a601380b7053204fc0d48f73056612849e680831a9e3dd47108cd722fe3dbc29b84c722720586264918d0d7e101c0b041cd87d6144c7b941a9846202da0b0c723248e1a7c00982cc827f02dc11b8605071e04fc0b0817580e60c6a0b0c13f016e0acc013823704620d040168161230a1e8c3cf90430a0a441442083eb02ea140c83091391e1e076c78f41619e823bfca338d44827f009c05b802d071e0a6409f866f02c201cc11c823103920a9479d8fa3230a090c5e74161827e02dc0138299046e08c40b0802d035105860168161230a1e7c8219105108205d42898dd482c3351477f81a11e85054e0a69184827f02dc01382b3053208dc041838f042601cc11881cd0ce204fc0a9853702c23fb20a9c0830566009c11b813f094244e42648fab248e01dc7a1815304423c820e6c027005a08dc1c78213046201cc14c81cd03533cec8c2879f220a06a20e6c237071e084c039802d039a46143cf9043220a21041f5851302e90736016821b0566)) (q (ReplayFast.packedGroup 6 0x469a048c66f0711018e7ce8dd904ca3cd47b68fcf1f8a3a4c1218062811b004c07b40718cde06c2031c12706523bdc414404d824e43ca024c0791892311c879403f8942083a017c4a122e9004e11b80271eda00fc009808d0472013410180b7004e0e3c2f88049047e018c06e8f13004e3e74017836d1f86359492e8029003a02f2031c5f107c608d42518673190a0ba411c806f18c6439430a83770d821afc35a83c1015a02ac2f285ef280202e2024c013011a08e402680b70ce617c4031803f004e004c0468239009a02dc3398203071e17c40378231012200b402480a505e201c48c282430f3a1e7c82f881d042a068c69d8f2509fe3c8a038c02700e23c02052c07d254e45ac0c683cb095612a481f8c6304ba4684155869f0b0606a2038c0271e923d346a380710215024601380c71b7100fe0138f6d002602dc046802704723e74026838f0be200fc11f823101223b6479a8e9306da17c411f823105d20c341c19332812317c41f182350ce632141748409047201bc0758c6321ca18548c0837a807f004c05b808d0472013433982030be200fc031c09100ea01941f3820f190a12ac25480628123004c101802704723e741188fc7004e3b6479a81951d2500fe0138239071e01bc118803f1bb201260248284807f03ac03e825d014a0ab415586ef05ba00fc0d381b30a9e179a024c0271f3a038c093802d028a0122026c013016e19cc04685f1047201cc026806d0532487c05d84ab095240fc031d0e5027e1852026c01300e608e401380dd0462086c013802f1d2600b4013813b009309940fd402f804e3b62009c027071e004c01784a10532083c6e78ca3194236e40248091018d0126250820f053236e46e78073017e36bc11c82131f3a0a1c1b6812900920e0c5574049853a1b1c39484ca805f009c7b680271e2608c42f88013005e0984013838f00c6031c107849f04723e740a4830d03de01248018d071d563d341d5833305e6082c1e28b6e80930e3c013802f002608c42f8826100c6031c0378239029207bc107849f061a3e7424e8439009203a4199820b078a0a0c0268b87083e3a9a074c27f04f20ad415380fc818f009c68a8df11bda00a427f8071875620fc3cc93f280c708c42f8802f04c2009c1c7806300ea083c24f82391f3a0c340a4807103de341c7558f4d06660bcc10580de80e3009c017823100c601d4107849f071e3e74186814903de01240b5833304163a4c026c333071e01341798a87023e3bbc1d680c6809b0ccc1c78ec71e9e047c1d6804c80930e3c013802f046201d40a481ef1f3a012465c8cb71cd20714700820b173601361e18a8a80930e3c013802f046201d47ce8149005207bc026801d009238246548cab267607143df807101d1013673d8ccf19a6385c76381c500f2048c14380cf173601320a4c20f093e0c347ce8c9d193634a46a381c505e6082c06080df9736031e1e18b6e80c708c4009802f004e01bc68a8dc50052007411c8da51f3a0b4c0248d94805f0884009c027071e17c402d802d00263c141308f8700c6128411a802f1aa200740638f83209a45fc76580a11c45031e66d8cd9012301d411c8231094214dc0638161248900be2508f8719b6336402d80731d9602fc11c8231028647047118f9d1e5e1e743d0801f03a204a414381a30fca448c03b81b925921ce407a924703ce3e0ca3783590992132c9768483005d018e01380130be209847c38f05005a016c742918b0f3a1e7c3de881d00c6354400e84ff1f0608e47ce82311e5e4cec0248ecb05a6388a031c0731d9608e47ce933b04623cba009c0270026024414c806301be00b402d8027037602fc0a441bb805a009c1c780a1029308c40dd81491e4506ee01381bb230a1e7c40e84ff1ac906ee0138d4722fe385a0a4cd751e920a4c72640638532009c0318f25046241847a640638532016c0138073017e08e47ce80631d86383c0a48f2280c708e4118805b053202fc03141498a220772031c02700c63e72048c5f10026024413080270292037e6bc8f2520060eac06f4149802602440138231044e00b401380e323161e7c40e810f02173d2427f8d4681c7009c74940918026009c03982391f3a038c00890670f420a3c118809120c20a2a071c02704723e742f8826100e63aac77681ff0276047c118879d06863d32048cec71cf64c7c7a4401380b6009c1c7810b0532004c0488075018f030410584a10be214dc13b84c722721324206814917363e7414e8b6315160c7c18c8b7d0462031c5b74091804e46f4039823904623e7412080632026393c0dd8f4c8027042c02d809100ea4f34250802d004e0e3c29b84c7014244e42648407081a1c8c11892470026184c16690d304c6331c669829319390246339810b0be2128411a8299005a009c1de91bd01c63c947278073202e3bb411c823106ea3e741c18f4d050e04a41218bc1155e2a7c0f380910c7a17b2071c10b237a009c039823904623e740318ec31e4e383c044c51703b9018e0138063003e38da031c02d004e0224833879d0f42448c07181a304861dec03180772481038e7638e1701c63d52044c02d004e04e40a187391d8e01dc044410b8216016c03a82a5021717c4130802700e60abc7558eed03fe08e43ce8f9d0f7a042c1188f4c855f08e401380730022419c3ce87bd1f3a) (ReplayFast.packedGroup 6 0xc2204bc36d0a2a038a041c07d095212ac1ef8083012e4a9c0c692d325fd003600680a882930e8c44c9328801b08e4006413f86de19c4071411b84623ccc0d1824327fd02361d9866f01c50036006808c817b34446af8fa31ece348c0a88d430cde051405e410da3520f7c2f890a90ce6046a078d1a901670f7c2f886730b0e4fba04bd1d522d20c22041c3df190a01f407591a1233a3e3c155858b035100d601c910f08e60e82006c0912766024400681490462025c00680f123520f7c04885f103ca020c01a820b26520f1c0b0810d17222e3c5b7807101663afc28f875317120a345ca4083801a03c4048917102c204fc03880831ee903c6006809101e20526325867302c204fa08dc5870296077c11881a88223024403a40f1801a025c8d483df0be208c40cf861503ae00d685485870296077c0d4400d812246a404b8039029608c497483df0c0a0df408d800d02224c5c25181490b1e18bc2a78035055a0214a0e400d823602448d480970072052c10592e907be18141be806f0706044498b800d094605242c7858b0c5e00d434f9071052213b495883c701e21bb4177414980724cc4887411180de02448d480970072052c1058110823702448d480970072052c118811b00de052208dd1a90072046c0a5c3df0b0e4d241d0870728c1052698b83872826082c0b08383152a2a1c544807102b23afa08dd1a907be17c40eb81a0812f025c339811b0c9605ec09fc23107ae37747b882532851046e04880970ce6082c8d484a700de0442080d2e9007212a425383df02023e3c6fa8a47078e11ec23692fe822314fc1c1817b02962dfc085c0b502b23b9a080c4a90956129c0e191a1283a153c9e040978c0a0df41ef85f1190a46a425484ab0122040408590e502221b143619149012d04468d483df0be23214302837d0216129c7c7854902d5042e302837d02020f7c2f88c852352129c04882310c2a042c08d8f8f0d7e1b0415093f1012f082c0bd8111076601c45cc8b69012e38b471d8e2103823912088cfa51fbe04bc71f410b8be218548d484a707be024403781110d7e1b04150813f0a7e0e0c105810b03e601c45c08ba316d20c7c9cb410b8706042c0f78149204e02cc0e98fb082930b2477e8ed316ca0c7c5bf410b9f223d9c0978e2882030f7c2f88c852352129c302837d012208c40858149020245840ba858b1f1e1b14361914902f62a5454281950cde3d9c1438e20832b00746f08f3d1eea38fc0c3c023012505ee9e281f31ee905d61ef816ba19205ec31f416187ae3c1a0a4c10b04620f7c2f88c852352129c302837d0122185408d8f8f0d824fc41058148829740942008ee682932ae41eb80b282370f7c2c58551035e06a2085d1a9094e0f7c048806f0216184c08886c10a7e046c09fd0a90b0e09545db93488237082c55c807101663bf40a58a8e816701c40598f90822312ac39a410b8be218141be80910c2a04048b083d71b0e3dc49438fde82030f7c2f88673190a15a42b28f8f235103f61b780e98a26038e656827081c30a246b540dd85123f9a048c06d012102de33783af2635024605b80dd03d60a2404882391f3a3db47e38dd91d2608c40878f3481bb038404880b724c20f7c7b68fc91e2637647e281f101c63a4c11392611f9207c406e8fc724023f0c0ba8fce81bb048409d850b01b9038e7b685f104720a647ce8fc7025a0db40a1850b030e1f743ea8505103209c413484dd0c96518a070c09100e63b62061c7d70faa1ef48218f5e81730ee483b4091816e4984039809106f207ac11c82891b42374c6ef8de11b5a36dc6e58515027a07c43378d7d26864c62048c0b724c201cc04881eb04720a2405c80c31eea3a6c7d28fe71d76047c28a80dd989a1f5498c40c3851208e40f5803301860e8c1d79077083a037433780e10276038c7d1836d234e090c19c40e38276145407e886d0fbe1e947cc80610486038a070ce9901d203f440c87fc81bb3dcc9f68f671d023dbc28a80fd0f8a047c4318e210f7a47648dd40c3851208e40f580dd01c204ec061884310821ef482191c500c2001c1218109023e038e1188f30818719bc06183eb0a2a3fb2070ce99049603a206ec289047207ac7818f731ece3a0411887c31e5902e67608ee11d923b7c0f8866f002248b412181ce812302dc93080e1047201cc05b93b500660244a0980b9240203741d7810081bb038c421884910821ef42829043020a03a409d80dd021103a63378e6f07123a22071c3d71fa24b1c7b840b9817203a4092884b0fbe21040a18515189a061c744836d1d01024603980b7276a00cc14c809101730e8c83b841d024a03f44348505020a19bc1eb8fa107123c5a048c29900e64ed4074884b0fbe024478b8f191e1e02e4781409180e602dc9da829901d2210440c88490a0a17c451f83df0066038c1dc9077083a024407ec1430a2a136a074c3d71fba046c7b840e3853214ec28c80e3109221042829043103203a4048cfa301223dca074c5f10286018426e823d0e76192405a8383166a044411882b681c70f5c6ea8f7081bb001c8e240bd848648b205bc0b70026375c118801300e602f40e440c782522aba05ec5f11ed63ccc12180bd1f720a2411f8fc11f6e3a441ba852b227d02f60a180610f4614141008fc0817314840ea40b780263eca052c2430286)))) (q (q (q (ReplayFast.packedGroup 6 0xdd403680270a263efc7d48d7107c2053c009884b0fbe3e6474f931102a1004e0138fbf006a0f840b5867107d605cc1d18ff12562161423a842d04f61ca4009416ba5d234120b0c0e502360dd4338851301c2003409b853f04720e0c6f28fa902862cdc0b380bf02a3390c0948ad8826f08e4091411b81ca19c4070800d0392046c39e813707c2053c11c838302b230f20a7cda70e821c1c11a413782361cf4072867101c200346d6824904720e0c0ac8c3d22da2f4208dc0e1001a3b92033c51300cd039609b811b01c200347bc873d1d92039411c8383016a30f43a49297166e4bf409e8e8082974ac4446841d09b104de00681cc82370384006853f02360392091c383016a30ba072c5131d923de439e80e5047202d2033cc7b01ca1d1c3a491b90e8243141b8836905520d8460a868f0df2019c37a8b45088204f40bb90f9004e2974412847d090e215463688a318cd046e006865902d1043611c8fa881e70914079916d187a04dc108824504b22f82081c6590a261cf431240f7804e03da074c0271ed5038603780e901c23f1a07ec1a3012103ce5f091b917a1037e06f915081c303cc07e865b0e7a03a46ec823704923c4c0708f350c4608bc4498f9d100e50c207ec0e91ed903ce074800d1f9903a6006823701d201cc7f58f731bbe196478c8d6b03de2b42074c237001a03a432c873d01e601cc11c810d0206144c6db8dd31a260dbc0f780e501fa14dc1d88dda820708e403986590e7a044412481031ab9044612480231da904366e5823701d2196478180f1066d03ce074810506f208e4124865901e6040ea188101a71a1ff2079c3d71f4103c612682f7221903a611b800d1bca00347bc8f1f0ce201cc6b8802303de22b41188f4081cf00340b440e598f646e461740e1849a443406fc7fb0c4503760138f9a817b038c11a40b387964fba01dc3b7007500d61f0803481270edc072403b86ca00ea048c65b0ac5023615f82bb04ae078a041c36f184d003611b800c80e32d2c5a4874b168d00f61ef803300c60ee401e80e680cf31dc0338c7d0eda30ca033c7670eca1d7c6184065986a495463e87511861018e36c92e6809730e42d98c36807f11fc1e340139876310c64580670ebe3102006c00d00263ecc2f883df007e012c339858726924324139404b84720034048803f0182082c2f892dd051246a47ce80631a5235e46a8804b1a2a08c40a28d4703ca5034583824316b243ac1ae816f2679018e0068091007e17c496e91a9009608c40f28f131f3a01940318e93024638da031cf9d0182082c03a82d3078e018c00e807116de0bcc081917d1b890196060820b00c901c67428e7b256a3692032c265150d012e8d485f1007e4b7411881e5001a012a01fc03f235201940a58039021901968d484a701e100fe048800d1aca08e4006803f1e25018e0c0940a807f00fc0328231001a018a032c00d235200fc11881e500970244060820b00de03cc1c1826516d900fea1d800d007e04440258231003a3db46ec8f35030e38da025d1a90956129c00680910182082c2f881c30462020c308804b254e05fc8ea8309055209740cc80eb20e62e0c7e7404b87be0b54253818d029e468412e8bb71f1e0aac2c582d0807f46a40068f9d012208c403784a7018200fc0328100807f00747e38f6d1f8a3b6479a8e37025a142c1b681a3050e033c0c5938903710036006801300e23c42006c09100e2004c6b1801300e2003401f801d0c0a0df419982391ed607bc6eb8f9b0046046a01fc07100263c4411c80710122004c6b18013001a01c4144801d007e012c04681f30766024c7bf8e8324223732046cfad1ffe3a946f58f810462043c7a3404b802601c40068289007e007404681f30766012c049c66f1f72004c7cd80fd1f81012e1d98f7f1b9a3194882884500963dea046c01d1bd63e04011823103223d1c0498e48807f0244009800d00e2082c01f820f0462079404681f3076602cc7cd83c31e660bcc5b740b3801a00fc03880131d210236107800d007e08c40f28091002601c41058fad1e8e3a947c082f303de037a038c00d051246a405982390be2024400692dd00e208c40468289017a34fc6908d351a6e34cc0878d0e817b17c400692dd00e208c404682891e063c642a58e6f1dfe36dc911929c80e3023400685f125ba0a24048823100e234fc6908d351a6e34cc17a806f1a5d01c60468f1b235217c400692dd04620794048820b05123c0c9e283b300e1023611c80e10be2003496e8091011a03741188289017a344c6b58d25021e3512070c091011a353a06ec5f125ba08c46a780e11aba34946a282f500de34c2046c239011a03741d981f30be2003496e8231003a0a24074866f02a2058463292b50f1e39dc6488f3a82c3377c07e8de682a33cc495a8dd281d30ecc0f9801d1b964fb48be40dd8be2003404692dd046203746f08e9b1f4a3dd40878f3c811b17c400692dd046202341d98150811b46a42f8800d25ba08c40f2809104160a2407481f302d601c6037838300e202340ba8097280e0584773417587063a647f68f3b02b20bcc5b6408d9f563b440ac808c82d73d9c7bd8f2d1d023dcc28982f316e64a7c037816182b22db2074c00d05123e947f3817b1fe63dd41b7867101d105461448fa51fce3dd479e8e9b05ea01bc77040e38e1a) (ReplayFast.packedGroup 6 0xec498d80a9008a3b0204bc013012e00340ab8de51e82008c6764097802607bc32e8ad106b500fe01d8013071e00e405193c50416025c0128f3f1e3a03fc7f781a30cde0ecc0378caf17562e3c7718ff50aae0f1c5f9803f1746075429080b38c6a3f8204bc013001a066406680971dfe3c6c78f8f1900de3b0428a81731092141499b82391e1d025e009800d03324f140598ff11fd60ecc0378ee5012e0432059c013001a06649e281b71e7a3cec0378ec50a2a02cc0b940cd802600340cc93c500de03347608bf31e2a058c05440cd80de00340cc93c5019a3b945f98fd902c605a2066c06f001a06640db816f02c604c2059c8490a0a35f411c8f30814700ec009837d01463cfc78e81ef026606dc7fa91f71fae2fcc0ad40a38026003405980cd23c20edc2bc806f2562107421980a302063bfc78f8f191d824be428a888d11260a3c4039307266e0f5c7378f0f1e2e1284397859282070edc958842d23c21614006806f07c24ba4081827b0e5210340a78239259a04447a08feb1dca3ea417a8e9e82230e0c0db8f3b1d8a3d0c7988e7705961cf408f8ade820700340b481b702610336059800d0026028c0668eff1e3e3c5478c83b10a1a0fac424850504723c3c99b806f1d81033600980b3014600340f781110762033400680a302220ec40db8f3b0a1a0fac0818f4282233cdc0db8fd8819b06c456980d700de3b92059c00d00b6004c03792bf014605bc0598f1f1e2a3b0412283b12636212428282011e4102ce0f781b7030a2fcc77240a3801a0d0201dc229019a08c46f1801300763fbc0fb83b30cde009478e820b003a2e3c03a917d1ca60f1c29b81391746028c0ea403b846200ec1148f1c807703341188de3004a004c01d81331fd205ec05981111fe900ee0098231019a394c0f7801d1bc633f41be83dd0076126c430826f28b23fd2066c2290026054410593c504620e3c0128fef1e3a03fc33783b3175601bc5c794050aae4acc01f8373174500fe1e3803f091611cc5cc8a19173e033406783ed084e214c2014151845a08c40098fa707c2016c0128f1d02a207bc7fa865d03ba3fa40bd836f0e7a053c61e806f0705077603792bf1dc62fcc7eb41db868236dc78c8f1f1e42044639e811083af3fa4081817a82a300940a88de283ab3fa4289817a839b0dbc67d419590c24afc6f141859bca4afc7ec417d801e1d140acd07702c20f1a099c67102f5031e1c180c6814f08dc118819080bb09348db81a327bd01161ee849b046a17cc02e8533014e3bec02240e583de4fcc072804e81fb128412f40e985e604ec8f1879d238a002400381f88127128497786b3017a0c241f48697002d023e1f184350b0e3baa032c3e5007210bc95f80fd20e1004e6a78013001a0d2a022c43523f1010e1f0803905f610bc0e6808f04520e84382858d0c05004e02180e91e06024c7bc83d71ee20f647bb813303a6058c7b98f7900de3b2428a80131eea0ecc0c24013a282335c0b18f731d9214541f08f7923c20edc2c292b1085a09ec34787290dd63dec3a082390206004c39e815907061dfc2e68b8500ca011423b8a408267024c1f0801d07ae3dc47b781951ee601bc76481331d02128411a854102f906161f581031ef504ce0c28132832b3dbc1d880931ef20f5c7b8806f1d92149c0ca81d38cb23dea0cac1551e5a068c1f5884320be074c0ae819483a73a04861813281270f647bb8093041907461ee912c81270f647bb82311b96008c1b18f788077024c01d41cf85e2484a0b1c3e10146073402e81630e85061628a813d023e06120e6c5312269061e36c81868397128492340bd86121c2c05e418581ae06143eb87d90f7a44140848007278d07166f182371b6d03b61ee8207086e0eec730803301da069c970854e838304b428581c08387194415e41c18286072c85241bb83e2155400f9214836722bc18183f683633fac2868fd8835f0f7473041a98cf6003433c41a1804e375a0aac3dd02a9067e1b581ed04d1066e32b80c4833319743378ff0832b0f84250823520e24bf411e82f1044a087479640b9806602e20c6cf75075e3dba0c3c6d7073d05ee0bd8ff682ff009c7de806d0302378c12191cb245a3fd40f8817e830319743378ff502ff49847f7403d83fa00f20bdc3d91f9d02ce1ef85870bfa02ca061c11f01864c620bbc78702eb394c9d4416f9d8a3bfc1678f3682d701b49308de482c30f7c99741518bfa094486f40b3816609ba09bc1f10aaa06f208dc0cf002903f62a683a081e71e6c8b140e58192464a070d46f251d0166521819b00b1019e09d9318806b453c9a1808a8027004c7e3801301c200d4295806704723e8c1c180b501ca196409b854101e64c4411b8ad9046204a47138e1b01fa3842079c03501ca196411c80131f4608c419f80131ee5039601a80e100ce08e405a838300263e8c295800d1f2a19c409b854101ca4c4456c81291cc5039675e811f15b1019e0098124806b004c0708ede802700d4009800d1f9a3db439e865b06ea08e407981da806b038476c801381c20034072867102360dd401380130e7a019c29f803504720e0c0798c3d0e9245b494b9071166e4bf4118813d1cf100d629f800d04720e0c0798c3d0e924a5c59b92fd04623672009c0e5023619c428980e1056200340b080e7026e150411c83830ce2)) (q (ReplayFast.packedGroup 6 0x4c0368019034100d6009806d003200d41bc8019002600946ed80731b5a149c32e80410472374c1b680b71b864cdc99a88031b42448c053930b010d012e0258019004a0034009806d1bc9012e009806d0086006401286051bc202dc6e1803f0389010e009806d006b372c00cc025046e0094006803500320d047bc4035803219740e94019806a00640738024806b019c00c80350086016c012800d1fd608e40a18fa906da469c1188156806b00640138025001a004c01a92011f7d00d603380190086126c012805b0026012c019815507ba018c012860506fa00347ec81570a4e08e411a8fa905da00d4721404b804e00940068fbe808700940068f788033012c00c80670026041407b92010772010c092404b8032019c012801300b2021412482390096023c1dc80431f46453c3ff905f221a0ce2047c0271f7203740a193e4809700940098239004e4804298914d01ba38d41b6914f050e04a48d387ff027620ac0258e90810b009c012860506fa3dac66b81d11ee6050c05b91cb1e59016600c8067004e0094302837d002633147888f0303a20ee40218f18803300640338059020a03dc1eb8fdd008642941d1904310824c6c7e84059803202a408280b701ee004c01983dd00b20eec1ce857928b604c202cc3d71fbe00fc79c401980ce05c402d8025001a023c07680f1003208e402c80b704b6055c1c180b50a822f3202cc1710a4e025a00cc01300660eec0c3802500b618141be800d093605541ee825b02ae081c1ce8437086a15e42c2854f047208d413d801905da1ca404292cd0c1201647328bbf17be2aa41928f3081e3009408680f11eea3f9c11c8249214a2f3c7d240f1821a03b4078805b004a003411c811107d6210c424905f0a0a08c488681571e62453c796411187460ebc0c680431fa50436076805b004a00340aa825b02ae05c4012823903520e0c05a8bd081e305c40128527012e3dbc7ea8155007e3cda076c027004a3ed47b582390a4e09247cd836d006a469c71a813b014e3a42047c067004e00940098f111e2a3c0c11c8f0f011e4c6c1d180431e3205541ee8eff1cc24cdc2bc87fd10364be2047c02504120cd2033c067004a0034772808f00ce1974764408f811e019c012800d1dca3b0476f80b71d8a03c477340b784620092047c067276a023c05b806707ba004c01983bb073a15e40128155004a00347728ec11d8a516c76440b7816e019c9da40b7811e019c0128155004a00347728ec11dc23b1401f8ec8811f0724033c0730025012e9b99364804b0f64009834b00e63b8c0138fbd0302012c012920100da3fa40bd8de306ea08a40528f3e804b0f6400982d907b2004c1a580731dc63f5c02580271f7a060403380b71fde0094114926104661f7479f8ff505ca3e9a033c84b0fbe00961ec8013069601cc7718fd70a4e012c0138fbd030200941198fa7011e019c04583dd1d3a057c720404b87b20d2c00980731dc6009c7de8181004a3c740768fd724020ee40368fe902f607546f1814300863fd493080b91fde03fc0258fa7045a05fc79f404b83e20dd40098073062204fc091838308ea012a076c3d900260b641ec8013069601cc77185271e3a009c7de8181006633f41be810d1fde0eec9308ff50492010c7f483dd073a15e48f4945b0c423a7479f888d01da08b489181171c8104361ec834b002601cc77180271f7a060405b81f1109214146be81f5061d040e3f28136819b0d440ae81cf25f9028e8a792270ff9023e009807302f614ac2a081228087145400990a5028609243d187a111220a3c310927d09b500fe0f880a28077079c952401387b2009c01d8d630076009c7de8027007600347df803b0026009c01f82371e2100fe32e8027036e08c4799403b807635bc01f803b06fa010c11b8d131a7203346b58013001a35c432e82490462023c6a240cd801a011403a403f807600fc6b740a3834632ba01fc03b046e00346b8801304623514122803f1ad6197469c808f81be1cf46b9404380764eca01fc237001a35c400983d71ad205546a2824500de34c469c91511ae641ac3fe8200807700ec009803f008608dc79f8de304862eec3d18505026605ec11994311f4d010e01d801301463cfc021813303aa05ec0478ff5019a2124282806f1dc6040c8fb8fef03ee198a081c013004a05ec771837503aa04cc7eb854101ae297461792ad02f103360b983eb1fde02ce1d188b8811f3fa40bd81d50266075c122873d07d600c41d1814a8087028c01c801300de3b8c0598845220a010c7f7814903ee4acc0278fd7019e39048a68e52808702cc422883b002600fc05180431fea04cc0378ee3004a00e4974805b06fa159c2c391f702c207740ca8fd7083a10d40f3852701ae11a436d85e70ada1a7c39f808e8167004c05180431fea04cc0378ee3007203347f792b307ae02cc7eb40cd80b647dc0ca80cc8087028c0378ee300763cfc01f80130cba010c4248505266e08cc7d340438026197430b80a300de3b8c01f83d71fc2010c43080cda6363f5a051c237007d025e7e985151db500fe01d801306fa00fc04b8f3f1e3a378c12181ef004604cc40a40978026003404b8db71e3e008c32e80a3278a50ba051c0971b6e003478f80130cba460c2bc802302ae017c821884103b6028c78a83b7228d028e0068f1f0cba) (ReplayFast.packedGroup 6 0x17e41fc84cb0d3e1af439386c1047640b405640a380b6020413e83df0066018c04592610096110406281670a8206a40c7817b06ea14a459a8b47168a40dc3af8b4881174bbc05f87f30116129c18091528103073c0ea80a301020344025844100b61054033851d02560ff488080e102d207f4116803513da090c9c58aa121d6489493440a38102016c0e980670286028a040c313010207520ddc08703f9020604083a30096081c24d83e304c209bc10e92611cc2010c01a86270c6e291412181bb01da2aa4119812903f9081e02582070882074c00c8511083e1f140b485410169081e93082128103012c0409261040e087624d83e304de086e00c8035004a090c96d4207a4c2086a040c04b043a098424d83e304de010c01a8a45048606ec076823303fa0db48a787ff20be40ec103812901a21104040862b15c201544fb421d8426086e0e98d610031084e06883df03a6010c2888a45014a4d9c0b440a582861284137803504860294916836d03e203a60fe823301d903861b6871d1cd902d69b292450d7e0a5c1f88416815300040c240a3888214ec28e81cf082a03441fe8a4d01c22cea045c3e3094e099c12f4045816a068c0d84001808a000402c408586da048a01fc0b100c10006220805b007e0754042803f03aa028c0e7804b0a3a08e40fe808b0fae1f54028904320b60004054403f80b60f6c033803f07b6019c02580a3039e0924109808f0c2e110402d80e9045208cc12d81fd06da020407b40a38146110402d821b010b019c11b80848437012c051823903fa0db4124851d038204b472581d302d208c488a8237006a04e48e580ec8147012c12486170882016c0ea864f07b6019c0428233045207f405180348337185c0cd40c582760312071c07d022a038c953421587b63b8a109c04100b6011403a40a9800e015a022c045046e009c0228023015208c4897879d20be03b48a8803484233c648a88124841f43540bd40a980b608c411b80b120b202a2104c3db1eed01160ea805b088205c41ed804483c70f6c0ea40e5803a03920c7d073031d029e11c80a6835f0b6c3ce418fa1364ae4056414b86da09a206fc23103d90216022808501bd03ee14e86c10d8e4b3207bc169010e00d2042c03f010a03a407b408182e2034409489e3153e020407d4123862205c409d811f14da43dc54f40f781da075401a804b0472068c0fe8091004903a6042861701da00d4327804b28b641842bc91cb0032050c1dd81af03a5021604280e784620752042c22d03fa185c327804b04920db40e191a7003204e40a1813b03a605a4042822325f903160a1815a807f00fc06281d081bf05c403a40c581be08dc11981fd0296092430b80c5229e1ff491382290245037e11b804b0c2e19d411981fd06da039c06f8c5c81cf195c12491a7027204ec88c8c5481bf195c124823303fa185c094822904b62aa201fc03f03a1017e0c7940a807f017c021804b01da00fc06ec2310069017e02180ed0096017c0ea4087823e03a202fc1f10cae017c000942e80bf07c41248657010d0116033805900be039c0e88073072603740258249225e1e8c4488044818308c40a440458c2e450402280250182074a06ec23700e6185c64b80f101ba011412480f701be075a073c07310c2074401386170c9e012c124912f0f461414a2b80ed046607f4049c26d06de009202fc0730126017a054c0e7221a04ca04bc1a3012203da049c1d10c2e023c02581e3012e08cc11481fd012602a20f1d23f012e08cc11481fd0153008c01a80a902d1025ea3380ec80bf07440138023041208dc04b81e3031a458c3c7904300be083611880b08413009c025912f0492025c3d182330a0a07f40bd836f0cb609b204bd467016a025c08140df8cb61cf406f8231027d030632d80308027004c06040b1802602c2103c01304c9080e0098d028403004c2dd41ff802640720fec0131f3907ee0098ea683f3004c77841f780263ff20fac0131ea107ce009901483db004c80341eb80263e320f1c0131f05077e009900083bb004c80841db80263bb20ebc0131af107560098fca83a7004c7e341d1802637620e7c0131c6d07260098fc2838b004c67341b18026385a0d0c0131c9d06660098e54832b004c72b418d8026388a0c3c0131c9906160098fcc8303004c804417f802635fa0bcc013201d05ce0098ef282df004c774416b8026334a0b4c0131d25058e0098e7a82c3004c757415f802639ca0adc0131d55055e0098eb082ab004c694415180263a8a0a7c0131d09052e0098f888293004c7a4413f8026351a099c0131e5d04c60098f4a824b004c7a6412380263d3a08bc0131d8d04460098f52821b004c668410580263fea081c0131e4504060098d7681ef004c6c040f3802635d2078c0131aa103b60098f1281cf004c78240dd802634ea05bc0131d8502d60098e0e81530934179937700bd025e01180f3225d023e0098d64810f50bc135800902061ffa042c3dd093608d2033c0131f8901660098ed88097004c7b6404380263f2201ac0131e69009e00980731ac900960098fce80333ecc009c027006a012c00c8025001a004c0b58fbe806b004c012806d00b202dc01a80430cba08e400c800d1b86379c6e9815702024cda02cc01300da01cc00c8dac806b00d40098059240201b400c8dde80b3))) (q (q (ReplayFast.packedGroup 6 0x39c051808903aa08dc11c824901d6097415480e3027201843ce87a120be0a3c06292771e8500860158011009a012c0518021045a08c40fe81f303823b8a010c1d500b60044015804d00ea012c0518239046e07f405d809f0796008409281c1022d008603e8001221a472c830878502721e8c071905b055200848ce81a701de01542a78e610209013603e80a30002030c253911503da046409c8231046e0172008c001002201341ed80b700c6030c0f681fb029205bc11c81ba80c7004402683db016e016c016825b0146012c124815b00c6059c0ed812114d902de02580a3000201cc04480c303da07ec0a480f3047244bc0d781fc811307cc05f8237225e40f4108404d87b6000402680c301bd0136008823103e500460f180a3009600443ce905f000208e40fe804d03f64d5c0604011849244bc90291a302aa01cc008404d8096028c015823903fa07042678249005a016c3ce87bd20be02240a28127009a01dc02c823901d608dc118919d04b644245364089846e08c40af910d02c500ae02580d50c0a022406581fd005608dc04fc0a3000202dc08181c101863c62015c0d50112032c0fe80590146092430281c1025a0db406c8287013e1ebc3d385050f0a20bc8219041033e09a4886832b064e481401588bd03d21c5413a814105fa2094118810d0fc1027e1b6812d0146037400f8287221a1fdc3c2882d0f460cac82d80070972027a06cc001030e030c0d040d58112032c0fe8209014600041ed821503da070406181f281a700040a4910d0205031606280a281970f6c05c40c383aa030c06e40418082073c02580cf0135030e11b804b0186480405180cb0f3a417400c40cba0be03168a880ec8187023c18b80898146012c01380a90f3a417c04481e2817308e40ea40b5879a0f4c12f405d85e2052402e81028153028c897804a814b00b40ff912f049235bc00081ed245241140f9920103ed028e0168184814301cc0bf409b8052023a046c1d3006a4c240b4402981da00640f78029037d0226118803522a208dc076408181da06dc01a407b84d20db4024c23903f900b6016805e806f00340ea402d806e00b48a6800d02ed00de006802d006e016c03981d5028e14dc207924501d64d5467c8537081e06949af9393052a45940699243038e0a7c03d81ad0ace162c1e182ea806f003401681d5006e012c02c81d500b6074c00b8143009207f41ed836d00ce103c988816902ce030c08f8a730a0640dc266404980b2074c0a1804b045a00d49ec8024806f45340a34033821600f2016c00d03aa00040e4802d028e45040e2826105d217e4040402d839e017c024802d028e074c29b804b002e00940198169253a078404481fd045a00d2019c025009645040e2803307be0064041907b177604e401b80348107012c3d18505010602263d185050f3a417c1219173286203a2041c035045a08a40fe81cd01d90126016805903a6012c0248024806f33dc01b4081a1a64c32024c0cf02864b048e4935c806f00dc9ca402d805a023a019c08b248a17ec2fc90d2805b00cc0398059003207540a3804b039e0754012802d0cce0dd40a680350bfa08b413081fd0112074a021c0db011500f60fe87370706020c56e40338066023c1ef800124c207240ea81cf008603b41dc920101721554039801f03a6107402c804b03e229140518035007a019c0658d0900121f8c09b403d80b208b405281fd02d200f40244063818a435a01ec129043d00ce04781e307be00cc031838f040601cc930805f240202e4219803d0102016403380430096074c1198a4503fa029407b40818bfa093c0d981aa80bf0724000c0a9001a00040ea4013a67e079411a40018002004c02f8175284a08aa02fc0130002017c04680e10046004c000813501da073c0f780d5037e02043c8803500a217f417f826102d2026c033408d802600040a3823301b1017e06c8146802f199c0bd4013802e004c070802300b6074c02581690402009494e850f0f3e1e8468e9105051e006426d83df0b0e10741cc83a327e603b4119822903fa043c01a40178002110400b81fd00be14e4102873701062bd40258067004a04bc1b781cf1866064c0cb8f6881071c6438e81dc80bf005c0fe80e1004600040e9804b004a199c1b7814d006a17f496e80a1003245fc0e74017845a03840118233009600d4076802503de199c4564013828e1104070804100be0f1c000805b002e004c119822903fa00d40e98135021e314a00bc4410082017c1e380130452005a009c0ff0416004c5c5802f8086155407640178882010402f83c7046607f40d4817b011a005c05080b5033a012c3338082802f05f400b802e81c3009c00040d180e603c205fc07303ad028e0d192352586480a000c00100b1022e250823480e30db403840018152003400040718486048a000c00100e20612040c02303de4aa40df407182ee016c03a80810096016c051807107c6126c174826104de022c0b2802506ea14a4070813b017e4e4c9aa80d081c33a740a881630cce054a068d153226e132c36080ac817f0dd406481890faa410c83380188117016c97793cd01160bc4671916702d501c6040804b0882016c05f80c502ce150401283750a522cd481b84cd0992513c03882e7256d028e040827d07be00cc03180a309360ba4130826f22a6) (ReplayFast.packedGroup 6 0x14482f821700d2002c05781ce800b000c0768233000a01640fe804b06da00dc00083e7001a003c01283830e32002414d8add023e04a40b480fd039d00260fe8037001a0164033812d00650016001822901d9000e001822d0096000c0048037028e016400281cf000600d4025801f0012004404780cf03de00dc00083e7001a068c0da800f07f607148a08013005e03fc1058a91142a047407c809d008605a2009c1cf019e012c00083e700261e443ca805120be448c8e1821702d208f498980cd00d6074c09c935d0049004e0e780cf00020104059804e801300040038185036a02040ec80b8800b012c00181b5001e0164000823903aa00b4036840f08161044047801d000a023c0e480d7000207148a083e7226e0bec045823503a605a425f91430a22413409e8019007237d40ac847b012a2812002c1850c9e0202001c04b03fa06d40078059038a45040008003039e0024033806d081e102c208808f039200740f78013006a064411d8169236a001417d81d280270004036808f01ae0db40e29141046244f40ea82fb03a6005c82682710032200c1f091230116060c0b44009800207f402c81e3001a08c40c2806d006a023c8a8824520d61ff4010400380b2003c1fd8002800f01b4047400383fa000c008808e80070a1c094801f03de033c003800303721eb40048795008d003e02c8011011e003c00981cf0036033c01181fd0096005407681ef050e001c0dc80090016011c3d48098800f033c3f487eb0f5a1e5c04c8007037d005611b80110096023c06781d303fa0db400a8169045204a40ea801707b6019c92292cd0a061c440e5818b00ee1f5c3ee888700a21414303805304e2154c140803a8047012c0168059001e074c00981cf004605a41168011011e000496c92cd248a08cc0ea80170e2215040768081004a07bc0c2837504e24c14400802f220a47dc02040238022023c015811a802701640078027002607f402580230022023c1168233006a03b404081ef03460614014827100570dd401240298022023c07681ef003a00043ff88010fca44140de81b901ca00bc14083a3015a22e4064809a8027012c01181d3002605a4008808f06da00a413881ef01da08a401a87bb0a2e0092014c11f027a1ffc40187bd224604248998182804f01640078013009600dc0ea8185047207f4118808c80270044047804b229201f49e58013006e07540c28239046208dc05a920902da462404040138fe6051a007c027009601640e780130022023c067801b00020f940ae84a724d20454178800f00ee08d41a88223047a0d5c3238035043202f496687f50466019c88287ab0052015c03281c8804f00040259219002701640b4802700020f9401581fd06da00c401f803d006a07f41c18013266500f60fe8037001a01641b68247007900fe02c81fd004e00440c29335006a00fc1188676807f08a402c81fd06da2b6404780ed0bfe07bc54a4031804a199c32d8037030900ae02c802b02d100b60658066805702e401381470022023c55f8233261a075407681c903de035c012866706ea30b49a18270804f004404781c52282000408e8121023e073c03381fd0472126c17d8233045a0754265872d067a0094055866700fe020489b81848047181400b401180da0002002c5110f7500060e880230146001402f8011000207f411980ed28ae023c013920100b208b410d40238046009c01180a3000a004402f8001011e016490081c30031008e00880a304920004328912f0f4614140494005800a074a008c1350001001600880a300b2012c002802480230004302817b009600040168605041e009c04180a8800b00c48524001800a0754008802300563b7401681790002077c7b8803f02020114852905d00a9011601180111ee200b41518178807f00b4008802302f209240158edd03de44bc3d1850500f500ae0168011004605e411881311ee201cc8a8802b0201008e1188049007e00b40da800100b601140c081eb014204440268023003a07bc0d18199050e06e48f387e2808b00fc02d820d008a0344099802323d9011601f8073008a07bc8978ad10f3a196c82f91511e85011604b813e807f00fc016823903f23b2408b81fd034602440b9403f805a06d40b8823903fa00fc05380fb008a07ac0cc836d050e031a022c05b02e208e40fe802d04b608341c1810b153e04a40c681b1008a02440ca403f847207f4016803f00ba05840a781a30122055a01fc13b02e200b4000805b023e0174030803f239601dc0c091bb00e9018602e802d027600fc8e580790331017602d802d04b604440588133010a058a002c0ed045200b4076823703fe07d412680051dc600447f0823303fa00040f6805b04b63ddc1b68087014a3a743ce87a3262a417c2828e4100ea498c99b826902520bc40cd81e7153e4bf407a83bd06a6044c910400581da08dc0088fe1046607f401681ff000207b429b80731ade08a47bb8023225e07d43ce805120be40ec9ab905305e23a74002800b25de4914720820f07f62b540a640559fba48047db403f8276016c016825b05e6041c3e087a1007e01c40f5403f80b600fa018c7a31122196c1248030809b029c0d2402183de052a008c3db0096028c000802100e6039c0ea82370022034c079802b8f0a1e8c8974011802200ac0258021009a)) (q (ReplayFast.packedGroup 1 0x1bc00180ed000a019c11b81e2800b000c0768005030a003c1fd8059000208cc0258237045207543278007006a09140fe836d00024d2c99a87ff02d2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30750 : (runProg 6 (evenMask 217) (s30750,get4 s30750 0) p30750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h88 h98 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u66 := (R u86 (R u72 (R u70 Z285 70) 72) 86)
  have u78 := (R u86 (R u72 (R u70 Z287 70) 72) 86)
  have u102 := (R u86 (R u72 (R u70 Z289 70) 72) 86)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s30750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R Z7797 u104 104),(R u1 Z3 1)⟩,⟨Z1029,Z4925,Z1029,Z1029⟩,⟨Z2140,Z5666,Z2140,Z2140⟩,⟨(R u101 Z2746 101),(R Z7180 u104 104),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3787,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z5071 u78 78),Z1307,Z1307⟩,⟨Z2261,Z5852,Z2261,Z2261⟩,⟨(R u57 Z2917 57),(R (R (R Z7333 u34 34) u88 88) u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z618,Z4200,Z618,Z618⟩,⟨Z1483,(R Z5185 u78 78),Z1483,Z1483⟩,⟨Z2434,(R (R Z6564 u34 34) u98 98),Z2434,Z2434⟩,⟨(R u121 Z3137 121),(R Z7493 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z796,Z4540,Z796,Z796⟩,⟨(R Z1655 u128 128),Z5369,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,(R (R Z6862 u104 104) u128 128),Z2619,Z2619⟩,⟨Z3323,(R Z7656 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R Z7822 u128 128),Z88⟩,⟨(R u86 Z1073 86),Z4980,(R u86 Z1073 86),(R u86 Z1073 86)⟩,⟨Z2181,Z5699,Z2181,Z2181⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R (R Z7228 u34 34) u88 88) u98 98),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z485,Z3860,Z485,Z485⟩,⟨(R u27 Z1365 27),(R Z5106 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),(R Z6138 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2946,(R (R (R Z7361 u34 34) u98 98) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z675,Z4280,Z675,Z675⟩,⟨Z1513,Z5242,Z1513,Z1513⟩,⟨Z2450,Z6765,Z2450,Z2450⟩,⟨Z3183,(R (R (R Z7530 u34 34) u98 98) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z833 1),Z4608,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1817,Z5398,Z1817,Z1817⟩,⟨Z2651,(R (R Z7058 u34 34) u98 98),Z2651,Z2651⟩,⟨Z3386,(R (R Z7691 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨Z1150,Z5011,Z1150,Z1150⟩,⟨Z2223,Z5751,Z2223,Z2223⟩,⟨Z2854,(R (R Z7254 u34 34) u98 98),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z554 91),Z4056,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),(R Z5128 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,Z6350,Z2358,Z2358⟩,⟨(R u121 Z2979 121),(R (R Z7401 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z732,Z4404,Z732,Z732⟩,⟨(R u27 Z1558 27),Z5292,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2486 u104 104) u128 128),Z6803,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7595 u34 34) u98 98),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u86 Z914 86),Z4676,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5521,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2674,(R Z7094 u128 128),Z2674,Z2674⟩,⟨Z3446,(R (R (R Z7740 u34 34) u98 98) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3750,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1206,Z5042,Z1206,Z1206⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨Z2871,Z7284,Z2871,Z2871⟩⟩,⟨⟨Z592,(R Z4128 u78 78),Z592,Z592⟩,⟨(R u91 Z1424 91),(R Z5153 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,(R (R Z6534 u34 34) u98 98),Z2414,Z2414⟩,⟨Z3070,(R (R Z7449 u34 34) u98 98),Z3070,Z3070⟩⟩,⟨⟨Z768,Z4472,Z768,Z768⟩,⟨(R u91 Z1598 91),Z5341,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2566 u34 34),Z6836,(R Z2566 u34 34),(R Z2566 u34 34)⟩,⟨Z3276,(R Z7626 u128 128),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z980 91),(R Z4905 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1997 101),Z5583,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2692,(R (R Z7133 u34 34) u98 98),Z2692,Z2692⟩,⟨Z3483,(R (R Z7756 u34 34) u98 98),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R Z7801 u104 104),(R u1 Z10 1)⟩,⟨(R Z1037 u88 88),Z4932,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2147,Z5675,Z2147,Z2147⟩,⟨(R u86 Z2783 86),(R Z7194 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z460,Z3818,Z460,Z460⟩,⟨Z1329,(R Z5077 u78 78),Z1329,Z1329⟩,⟨Z2266,Z5866,Z2266,Z2266⟩,⟨(R u57 Z2926 57),(R (R Z7343 u34 34) u98 98),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4220,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1495,Z5201,Z1495,Z1495⟩,⟨Z2438,Z6641,Z2438,Z2438⟩,⟨(R u121 Z3144 121),(R Z7507 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4556,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5375,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2630,Z6871,Z2630,Z2630⟩,⟨Z3337,(R (R Z7663 u88 88) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R Z7842 u128 128),(R u1 Z92 1)⟩,⟨(R u86 (R u70 Z1127 70) 86),Z4986,(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,⟨Z2195,Z5716,Z2195,Z2195⟩,⟨Z2834,(R Z7234 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z509 u66 66),Z3864,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1379 91),(R Z5111 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R Z6202 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2950 57),(R Z7371 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z683,Z4296,Z683,Z683⟩,⟨(R Z1524 u22 22),Z5249,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2454,(R Z6771 u104 104),Z2454,Z2454⟩,⟨Z3201,(R Z7551 u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z859 65),Z4624,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1825,Z5403,Z1825,Z1825⟩,⟨Z2656,Z7062,Z2656,Z2656⟩,⟨Z3413,(R (R Z7695 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3694,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1158,Z5020,Z1158,Z1158⟩,⟨Z2227,Z5765,Z2227,Z2227⟩,⟨Z2858,Z7261,Z2858,Z2858⟩⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z5132 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2379 u78 78) u102 102),Z6390,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z2998,(R (R (R Z7424 u34 34) u88 88) u98 98),Z2998,Z2998⟩⟩,⟨⟨Z747,Z4420,Z747,Z747⟩,⟨(R u27 Z1566 27),Z5296,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z6812,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,(R Z7605 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z933 u66 66),Z4692,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1894 101),Z5527,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2678,Z7102,Z2678,Z2678⟩,⟨Z3452,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3755,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5049,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2248,Z5799,Z2248,Z2248⟩,⟨Z2875,(R (R Z7297 u34 34) u98 98),Z2875,Z2875⟩⟩,⟨⟨Z603,(R Z4148 u78 78),Z603,Z603⟩,⟨(R u91 Z1428 91),(R Z5166 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z6542 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3076,(R Z7461 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z773,Z4488,Z773,Z773⟩,⟨Z1616,Z5348,Z1616,Z1616⟩,⟨Z2578,(R (R Z6842 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3280,(R Z7640 u88 88),Z3280,Z3280⟩⟩,⟨⟨Z990,(R Z4910 u78 78),Z990,Z990⟩,⟨(R Z2009 u104 104),Z5591,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2696,Z7139,Z2696,Z2696⟩,⟨Z3493,(R (R Z7760 u34 34) u98 98),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R (R Z7807 u104 104) u128 128),(R u65 Z27 65)⟩,⟨Z1042,Z4940,Z1042,Z1042⟩,⟨Z2162,Z5687,Z2162,Z2162⟩,⟨(R u86 Z2794 86),Z7210,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z472,Z3824,Z472,Z472⟩,⟨Z1349,(R Z5082 u78 78),Z1349,Z1349⟩,⟨Z2271,Z5872,Z2271,Z2271⟩,⟨(R u121 Z2932 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z657,Z4244,Z657,Z657⟩,⟨Z1500,Z5206,Z1500,Z1500⟩,⟨Z2442,Z6737,Z2442,Z2442⟩,⟨Z3158,(R (R Z7522 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z810,Z4576,Z810,Z810⟩,⟨Z1773,Z5379,Z1773,Z1773⟩,⟨Z2641,Z7039,Z2641,Z2641⟩,⟨Z3352,(R Z7674 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u70 Z1131 70) 86),Z4993,(R u86 (R u70 Z1131 70) 86),(R u86 (R u70 Z1131 70) 86)⟩,⟨Z2203,Z5735,Z2203,Z2203⟩,⟨Z2840,Z7244,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),(R Z5119 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,Z6251,Z2341,Z2341⟩,⟨(R u57 Z2955 57),(R (R Z7376 u104 104) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z692 u6 6),Z4312,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u86 Z1531 86),Z5255,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2462,(R (R Z6783 u34 34) u98 98),Z2462,Z2462⟩,⟨(R Z3205 u128 128),(R (R Z7578 u34 34) u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z875 65),Z4640,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1836,Z5409,Z1836,Z1836⟩,⟨Z2660,Z7075,Z2660,Z2660⟩,⟨Z3432,Z7719,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3716,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1190,Z5029,Z1190,Z1190⟩,⟨Z2231,Z5774,Z2231,Z2231⟩,⟨Z2863,(R Z7268 u104 104),Z2863,Z2863⟩⟩,⟨⟨Z578,Z4096,Z578,Z578⟩,⟨(R u27 Z1400 27),(R Z5138 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,(R Z6419 u104 104),Z2388,Z2388⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7439,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z754,Z4436,Z754,Z754⟩,⟨(R u91 Z1584 91),Z5304,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2537,(R (R Z6821 u88 88) u104 104),Z2537,Z2537⟩,⟨Z3268,(R Z7609 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z951 27),Z4708,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1899 101),Z5538,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2683,(R Z7115 u88 88),Z2683,Z2683⟩,⟨Z3463,(R (R Z7748 u34 34) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u72 Z384 72),Z3762,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5061 u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2253,Z5829,Z2253,Z2253⟩,⟨Z2879,Z7311,Z2879,Z2879⟩⟩,⟨⟨Z607,(R Z4164 u78 78),Z607,Z607⟩,⟨Z1447,(R Z5173 u78 78),Z1447,Z1447⟩,⟨Z2425,(R (R Z6554 u34 34) u98 98),Z2425,Z2425⟩,⟨(R Z3099 u128 128),(R Z7466 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z777,Z4508,Z777,Z777⟩,⟨Z1622,Z5355,Z1622,Z1622⟩,⟨(R Z2590 u98 98),(R (R Z6846 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3284,(R (R (R Z7646 u34 34) u88 88) u98 98),Z3284,Z3284⟩⟩,⟨⟨Z1002,(R Z4914 u78 78),Z1002,Z1002⟩,⟨(R u121 Z2096 121),Z5596,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2729 101),(R Z7147 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3517,(R (R Z7764 u34 34) u98 98),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3575,(R Z7812 u104 104),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z4948,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R Z2168 u98 98),Z5691,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2811,Z7221,Z2811,Z2811⟩⟩,⟨⟨Z480,Z3835,Z480,Z480⟩,⟨Z1356,(R Z5086 u78 78),Z1356,Z1356⟩,⟨Z2275,(R (R Z5992 u34 34) u98 98),Z2275,Z2275⟩,⟨(R u121 Z2939 121),(R (R Z7357 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4264,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1506,Z5237,Z1506,Z1506⟩,⟨Z2446,Z6743,Z2446,Z2446⟩,⟨Z3173,(R (R Z7526 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨(R u72 Z821 72),Z4592,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1812,Z5386,Z1812,Z1812⟩,⟨Z2647,Z7048,Z2647,Z2647⟩,⟨Z3359,(R Z7683 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 (R u70 Z1141 70) 86),Z4997,(R u86 (R u70 Z1141 70) 86),(R u86 (R u70 Z1141 70) 86)⟩,⟨Z2217,Z5747,Z2217,Z2217⟩,⟨Z2849,(R (R Z7250 u34 34) u98 98),Z2849,Z2849⟩⟩,⟨⟨(R u91 Z541 91),Z3881,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),(R Z5123 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u38 Z2346 38),(R Z6264 u104 104),(R u38 Z2346 38),(R u38 Z2346 38)⟩,⟨(R u121 Z2975 121),(R Z7387 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4388,Z724,Z724⟩,⟨Z1539,Z5276,Z1539,Z1539⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6796 u34 34) u98 98),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3210 u128 128),(R (R Z7591 u34 34) u98 98),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z904 u22 22),Z4660,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1853,Z5509,Z1853,Z1853⟩,⟨Z2664,(R Z7087 u104 104),Z2664,Z2664⟩,⟨Z3439,(R (R Z7736 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3722,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1196 u88 88),Z5036,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2235,Z5780,Z2235,Z2235⟩,⟨Z2867,Z7272,Z2867,Z2867⟩⟩,⟨⟨Z586,Z4112,Z586,Z586⟩,⟨(R u27 Z1404 27),(R Z5144 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z6462 u88 88) u104 104),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7445 u34 34) u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,Z4456,Z760,Z760⟩,⟨(R u91 Z1591 91),Z5328,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2562 u34 34),(R Z6826 u88 88),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3272,Z7615,Z3272,Z3272⟩⟩,⟨⟨(R u91 Z970 91),Z4724,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5572,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2687,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2687,Z2687⟩,⟨Z3471,(R (R Z7752 u34 34) u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3780,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5066 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2257,Z5848,Z2257,Z2257⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z7323,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z613,(R Z4180 u78 78),Z613,Z613⟩,⟨Z1469,(R Z5179 u78 78),Z1469,Z1469⟩,⟨Z2430,(R (R Z6558 u34 34) u98 98),Z2430,Z2430⟩,⟨Z3105,(R Z7473 u128 128),Z3105,Z3105⟩⟩,⟨⟨Z784,Z4524,Z784,Z784⟩,⟨Z1629,Z5360,Z1629,Z1629⟩,⟨Z2594,(R Z6858 u104 104),Z2594,Z2594⟩,⟨Z3317,(R (R (R Z7650 u34 34) u88 88) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z1013,(R Z4918 u78 78),Z1013,Z1013⟩,⟨Z2112,Z5636,Z2112,Z2112⟩,⟨(R u101 Z2738 101),(R Z7162 u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3524,(R (R (R Z7768 u34 34) u98 98) u128 128),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R Z7798 u104 104),(R u1 Z5 1)⟩,⟨Z1031,Z4929,Z1031,Z1031⟩,⟨(R Z2141 u34 34),Z5667,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2748,Z7182,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z450 65),Z3789,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1318,(R Z5074 u78 78),Z1318,Z1318⟩,⟨Z2262,Z5854,Z2262,Z2262⟩,⟨(R u57 Z2923 57),(R Z7334 u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z621,Z4204,Z621,Z621⟩,⟨Z1487,(R Z5190 u78 78),Z1487,Z1487⟩,⟨Z2435,(R Z6570 u104 104),Z2435,Z2435⟩,⟨(R u121 Z3138 121),(R (R (R Z7502 u34 34) u88 88) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4544,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5370,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2621,Z6866,Z2621,Z2621⟩,⟨Z3325,(R (R Z7660 u88 88) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7826 u128 128),(R u1 Z89 1)⟩,⟨(R u86 Z1077 86),Z4983,(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2185,Z5700,Z2185,Z2185⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7230 u88 88) u104 104),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨(R u27 Z1374 27),(R Z5107 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2313 101),(R Z6140 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2947 57),(R Z7362 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,Z4284,Z677,Z677⟩,⟨Z1516,Z5244,Z1516,Z1516⟩,⟨Z2451,Z6768,Z2451,Z2451⟩,⟨Z3192,(R Z7539 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u1 Z836 1),Z4612,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1818,Z5399,Z1818,Z1818⟩,⟨Z2652,Z7059,Z2652,Z2652⟩,⟨Z3388,(R (R Z7692 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z149,Z3690,Z149,Z149⟩,⟨Z1151,Z5013,Z1151,Z1151⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨Z2855,(R (R Z7255 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z555 91),Z4060,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),(R Z5129 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2367,(R (R Z6362 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u121 Z2980 121),(R Z7403 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z733,Z4408,Z733,Z733⟩,⟨(R u27 Z1559 27),Z5293,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2487 u104 104) u128 128),Z6807,(R (R Z2487 u104 104) u128 128),(R (R Z2487 u104 104) u128 128)⟩,⟨(R Z3259 u128 128),(R (R (R Z7596 u34 34) u98 98) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u86 Z920 86),Z4680,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5523,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2675,(R (R Z7097 u34 34) u98 98),Z2675,Z2675⟩,⟨Z3447,(R (R (R Z7741 u34 34) u98 98) u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3752,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1208,Z5044,Z1208,Z1208⟩,⟨Z2241,Z5789,Z2241,Z2241⟩,⟨Z2872,Z7285,Z2872,Z2872⟩⟩,⟨⟨Z593,(R Z4136 u78 78),Z593,Z593⟩,⟨(R u91 Z1425 91),(R Z5156 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,(R (R Z6536 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3073,(R (R Z7450 u34 34) u98 98),Z3073,Z3073⟩⟩,⟨⟨Z770,Z4476,Z770,Z770⟩,⟨Z1606,Z5342,Z1606,Z1606⟩,⟨(R Z2567 u34 34),(R (R Z6839 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3277,(R Z7629 u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z982 91),(R Z4907 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1998 101),Z5588,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2693,(R (R Z7134 u34 34) u98 98),Z2693,Z2693⟩,⟨Z3488,(R (R Z7757 u34 34) u98 98),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R (R Z7802 u104 104) u128 128),(R u1 Z15 1)⟩,⟨(R Z1038 u88 88),Z4934,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2150,Z5680,Z2150,Z2150⟩,⟨(R u86 Z2788 86),Z7199,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z462,Z3820,Z462,Z462⟩,⟨Z1330,(R Z5078 u78 78),Z1330,Z1330⟩,⟨Z2267,Z5869,Z2267,Z2267⟩,⟨(R u57 Z2929 57),Z7347,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4228,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1496,Z5202,Z1496,Z1496⟩,⟨Z2439,Z6643,Z2439,Z2439⟩,⟨(R u121 Z3149 121),(R Z7509 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4564,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5376,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,Z6874,Z2632,Z2632⟩,⟨Z3339,(R (R Z7664 u88 88) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3599,(R Z7848 u128 128),(R u1 Z99 1)⟩,⟨(R u86 Z1128 86),Z4988,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2197,Z5718,Z2197,Z2197⟩,⟨Z2836,(R Z7235 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3866,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R u91 Z1380 91),(R Z5113 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R Z6204 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2951 57),(R Z7372 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z684,Z4300,Z684,Z684⟩,⟨(R Z1526 u22 22),Z5251,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2455,Z6775,Z2455,Z2455⟩,⟨Z3202,Z7554,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z862 65),Z4628,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1827,Z5404,Z1827,Z1827⟩,⟨Z2657,Z7065,Z2657,Z2657⟩,⟨Z3415,(R (R (R Z7696 u34 34) u98 98) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3696,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1160,Z5021,Z1160,Z1160⟩,⟨Z2228,Z5767,Z2228,Z2228⟩,⟨Z2859,Z7262,Z2859,Z2859⟩⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,⟨(R u27 Z1397 27),(R Z5133 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2380 u78 78) u102 102),Z6406,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7426 u88 88) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z749,Z4424,Z749,Z749⟩,⟨(R u27 Z1570 27),Z5297,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2523 121),Z6814,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,(R Z7606 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z936,Z4696,Z936,Z936⟩,⟨(R u101 Z1895 101),Z5529,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2679,(R (R (R Z7108 u34 34) u88 88) u98 98),Z2679,Z2679⟩,⟨Z3456,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3756,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5057 u78 78),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2250,Z5817,Z2250,Z2250⟩,⟨Z2876,(R Z7299 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z604,(R Z4152 u78 78),Z604,Z604⟩,⟨(R u91 Z1429 91),(R Z5167 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R (R Z6544 u34 34) u98 98),Z2420,Z2420⟩,⟨Z3092,(R Z7462 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z774,Z4496,Z774,Z774⟩,⟨Z1617,Z5349,Z1617,Z1617⟩,⟨Z2580,(R (R Z6843 u34 34) u98 98),Z2580,Z2580⟩,⟨Z3281,(R (R (R Z7643 u34 34) u88 88) u98 98),Z3281,Z3281⟩⟩,⟨⟨Z995,(R Z4911 u78 78),Z995,Z995⟩,⟨(R (R Z2036 u8 8) u39 39),Z5592,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2697,Z7141,Z2697,Z2697⟩,⟨Z3495,(R (R Z7761 u34 34) u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R Z7808 u104 104),(R u65 Z31 65)⟩,⟨Z1053,Z4945,Z1053,Z1053⟩,⟨(R Z2164 u98 98),Z5688,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u86 Z2797 86),(R Z7214 u128 128),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z473,Z3825,Z473,Z473⟩,⟨Z1352,(R Z5083 u78 78),Z1352,Z1352⟩,⟨Z2272,Z5978,Z2272,Z2272⟩,⟨(R u121 Z2933 121),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4248,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨Z1501,Z5227,Z1501,Z1501⟩,⟨Z2443,(R (R Z6738 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3160,(R (R (R Z7523 u34 34) u98 98) u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u72 Z811 72),Z4580,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1785,Z5380,Z1785,Z1785⟩,⟨Z2642,(R (R Z7043 u34 34) u98 98),Z2642,Z2642⟩,⟨Z3353,(R Z7675 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 (R u70 Z1138 70) 86),Z4994,(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,⟨Z2205,Z5736,Z2205,Z2205⟩,⟨Z2841,Z7245,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z522 27),Z3876,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),(R Z5120 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,(R (R Z6254 u34 34) u98 98),Z2342,Z2342⟩,⟨(R u57 Z2956 57),Z7377,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z694,Z4372,Z694,Z694⟩,⟨Z1533,Z5256,Z1533,Z1533⟩,⟨Z2465,Z6793,Z2465,Z2465⟩,⟨(R Z3206 u128 128),(R (R Z7588 u34 34) u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z878,Z4644,Z878,Z878⟩,⟨Z1837,Z5412,Z1837,Z1837⟩,⟨Z2661,(R Z7083 u88 88),Z2661,Z2661⟩,⟨Z3433,(R (R (R Z7733 u34 34) u98 98) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3718,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,Z5030,Z1193,Z1193⟩,⟨Z2232,Z5775,Z2232,Z2232⟩,⟨Z2864,(R Z7269 u104 104),Z2864,Z2864⟩⟩,⟨⟨Z579,Z4100,Z579,Z579⟩,⟨(R u27 Z1401 27),(R Z5139 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,(R Z6420 u104 104),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7440,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z755,Z4444,Z755,Z755⟩,⟨(R u91 Z1585 91),Z5305,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,(R Z6823 u88 88),Z2541,Z2541⟩,⟨Z3269,(R Z7610 u104 104),Z3269,Z3269⟩⟩,⟨⟨(R u27 Z954 27),Z4712,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z5547,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2684,(R (R Z7118 u34 34) u98 98),Z2684,Z2684⟩,⟨Z3465,(R (R Z7749 u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),Z3763,(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5062 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2254,Z5840,Z2254,Z2254⟩,⟨Z2886,(R Z7312 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z609,(R Z4168 u78 78),Z609,Z609⟩,⟨Z1455,(R Z5174 u78 78),Z1455,Z1455⟩,⟨Z2427,(R (R Z6555 u34 34) u98 98),Z2427,Z2427⟩,⟨(R Z3100 u128 128),(R (R Z7467 u104 104) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z778,Z4512,Z778,Z778⟩,⟨Z1623,Z5356,Z1623,Z1623⟩,⟨(R Z2591 u98 98),(R (R (R Z6847 u34 34) u98 98) u128 128),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3286,(R (R (R Z7647 u34 34) u88 88) u98 98),Z3286,Z3286⟩⟩,⟨⟨Z1005,(R Z4915 u78 78),Z1005,Z1005⟩,⟨(R u121 Z2100 121),Z5599,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2732 101),Z7153,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3519,(R (R (R Z7765 u34 34) u98 98) u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3577,(R Z7813 u104 104),(R u1 Z37 1)⟩,⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z4949,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R Z2169 u98 98),Z5693,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2813,Z7222,Z2813,Z2813⟩⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,⟨Z1357,(R Z5102 u78 78),Z1357,Z1357⟩,⟨(R u101 Z2304 101),(R Z5998 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2940 121),(R (R Z7358 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4268,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,Z5239,Z1507,Z1507⟩,⟨Z2447,(R (R Z6754 u34 34) u98 98),Z2447,Z2447⟩,⟨Z3174,(R (R Z7527 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z822,Z4596,Z822,Z822⟩,⟨Z1813,Z5388,Z1813,Z1813⟩,⟨Z2648,Z7050,Z2648,Z2648⟩,⟨Z3382,(R (R Z7688 u34 34) u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 Z1143 86) u88 88),Z4999,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,⟨Z2219,Z5748,Z2219,Z2219⟩,⟨Z2850,(R (R Z7251 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z544 91),Z3890,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),(R Z5124 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2348,Z6298,Z2348,Z2348⟩,⟨(R u121 Z2976 121),Z7388,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z726,Z4392,Z726,Z726⟩,⟨(R u86 Z1541 86),Z5278,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2483 u104 104),(R Z6798 u104 104),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3211,(R (R Z7592 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z905 u22 22),Z4664,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1854,Z5510,Z1854,Z1854⟩,⟨Z2665,Z7088,Z2665,Z2665⟩,⟨Z3441,(R (R Z7737 u34 34) u98 98),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z300,Z3724,Z300,Z300⟩,⟨(R Z1197 u88 88),Z5037,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2236,Z5782,Z2236,Z2236⟩,⟨Z2868,Z7275,Z2868,Z2868⟩⟩,⟨⟨Z588,Z4116,Z588,Z588⟩,⟨(R u91 Z1421 91),(R Z5145 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R (R Z6464 u88 88) u104 104),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3052,(R (R Z7446 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z764,Z4460,Z764,Z764⟩,⟨(R u91 Z1592 91),Z5333,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2563,(R Z6827 u88 88),Z2563,Z2563⟩,⟨Z3273,(R Z7617 u128 128),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5578,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2688,(R (R Z7130 u34 34) u98 98),Z2688,Z2688⟩,⟨Z3472,(R (R (R Z7753 u34 34) u98 98) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3783,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5067 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2258,Z5849,Z2258,Z2258⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z7324 u104 104),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z614,(R Z4184 u78 78),Z614,Z614⟩,⟨Z1470,(R Z5180 u78 78),Z1470,Z1470⟩,⟨Z2431,(R (R Z6559 u34 34) u98 98),Z2431,Z2431⟩,⟨(R u57 Z3112 57),Z7474,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z787,Z4528,Z787,Z787⟩,⟨Z1644,Z5361,Z1644,Z1644⟩,⟨Z2600,(R Z6859 u104 104),Z2600,Z2600⟩,⟨Z3319,(R (R (R (R Z7651 u34 34) u88 88) u98 98) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z1014,(R Z4919 u78 78),Z1014,Z1014⟩,⟨Z2117,Z5644,Z2117,Z2117⟩,⟨(R u101 Z2740 101),Z7175,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3525,(R Z7769 u104 104),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7799 u104 104),(R u1 Z6 1)⟩,⟨Z1035,Z4930,Z1035,Z1035⟩,⟨(R Z2143 u34 34),Z5669,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨Z2753,Z7185,Z2753,Z2753⟩⟩,⟨⟨Z455,Z3792,Z455,Z455⟩,⟨Z1319,(R Z5075 u78 78),Z1319,Z1319⟩,⟨Z2263,Z5857,Z2263,Z2263⟩,⟨(R u57 Z2924 57),(R (R Z7335 u88 88) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z630,Z4208,Z630,Z630⟩,⟨Z1493,Z5195,Z1493,Z1493⟩,⟨Z2436,Z6596,Z2436,Z2436⟩,⟨(R u121 Z3142 121),(R (R Z7504 u88 88) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4548,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5372,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2623,(R Z6868 u128 128),Z2623,Z2623⟩,⟨Z3326,(R (R Z7661 u88 88) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R Z7836 u128 128),(R u1 Z90 1)⟩,⟨Z1083,Z4984,Z1083,Z1083⟩,⟨Z2193,Z5705,Z2193,Z2193⟩,⟨(R Z2831 u39 39),(R Z7232 u88 88),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3862,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨(R u27 Z1377 27),(R Z5108 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R Z6194 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2948 57),Z7366,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z678,Z4288,Z678,Z678⟩,⟨Z1519,Z5245,Z1519,Z1519⟩,⟨Z2452,(R (R Z6769 u34 34) u98 98),Z2452,Z2452⟩,⟨Z3193,(R Z7541 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u1 Z840 1),Z4616,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1823,Z5400,Z1823,Z1823⟩,⟨Z2654,(R Z7060 u104 104),Z2654,Z2654⟩,⟨Z3390,(R (R Z7693 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z161,Z3691,Z161,Z161⟩,⟨Z1152,Z5014,Z1152,Z1152⟩,⟨Z2225,Z5760,Z2225,Z2225⟩,⟨Z2856,(R (R (R Z7256 u34 34) u98 98) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z557 91),Z4068,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z5130 u78 78),Z1394,Z1394⟩,⟨(R Z2376 u102 102),(R (R Z6364 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2981 121),(R (R Z7413 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨(R u27 Z1564 27),Z5294,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R (R Z6808 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3260 u128 128),Z7599,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u86 Z922 86),Z4684,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1869 u104 104),Z5525,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2676,(R Z7099 u104 104),Z2676,Z2676⟩,⟨Z3449,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3753,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1210,Z5045,Z1210,Z1210⟩,⟨Z2242,Z5793,Z2242,Z2242⟩,⟨Z2873,Z7290,Z2873,Z2873⟩⟩,⟨⟨Z598,(R Z4140 u78 78),Z598,Z598⟩,⟨(R u91 Z1426 91),(R Z5163 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2416,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2416,Z2416⟩,⟨Z3074,(R (R Z7451 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨Z771,Z4480,Z771,Z771⟩,⟨Z1614,Z5345,Z1614,Z1614⟩,⟨Z2568,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2568,Z2568⟩,⟨Z3278,(R Z7632 u128 128),Z3278,Z3278⟩⟩,⟨⟨Z985,(R Z4908 u78 78),Z985,Z985⟩,⟨(R u101 Z1999 101),Z5589,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2694,(R (R Z7135 u34 34) u98 98),Z2694,Z2694⟩,⟨Z3489,(R (R (R Z7758 u34 34) u98 98) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3566,(R Z7803 u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z1040 u88 88),Z4935,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2155,Z5682,Z2155,Z2155⟩,⟨Z2790,(R (R Z7205 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z469,Z3822,Z469,Z469⟩,⟨Z1331,(R Z5079 u78 78),Z1331,Z1331⟩,⟨Z2268,Z5870,Z2268,Z2268⟩,⟨(R u121 Z2930 121),Z7349,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4236,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1498,Z5203,Z1498,Z1498⟩,⟨Z2440,(R Z6712 u128 128),Z2440,Z2440⟩,⟨(R u121 Z3150 121),(R Z7510 u88 88),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4568,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5377,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2636,Z6878,Z2636,Z2636⟩,⟨Z3341,(R (R Z7665 u88 88) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3602,Z7849,(R u1 Z101 1)⟩,⟨(R u86 (R u70 Z1129 70) 86),Z4989,(R u86 (R u70 Z1129 70) 86),(R u86 (R u70 Z1129 70) 86)⟩,⟨Z2198,Z5725,Z2198,Z2198⟩,⟨Z2837,(R (R Z7238 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3868,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R u91 Z1381 91),(R Z5115 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z6234,Z2325,Z2325⟩,⟨(R u57 Z2952 57),(R Z7373 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z687,Z4304,Z687,Z687⟩,⟨(R u86 Z1528 86),Z5252,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2457,Z6776,Z2457,Z2457⟩,⟨Z3203,(R (R (R Z7568 u34 34) u88 88) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z866 65),Z4632,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1828,Z5405,Z1828,Z1828⟩,⟨Z2658,(R (R Z7072 u34 34) u98 98),Z2658,Z2658⟩,⟨Z3417,Z7701,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z165,Z3708,Z165,Z165⟩,⟨Z1164,Z5022,Z1164,Z1164⟩,⟨Z2229,Z5771,Z2229,Z2229⟩,⟨Z2861,(R Z7265 u104 104),Z2861,Z2861⟩⟩,⟨⟨Z570,Z4084,Z570,Z570⟩,⟨(R u27 Z1398 27),(R Z5135 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6410 u34 34) u98 98),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7431 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4428,Z751,Z751⟩,⟨(R u27 Z1572 27),Z5298,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),(R Z6817 u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,(R Z7607 u104 104),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z941 27),Z4700,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),Z5535,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2680,(R Z7109 u88 88),Z2680,Z2680⟩,⟨Z3460,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z3757,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5059 u78 78),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2251,Z5819,Z2251,Z2251⟩,⟨Z2877,Z7300,Z2877,Z2877⟩⟩,⟨⟨Z605,(R Z4156 u78 78),Z605,Z605⟩,⟨(R u91 Z1430 91),(R Z5170 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R (R Z6550 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3094,(R Z7463 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z775,Z4500,Z775,Z775⟩,⟨Z1620,Z5352,Z1620,Z1620⟩,⟨Z2582,(R (R Z6844 u34 34) u98 98),Z2582,Z2582⟩,⟨Z3282,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z3282,Z3282⟩⟩,⟨⟨Z1000,(R Z4912 u78 78),Z1000,Z1000⟩,⟨(R u57 Z2067 57),Z5593,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2698,(R Z7145 u104 104),Z2698,Z2698⟩,⟨Z3508,(R (R (R Z7762 u34 34) u98 98) u128 128),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7809 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1063 u5 5) u22 22),Z4946,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R Z2165 u98 98),Z5689,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R Z2800 u102 102),(R (R Z7217 u34 34) u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1353,(R Z5084 u78 78),Z1353,Z1353⟩,⟨Z2273,(R (R Z5989 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u121 Z2934 121),(R (R Z7355 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4252,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1503,Z5228,Z1503,Z1503⟩,⟨Z2444,(R Z6740 u104 104),Z2444,Z2444⟩,⟨Z3168,(R (R Z7524 u34 34) u98 98),Z3168,Z3168⟩⟩,⟨⟨(R u72 Z812 72),Z4584,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R Z1787 u33 33) u39 39),Z5381,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2644,(R Z7045 u104 104),Z2644,Z2644⟩,⟨Z3355,(R Z7680 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1139 86),Z4995,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2207,Z5737,Z2207,Z2207⟩,⟨Z2843,(R (R Z7248 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨(R u27 Z529 27),Z3877,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1385 91),(R Z5121 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u38 Z2343 38),(R (R Z6256 u34 34) u98 98),(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨(R u121 Z2973 121),Z7378,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z695 u6 6),Z4376,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u86 Z1535 86),Z5261,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2468,(R Z6794 u88 88),Z2468,Z2468⟩,⟨(R Z3207 u128 128),(R (R (R Z7589 u34 34) u98 98) u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1838,Z5415,Z1838,Z1838⟩,⟨Z2662,Z7084,Z2662,Z2662⟩,⟨Z3436,(R (R Z7734 u34 34) u98 98),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3719,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,Z5033,Z1194,Z1194⟩,⟨Z2233,Z5776,Z2233,Z2233⟩,⟨Z2865,(R Z7270 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z580,Z4104,Z580,Z580⟩,⟨(R u27 Z1402 27),(R Z5141 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,(R (R (R Z6454 u34 34) u88 88) u98 98),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7441,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4448,Z758,Z758⟩,⟨(R u91 Z1586 91),Z5310,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,(R Z6824 u88 88),Z2554,Z2554⟩,⟨Z3270,(R (R Z7611 u104 104) u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u91 Z964 91),Z4716,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z5550,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2685,Z7125,Z2685,Z2685⟩,⟨Z3469,(R (R Z7750 u34 34) u98 98),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3775,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5064 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2255,Z5844,Z2255,Z2255⟩,⟨(R (R Z2908 u88 88) u104 104),Z7317,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z610,(R Z4172 u78 78),Z610,Z610⟩,⟨Z1461,(R Z5176 u78 78),Z1461,Z1461⟩,⟨Z2428,(R (R Z6556 u34 34) u98 98),Z2428,Z2428⟩,⟨(R Z3101 u128 128),Z7468,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z781,Z4516,Z781,Z781⟩,⟨Z1626,Z5357,Z1626,Z1626⟩,⟨(R Z2592 u98 98),(R Z6856 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3288,(R (R (R Z7648 u34 34) u88 88) u98 98),Z3288,Z3288⟩⟩,⟨⟨Z1006,(R Z4916 u78 78),Z1006,Z1006⟩,⟨(R u121 Z2102 121),Z5616,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2734 101),Z7155,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3521,(R (R Z7766 u34 34) u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7815 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z4967,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2170,Z5695,Z2170,Z2170⟩,⟨Z2815,Z7224,Z2815,Z2815⟩⟩,⟨⟨Z482,Z3858,Z482,Z482⟩,⟨Z1358,(R Z5103 u78 78),Z1358,Z1358⟩,⟨(R u101 Z2307 101),(R Z6000 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2942 121),(R (R Z7359 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,Z4272,Z672,Z672⟩,⟨Z1510,Z5240,Z1510,Z1510⟩,⟨Z2448,Z6761,Z2448,Z2448⟩,⟨Z3178,(R (R Z7528 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨(R u72 Z823 72),Z4600,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1814,Z5390,Z1814,Z1814⟩,⟨Z2649,Z7055,Z2649,Z2649⟩,⟨Z3384,(R (R (R Z7689 u34 34) u98 98) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5000,Z1148,Z1148⟩,⟨Z2220,Z5749,Z2220,Z2220⟩,⟨Z2851,(R (R Z7252 u34 34) u98 98),Z2851,Z2851⟩⟩,⟨⟨(R u91 Z548 91),Z3891,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),(R Z5125 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2352 u45 45),(R (R Z6310 u34 34) u98 98),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z2977 121),Z7390,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,Z4396,Z728,Z728⟩,⟨(R u86 Z1544 86),Z5285,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2484 u128 128),Z6800,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3219,(R (R Z7593 u34 34) u98 98),Z3219,Z3219⟩⟩,⟨⟨(R Z906 u22 22),Z4668,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1864,Z5516,Z1864,Z1864⟩,⟨Z2666,Z7090,Z2666,Z2666⟩,⟨Z3443,(R (R Z7738 u34 34) u98 98),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3727,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1198 u88 88),Z5038,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2237,Z5783,Z2237,Z2237⟩,⟨Z2869,Z7278,Z2869,Z2869⟩⟩,⟨⟨Z589,Z4120,Z589,Z589⟩,⟨(R u91 Z1422 91),(R Z5146 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6494 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3063,(R (R Z7447 u34 34) u98 98),Z3063,Z3063⟩⟩,⟨⟨Z765,Z4464,Z765,Z765⟩,⟨(R u91 Z1596 91),Z5337,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2564 u34 34),(R (R Z6829 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3274,Z7620,Z3274,Z3274⟩⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1995 101),Z5579,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2690,(R (R Z7131 u34 34) u98 98),Z2690,Z2690⟩,⟨Z3473,(R (R Z7754 u34 34) u98 98),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3784,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5068 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2259,Z5850,Z2259,Z2259⟩,⟨(R u57 Z2915 57),Z7326,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z616,(R Z4188 u78 78),Z616,Z616⟩,⟨Z1473,(R Z5181 u78 78),Z1473,Z1473⟩,⟨Z2432,(R (R Z6560 u34 34) u98 98),Z2432,Z2432⟩,⟨(R u121 Z3132 121),(R Z7482 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z789,Z4532,Z789,Z789⟩,⟨(R Z1653 u88 88),Z5363,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2616,(R Z6860 u104 104),Z2616,Z2616⟩,⟨Z3320,(R Z7654 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1018,Z4921,Z1018,Z1018⟩,⟨Z2130,Z5650,Z2130,Z2130⟩,⟨(R u101 Z2742 101),(R Z7176 u88 88),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3545,(R Z7773 u104 104),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R Z7800 u104 104),(R u1 Z9 1)⟩,⟨(R Z1036 u88 88),Z4931,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2144,Z5674,Z2144,Z2144⟩,⟨(R (R Z2775 u22 22) u53 53),(R (R Z7192 u34 34) u98 98),(R (R Z2775 u22 22) u53 53),(R (R Z2775 u22 22) u53 53)⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨Z1324,(R Z5076 u78 78),Z1324,Z1324⟩,⟨Z2265,Z5860,Z2265,Z2265⟩,⟨(R u57 Z2925 57),(R Z7337 u88 88),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4212,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1494,Z5196,Z1494,Z1494⟩,⟨Z2437,(R Z6610 u104 104),Z2437,Z2437⟩,⟨(R u121 Z3143 121),(R Z7506 u88 88),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4552,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R Z1658 u88 88) u128 128),Z5374,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2626,Z6870,Z2626,Z2626⟩,⟨Z3331,(R (R Z7662 u88 88) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7839 u128 128),(R u1 Z91 1)⟩,⟨(R Z1094 u69 69),Z4985,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2194,Z5713,Z2194,Z2194⟩,⟨Z2833,(R Z7233 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3863,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨(R u91 Z1378 91),(R Z5110 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z6196 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2949 57),(R Z7370 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z681,Z4292,Z681,Z681⟩,⟨(R Z1521 u22 22),Z5248,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2453,Z6770,Z2453,Z2453⟩,⟨Z3194,(R (R Z7545 u104 104) u128 128),Z3194,Z3194⟩⟩,⟨⟨Z852,Z4620,Z852,Z852⟩,⟨Z1824,Z5401,Z1824,Z1824⟩,⟨Z2655,Z7061,Z2655,Z2655⟩,⟨Z3412,(R (R Z7694 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3692,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1156,Z5018,Z1156,Z1156⟩,⟨Z2226,Z5761,Z2226,Z2226⟩,⟨Z2857,(R Z7257 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,⟨(R u27 Z1395 27),(R Z5131 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z6372 u104 104),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨(R u121 Z2982 121),(R Z7415 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z745,Z4416,Z745,Z745⟩,⟨(R u27 Z1565 27),Z5295,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2503 57),(R Z6810 u104 104),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3262 u128 128),Z7601,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u86 Z927 86),Z4688,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5526,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2677,Z7100,Z2677,Z2677⟩,⟨Z3451,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3754,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1219,Z5048,Z1219,Z1219⟩,⟨Z2243,Z5798,Z2243,Z2243⟩,⟨Z2874,(R Z7292 u128 128),Z2874,Z2874⟩⟩,⟨⟨Z600,(R Z4144 u78 78),Z600,Z600⟩,⟨(R u91 Z1427 91),(R Z5165 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2417,Z2417⟩,⟨Z3075,(R (R (R Z7452 u34 34) u98 98) u128 128),Z3075,Z3075⟩⟩,⟨⟨Z772,Z4484,Z772,Z772⟩,⟨Z1615,Z5347,Z1615,Z1615⟩,⟨Z2571,(R (R Z6841 u34 34) u98 98),Z2571,Z2571⟩,⟨Z3279,(R (R (R Z7633 u34 34) u88 88) u98 98),Z3279,Z3279⟩⟩,⟨⟨Z989,(R Z4909 u78 78),Z989,Z989⟩,⟨(R u101 Z2000 101),Z5590,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2695,(R (R (R Z7136 u34 34) u98 98) u128 128),Z2695,Z2695⟩,⟨Z3491,(R (R Z7759 u34 34) u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R Z7806 u104 104),(R u65 Z25 65)⟩,⟨(R Z1041 u88 88),Z4939,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2156,Z5684,Z2156,Z2156⟩,⟨(R u86 Z2792 86),(R Z7207 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,⟨Z1347,(R Z5081 u78 78),Z1347,Z1347⟩,⟨Z2269,Z5871,Z2269,Z2269⟩,⟨(R u121 Z2931 121),Z7351,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4240,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1499,Z5205,Z1499,Z1499⟩,⟨Z2441,Z6734,Z2441,Z2441⟩,⟨Z3155,(R (R Z7512 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z809,Z4572,Z809,Z809⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨Z2639,Z7037,Z2639,Z2639⟩,⟨Z3351,(R Z7670 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1130 86),Z4992,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2201,Z5734,Z2201,Z2201⟩,⟨Z2839,Z7242,Z2839,Z2839⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R u91 Z1382 91),(R Z5116 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,Z6250,Z2329,Z2329⟩,⟨(R u57 Z2953 57),(R Z7375 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z690,Z4308,Z690,Z690⟩,⟨Z1530,Z5253,Z1530,Z1530⟩,⟨Z2458,Z6779,Z2458,Z2458⟩,⟨Z3204,(R (R Z7570 u88 88) u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z872 65),Z4636,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1835,Z5406,Z1835,Z1835⟩,⟨Z2659,(R Z7074 u104 104),Z2659,Z2659⟩,⟨Z3418,Z7715,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3713,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1189,Z5026,Z1189,Z1189⟩,⟨Z2230,Z5773,Z2230,Z2230⟩,⟨Z2862,(R Z7267 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,⟨(R u27 Z1399 27),(R Z5136 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,(R Z6418 u104 104),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7434 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z753,Z4432,Z753,Z753⟩,⟨(R u91 Z1580 91),Z5300,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R Z7608 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u27 Z945 27),Z4704,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z5536,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2682,(R (R Z7110 u88 88) u104 104),Z2682,Z2682⟩,⟨Z3462,(R (R (R (R Z7747 u34 34) u98 98) u104 104) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z3760,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨(R Z1226 u8 8),(R Z5060 u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2252,Z5820,Z2252,Z2252⟩,⟨Z2878,(R (R Z7310 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨Z606,(R Z4160 u78 78),Z606,Z606⟩,⟨Z1446,(R Z5172 u78 78),Z1446,Z1446⟩,⟨Z2424,(R (R Z6552 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3098,(R Z7464 u104 104),Z3098,Z3098⟩⟩,⟨⟨Z776,Z4504,Z776,Z776⟩,⟨Z1621,Z5353,Z1621,Z1621⟩,⟨(R Z2588 u98 98),(R (R Z6845 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,(R (R (R Z7645 u34 34) u88 88) u98 98),Z3283,Z3283⟩⟩,⟨⟨Z1001,(R Z4913 u78 78),Z1001,Z1001⟩,⟨(R u121 Z2093 121),Z5595,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2699,(R Z7146 u104 104),Z2699,Z2699⟩,⟨Z3512,(R (R Z7763 u34 34) u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3574,(R (R Z7811 u104 104) u128 128),(R u65 Z33 65)⟩,⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z4947,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R Z2167 u98 98),Z5690,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2806,(R Z7219 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨Z1355,(R Z5085 u78 78),Z1355,Z1355⟩,⟨Z2274,(R (R Z5990 u34 34) u98 98),Z2274,Z2274⟩,⟨(R u121 Z2935 121),(R (R Z7356 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4260,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨Z1504,Z5235,Z1504,Z1504⟩,⟨Z2445,Z6741,Z2445,Z2445⟩,⟨Z3172,(R (R Z7525 u34 34) u98 98),Z3172,Z3172⟩⟩,⟨⟨(R u72 Z820 72),Z4588,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5383,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2646,Z7047,Z2646,Z2646⟩,⟨Z3357,(R Z7682 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u70 Z1140 70) 86),Z4996,(R u86 (R u70 Z1140 70) 86),(R u86 (R u70 Z1140 70) 86)⟩,⟨Z2214,Z5739,Z2214,Z2214⟩,⟨Z2845,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2845,Z2845⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z5122 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z6262 u104 104),Z2345,Z2345⟩,⟨(R u121 Z2974 121),Z7380,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z697 u6 6),Z4380,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u86 Z1537 86),Z5264,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2474,Z6795,Z2474,Z2474⟩,⟨(R Z3208 u128 128),(R (R Z7590 u34 34) u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z898,Z4656,Z898,Z898⟩,⟨Z1852,Z5417,Z1852,Z1852⟩,⟨Z2663,(R (R Z7085 u34 34) u98 98),Z2663,Z2663⟩,⟨Z3437,(R (R Z7735 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3721,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1195 u88 88),Z5034,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2234,Z5778,Z2234,Z2234⟩,⟨Z2866,(R (R Z7271 u104 104) u128 128),Z2866,Z2866⟩⟩,⟨⟨Z583,Z4108,Z583,Z583⟩,⟨(R u27 Z1403 27),(R Z5142 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R (R (R Z6456 u34 34) u88 88) u98 98),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7444 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z759,Z4452,Z759,Z759⟩,⟨(R u91 Z1590 91),Z5327,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2556,(R Z6825 u88 88),Z2556,Z2556⟩,⟨Z3271,Z7614,Z3271,Z3271⟩⟩,⟨⟨(R u91 Z967 91),Z4720,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5567,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2686,(R (R Z7128 u34 34) u98 98),Z2686,Z2686⟩,⟨Z3470,(R (R Z7751 u34 34) u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z406,Z3776,Z406,Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5065 u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2256,Z5847,Z2256,Z2256⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z7322 u34 34) u98 98),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z611,(R Z4176 u78 78),Z611,Z611⟩,⟨Z1467,(R Z5178 u78 78),Z1467,Z1467⟩,⟨Z2429,(R (R Z6557 u34 34) u98 98),Z2429,Z2429⟩,⟨(R Z3103 u128 128),Z7469,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z783,Z4520,Z783,Z783⟩,⟨Z1627,Z5358,Z1627,Z1627⟩,⟨(R Z2593 u98 98),(R Z6857 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3290,(R (R (R Z7649 u34 34) u88 88) u98 98),Z3290,Z3290⟩⟩,⟨⟨Z1008,(R Z4917 u78 78),Z1008,Z1008⟩,⟨(R u121 Z2106 121),Z5634,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2736 101),Z7160,(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3522,(R (R (R Z7767 u34 34) u98 98) u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3579,Z7818,(R u1 Z43 1)⟩,⟨(R u86 Z1070 86),Z4979,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2175,Z5696,Z2175,Z2175⟩,⟨Z2824,(R Z7226 u128 128),Z2824,Z2824⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨(R u27 Z1364 27),(R Z5104 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),(R (R Z6130 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2945 121),(R (R Z7360 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z674,Z4276,Z674,Z674⟩,⟨Z1512,Z5241,Z1512,Z1512⟩,⟨Z2449,(R Z6763 u128 128),Z2449,Z2449⟩,⟨Z3181,(R (R Z7529 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R Z826 u78 78),Z4604,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1815,Z5393,Z1815,Z1815⟩,⟨Z2650,Z7057,Z2650,Z2650⟩,⟨Z3385,(R (R Z7690 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨Z1149,Z5003,Z1149,Z1149⟩,⟨Z2222,Z5750,Z2222,Z2222⟩,⟨Z2853,(R (R Z7253 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z550 91),(R Z4052 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),(R Z5127 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,(R (R Z6312 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u121 Z2978 121),(R Z7394 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z729,Z4400,Z729,Z729⟩,⟨(R Z1549 u78 78),Z5290,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6801,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3251,(R (R Z7594 u34 34) u98 98),Z3251,Z3251⟩⟩,⟨⟨(R Z909 u22 22),Z4672,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5517,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2667,Z7093,Z2667,Z2667⟩,⟨Z3445,(R (R Z7739 u34 34) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3743,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R Z1199 u88 88),Z5039,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2239,Z5785,Z2239,Z2239⟩,⟨Z2870,Z7279,Z2870,Z2870⟩⟩,⟨⟨Z590,(R Z4124 u78 78),Z590,Z590⟩,⟨(R u91 Z1423 91),(R Z5147 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,(R (R Z6496 u34 34) u98 98),Z2411,Z2411⟩,⟨Z3069,(R (R Z7448 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨Z766,Z4468,Z766,Z766⟩,⟨(R u91 Z1597 91),Z5340,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2565 u34 34),Z6835,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3275,(R Z7622 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z979 91),(R Z4904 u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1996 101),Z5582,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2691,(R (R Z7132 u34 34) u98 98),Z2691,Z2691⟩,⟨Z3475,(R (R Z7755 u34 34) u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3786,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5070 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2260,Z5851,Z2260,Z2260⟩,⟨(R u57 Z2916 57),Z7329,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z617,Z4192,Z617,Z617⟩,⟨Z1481,(R Z5184 u78 78),Z1481,Z1481⟩,⟨Z2433,(R (R Z6562 u34 34) u98 98),Z2433,Z2433⟩,⟨(R u121 Z3136 121),(R (R Z7491 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z790,Z4536,Z790,Z790⟩,⟨(R (R Z1654 u88 88) u128 128),Z5366,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2618,(R Z6861 u104 104),Z2618,Z2618⟩,⟨Z3321,(R Z7655 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z1025,Z4924,Z1025,Z1025⟩,⟨(R Z2138 u34 34),Z5665,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u101 Z2745 101),(R (R Z7178 u34 34) u98 98),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3546,Z7787,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30750 ok30750)
